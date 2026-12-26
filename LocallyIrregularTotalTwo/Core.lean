module

public import LocallyIrregularTotalTwo.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

set_option maxHeartbeats 400000

private def tlTone (m t : ℕ) : Fin 2 := if t < m then 0 else 1
private def tlOuter (m : ℕ) : Fin 2 := if m % 2 = 0 then 0 else 1
private def tlMirror (m r : ℕ) : ℕ := if r + m / 2 < m then m - m / 2 - 1 - r else r
private def tlBase (m a : ℕ) (i : Fin 2) : ℕ := if i = 0 then m - a else a
private def tlScore (m a d : ℕ) (i : Fin 2) : ℕ :=
  tlBase m a i + if tlTone m (a + m / 2) = i then d else 0

private theorem tl_fz : ¬ ((1 : Fin 2) = 0) := by decide
private theorem tl_zf : ¬ ((0 : Fin 2) = 1) := by decide

private theorem tl_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · left
    exact Fin.ext h0
  · right
    exact Fin.ext (by show i.val = 1; omega)

private theorem tl_ranks {V : Type} [DecidableEq V] (d : V → ℕ) :
    ∀ (n : ℕ) (s : Finset V), s.card = n → ∃ r : V → ℕ, (∀ x ∈ s, r x < n) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (r x < r y ∧ d x ≤ d y) ∨ (r y < r x ∧ d y ≤ d x) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have h0 : s = ∅ := Finset.card_eq_zero.mp hs
    subst h0
    exact ⟨fun _ => 0, fun x hx => by simp at hx, fun x hx => by simp at hx⟩
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image s d hne
    have hc : (s.erase z).card = n := by
      have h1 := Finset.card_erase_of_mem hz
      omega
    obtain ⟨r, hr, ho⟩ := ih (s.erase z) hc
    refine ⟨fun x => if x = z then n else r x, ?_, ?_⟩
    · intro x hx
      show (if x = z then n else r x) < n + 1
      by_cases h : x = z
      · rw [if_pos h] <;> omega
      · have h1 := hr x (Finset.mem_erase.mpr ⟨h, hx⟩)
        rw [if_neg h] <;> omega
    · intro x hx y hy hxy
      show ((if x = z then n else r x) < (if y = z then n else r y) ∧ d x ≤ d y) ∨
        ((if y = z then n else r y) < (if x = z then n else r x) ∧ d y ≤ d x)
      by_cases hxz : x = z
      · have hyz : ¬ y = z := fun h => hxy (hxz.trans h.symm)
        rw [if_pos hxz, if_neg hyz]
        refine Or.inr ⟨hr y (Finset.mem_erase.mpr ⟨hyz, hy⟩), ?_⟩
        rw [hxz]
        exact hmax y hy
      · by_cases hyz : y = z
        · rw [if_neg hxz, if_pos hyz]
          refine Or.inl ⟨hr x (Finset.mem_erase.mpr ⟨hxz, hx⟩), ?_⟩
          rw [hyz]
          exact hmax x hx
        · rw [if_neg hxz, if_neg hyz]
          exact ho x (Finset.mem_erase.mpr ⟨hxz, hx⟩) y (Finset.mem_erase.mpr ⟨hyz, hy⟩) hxy

private theorem tl_countRange (m b : ℕ) (hb : b ≤ m) (i : Fin 2) :
    ((Finset.range m).filter fun j => tlTone m (b + j) = i).card = tlBase m b i := by
  rcases tl_fin2 i with rfl | rfl
  · have h : ((Finset.range m).filter fun j => tlTone m (b + j) = 0) = Finset.range (m - b) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      unfold tlTone
      by_cases h1 : b + j < m
      · rw [if_pos h1]
        exact ⟨fun _ => by omega, fun _ => ⟨by omega, rfl⟩⟩
      · rw [if_neg h1]
        exact ⟨fun h2 => absurd h2.2 tl_fz, fun h2 => absurd h2 (by omega)⟩
    rw [h, Finset.card_range]
    unfold tlBase
    rw [if_pos (rfl : (0 : Fin 2) = 0)]
  · have h : ((Finset.range m).filter fun j => tlTone m (b + j) = 1) = Finset.Ico (m - b) m := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      unfold tlTone
      by_cases h1 : b + j < m
      · rw [if_pos h1]
        exact ⟨fun h2 => absurd h2.2 tl_zf, fun h2 => absurd h2.1 (by omega)⟩
      · rw [if_neg h1]
        exact ⟨fun h2 => ⟨by omega, h2.1⟩, fun h2 => ⟨h2.2, rfl⟩⟩
    rw [h, Nat.card_Ico]
    unfold tlBase
    rw [if_neg tl_fz]
    omega

private theorem tl_countRow {V : Type} (s : Finset V) (a : V → ℕ) (m : ℕ)
    (hm : s.card = m) (hb : ∀ x ∈ s, a x < m) (hi : Set.InjOn a (s : Set V))
    (b : ℕ) (hle : b ≤ m) (i : Fin 2) :
    (s.filter fun x => tlTone m (b + a x) = i).card = tlBase m b i := by
  have himg : s.image a = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hb x hx)
    · exact le_of_eq (by rw [Finset.card_range, Finset.card_image_of_injOn hi, hm])
  have hj : Set.InjOn a ((s.filter fun x => tlTone m (b + a x) = i : Finset V) : Set V) :=
    hi.mono (Finset.coe_subset.mpr (Finset.filter_subset _ s))
  have him : (s.filter fun x => tlTone m (b + a x) = i).image a =
      (Finset.range m).filter fun j => tlTone m (b + j) = i := by
    rw [← himg]
    ext j
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hp⟩
    · rintro ⟨⟨x, hx, rfl⟩, hp⟩
      exact ⟨x, ⟨hx, hp⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hj, him]
  exact tl_countRange m b hle i

private theorem tl_mirror_lt {m t : ℕ} (ht : t < m) : tlMirror m t < m := by
  unfold tlMirror
  split_ifs <;> omega

private theorem tl_mirror_inj {m x y : ℕ} (hx : x < m) (hy : y < m)
    (h : tlMirror m x = tlMirror m y) : x = y := by
  unfold tlMirror at h
  split_ifs at h <;> omega

private theorem tl_score_lo {m a d : ℕ} (h : a + m / 2 < m) :
    tlScore m a d 0 = m - a + d ∧ tlScore m a d 1 = a := by
  have ht : tlTone m (a + m / 2) = 0 := by unfold tlTone; rw [if_pos h]
  unfold tlScore tlBase
  rw [ht, if_pos (rfl : (0 : Fin 2) = 0), if_pos (rfl : (0 : Fin 2) = 0), if_neg tl_fz,
    if_neg tl_zf]
  exact ⟨rfl, rfl⟩

private theorem tl_score_hi {m a d : ℕ} (h : ¬ a + m / 2 < m) :
    tlScore m a d 0 = m - a ∧ tlScore m a d 1 = a + d := by
  have ht : tlTone m (a + m / 2) = 1 := by unfold tlTone; rw [if_neg h]
  unfold tlScore tlBase
  rw [ht, if_pos (rfl : (0 : Fin 2) = 0), if_neg tl_fz, if_neg tl_fz,
    if_pos (rfl : (1 : Fin 2) = 1)]
  exact ⟨rfl, rfl⟩

private theorem tl_rank_lo {m x d : ℕ} (h : x + m / 2 < m) :
    tlScore m (tlMirror m x) d 0 = m - (m - m / 2 - 1 - x) + d ∧
      tlScore m (tlMirror m x) d 1 = m - m / 2 - 1 - x := by
  have hm : tlMirror m x = m - m / 2 - 1 - x := by unfold tlMirror; rw [if_pos h]
  rw [hm]
  exact tl_score_lo (by omega)

private theorem tl_rank_hi {m x d : ℕ} (h : ¬ x + m / 2 < m) :
    tlScore m (tlMirror m x) d 0 = m - x ∧ tlScore m (tlMirror m x) d 1 = x + d := by
  have hm : tlMirror m x = x := by unfold tlMirror; rw [if_neg h]
  rw [hm]
  exact tl_score_hi h

private theorem tl_separate {m r t d e : ℕ} (i : Fin 2) (hrt : r < t) (htm : t < m)
    (hde : d ≤ e) : tlScore m (tlMirror m r) d i ≠ tlScore m (tlMirror m t) e i := by
  rcases tl_fin2 i with rfl | rfl
  · by_cases ht : t + m / 2 < m
    · rw [(tl_rank_lo (d := d) (show r + m / 2 < m by omega)).1, (tl_rank_lo (d := e) ht).1]
      omega
    · rw [(tl_rank_hi (d := e) ht).1]
      by_cases hr : r + m / 2 < m
      · rw [(tl_rank_lo (d := d) hr).1]
        omega
      · rw [(tl_rank_hi (d := d) hr).1]
        omega
  · by_cases ht : t + m / 2 < m
    · rw [(tl_rank_lo (d := d) (show r + m / 2 < m by omega)).2, (tl_rank_lo (d := e) ht).2]
      omega
    · rw [(tl_rank_hi (d := e) ht).2]
      by_cases hr : r + m / 2 < m
      · rw [(tl_rank_lo (d := d) hr).2]
        omega
      · rw [(tl_rank_hi (d := d) hr).2]
        omega

private theorem tl_crossGap (m a d : ℕ) (hd : 0 < d) :
    tlBase m (m / 2) (tlTone m (a + m / 2)) +
        (if tlOuter m = tlTone m (a + m / 2) then 1 else 0) <
      tlScore m a d (tlTone m (a + m / 2)) := by
  by_cases h : a + m / 2 < m
  · have ht : tlTone m (a + m / 2) = 0 := by unfold tlTone; rw [if_pos h]
    rw [ht, (tl_score_lo (d := d) h).1]
    unfold tlBase tlOuter
    rw [if_pos (rfl : (0 : Fin 2) = 0)]
    by_cases e : m % 2 = 0
    · rw [if_pos e, if_pos (rfl : (0 : Fin 2) = 0)]
      omega
    · rw [if_neg e, if_neg tl_fz]
      omega
  · have ht : tlTone m (a + m / 2) = 1 := by unfold tlTone; rw [if_neg h]
    rw [ht, (tl_score_hi (d := d) h).2]
    unfold tlBase tlOuter
    rw [if_neg tl_fz]
    by_cases e : m % 2 = 0
    · rw [if_pos e, if_neg tl_zf]
      omega
    · rw [if_neg e, if_pos (rfl : (1 : Fin 2) = 1)]
      omega

private theorem tl_bipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsTwoColorable G) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  obtain ⟨f, hf⟩ := h
  let ce : Sym2 V → Fin 2 := fun _ => 0
  let cv : V → Fin 2 := fun v =>
    if (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = 0).card % 2 = (f v).val then 1 else 0
  have par : ∀ v, totalDegree G cv ce 0 v % 2 = (f v).val := by
    intro v
    have hb : (f v).val < 2 := (f v).isLt
    show ((Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = 0).card +
      if cv v = 0 then 1 else 0) % 2 = (f v).val
    by_cases hv : (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = 0).card % 2 = (f v).val
    · have hc : cv v = 1 := by
        first
        | exact if_pos hv
        | simp only [cv, if_pos hv]
      rw [hc, if_neg tl_fz]
      omega
    · have hc : cv v = 0 := by
        first
        | exact if_neg hv
        | simp only [cv, if_neg hv]
      rw [hc, if_pos (rfl : (0 : Fin 2) = 0)]
      omega
  refine ⟨cv, ce, ?_⟩
  intro u v huv he
  apply hf u v huv
  apply Fin.ext
  have h1 := par u
  have h2 := par v
  have h3 : totalDegree G cv ce 0 u = totalDegree G cv ce 0 v := he
  omega

private theorem tl_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsSplitGraph G) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  obtain ⟨K, hK, hI⟩ := h
  obtain ⟨s, hs⟩ : ∃ s : Finset V, ∀ v, v ∈ s ↔ v ∈ K := by
    classical
    exact ⟨Finset.univ.filter fun v => v ∈ K, fun v => by simp⟩
  have clique : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y := by
    intro x hx y hy hne
    have hx' : x ∈ K := (hs x).mp hx
    have hy' : y ∈ K := (hs y).mp hy
    first
    | exact hK hx' hy' hne
    | exact (show K.Pairwise G.Adj from hK) hx' hy' hne
  have indep : ∀ x y, G.Adj x y → x ∉ s → y ∈ s := by
    intro x y hxy hx
    by_contra hy
    have hx' : x ∈ Kᶜ := Set.mem_compl fun h => hx ((hs x).mpr h)
    have hy' : y ∈ Kᶜ := Set.mem_compl fun h => hy ((hs y).mpr h)
    first
    | exact hI hx' hy' hxy.ne hxy
    | exact (hI hx' hy' hxy.ne).2 hxy
    | exact hI hx' hy' hxy
  obtain ⟨m, hm⟩ : ∃ m, s.card = m := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ,
      ∀ x, d x = (Finset.univ.filter fun y => G.Adj x y ∧ y ∉ s).card :=
    ⟨fun x => (Finset.univ.filter fun y => G.Adj x y ∧ y ∉ s).card, fun _ => rfl⟩
  obtain ⟨r, hr, ho⟩ := tl_ranks d m s hm
  obtain ⟨a, ha, hp⟩ : ∃ a : V → ℕ,
      (∀ x ∈ s, a x = tlMirror m (r x)) ∧ ∀ x, x ∉ s → a x = m / 2 :=
    ⟨fun x => if x ∈ s then tlMirror m (r x) else m / 2,
      fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have hb : ∀ x ∈ s, a x < m := by
    intro x hx
    rw [ha x hx]
    exact tl_mirror_lt (hr x hx)
  have hinj : Set.InjOn a (s : Set V) := by
    intro x hx y hy hxy
    have hx' : x ∈ s := Finset.mem_coe.mp hx
    have hy' : y ∈ s := Finset.mem_coe.mp hy
    rw [ha x hx', ha y hy'] at hxy
    have hr' := tl_mirror_inj (hr x hx') (hr y hy') hxy
    by_contra hne
    rcases ho x hx' y hy' hne with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  let cv : V → Fin 2 := fun x => if x ∈ s then tlTone m (a x + a x) else tlOuter m
  let ce : Sym2 V → Fin 2 :=
    Sym2.lift ⟨fun u v => tlTone m (a u + a v),
      fun u v => congrArg (tlTone m) (Nat.add_comm (a u) (a v))⟩
  have he : ∀ u v, ce s(u, v) = tlTone m (a u + a v) := by
    intro u v
    first
    | rfl
    | exact Sym2.lift_mk _ u v
  have inside : ∀ x ∈ s, ∀ i : Fin 2,
      totalDegree G cv ce i x = tlScore m (a x) (d x) i := by
    intro x hx i
    let A := s.filter fun y => tlTone m (a x + a y) = i
    let C := (Finset.univ.filter fun y => G.Adj x y ∧ y ∉ s).filter
      fun _ => tlTone m (a x + m / 2) = i
    have hA : A.card = tlBase m (a x) i :=
      tl_countRow s a m hm hb hinj (a x) (Nat.le_of_lt (hb x hx)) i
    have hC : C.card = if tlTone m (a x + m / 2) = i then d x else 0 := by
      by_cases ht : tlTone m (a x + m / 2) = i
      · have hCe : C = Finset.univ.filter fun y => G.Adj x y ∧ y ∉ s := by
          first
          | exact Finset.filter_true_of_mem fun y _ => ht
          | exact Finset.filter_eq_self.mpr fun y _ => ht
        rw [hCe, if_pos ht, hd x]
      · have hCe : C = ∅ := by
          first
          | exact Finset.filter_false_of_mem fun y _ => ht
          | exact Finset.filter_eq_empty_iff.mpr fun y _ => ht
        rw [hCe, if_neg ht, Finset.card_empty]
    have eqset : (Finset.univ.filter fun w => G.Adj x w ∧ ce s(x, w) = i) = A.erase x ∪ C := by
      ext y
      simp only [A, C, Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
        Finset.mem_univ, true_and, he]
      by_cases hy : y ∈ s
      · constructor
        · rintro ⟨hadj, hc⟩
          exact Or.inl ⟨hadj.ne.symm, hy, hc⟩
        · rintro (⟨hne, _, hc⟩ | ⟨⟨_, hns⟩, _⟩)
          · exact ⟨clique x hx y hy (Ne.symm hne), hc⟩
          · exact absurd hy hns
      · rw [hp y hy]
        constructor
        · rintro ⟨hadj, hc⟩
          exact Or.inr ⟨⟨hadj, hy⟩, hc⟩
        · rintro (⟨_, hs', _⟩ | ⟨⟨hadj, _⟩, hc⟩)
          · exact absurd hs' hy
          · exact ⟨hadj, hc⟩
    have disj : Disjoint (A.erase x) C := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hy1).2).1
    have hcv : cv x = tlTone m (a x + a x) := by
      first
      | exact if_pos hx
      | simp only [cv, if_pos hx]
    have hmem : x ∈ A ↔ cv x = i := by
      rw [hcv]
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hx, h⟩⟩
    have loop : (A.erase x).card + (if cv x = i then 1 else 0) = A.card := by
      by_cases hc : cv x = i
      · rw [if_pos hc]
        exact Finset.card_erase_add_one (hmem.mpr hc)
      · have hxA : x ∉ A := fun h => hc (hmem.mp h)
        have hE : A.erase x = A := by
          first
          | exact Finset.erase_eq_self.mpr hxA
          | exact Finset.erase_eq_of_notMem hxA
          | exact Finset.erase_eq_of_not_mem hxA
        rw [if_neg hc, Nat.add_zero, hE]
    have hu : (A.erase x ∪ C).card = (A.erase x).card + C.card := by
      first
      | exact Finset.card_union_of_disjoint disj
      | exact Finset.card_union_eq_card_add_card.mpr disj
    show (Finset.univ.filter fun w => G.Adj x w ∧ ce s(x, w) = i).card +
        (if cv x = i then 1 else 0) =
      tlBase m (a x) i + (if tlTone m (a x + m / 2) = i then d x else 0)
    rw [eqset, hu, Nat.add_right_comm, loop, hA, hC]
  have outside : ∀ y, y ∉ s → ∀ i : Fin 2,
      totalDegree G cv ce i y ≤ tlBase m (m / 2) i + (if tlOuter m = i then 1 else 0) := by
    intro y hy i
    have sub : (Finset.univ.filter fun w => G.Adj y w ∧ ce s(y, w) = i) ⊆
        s.filter fun w => tlTone m (m / 2 + a w) = i := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      rw [he, hp y hy] at hw'
      exact Finset.mem_filter.mpr ⟨indep y w hw'.1 hy, hw'.2⟩
    have hc : (s.filter fun w => tlTone m (m / 2 + a w) = i).card = tlBase m (m / 2) i :=
      tl_countRow s a m hm hb hinj (m / 2) (Nat.div_le_self m 2) i
    have hcv : cv y = tlOuter m := by
      first
      | exact if_neg hy
      | simp only [cv, if_neg hy]
    have hle : (Finset.univ.filter fun w => G.Adj y w ∧ ce s(y, w) = i).card ≤
        (s.filter fun w => tlTone m (m / 2 + a w) = i).card := by
      first
      | exact Finset.card_le_card sub
      | exact Finset.card_le_of_subset sub
    show (Finset.univ.filter fun w => G.Adj y w ∧ ce s(y, w) = i).card +
      (if cv y = i then 1 else 0) ≤ _
    rw [hcv, ← hc]
    exact Nat.add_le_add_right hle _
  have cross : ∀ x y, x ∈ s → y ∉ s → G.Adj x y →
      totalDegree G cv ce (ce s(x, y)) x ≠ totalDegree G cv ce (ce s(x, y)) y := by
    intro x y hx hy hxy
    have hdpos : 0 < d x := by
      rw [hd x]
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hy⟩⟩
    rw [he x y, hp y hy]
    have h0 := inside x hx (tlTone m (a x + m / 2))
    have h1 := outside y hy (tlTone m (a x + m / 2))
    have h2 := tl_crossGap m (a x) (d x) hdpos
    omega
  refine ⟨cv, ce, ?_⟩
  intro u v huv
  by_cases hu : u ∈ s
  · by_cases hv : v ∈ s
    · rw [inside u hu, inside v hv, ha u hu, ha v hv]
      rcases ho u hu v hv huv.ne with ⟨hlt, hle⟩ | ⟨hlt, hle⟩
      · exact tl_separate (ce s(u, v)) hlt (hr v hv) hle
      · exact (tl_separate (ce s(u, v)) hlt (hr u hu) hle).symm
    · exact cross u v hu hv huv
  · have hv : v ∈ s := indep u v huv hu
    have hswap : ce s(u, v) = ce s(v, u) := by
      rw [he u v, he v u, Nat.add_comm (a u) (a v)]
    rw [hswap]
    exact (cross v u hv hu huv.symm).symm

/-- Every bipartite or split graph admits a locally irregular total `2`-coloring. -/
theorem tlir_le_two_of_bipartite_or_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsTwoColorable G ∨ IsSplitGraph G) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  rcases hG with h | h
  · exact tl_bipartite G h
  · exact tl_split G h
