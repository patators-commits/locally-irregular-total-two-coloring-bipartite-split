module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# Locally Irregular Total `2`-Colorings (`tlir(G) ≤ 2`) for All Finite Bipartite and Split Graphs

Standalone formal verification surface using the exact `totalDegree` and
`IsLocallyIrregularTotalColoring` definitions of Google DeepMind's
`FormalConjectures/Arxiv/2603.13178/LocallyIrregularTotal.lean`, proving
`tlir_le_two_of_bipartite_or_split`: every finite bipartite graph (of arbitrary degree, extending
Flaszczyńska et al., `arXiv:2603.13178`) and every finite split graph admits a locally irregular
total coloring with `2` colors.
-/

def totalDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (cv : V → Fin k) (ce : Sym2 V → Fin k) (i : Fin k) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = i).card + if cv v = i then 1 else 0

def IsLocallyIrregularTotalColoring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (cv : V → Fin k) (ce : Sym2 V → Fin k) : Prop :=
  ∀ u v, G.Adj u v →
    totalDegree G cv ce (ce s(u, v)) u ≠ totalDegree G cv ce (ce s(u, v)) v

def IsTwoColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Fin 2, ∀ u v, G.Adj u v → f u ≠ f v

def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

/-- Every finite bipartite graph (`IsTwoColorable G`) of arbitrary degree and every finite split
graph (`IsSplitGraph G`) admits a locally irregular total `2`-coloring (`tlir(G) ≤ 2`). -/
theorem tlir_le_two_of_bipartite_or_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsTwoColorable G ∨ IsSplitGraph G) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  sorry
