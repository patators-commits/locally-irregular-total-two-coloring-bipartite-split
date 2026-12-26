module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

@[expose] public section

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
