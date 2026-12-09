import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.Int.Interval

open scoped BigOperators

open Classical in
/-- Vertex weight is the sum of incoming labels minus the sum of outgoing labels. -/
noncomputable def FiveNodeCycleCount.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (v : V) : ℤ :=
  (∑ u, if u ∈ {u | G.Adj u v} then g u else 0) -
    (∑ u, if u ∈ {u | G.Adj v u} then g u else 0)

/-- A consecutive bijective labeling with a common vertex weight. -/
def FiveNodeCycleCount.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v : V, FiveNodeCycleCount.weight G g v = (k : ℤ)

/-- Each row is one consistently directed cycle. -/
def FiveNodeCycleCount.cycles (p L : ℕ) [NeZero L] : Digraph (Fin p × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- The weighted sum at shift zero retains both internal arc sets. -/
noncomputable def FiveNodeCycleCount.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => FiveNodeCycleCount.weight H h x = -g v
    | .inr x, .inl v => FiveNodeCycleCount.weight H h x = g v

open Classical in
/-- The distinct base vertices incident to a cross arc. -/
noncomputable def FiveNodeCycleCount.attachmentNodes {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (FiveNodeCycleCount.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (FiveNodeCycleCount.weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Definitions 1.4 and 1.5 at shift zero with exactly five attachment vertices. -/
def FiveNodeCycleCount.IsAttachment {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, FiveNodeCycleCount.weight H h x = 0 ∨
    ∃ v, |FiveNodeCycleCount.weight H h x| = g v) ∧
  Std.Asymm (FiveNodeCycleCount.weightedJoin G g H h).Adj ∧
  FiveNodeCycleCount.IsDDMLabeling
    (FiveNodeCycleCount.weightedJoin G g H h) (Sum.elim g h) ∧
  (FiveNodeCycleCount.attachmentNodes G g H h).card = 5

/-- The feasible counts at fixed length range over all finite labeled DDM bases. -/
def FiveNodeCycleCount.feasibleCounts (L : ℕ) : Set ℕ :=
  {p | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ) (h : Fin p × Fin L → ℤ),
      Std.Asymm G.Adj ∧ FiveNodeCycleCount.IsDDMLabeling G g ∧
        FiveNodeCycleCount.IsAttachment G g (FiveNodeCycleCount.cycles p L) h}

/-- Question 1.9 for five attachment vertices and common lengths three through five. -/
def wishpool_target_prop : Prop :=
  ∀ L : ℕ, 3 ≤ L → L ≤ 5 →
    IsLeast (FiveNodeCycleCount.feasibleCounts L) (if L = 3 then 7 else if L = 4 then 5 else 4)
