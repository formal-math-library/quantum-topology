import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.Topology.KrullDimension

/-!
# The dimension of the closure of a set

The dimension of the closure of a dense set is that of the space, the empty set has no dimension,
and a set in a discrete space has dimension `0` unless it is empty.
-/

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.Perverse

variable {X : Type*} [TopologicalSpace X]

/-- The closure of a dense set has the dimension of the space. -/
theorem topologicalKrullDim_closure {s : Set X} (h : Dense s) :
    topologicalKrullDim (closure s) = topologicalKrullDim X := by
  rw [h.closure_eq]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph

variable (X) in
/-- The empty set has no dimension. -/
theorem topologicalKrullDim_closure_empty : topologicalKrullDim (closure (∅ : Set X)) = ⊥ := by
  rw [closure_empty]
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds (∅ : Set X)) :=
    ⟨fun s => (s.isIrreducible.nonempty.some : (∅ : Set X)).2⟩
  exact Order.krullDim_eq_bot

/-- The closure of a set has a dimension if and only if the set is not empty. -/
theorem zero_le_topologicalKrullDim_closure_iff (s : Set X) :
    0 ≤ topologicalKrullDim (closure s) ↔ s.Nonempty := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [topologicalKrullDim_closure_empty] at h
      exact absurd h (by simp)
    · exact hs
  · have : Nonempty (TopologicalSpace.IrreducibleCloseds (closure s)) :=
      ⟨⟨closure {⟨x, subset_closure hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg

/-- In a discrete space the closure of a set has dimension `0`, unless the set is empty. -/
theorem le_topologicalKrullDim_closure_iff [DiscreteTopology X] (s : Set X) (n : ℕ) :
    n ≤ topologicalKrullDim (closure s) ↔ s.Nonempty ∧ n = 0 := by
  rw [← zero_le_topologicalKrullDim_closure_iff]
  refine ⟨fun h => ⟨(Nat.cast_nonneg n).trans h, ?_⟩, fun ⟨h, hn⟩ => hn ▸ h⟩
  exact Nat.le_zero.1 (mod_cast h.trans (topologicalKrullDim_zero_of_discreteTopology _))

variable {C : Type*} [Category* C] (S : SchemeCategory C)

instance : Nonempty (S.scheme.obj S.point).left :=
  ⟨inv (S.scheme.obj S.point).hom (IsLocalRing.closedPoint S.k)⟩

/-- The point is a discrete space. -/
instance : DiscreteTopology (S.scheme.obj S.point).left :=
  have : Subsingleton (S.scheme.obj S.point).left :=
    (Scheme.homeoOfIso (asIso (S.scheme.obj S.point).hom)).injective.subsingleton
  inferInstance

end ComplementaryLemmas.Perverse
