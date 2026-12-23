import Canon.Manifold.CompactIsotopy

/-!
# Maps isotopic to the identity in the complement of a set

A map of a manifold is isotopic to the identity in the complement of a set when it is the end of
an isotopy that moves points only in a compact set missing the given set.

## Main definitions

* `Export.IsIsotopicToIdOff`: the map is isotopic to the identity in the complement of a set.
-/

open scoped Manifold ContDiff

namespace Export

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The map `h` of the manifold `N` is isotopic to the identity in the complement of the set `W`:
it is the stage at time `1` of a smooth isotopy from the identity, all of whose stages fix every
point outside one compact set that does not meet `W`.  Such a map is a diffeomorphism of `N` and
fixes `W` pointwise.

See more: standard textbooks
Convention: isotopy is with compact support in the complement, so that it extends by the identity to all of `N` and the map is a diffeomorphism of `N`. -/
def IsIsotopicToIdOff (W : Set N) (h : N → N) : Prop :=
  ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N, Manifold.IsCompactlySupportedIsotopy IN ψ ∧
    (∃ K : Set N, IsCompact K ∧ Disjoint K W ∧ ∀ t, ∀ x ∉ K, ψ t x = x) ∧ ⇑(ψ 1) = h

end Export
