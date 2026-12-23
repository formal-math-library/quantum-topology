import Canon.Geometry.Manifold.Bordism.DisjointUnion

namespace SurfaceGenus

/-- If `Surface.HasGenus S g` holds for some `g` (`S` is homeomorphic to a bordered polygon model
of genus `g`), then `Surface.HasGenus S (Surface.genus S)` holds: the least such `g` is itself a
genus of `S`.
Catalogue: qt-def-genus-of-a-surface-with-boundary. -/
theorem hasGenus_genus (S : Type*) [TopologicalSpace S] (h : ∃ g, Surface.HasGenus S g) :
    Surface.HasGenus S (Surface.genus S) :=
  Nat.sInf_mem h

/-- If no `g` satisfies `Surface.HasGenus S g`, then `Surface.genus S = 0`: the infimum of the
empty set of natural numbers. This `0` is no genus of `S`.
Catalogue: qt-def-genus-of-a-surface-with-boundary. -/
theorem genus_eq_zero_of_not_exists_hasGenus (S : Type*) [TopologicalSpace S]
    (h : ¬ ∃ g, Surface.HasGenus S g) : Surface.genus S = 0 :=
  Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun g hg => h ⟨g, hg⟩))

end SurfaceGenus
