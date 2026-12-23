/-
The mapping class group as the set of components of the group of homeomorphisms.
-/
import Canon.Lemmas.Checks.IsotopyComponents
import Canon.Surface.Homeotopy

/-!
# The mapping class group as a set of components

Paris defines the mapping class group of a surface with punctures as `π₀` of the group of
orientation-preserving homeomorphisms that fix the boundary and keep the punctures, with the
compact-open topology.  The mapping class group of the library is this set.

## Main results

* `Surface.HomeoMod.exists_equiv_components`: mapping classes are the path components.
-/

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- **The mapping class group is `π₀ (Homeo⁺ (S, P))`**, for the compact-open topology on the group
`Homeo⁺ (S, P)` of the orientation-preserving homeomorphisms that fix the boundary pointwise and
keep the marked points: the class of a homeomorphism is its path component. -/
theorem HomeoMod.exists_equiv_components [LocallyCompactSpace S] (o : Manifold.Orientation I S)
    (P : Set S) :
    letI : TopologicalSpace (homeoGroup o P) :=
      .induced (fun k : homeoGroup o P => ((k : S ≃ₜ S) : C(S, S))) inferInstance
    ∃ e : HomeoMod o P ≃ ZerothHomotopy (homeoGroup o P),
      ∀ k, e (HomeoMod.mk k) = ZerothHomotopy.mk k :=
  Checks.IsotopyComponents.exists_equiv_zerothHomotopy

end Surface
