/-
The mapping class group of a surface with boundary and marked points as the set of path components
of its diffeomorphism group.
-/
import Canon.Lemmas.Checks.Surface.Proofs.MarkedIsotopy

/-!
# The mapping class group is `π₀(Diff⁺(S))`

Birman and Brendle (p. 6) give the group `Diff⁺(S)` of a surface `S` with boundary and punctures the
compact-open topology and define the mapping class group as the set `π₀(Diff⁺(S))` of its path
components.  `Surface.Mod` is the quotient by smooth isotopy; the two agree.

## Main results

* `Checks.PathComponents.exists_equiv_zerothHomotopy`: classes up to smooth isotopy are path
  components, with any number of boundary circles and marked points.
* `Checks.PathComponents.mem_smoothIsotopicToOne_iff_joined`: the path component of the identity.
-/

open Surface Checks.MappingClassComponents
open scoped Manifold ContDiff

namespace Checks.PathComponents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S} {g b : ℕ}

/-- **The mapping class group is `π₀(Diff⁺(S))`**: on a compact connected surface `S` with finitely
many marked points inside, the classes of diffeomorphisms up to smooth isotopy are the path
components of the group of diffeomorphisms in the compact-open topology. -/
theorem exists_equiv_zerothHomotopy (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) :
    ∃ e : Mod o P ≃ ZerothHomotopy (diffeoSpace o P),
      ∀ f : diffeoGroup o P, e (QuotientGroup.mk f) = Quotient.mk _ (point f) :=
  exists_equiv_of_forall fun _ _ hfk => MarkedIsotopy.mk_eq_mk_of_joined hS hP hPi hfk

/-- **A diffeomorphism is smoothly isotopic to the identity exactly when a path in `Diff⁺(S)`**,
continuous in the compact-open topology, joins it to the identity. -/
theorem mem_smoothIsotopicToOne_iff_joined (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) {f : diffeoGroup o P} :
    f ∈ smoothIsotopicToOne o P ↔ Joined (point f) (point 1) := by
  rw [← QuotientGroup.eq_one_iff]
  exact ⟨joined_of_mk_eq_mk, MarkedIsotopy.mk_eq_mk_of_joined hS hP hPi⟩

end Checks.PathComponents
