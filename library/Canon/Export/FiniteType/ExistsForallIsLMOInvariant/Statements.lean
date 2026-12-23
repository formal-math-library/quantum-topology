/-
Well-definedness of the LMO invariant of integral homology spheres.
-/
import Canon.LMO.ZInvariant
import Canon.Jacobi.BaseChange
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.FiniteType

/-!
# The LMO invariant descends to integral homology spheres

The LMO invariant is a function of the class of an integral homology sphere, with rational
coefficients.
-/

open scoped Manifold

namespace Export

open Jacobi

/-- **Well-definedness of the LMO invariant on integral homology spheres.** There is a function
`Z` that sends the class of an integral homology sphere to a rational series of trivalent graphs,
equal on orientation-preservingly homeomorphic spheres, such that for every oriented integral
homology sphere `M` the LMO invariant of `M` has one value, `Z` of the class of `M` read with
complex coefficients. Neither the existence of surgery presentations nor the invariance under
handle slides is assumed: both are part of what is claimed.

Catalogue: qt-thm-w-export-finitetype-lmo-exists-forall-islmoinvariant
Convention: the term of index `n` of a series is its part with `2n` trivalent vertices; classes of homology spheres are those of orientation-preserving diffeomorphism, and the equality on homeomorphic spheres is stated too. -/
theorem exists_forall_isLMOValue_iff :
    ∃ Z : Manifold3.HomologySphereClass → Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        LMO.IsValue M z ↔
          z = Space.Completed.baseChange (algebraMap ℚ ℂ) (Z (Quot.mk _ ⟨M, hM⟩))) ∧
      ∀ (M M' : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
        (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier),
        (∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f) →
          Z (Quot.mk _ ⟨M, hM⟩) = Z (Quot.mk _ ⟨M', hM'⟩) :=
  sorry

end Export
