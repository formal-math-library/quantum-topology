import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.DerivedGeometry.QuasiSmooth.SingularityIdeal
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Presentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Symmetric
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Coordinates
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# The singularities over a derived fibre

Over a chart that is the derived fibre over `0` of a map `φ` from a smooth affine scheme to affine
space, the classical scheme is the zero locus of `φ` and the classes of the coordinates present
the singularity ring as the polynomials modulo the preimage of the singularity ideal.

## Main results

* `DerivedGeometry.DerivedFibrePresentation.exists_singularityRing_presentation`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DerivedFibrePresentation

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {R : Type u} [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- **The singularities of a derived fibre.** The classes of the coordinates present the
singularity ring of a derived fibre of a smooth algebra as the polynomials on the zero locus in
as many variables, modulo the singularity ideal. -/
theorem exists_singularityRing_presentation (P : DerivedFibrePresentation φ A θ) :
    Function.Surjective θ ∧ RingHom.ker θ = Ideal.span (Set.range φ) ∧
      ∃ c : Fin m → DG.DegreeTwoClass A.1, (∀ i, P.IsCoordinateClass i (c i)) ∧
        let β : MvPolynomial (Fin m) R →+* DG.SingularityRing A.1 :=
          MvPolynomial.eval₂Hom
            ((algebraMap A.1.zeroHomology (DG.SingularityRing A.1)).comp θ.toRingHom)
            fun i => SymmetricAlgebra.ι A.1.zeroHomology (DG.DegreeTwoClass A.1) (c i)
        Function.Surjective β ∧
          RingHom.ker β = (singularityIdeal k φ).comap
            (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span (Set.range φ)))) := by
  obtain ⟨hθ, hker⟩ := P.surjective_and_ker
  obtain ⟨c, hc, hsurj, hrel⟩ := P.exists_coordinateClasses
  exact ⟨hθ, hker, c, hc, eval₂_surjective_and_ker_eq_comap_singularityIdeal k φ θ.toRingHom
    hθ hker c hsurj hrel⟩

end DerivedGeometry.DerivedFibrePresentation
