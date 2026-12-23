import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.QuasiSmooth.Statements
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Loops
import Canon.Lemmas.FurtherTheory.QuasiSmooth.Assembly
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# The theorem on quasi-smooth schemes and their singularities: proof
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

/-- The theorem on quasi-smooth schemes and their singularities.

Route: the results that the source cites become the following lemmas.  For Lemma 2.1.9 and
Proposition 2.1.10, a quasi-smooth algebra is near each prime the derived fibre of a map of affine
spaces (`Localisation.exists_derivedFibrePresentation_near`), and a derived fibre of a smooth
algebra is quasi-smooth (`DerivedFibrePresentation.isQuasiSmoothAlgebra`), so Corollary 2.1.6 is
`isQuasiSmooth_iff_isCoveredByCharts`.  For the cone of 2.3.5, the classes of the coordinates
present `H¹(T)` (`DerivedFibrePresentation.exists_coordinateClasses`), whence the singularity
ring (`DerivedFibrePresentation.exists_singularityRing_presentation`).  For Lemma 2.1.2, smooth
classical algebras are those without classes of degree two
(`subsingleton_degreeTwoClass_iff_smooth`), whence
`FurtherTheory.QuasiSmooth.isClassical_and_smooth_iff_isIso_projection`.

Departures: the argument is on semifree dg algebras, through `isEquivalence_toAnimated`; those of
affine opens are almost of finite type (`isAlmostFiniteType_of_isAffineOpenPoint`); cycles cut out
basic opens of charts (`exists_basicOpen`) and every chart of a quasi-smooth scheme is quasi-smooth
(`AffineChart.isQuasiSmoothAlgebra_of_basicOpen`); the gluing that the source takes for granted is
`exists_singularityStep_forward`, `exists_singularityStep_backward`, `span_eq_top_of_eqvGen` and
`isPullback_sheafify_gluedPointsMap`; descent enters only as part of the notion of a quasi-smooth
scheme, which is otherwise read chart by chart. -/
theorem quasiSmooth_singularities_proved {k : Type u} [Field k] [CharZero k] (Z : Prestack k)
    (hstack : IsDerivedStack Z.obj) (hcover : HasAffineOpenCover Z)
    (hfin : IsLocallyAlmostFiniteType Z) :
    (IsQuasiSmooth Z ↔
      IsCoveredByCharts Z {y | ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (m : ℕ)
        (φ : Fin m → R) (θ : R →ₐ[k] y.algebra.1.zeroHomology),
        Algebra.Smooth k R ∧ Nonempty (DerivedFibrePresentation φ y.algebra θ)}) ∧
    (∀ hqs : IsQuasiSmooth Z,
      (∀ y : AffineChart Z,
        IsPullback (y.singularityMap hstack hcover hqs) y.singularityBase
          (singularityProjection Z hstack hcover hqs) (y.classicalMap hstack hcover)) ∧
      (∀ (y : AffineChart Z) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] (m : ℕ)
          (φ : Fin m → R) (θ : R →ₐ[k] y.algebra.1.zeroHomology)
          (P : DerivedFibrePresentation φ y.algebra θ),
        Function.Surjective θ ∧ RingHom.ker θ = Ideal.span (Set.range φ) ∧
          ∃ c : Fin m → DG.DegreeTwoClass y.algebra.1,
            (∀ i, P.IsCoordinateClass i (c i)) ∧
              let β : MvPolynomial (Fin m) R →+* DG.SingularityRing y.algebra.1 :=
                MvPolynomial.eval₂Hom
                  ((algebraMap y.algebra.1.zeroHomology (DG.SingularityRing y.algebra.1)).comp
                    θ.toRingHom)
                  fun i => SymmetricAlgebra.ι y.algebra.1.zeroHomology
                    (DG.DegreeTwoClass y.algebra.1) (c i)
              Function.Surjective β ∧
                RingHom.ker β = (singularityIdeal k φ).comap
                  (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span (Set.range φ))))) ∧
      ((IsClassical Z ∧ ∀ y : AffineChart Z, Algebra.Smooth k y.algebra.1.zeroHomology) ↔
        IsIso (singularityProjection Z hstack hcover hqs))) := by
  have hT := isEquivalence_toAnimated k
  have hbasic := exists_basicOpen (Y := Z) hT
  have hfin (y) (hy : IsAffineOpenPoint Z y) : animatedAlgebras.IsAlmostFiniteType _ :=
    FurtherNotions.LocallyFiniteScheme.isAlmostFiniteType_of_isAffineOpenPoint hfin hy
  exact FurtherTheory.QuasiSmooth.quasiSmooth_singularities_of_inputs hT hfin hbasic hstack hcover
    (fun hZ => exists_singularityStep_forward hfin
      (fun y => y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hZ) hT hbasic)
    (fun hZ => exists_singularityStep_backward hfin
      (fun y => y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hZ) hT hbasic)
    (fun hZ => span_eq_top_of_eqvGen hfin
      (fun y => y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hZ) hT hbasic)

end DerivedGeometry.Prestack
