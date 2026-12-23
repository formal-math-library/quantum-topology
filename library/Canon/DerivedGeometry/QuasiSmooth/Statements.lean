import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre
import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.DerivedGeometry.QuasiSmooth.SingularityIdeal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# The theorem on quasi-smooth schemes and their singularities
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

/-- Let `Z` be a derived scheme almost of finite type over a field `k` of characteristic zero.
`Z` is quasi-smooth exactly when every point lies in an affine chart that is the derived fibre
over `0` of a map `φ : U → 𝔸^m` with `U` smooth and affine.  When it is, `Sing(Z)` is over every
affine chart the spectrum of the symmetric algebra of `H¹(T)`; over a chart that is such a fibre
the classical scheme is the zero locus of `φ` and the coordinates give a closed embedding of
`Sing(Z)` in `Z₀ × 𝔸^m` with the ideal of the pairs `(z, ξ)` such that `∑ ξ_i dφ_i(z) = 0`; and
`Z` is smooth and classical exactly when `Sing(Z) → Z₀` is an isomorphism.

Catalogue: qt-thm-w-gl-quasi-smooth-schemes-and-sing
First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture.
See more: arinkin-gaitsgory-singular-support p.17 ; arinkin-gaitsgory-singular-support p.20 ; arinkin-gaitsgory-singular-support p.21
Convention: charts are affine opens with a semifree presentation; schemes are functors of points on ordinary algebras, so being over a chart is a pullback of such functors; smooth means that the classical algebra of each chart is smooth. -/
theorem quasiSmooth_singularities {k : Type u} [Field k] [CharZero k] (Z : Prestack k)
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
        IsIso (singularityProjection Z hstack hcover hqs))) :=
  sorry

end DerivedGeometry.Prestack
