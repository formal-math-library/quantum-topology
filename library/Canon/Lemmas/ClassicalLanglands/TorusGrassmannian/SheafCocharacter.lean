/-
The points `t^λ` of the affine Grassmannian of a torus over reduced algebras.
-/
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Sheaf
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The reduced affine Grassmannian of a torus is discrete

Over a reduced algebra the point `t^λ` is the constant function `λ`, and every point of
`LT/L⁺T` is, Zariski locally on the algebra, one of the points `t^λ`.

## Main results

* `AlgebraicGeometry.torusQuotientEquiv_tPow`: the function of `t^λ`.
* `AlgebraicGeometry.exists_localization_eq_tPow`: points are locally of the form `t^λ`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] {X : Type u} [AddCommGroup X]

/-- The loop `t^λ` over an algebra. -/
def tPowLoop (R : CommAlgCat.{u} k) (lam : X →+ ℤ) : LoopGroup k (AddMonoidAlgebra k X) R :=
  ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map
    (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R)).hom
      (AffineGrassmannian.tPow k (AddMonoidAlgebra k X) (AddMonoidAlgebra.mapDomainBialgHom k lam))

/-- The value of `t^λ` at a character `χ` is `t^⟨λ, χ⟩`. -/
theorem charactersEval_tPowLoop (R : CommAlgCat.{u} k) (lam : X →+ ℤ) (χ : X) :
    (charactersEval k X (LaurentSeries R) (tPowLoop k R lam) (Multiplicative.ofAdd χ) :
      LaurentSeries R) = HahnSeries.single (lam χ) 1 := by
  change LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)
    (LaurentPolynomial.toLaurentSeriesAlgHom k
      (AddMonoidAlgebra.mapDomainBialgHom k lam (AddMonoidAlgebra.single χ 1))) = _
  have h : LaurentPolynomial.toLaurentSeriesAlgHom k
      (AddMonoidAlgebra.mapDomainBialgHom k lam (AddMonoidAlgebra.single χ 1)) =
      HahnSeries.single (lam χ) 1 := by
    simp [LaurentPolynomial.toLaurentSeriesAlgHom, -LaurentPolynomial.single_eq_C_mul_T]
    rw [Algebra.smul_def]
    simp
  rw [h]
  refine HahnSeries.ext (funext fun i => ?_)
  rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- Over a reduced algebra the point `t^λ` is the constant function `λ`. -/
theorem torusQuotientEquiv_tPow (R : CommAlgCat.{u} k) [_root_.IsReduced R] (lam : X →+ ℤ) :
    torusQuotientEquiv k X R (loopQuotientPoint k _ R (tPowLoop k R lam)) =
      LocallyConstant.const (PrimeSpectrum R) lam := by
  rw [torusQuotientEquiv_point]
  refine LocallyConstant.ext fun p => AddMonoidHom.ext fun χ => ?_
  rw [torusCosetEquiv_ofLoop, charactersEval_tPowLoop, LocallyConstant.coe_const,
    Function.const_apply]
  refine LaurentSeries.degreeAt_eq (fun i hi => ?_) ?_
  · rw [HahnSeries.coeff_single_of_ne (ne_of_lt hi)]
    exact zero_mem _
  · rw [HahnSeries.coeff_single_same]
    exact fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- Every point over a reduced algebra is, near each prime, one of the points `t^λ`. -/
theorem exists_localization_eq_tPow (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (y : (loopQuotient k (AddMonoidAlgebra k X)).obj R) (p : PrimeSpectrum R) :
    ∃ e : R, e ∉ p.asIdeal ∧ ∃ lam : X →+ ℤ,
      (loopQuotient k (AddMonoidAlgebra k X)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away e)) :
            R ⟶ CommAlgCat.of k (Localization.Away e)) y =
        loopQuotientPoint k _ (CommAlgCat.of k (Localization.Away e))
          (tPowLoop k (CommAlgCat.of k (Localization.Away e)) lam) := by
  set d := torusQuotientEquiv k X R y
  obtain ⟨_, ⟨e, rfl⟩, hp, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ {q | d q = d p} from rfl) (d.isLocallyConstant.isOpen_fiber (d p))
  refine ⟨e, hp, d p, ?_⟩
  have : _root_.IsReduced (Localization.Away e) :=
    inferInstance
  apply (torusQuotientEquiv k X (CommAlgCat.of k (Localization.Away e))).injective
  rw [torusQuotientEquiv_map, torusQuotientEquiv_tPow]
  refine LocallyConstant.ext fun q => ?_
  have hq : PrimeSpectrum.comap (algebraMap R (Localization.Away e)) q ∈
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away e) e]
    exact ⟨q, rfl⟩
  exact hle hq

end AlgebraicGeometry
