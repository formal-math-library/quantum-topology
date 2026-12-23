/-
The function field of a two-chart curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The function field of a two-chart curve

The fraction field of the overlap of a two-chart curve is a curve field, and the functions on a
chart are its elements regular wherever the coordinate of the chart is.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.isCurveField`.
* `ClassicalLanglands.Picard.TwoChartCurve.mem_range_iff₀`,
  `ClassicalLanglands.Picard.TwoChartCurve.mem_range_iff₁`.
-/

open AlgebraicSet CurveField
open Polynomial (aeval X)
open scoped Polynomial

universe u

namespace ClassicalLanglands.Picard

section Chart

variable {k : Type u} [Field k] {B A K : Type u} [CommRing B] [CommRing A] [Algebra k B]
  [Algebra k A] [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
  {i : B →ₐ[k] A} {u : B}

/-- The functions on a chart are integral over the polynomials in the coordinate. -/
theorem isIntegral_adjoin_of_finite (hfin : (aeval u : k[X] →ₐ[k] B).toRingHom.Finite) (b : B) :
    IsIntegral (Algebra.adjoin k {algebraMap A K (i u)}) (algebraMap A K (i b)) := by
  let _ := (aeval (R := k) u).toRingHom.toAlgebra
  have : Module.Finite k[X] B := hfin
  let z := algebraMap A K (i u)
  let φ : k[X] →ₐ[k] Algebra.adjoin k {z} :=
    aeval (⟨z, Algebra.self_mem_adjoin_singleton k z⟩ : Algebra.adjoin k {z})
  refine IsIntegral.map_of_comp_eq φ.toRingHom ((algebraMap A K).comp i.toRingHom) ?_
    (Algebra.IsIntegral.isIntegral (R := k[X]) b)
  have h : (Algebra.adjoin k {z}).val.comp φ =
      ((IsScalarTower.toAlgHom k A K).comp i).comp (aeval u) := by
    refine Polynomial.algHom_ext ?_
    simp [φ, z]
  exact RingHom.ext fun p => DFunLike.congr_fun h p

variable [IsFractionRing A K]

omit [Algebra k K] [IsScalarTower k A K] in
/-- Every element of the field is a fraction of functions on a chart. -/
theorem exists_eq_div_range (hu : IsUnit (i u)) (hpow : ∀ a, ∃ n : ℕ, i u ^ n * a ∈ i.range)
    (z : K) : ∃ a b : B, z = algebraMap A K (i a) / algebraMap A K (i b) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
  obtain ⟨n, hn⟩ := hpow a
  obtain ⟨m, hm⟩ := hpow b
  obtain ⟨a', ha'⟩ := hn
  obtain ⟨b', hb'⟩ := hm
  refine ⟨a' * u ^ m, b' * u ^ n, ?_⟩
  rw [map_mul i, map_mul i, map_pow i, map_pow i, show i a' = i u ^ n * a from ha',
    show i b' = i u ^ m * b from hb', show i u ^ n * a * i u ^ m = i u ^ n * i u ^ m * a by ring,
    show i u ^ m * b * i u ^ n = i u ^ n * i u ^ m * b by ring, map_mul (algebraMap A K) _ a,
    map_mul (algebraMap A K) _ b,
    mul_div_mul_left _ _ ((((hu.pow n).mul (hu.pow m)).map (algebraMap A K)).ne_zero)]

/-- The functions on a normal chart are the elements regular where its coordinate is. -/
theorem mem_range_iff_isRegularAway [IsAlgClosed k] [IsCurveField k K] [IsDomain B]
    [IsIntegrallyClosed B] (hi : Function.Injective i) (hu : IsUnit (i u))
    (hpow : ∀ a, ∃ n : ℕ, i u ^ n * a ∈ i.range)
    (hfin : (aeval u : k[X] →ₐ[k] B).toRingHom.Finite) (z : K) :
    z ∈ Set.range (fun b => algebraMap A K (i b)) ↔
      IsRegularAway k (algebraMap A K (i u)) z := by
  constructor
  · rintro ⟨b, rfl⟩
    exact mem_integralClosure_iff.1 (isIntegral_adjoin_of_finite hfin b)
  · intro hz
    let f : B →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp i
    let _ := f.toRingHom.toAlgebra
    have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2
      ((IsFractionRing.injective A K).comp hi)
    have : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
      obtain ⟨a, b, h⟩ := exists_eq_div_range hu hpow z
      exact ⟨a, b, h⟩
    have hle : ∀ p ∈ Algebra.adjoin k {algebraMap A K (i u)},
        p ∈ (algebraMap B K).range := fun p hp => by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hp
      obtain ⟨q, rfl⟩ := hp
      exact ⟨aeval u q, (Polynomial.aeval_algHom_apply f u q).symm⟩
    have hint : IsIntegral B z := by
      obtain ⟨p, hp, hpz⟩ := mem_integralClosure_iff.2 hz
      have hlift : p.map (algebraMap _ K) ∈ Polynomial.lifts (algebraMap B K) :=
        (Polynomial.lifts_iff_coeff_lifts _).2 fun j => by
          rw [Polynomial.coeff_map]
          exact hle _ (p.coeff j).2
      obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
      exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpz]⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint

end Chart

namespace TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
  [Algebra C.A K] [IsScalarTower k C.A K]

/-- The coordinate in the function field. -/
abbrev coordField : K :=
  algebraMap C.A K (C.i₀ C.t)

omit [Algebra k K] [IsScalarTower k C.A K] in
theorem coordField_inv [IsFractionRing C.A K] :
    (C.coordField K)⁻¹ = algebraMap C.A K (C.i₁ C.s) :=
  inv_eq_of_mul_eq_one_right (by rw [← map_mul, C.mul_eq_one, map_one])

theorem isUnit_coord₀ : IsUnit (C.i₀ C.t) :=
  IsUnit.of_mul_eq_one _ C.mul_eq_one

theorem isUnit_coord₁ : IsUnit (C.i₁ C.s) :=
  IsUnit.of_mul_eq_one _ (mul_comm (C.i₁ C.s) (C.i₀ C.t) ▸ C.mul_eq_one)

variable [IsFractionRing C.A K]

/-- The coordinate is transcendental. -/
theorem transcendental_coordField : Transcendental k (C.coordField K) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective C.A K)).2
    fun h => C.transcendental₀ ((isAlgebraic_algHom_iff C.i₀ C.injective₀).1 h)

include C in
/-- The fraction field of a two-chart curve is a curve field. -/
theorem isCurveField : IsCurveField k K := by
  have : Algebra.FiniteType k C.A₀ := by
    let _ := (aeval (R := k) C.t).toRingHom.toAlgebra
    have : IsScalarTower k k[X] C.A₀ := .of_algebraMap_eq fun c => by
      simp [RingHom.algebraMap_toAlgebra]
    have : Module.Finite k[X] C.A₀ := C.finite₀
    exact Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : Algebra.FiniteType k C.A := by
    let _ := C.i₀.toRingHom.toAlgebra
    have : IsScalarTower k C.A₀ C.A := .of_algebraMap_eq fun c => (C.i₀.commutes c).symm
    have : Algebra.FiniteType k C.A₀[X] :=
      Algebra.FiniteType.trans (S := C.A₀) inferInstance inferInstance
    refine Algebra.FiniteType.of_surjective
      ((aeval (C.i₁ C.s) : C.A₀[X] →ₐ[C.A₀] C.A).restrictScalars k) fun a => ?_
    obtain ⟨n, b, hb⟩ := C.exists_pow₀ a
    refine ⟨Polynomial.C b * X ^ n, ?_⟩
    rw [AlgHom.restrictScalars_apply, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      RingHom.algebraMap_toAlgebra]
    change C.i₀ b * C.i₁ C.s ^ n = a
    rw [show C.i₀ b = C.i₀ C.t ^ n * a from hb, mul_comm (C.i₀ C.t ^ n) a, mul_assoc, ← mul_pow,
      C.mul_eq_one, one_pow, mul_one]
  have : Algebra.EssFiniteType C.A K := .of_isLocalization K (nonZeroDivisors C.A)
  have := Algebra.EssFiniteType.comp k C.A K
  refine { trdeg_eq_one := le_antisymm ?_ ?_ }
  · have : Algebra.IsAlgebraic (Algebra.adjoin k {C.coordField K}) K := ⟨fun z => by
      obtain ⟨a, b, rfl⟩ := exists_eq_div_range C.isUnit_coord₀ C.exists_pow₀ z
      rw [div_eq_mul_inv]
      exact (isIntegral_adjoin_of_finite C.finite₀ a).isAlgebraic.mul
        (isIntegral_adjoin_of_finite C.finite₀ b).isAlgebraic.inv⟩
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k {C.coordField K}).trans (by simp)
  · rw [Cardinal.one_le_iff_ne_zero, trdeg_ne_zero_iff]
    exact ⟨⟨_, C.transcendental_coordField K⟩⟩

variable [IsAlgClosed k] [IsCurveField k K]

/-- The functions on the first chart. -/
theorem mem_range_iff₀ (z : K) :
    z ∈ Set.range (fun b => algebraMap C.A K (C.i₀ b)) ↔ IsRegularAway k (C.coordField K) z :=
  mem_range_iff_isRegularAway C.injective₀ C.isUnit_coord₀ C.exists_pow₀ C.finite₀ z

/-- The functions on the second chart. -/
theorem mem_range_iff₁ (z : K) :
    z ∈ Set.range (fun b => algebraMap C.A K (C.i₁ b)) ↔ IsRegularAway k (C.coordField K)⁻¹ z := by
  rw [C.coordField_inv K]
  exact mem_range_iff_isRegularAway C.injective₁ C.isUnit_coord₁ C.exists_pow₁ C.finite₁ z

end TwoChartCurve

end ClassicalLanglands.Picard
