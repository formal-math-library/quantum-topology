/-
Lemmas only: the coefficients of the powers of `a` in a count of curves.
-/
import Canon.Lemmas.BareCurves.Disc.CircleTube
import Canon.Lemmas.BareCurves.Value.Specialise
import Canon.Lemmas.BareCurves.ValueRing

/-!
# The coefficients of the powers of the framing variable

When powers of `s` are put for the variable `a`, the values determine the coefficients of the powers
of `a`.

## Main results

* `BareCurves.eq_zero_of_forall_finsum_rootVar`: the values determine the coefficients.
* `BareCurves.isColouredInvariant_finsum`: a power of `s` put for `a` in a coloured invariant.
* `BareCurves.eq_of_forall_finsum_eq`: a count with the right values has the right coefficients.
-/

open SkeinCount
open LowDimensionalTopology.OoguriVafa (halfPower halfPowerSeries isUnit_halfPower_pow_sub_one)
open Homfly hiding thickening
open scoped LaurentPolynomial LaurentSeries

noncomputable section

namespace BareCurves

/-- The differences of powers of `s` are invertible. -/
theorem isUnit_rootVar_zpow_sub {m n : ℤ} (h : m ≠ n) :
    IsUnit (((rootVar ^ m : Scalarsˣ) : Scalars) - (rootVar ^ n : Scalarsˣ)) := by
  wlog hmn : n < m generalizing m n
  · rw [← neg_sub]
    exact (this h.symm (by omega)).neg
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n + (k + 1 : ℕ) := ⟨(m - n - 1).toNat, by omega⟩
  have h1 : IsUnit ((rootVar : Scalars) ^ (2 * (k + 1)) - 1) :=
    isUnit_halfPower_pow_sub_one ℚ[T;T⁻¹] k.succ_pos
  rw [show (rootVar : Scalars) ^ (2 * (k + 1)) - 1 =
    ((rootVar : Scalars) ^ (k + 1) - 1) * ((rootVar : Scalars) ^ (k + 1) + 1) by ring] at h1
  rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  convert (Units.isUnit (rootVar ^ n)).mul (isUnit_of_mul_isUnit_left h1) using 1
  rw [mul_sub, mul_one]

/-- **The coefficients** of a Laurent polynomial are determined by its values at the powers of
`s`. -/
theorem eq_zero_of_forall_finsum_rootVar {V : Type*} [AddCommGroup V] [Module Scalars V] {x : ℤ → V}
    (hx : {m | x m ≠ 0}.Finite)
    (h : ∀ M : ℕ, ∑ᶠ m : ℤ, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) • x m = 0) : x = 0 := by
  have h1 (p : Polynomial Scalars) :
      ∑ m ∈ hx.toFinset, p.eval ((rootVar ^ m : Scalarsˣ) : Scalars) • x m = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, add_smul, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial M c =>
      have h2 := h M
      rw [finsum_eq_sum_of_support_subset (s := hx.toFinset) _ fun m hm => by
        rw [Set.Finite.coe_toFinset]
        exact right_ne_zero_of_smul hm] at h2
      refine Eq.trans ?_ ((congrArg (c • ·) h2).trans (smul_zero c))
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval_monomial, mul_smul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← zpow_mul, mul_comm m]
  funext m₀
  by_contra h0
  have h2 := h1 (∏ m ∈ hx.toFinset.erase m₀,
    (Polynomial.X - Polynomial.C ((rootVar ^ m : Scalarsˣ) : Scalars)))
  rw [Finset.sum_eq_single_of_mem m₀ (by simpa using h0) fun m hm hm' => ?_,
    Polynomial.eval_prod] at h2
  · refine h0 (((IsUnit.prod_iff.2 fun m hm => ?_).smul_eq_zero).1 h2)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact isUnit_rootVar_zpow_sub (Finset.ne_of_mem_erase hm).symm
  · rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hm', hm⟩) (by simp),
      zero_smul]

/-- **A power of `s` can be put for `a`.** -/
theorem exists_ringHom_rootVar (M : ℤ) : ∃ τ : Scalars →+* Scalars,
    τ framingVar = (rootVar ^ M : Scalarsˣ) ∧ ∀ g ∈ constantSeries, τ g = g := by
  let f := HahnSeries.ofPowerSeries ℤ ℚ
  obtain ⟨σ, h1, h2, -⟩ := exists_specialisation (a := halfPower ℚ ^ M)
    ⟨halfPowerSeries ℚ ^ M, congrArg Units.val (map_zpow (Units.map f.toMonoidHom) _ M)⟩
  let ι := QuasiRFactorisation.hahnMapRingHom (LaurentPolynomial.C (R := ℚ))
  have hι : Units.map (ι : ℚ⸨X⸩ →* Scalars) (halfPower ℚ) = rootVar :=
    Units.ext ((hahnMapRingHom_ofPowerSeries _ _).trans (congrArg _ (map_halfPowerSeries _)))
  refine ⟨ι.comp σ, ?_, fun g hg => ?_⟩
  · have h3 := h1 0 1
    rw [zpow_one] at h3
    refine (congrArg ι (h3.trans (one_mul _))).trans ?_
    rw [← hι, ← map_zpow]
    rfl
  · choose r hr using hg
    have h3 : g.powerSeriesPart =
        (PowerSeries.mk fun k => r (g.order + k)).map LaurentPolynomial.C := by
      ext k : 1
      rw [LaurentSeries.powerSeriesPart_coeff, PowerSeries.coeff_map, PowerSeries.coeff_mk, hr]
    have h4 := h1 g.order 0
    rw [LaurentPolynomial.T_zero, zpow_zero, Units.val_one, mul_one] at h4
    have h5 : ι (HahnSeries.single g.order 1) = HahnSeries.single g.order 1 := by
      ext k : 2
      rw [QuasiRFactorisation.coeff_hahnMapRingHom, HahnSeries.coeff_single,
        HahnSeries.coeff_single, apply_ite LaurentPolynomial.C, map_one, map_zero]
    nth_rw 1 [← g.single_order_mul_powerSeriesPart]
    rw [h3, RingHom.comp_apply, map_mul, h4, h2, map_mul, h5, hahnMapRingHom_ofPowerSeries, ← h3,
      g.single_order_mul_powerSeriesPart]

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- **A power of `s` put for `a`** in a coloured invariant. -/
theorem isColouredInvariant_finsum {μ : YoungDiagram} {h : Scalars}
    (hh : IsColouredInvariant framingVar⁻¹ rootVar K μ h) (M : ℤ) :
    IsColouredInvariant (rootVar ^ M)⁻¹ rootVar K μ
      (∑ᶠ m : ℤ, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) * framingCoeff m h) := by
  obtain ⟨τ, h1, h2⟩ := exists_ringHom_rootVar M
  have h3 : Units.map (τ : Scalars →* Scalars) framingVar = rootVar ^ M := Units.ext h1
  have h4 : τ rootVar = rootVar := h2 _ rootVar_mem_constantSeries
  have h5 : Units.map (τ : Scalars →* Scalars) rootVar = rootVar := Units.ext h4
  have hp : ParamMap τ 1 framingVar⁻¹ (↑rootVar - ↑rootVar⁻¹) 1 (rootVar ^ M)⁻¹
      (↑rootVar - ↑rootVar⁻¹) := by
    refine ⟨map_one τ, ?_, ?_⟩
    · rw [← h3, ← map_inv]
      rfl
    · rw [map_sub, h4]
      exact congrArg _ (congrArg Units.val ((map_inv _ _).trans (congrArg _ h5)))
  -- the value of the sum over the powers of `a`
  have h6 : τ h = ∑ᶠ m : ℤ, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) * framingCoeff m h := by
    obtain ⟨N, hN⟩ := exists_eq_sum_framingCoeff (mem_valueRing hh)
    obtain ⟨h7, h8⟩ := hN _ subset_rfl
    rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-N : ℤ) N) _ fun m hm => by
      by_contra hm'
      exact hm (by simp only [h8 m hm', mul_zero])]
    nth_rw 1 [h7]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, h2 (framingCoeff m h) fun n => ⟨(h.coeff n).coeff m, rfl⟩, zpow_mul, ← h3,
      ← map_zpow]
    rfl
  obtain ⟨E, hE, W, hW, e⟩ := hh
  refine ⟨E, hE, _, hW.map hp h4, ?_⟩
  rw [← ClosedSkein.map_pushMap, e, LinearMap.map_smulₛₗ, ClosedSkein.map_mk, h6]

/-- **The count for each class** is the coefficient of a power of `a`. -/
theorem eq_of_forall_finsum_eq {Z : ℤ → ℤ → CompletedSkein Annulus.region}
    (hfin : ∀ k, {m | Z k m ≠ 0}.Finite) (hneg : ∀ k < 0, ∀ m, Z k m = 0)
    (hZ : ∀ (k : ℕ) (M : ℤ) (W : YoungDiagram → CountSkein Annulus.region)
      (H : YoungDiagram → Scalars),
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
        IsColouredInvariant (rootVar ^ M)⁻¹ rootVar K μ (H μ)) →
      ∑ᶠ m, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) • Z k m =
        CompletedSkein.of (∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, H μ • W μ))
    {W : YoungDiagram → CountSkein Annulus.region} {H : YoungDiagram → Scalars}
    (hWH : ∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
      IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) (k m : ℤ) :
    Z k m = CompletedSkein.of
      (∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ) := by
  obtain hk | ⟨k, rfl⟩ : k < 0 ∨ ∃ j : ℕ, k = j := (lt_or_ge k 0).imp_right Int.eq_ofNat_of_zero_le
  · rw [hneg k hk, finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ => absurd hμ (by simp; omega),
      map_zero]
  simp only [Nat.cast_inj]
  have hS := YoungDiagram.finite_setOf_card k
  choose N hN using fun μ => exists_eq_sum_framingCoeff (mem_valueRing (hWH μ).2)
  let T : Finset ℤ := Finset.Icc (-(hS.toFinset.sup N : ℕ)) (hS.toFinset.sup N : ℕ) ∪
    (hfin k).toFinset
  have hT {μ m} (hμ : μ ∈ hS.toFinset) (hm : m ∉ T) : framingCoeff m (H μ) = 0 :=
    (hN μ T ((Finset.Icc_subset_Icc (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup hμ)))
      (Int.ofNat_le.2 (Finset.le_sup hμ))).trans Finset.subset_union_left)).2 m hm
  have hT' {m} (hm : m ∉ T) : Z k m = 0 := by
    by_contra h
    exact hm (Finset.mem_union_right _ ((hfin k).mem_toFinset.2 h))
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  let D (m : ℤ) : CompletedSkein Annulus.region :=
    Z k m - CompletedSkein.of (∑ μ ∈ hS.toFinset, framingCoeff m (H μ) • W μ)
  have hD {m} (hm : m ∉ T) : D m = 0 := by
    show Z k m - CompletedSkein.of _ = 0
    rw [hT' hm, Finset.sum_eq_zero fun μ hμ => by rw [hT hμ hm, zero_smul],
      map_zero, sub_zero]
  refine sub_eq_zero.1 (congrFun (eq_zero_of_forall_finsum_rootVar (x := D)
    (T.finite_toSet.subset fun m hm => by_contra fun h => hm (hD h)) fun M => ?_) m)
  have h1 := hZ k M W _ fun μ => ⟨(hWH μ).1, isColouredInvariant_finsum (hWH μ).2 M⟩
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun m hm => by
    by_contra h
    exact hm (by simp only [hT' h, smul_zero])] at h1
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun m hm => by
    by_contra h
    exact hm (by simp only [hD h, smul_zero])]
  simp only [D, smul_sub, Finset.sum_sub_distrib, h1, ← map_smul]
  rw [sub_eq_zero, finsum_mem_eq_finite_toFinset_sum _ hS]
  refine .trans ?_ (map_sum CompletedSkein.of _ _)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun μ hμ => ?_)
  rw [← Finset.sum_smul, finsum_eq_sum_of_support_subset (s := T) _ fun m hm => by
    by_contra h
    exact hm (by simp only [hT hμ h, mul_zero])]

end BareCurves
