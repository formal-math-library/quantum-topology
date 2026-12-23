/-
A path of linear maps spread slowly along the radius.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Linear maps spread slowly along the radius

A smooth path `N` of invertible linear maps, followed as the radius runs through an interval, need
not give an injective map.  It does once the radius is shrunk fast enough along the path: for all
large `L` the map `x ↦ exp (L * (s ‖e x‖ - 1)) • N (s ‖e x‖) x` is a diffeomorphism.  The radius
is read through an injective linear map `e` into an inner product space.

## Main definitions

* `FieldTheoryResults.Orbifold.slowLinear`: the map.

## Main results

* `FieldTheoryResults.Orbifold.hasFDerivAt_slowLinear`: its derivative.
* `FieldTheoryResults.Orbifold.fderiv_slowLinear_apply_self`: the derivative along the line of a point.
* `FieldTheoryResults.Orbifold.exists_slowLinear`: for large `L` it is a diffeomorphism keeping orientation.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {e : E →L[ℝ] F} {s : ℝ → ℝ} {N : ℝ → E →L[ℝ] E} {L : ℝ}

/-- A path of linear maps followed along the radius, shrunk by a factor growing along it. -/
def slowLinear (e : E →L[ℝ] F) (s : ℝ → ℝ) (N : ℝ → E →L[ℝ] E) (L : ℝ) (x : E) : E :=
  Real.exp (L * (s ‖e x‖ - 1)) • N (s ‖e x‖) x

/-- Where the profile is still `0` the map is linear. -/
theorem slowLinear_of_eq_zero {x : E} (h : s ‖e x‖ = 0) :
    slowLinear e s N L x = Real.exp (-L) • N 0 x := by
  simp [slowLinear, h]

/-- Where the profile has reached `1` the map is the end of the path. -/
theorem slowLinear_of_eq_one {x : E} (h : s ‖e x‖ = 1) : slowLinear e s N L x = N 1 x := by
  simp [slowLinear, h]

/-- The derivative of the radius off the kernel. -/
theorem hasFDerivAt_profile_norm (hs : Differentiable ℝ s) {x : E} (hx : e x ≠ 0) :
    HasFDerivAt (fun y => s ‖e y‖) ((deriv s ‖e x‖ / ‖e x‖) • (innerSL ℝ (e x)).comp e) x := by
  have hsq : HasFDerivAt (fun y => √(‖e y‖ ^ 2))
      ((1 / (2 * √(‖e x‖ ^ 2))) • (2 • (innerSL ℝ (e x)).comp e)) x :=
    e.hasFDerivAt.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hsq
  refine ((hs ‖e x‖).hasDerivAt.comp_hasFDerivAt x hsq).congr_fderiv ?_
  ext v
  simp
  field_simp

/-- The profile of the radius is smooth, being constant near the kernel. -/
theorem contDiff_profile_norm (hs : ContDiff ℝ ∞ s) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hs0 : ∀ r ≤ r₁, s r = 0) : ContDiff ℝ ∞ fun y => s ‖e y‖ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : e x = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(e.continuous.norm.tendsto x).eventually
      (Iio_mem_nhds (show ‖e x‖ < r₁ by simpa [hx]))] with y hy
    exact hs0 _ hy.le
  · exact hs.contDiffAt.comp x ((contDiffAt_norm ℝ hx).comp x e.contDiff.contDiffAt)

/-- The derivative of the map, in terms of that of the profile of the radius. -/
theorem hasFDerivAt_slowLinear (hN : Differentiable ℝ N) {x : E} {σ' : E →L[ℝ] ℝ}
    (hσ : HasFDerivAt (fun y => s ‖e y‖) σ' x) :
    HasFDerivAt (slowLinear e s N L) (Real.exp (L * (s ‖e x‖ - 1)) • (N (s ‖e x‖) +
      σ'.smulRight (L • N (s ‖e x‖) x + deriv N (s ‖e x‖) x))) x := by
  refine ((((hσ.sub_const 1).const_mul L).exp).smul
    (((hN (s ‖e x‖)).hasDerivAt.hasFDerivAt.comp x hσ).clm_apply
      (hasFDerivAt_id x))).congr_fderiv ?_
  ext v
  let c := Real.exp (L * (s ‖e x‖ - 1))
  show c • (N (s ‖e x‖) v + σ' v • deriv N (s ‖e x‖) x) +
      (c • (L • σ' v)) • N (s ‖e x‖) x =
    c • (N (s ‖e x‖) v + σ' v • (L • N (s ‖e x‖) x + deriv N (s ‖e x‖) x))
  simp only [smul_eq_mul]
  module

/-- The derivative along the line of a point. -/
theorem fderiv_slowLinear_apply_self (hs : Differentiable ℝ s) (hN : Differentiable ℝ N) {x : E}
    (hx : e x ≠ 0) : fderiv ℝ (slowLinear e s N L) x x = Real.exp (L * (s ‖e x‖ - 1)) •
      (N (s ‖e x‖) x + (deriv s ‖e x‖ * ‖e x‖) •
        (L • N (s ‖e x‖) x + deriv N (s ‖e x‖) x)) := by
  rw [(hasFDerivAt_slowLinear hN (hasFDerivAt_profile_norm hs hx)).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  congr 3
  field_simp

variable [FiniteDimensional ℝ E]

/-- A linear map of positive determinant is a unit. -/
private theorem isUnit_of_det_pos {f : E →L[ℝ] E} (hf : 0 < f.det) : IsUnit f :=
  ⟨((f : E →ₗ[ℝ] E).equivOfDetNeZero hf.ne').toContinuousLinearEquiv.toUnit, rfl⟩

variable (hN : ContDiff ℝ ∞ N) (hdet : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (N t).det) (he : Injective e)

include hN hdet he in
/-- The turning of the path is bounded against the radius. -/
private theorem exists_turn_bound :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      |⟪e z, e (Ring.inverse (N t) (deriv N t z))⟫| ≤ C * ‖e z‖ ^ 2 := by
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (e : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.2 he)
  have hcont : ContinuousOn (fun t => e.comp ((Ring.inverse (N t)).comp (deriv N t))) (Icc 0 1) :=
    fun t ht => by
      have hinv : ContinuousAt (fun u => Ring.inverse (N u)) t := by
        obtain ⟨u, hu⟩ := isUnit_of_det_pos (hdet t ht)
        exact ContinuousAt.comp (g := Ring.inverse)
          (by rw [← hu]; exact (contDiffAt_ringInverse ℝ u (n := 0)).continuousAt)
          hN.continuous.continuousAt
      exact (continuousAt_const.clm_comp
        (hinv.clm_comp (hN.continuous_deriv (by simp)).continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 0 * K, mul_nonneg (le_max_right _ _) K.2, fun t ht z => ?_⟩
  have hz : ‖z‖ ≤ K * ‖e z‖ := by simpa using hK.le_mul_dist z 0
  calc |⟪e z, e (Ring.inverse (N t) (deriv N t z))⟫|
      ≤ ‖e z‖ * ‖e (Ring.inverse (N t) (deriv N t z))‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖e z‖ * (max B 0 * (K * ‖e z‖)) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hz
        (le_max_right _ _))) (norm_nonneg _)
      exact ((e.comp ((Ring.inverse (N t)).comp (deriv N t))).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left _ _)) (norm_nonneg _))
    _ = max B 0 * K * ‖e z‖ ^ 2 := by ring

variable (hs : ContDiff ℝ ∞ s) (hmono : Monotone s) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
  (hs0 : ∀ r ≤ r₁, s r = 0) (hs1 : ∀ r, r₂ ≤ r → s r = 1)

include hmono hs0 hs1 in
/-- The profile takes its values between `0` and `1`. -/
private theorem profile_mem (r : ℝ) : s r ∈ Icc (0 : ℝ) 1 :=
  ⟨(hs0 (min r r₁) (min_le_right _ _)).symm.le.trans (hmono (min_le_left _ _)),
    (hmono (le_max_left r r₂)).trans (hs1 _ (le_max_right _ _)).le⟩

include hN hdet he hs hmono hr₁ hs0 hs1 in
/-- **A path of linear maps spread slowly along the radius is a diffeomorphism**, keeping the
orientation, once it is shrunk fast enough. -/
theorem exists_slowLinear :
    ∃ C, ∀ L, C ≤ L → ∃ R : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ⇑R = slowLinear e s N L ∧ ∀ x, 0 < (fderiv ℝ (slowLinear e s N L) x).det := by
  obtain ⟨C, hC0, hC⟩ := exists_turn_bound hN hdet he
  refine ⟨C, fun L hL => ?_⟩
  have hmem := profile_mem hmono hs0 hs1
  have hunit : ∀ r, IsUnit (N (s r)) := fun r => isUnit_of_det_pos (hdet _ (hmem r))
  have hleft : ∀ r v, Ring.inverse (N (s r)) (N (s r) v) = v := fun r v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hunit r)) v
  have hσ := contDiff_profile_norm (e := e) hs hr₁ hs0
  have hd : ∀ x, HasFDerivAt (slowLinear e s N L) _ x := fun x =>
    hasFDerivAt_slowLinear (hN.differentiable (by simp))
      ((hσ.differentiable (by simp)) x).hasFDerivAt
  have hsmooth : ContDiff ℝ ∞ (slowLinear e s N L) :=
    (((contDiff_const.mul (hσ.sub contDiff_const)).exp).smul
      ((hN.comp hσ).clm_apply contDiff_id) :)
  -- the derivative has no kernel
  have hinj : ∀ x, Injective (fderiv ℝ (slowLinear e s N L) x) := fun x => by
    rw [(hd x).fderiv, injective_iff_map_eq_zero]
    intro v hv
    rw [smul_apply] at hv
    have hz := (smul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne'
    replace hv := congrArg (fun z => Ring.inverse (N (s ‖e x‖)) z) hz
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, map_add,
      map_smul, map_zero, hleft] at hv
    by_cases hx : e x = 0
    · have hflat : fderiv ℝ (fun y => s ‖e y‖) x = 0 := by
        refine HasFDerivAt.fderiv ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_)
        filter_upwards [(e.continuous.norm.tendsto x).eventually
          (Iio_mem_nhds (show ‖e x‖ < r₁ by simpa [hx]))] with y hy
        exact hs0 _ hy.le
      simpa [hflat] using hv
    rw [(hasFDerivAt_profile_norm (hs.differentiable (by simp)) hx).fderiv] at hv
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul] at hv
    set a := deriv s ‖e x‖ / ‖e x‖ * ⟪e x, e v⟫
    have hev := congrArg (fun z => ⟪e x, e z⟫) hv
    simp only [map_add, map_smul, map_zero, inner_add_right, real_inner_smul_right,
      inner_zero_right, real_inner_self_eq_norm_sq] at hev
    have hD : 0 ≤ deriv s ‖e x‖ / ‖e x‖ := div_nonneg hmono.deriv_nonneg (norm_nonneg _)
    have hb : 0 ≤ L * ‖e x‖ ^ 2 + ⟪e x, e (Ring.inverse (N (s ‖e x‖)) (deriv N (s ‖e x‖) x))⟫ := by
      have := abs_le.1 (hC _ (hmem ‖e x‖) x)
      nlinarith [this.1, mul_le_mul_of_nonneg_right hL (sq_nonneg ‖e x‖)]
    have h0 : ⟪e x, e v⟫ = 0 := by
      by_contra hne
      have := mul_left_cancel₀ hne (b := 1 + deriv s ‖e x‖ / ‖e x‖ *
        (L * ‖e x‖ ^ 2 + ⟪e x, e (Ring.inverse (N (s ‖e x‖)) (deriv N (s ‖e x‖) x))⟫)) (c := 0)
        (by rw [mul_zero]; linear_combination hev)
      linarith [mul_nonneg hD hb]
    simpa [a, h0] using hv
  have hbij : ∀ x, Bijective (fderiv ℝ (slowLinear e s N L) x) := fun x =>
    ⟨hinj x, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (slowLinear e s N L) x : E →ₗ[ℝ] E)) (hinj x)⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (slowLinear e s N L) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun y => hsmooth.contDiffAt)
      ((hsmooth.differentiable (by simp)) x).hasFDerivAt (hbij x)
  -- each value is taken at exactly one radius
  have hanti : ∀ y, AntitoneOn
      (fun t => Real.exp (-(L * (t - 1))) * ‖e (Ring.inverse (N t) y)‖) (Icc 0 1) := fun y => by
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun t => Real.exp (-(2 * L * (t - 1))) * ‖e (Ring.inverse (N t) y)‖ ^ 2)
        (Real.exp (-(2 * L * (t - 1))) * (-(2 * L) * ‖e (Ring.inverse (N t) y)‖ ^ 2 -
          2 * ⟪e (Ring.inverse (N t) y),
            e (Ring.inverse (N t) (deriv N t (Ring.inverse (N t) y)))⟫)) t := fun t ht => by
      obtain ⟨u, hu⟩ := isUnit_of_det_pos (hdet t ht)
      have hexp := ((((hasDerivAt_id t).sub_const 1).const_mul (2 * L)).neg).exp
      have hMy := e.hasFDerivAt.comp_hasDerivAt t
        ((((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u :
            HasFDerivAt (Ring.inverse (M₀ := E →L[ℝ] E))
              (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹) (N t)).comp_hasDerivAt t
          ((hN.differentiable (by simp)) t).hasDerivAt).clm_apply (hasDerivAt_const t y)))
      refine (hexp.mul hMy.norm_sq).congr_deriv ?_
      simp only [comp_apply, id, Pi.neg_apply, ← hu, Ring.inverse_unit, neg_apply,
        ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, map_zero, add_zero, map_neg, inner_neg_right]
      ring
    intro t ht t' ht' htt
    have hsq := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have := abs_le.1 (hC t (interior_subset ht) (Ring.inverse (N t) y))
        nlinarith [this.1,
          mul_le_mul_of_nonneg_right hL (sq_nonneg ‖e (Ring.inverse (N t) y)‖)])) ht ht' htt
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    simp only [mul_pow, ← Real.exp_nat_mul]
    convert hsq using 3 <;> push_cast <;> ring
  have hroot : ∀ x y, slowLinear e s N L x = y ↔
      x = Real.exp (-(L * (s ‖e x‖ - 1))) • Ring.inverse (N (s ‖e x‖)) y := fun x y => by
    constructor
    · rintro rfl
      simp [slowLinear, smul_smul, ← Real.exp_add, hleft]
    · intro h
      have hright := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit ‖e x‖)) y
      rw [slowLinear]
      nth_rw 3 [h]
      rw [map_smul, show N (s ‖e x‖) (Ring.inverse (N (s ‖e x‖)) y) = y from hright, smul_smul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hψ : ∀ y r, ‖e (Real.exp (-(L * (s r - 1))) • Ring.inverse (N (s r)) y)‖ =
      Real.exp (-(L * (s r - 1))) * ‖e (Ring.inverse (N (s r)) y)‖ := fun y r => by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbijective : Bijective (slowLinear e s N L) := by
    refine ⟨fun x x' hxx' => ?_, fun y => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, y = slowLinear e s N L x := ⟨_, rfl⟩
      have h := (hroot x y).1 hy.symm
      have h' := (hroot x' y).1 (hy.trans hxx').symm
      have key : ∀ a b : E,
          a = Real.exp (-(L * (s ‖e a‖ - 1))) • Ring.inverse (N (s ‖e a‖)) y →
          b = Real.exp (-(L * (s ‖e b‖ - 1))) • Ring.inverse (N (s ‖e b‖)) y →
          ‖e a‖ ≤ ‖e b‖ → a = b := fun a b ha hb hab => by
        have hba : ‖e b‖ ≤ ‖e a‖ := by
          have := hanti y (hmem _) (hmem _) (hmono hab)
          simp only [← hψ] at this
          rwa [← ha, ← hb] at this
        rw [ha, hb, le_antisymm hab hba]
      rcases le_total ‖e x‖ ‖e x'‖ with hle | hle
      · exact key x x' h h' hle
      · exact (key x' x h' h hle).symm
    · set g := fun r => Real.exp (-(L * (s r - 1))) • Ring.inverse (N (s r)) y
      have hg : Continuous g := by
        refine (Real.continuous_exp.comp
          ((continuous_const.mul (hs.continuous.sub continuous_const)).neg)).smul
          (continuous_iff_continuousAt.2 fun r => ?_ : Continuous fun r => Ring.inverse (N (s r)) y)
        obtain ⟨u, hu⟩ := hunit r
        refine (ContinuousAt.comp (g := Ring.inverse) ?_
          (hN.continuous.comp hs.continuous).continuousAt).clm_apply continuousAt_const
        rw [show (N ∘ s) r = (u : E →L[ℝ] E) from hu.symm]
        exact (contDiffAt_ringInverse ℝ u (n := 0)).continuousAt
      set R₀ := ‖e (g 0)‖
      have hR₀ : ‖e (g R₀)‖ ≤ R₀ := ((hψ y R₀).trans_le
        (hanti y (hmem _) (hmem _) (hmono (norm_nonneg (e (g 0)))))).trans_eq (hψ y 0).symm
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc (norm_nonneg (e (g 0)))
        (continuous_id.sub (e.continuous.comp hg).norm).continuousOn
        (show (0 : ℝ) ∈ Icc ((0 : ℝ) - ‖e (g 0)‖) (R₀ - ‖e (g R₀)‖) from
          ⟨by simp, sub_nonneg.2 hR₀⟩)
      refine ⟨g r, (hroot _ y).2 ?_⟩
      rw [show ‖e (g r)‖ = r from (sub_eq_zero.1 hr).symm]
  refine ⟨hloc.diffeomorphOfBijective hbijective, rfl, fun x => ?_⟩
  -- the determinant has the sign it has in the middle
  have hne : ∀ x, (fderiv ℝ (slowLinear e s N L) x).det ≠ 0 := fun x h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hinj x (hv.trans (map_zero _).symm))
  have h00 : 0 < (fderiv ℝ (slowLinear e s N L) 0).det := by
    have h : HasFDerivAt (slowLinear e s N L) (Real.exp (-L) • N 0) 0 := by
      refine (Real.exp (-L) • N 0).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(e.continuous.norm.tendsto 0).eventually
        (Iio_mem_nhds (show ‖e (0 : E)‖ < r₁ by simpa))] with y hy
      exact slowLinear_of_eq_zero (hs0 _ hy.le)
    rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos (Real.exp_pos _) _) (hdet 0 (left_mem_Icc.2 zero_le_one))
  by_contra hx
  have hc : Continuous fun x => (fderiv ℝ (slowLinear e s N L) x).det :=
    ContinuousLinearMap.continuous_det.comp (hsmooth.continuous_fderiv (by simp))
  obtain ⟨z, hz⟩ := intermediate_value_univ x 0 hc ⟨not_lt.1 hx, h00.le⟩
  exact hne z hz

end FieldTheoryResults.Orbifold

end
