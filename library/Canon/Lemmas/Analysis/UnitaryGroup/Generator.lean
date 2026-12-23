import Canon.Lemmas.Analysis.UnitaryGroup.Smearing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generators of unitary groups in the domain of each other

`x` lies in the domain of the generator of `U`, with value `z`, when `t ↦ U t x` has derivative
`i z` at `0`.  For two groups with the Weyl relation the sum of the generators has, as closure,
the generator of the group `t ↦ exp (i c t ^ 2 / 2) U t V t`.

## Main results

* `UnitaryGroup.hasDerivAt_calculus`: differentiating a bounded function of the generator.
* `UnitaryGroup.generator_closed`: the generator is a closed operator.
* `UnitaryGroup.hasDerivAt_weyl_sum`: on the common domain the generators add.
* `UnitaryGroup.exists_approx_weyl_sum`: the common domain is a core for the sum.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- The product rule at `0` for a differentiable family of bounded functions of the generator
applied to a differentiable family of vectors. -/
theorem hasDerivAt_calculus (hU : UnitaryGroup U) {F : ℝ → ℝ →ᵇ ℂ} {F' : ℝ →ᵇ ℂ} {C : ℝ}
    (hC : ∀ t, ‖F t - F 0‖ ≤ C * |t|) (hF : ∀ x, HasDerivAt (fun t => F t x) (F' x) 0)
    {y : ℝ → H} {y' : H} (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun t => hU.calculus (F t) (y t))
      (hU.calculus F' (y 0) + hU.calculus (F 0) y') 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hys := hy.tendsto_slope.comp hs
  obtain ⟨hs0, hsne⟩ := tendsto_nhdsWithin_iff.1 hs
  have hys0 : Tendsto (fun n => y (s n) - y 0) atTop (𝓝 0) := by
    simpa using ((hy.continuousAt.tendsto.comp hs0).sub_const (y 0))
  set G : ℕ → ℝ →ᵇ ℂ := fun n => ((s n : ℂ)⁻¹) • (F (s n) - F 0) with hGdef
  have hGC : ∀ n, ‖G n‖ ≤ max C 0 := fun n => by
    rw [hGdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) (le_max_right _ _)
      ((hC _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
  have hG : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (F' x)) := fun x => by
    refine ((hF x).tendsto_slope.comp hs).congr fun n => ?_
    simp [slope_def_module, hGdef, Complex.real_smul]
  have h1 : Tendsto (fun n => hU.calculus (G n) (y (s n) - y 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hU.norm_calculus_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (hGC n) (norm_nonneg _))) ?_
    simpa using hys0.norm.const_mul (max C 0)
  have h := (h1.add (hU.tendsto_calculus hGC hG (y 0))).add
    (((hU.calculus (F 0)).continuous.tendsto _).comp hys)
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have hcalc : ∀ w : H, hU.calculus (G n) w =
      ((s n : ℂ)⁻¹) • (hU.calculus (F (s n)) w - hU.calculus (F 0) w) := fun w => by
    rw [hGdef, map_smul, map_sub, smul_apply, sub_apply]
  simp only [Function.comp_apply, slope_def_module, sub_zero, hcalc, map_sub,
    ContinuousLinearMap.map_smul_of_tower, ← Complex.ofReal_inv, Complex.coe_smul, smul_sub]
  abel

omit [CompleteSpace H] in
/-- A vector differentiable along the group at `0` is differentiable at every time. -/
theorem hasDerivAt_apply (hU : UnitaryGroup U) {x z : H}
    (h : HasDerivAt (fun t => U t x) z 0) (s : ℝ) : HasDerivAt (fun t => U t x) (U s z) s := by
  rw [← sub_self s] at h
  have h2 := ((U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h.comp_sub_const s s)
  simpa [Function.comp_def, hU.apply_apply] using! h2

/-- The generator of a group is a closed operator. -/
theorem generator_closed (hU : UnitaryGroup U) {x : ℕ → H} {z : ℕ → H} {x₀ z₀ : H}
    (h : ∀ n, HasDerivAt (fun t => U t (x n)) (z n) 0) (hx : Tendsto x atTop (𝓝 x₀))
    (hz : Tendsto z atTop (𝓝 z₀)) : HasDerivAt (fun t => U t x₀) z₀ 0 := by
  have hint : ∀ t, U t x₀ - x₀ = ∫ s in (0 : ℝ)..t, U s z₀ := fun t => by
    have hlhs : Tendsto (fun n => U t (x n) - x n) atTop (𝓝 (U t x₀ - x₀)) :=
      (((U t).continuous.tendsto _).comp hx).sub hx
    have hrhs : Tendsto (fun n => ∫ s in (0 : ℝ)..t, U s (z n)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, U s z₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (g := fun n => ‖z n - z₀‖ * |t - 0|)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hz).mul_const |t - 0|)
      rw [← intervalIntegral.integral_sub ((hU.continuous (z n)).intervalIntegrable _ _)
        ((hU.continuous z₀).intervalIntegrable _ _)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z n - z₀‖) fun s _ => ?_
      rw [← map_sub, hU.norm_map]
    refine tendsto_nhds_unique hlhs (hrhs.congr fun n => ?_)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hU.hasDerivAt_apply (h n) s)
      ((hU.continuous _).intervalIntegrable _ _), hU.zero_apply]
  have h2 := (intervalIntegral.integral_hasDerivAt_right
    ((hU.continuous z₀).intervalIntegrable 0 0) ((hU.continuous z₀).stronglyMeasurableAtFilter _ _)
    (hU.continuous z₀).continuousAt).add_const x₀
  rw [hU.zero_apply] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [← hint]

omit [CompleteSpace H] in
/-- A differentiable family of vectors moved by the group. -/
theorem hasDerivAt_apply_family (hU : UnitaryGroup U) {y : ℝ → H} {y' z : H}
    (hy : HasDerivAt y y' 0) (hz : HasDerivAt (fun t => U t (y 0)) z 0) :
    HasDerivAt (fun t => U t (y t)) (y' + z) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hz ⊢
  have h0 : Tendsto (fun t => U t y') (𝓝[≠] 0) (𝓝 y') := by
    simpa [hU.zero_apply] using ((hU.continuous y').tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t => U t (slope y 0 t - y')) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hU.norm_map] using (tendsto_iff_norm_sub_tendsto_zero.1 hy)
  have h := (h1.add h0).add hz
  rw [zero_add] at h
  refine h.congr fun t => ?_
  simp only [slope_def_module, map_sub, ContinuousLinearMap.map_smul_of_tower, hU.zero_apply,
    sub_zero, smul_sub]
  abel

omit [CompleteSpace H] in
/-- On the common domain the generators of a Weyl pair add up to the generator of the product
group. -/
theorem hasDerivAt_weyl_sum (hU : UnitaryGroup U) (hV : UnitaryGroup V) (c : ℝ) {x a b : H}
    (ha : HasDerivAt (fun t => U t x) a 0) (hb : HasDerivAt (fun t => V t x) b 0) :
    HasDerivAt (fun t : ℝ => Complex.exp ((c * t ^ 2 : ℝ) * Complex.I) • U t (V t x))
      (a + b) 0 := by
  have h := hU.hasDerivAt_apply_family hb (z := a) (by simpa [hV.zero_apply] using ha)
  have hp : HasDerivAt (fun t : ℝ => Complex.exp ((c * t ^ 2 : ℝ) * Complex.I)) 0 0 := by
    have h2 := ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul c).ofReal_comp).mul_const Complex.I).cexp
    simpa using h2
  simpa [hU.zero_apply, hV.zero_apply, add_comm, Pi.smul_def'] using hp.smul h

/-- A differentiable function of Lipschitz type, shifted along a multiple of the time. -/
theorem hasDerivAt_calculus_shift (hU : UnitaryGroup U) (g g' : ℝ →ᵇ ℂ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (κ : ℝ) {y : ℝ → H} {y' : H} (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun t : ℝ => hU.calculus
        (g.compContinuous ⟨fun x => x + κ * t, by fun_prop⟩) (y t))
      (hU.calculus ((κ : ℂ) • g') (y 0) + hU.calculus g y') 0 := by
  have h := hU.hasDerivAt_calculus (F := fun t : ℝ => g.compContinuous
    ⟨fun x => x + κ * t, by fun_prop⟩) (F' := (κ : ℂ) • g') (C := ‖g'‖ * |κ|) (fun t => ?_)
    (fun x => ?_) hy
  · have h0 : g.compContinuous ⟨fun x => x + κ * 0, by fun_prop⟩ = g := by
      ext x
      simp
    simpa only [h0] using h
  · refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _))).2 fun x => ?_
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, mul_zero, add_zero]
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (fun u _ => (hg u).hasDerivWithinAt) (fun u _ => g'.norm_coe_le_norm u) (Set.mem_univ x)
      (Set.mem_univ (x + κ * t))
    refine h.trans_eq ?_
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, mul_assoc]
  · simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      BoundedContinuousFunction.coe_smul]
    have hl : HasDerivAt (fun t : ℝ => x + κ * t) κ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).const_add x
    have h := HasDerivAt.scomp (0 : ℝ) (g₁ := g) (by simpa using hg x) hl
    simpa [Complex.real_smul, Function.comp_def] using h

/-- The Gaussian cut-off, its derivative, and its product with the variable, as bounded
functions, with bounds that make them converge to `1` and `0`. -/
theorem exists_cutoff (n : ℕ) : ∃ g g' xg : ℝ →ᵇ ℂ, ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 2 / √((n : ℝ) + 1) ∧
    (∀ x, g x = (Real.exp (-x ^ 2 / ((n : ℝ) + 1)) : ℂ)) ∧ (∀ x, HasDerivAt g (g' x) x) ∧
    ∀ x, xg x = (x : ℂ) * g x := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hexp : ∀ x : ℝ, Real.exp (-x ^ 2 / N) ≤ 1 := fun x =>
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) hN0.le)
  have hxe : ∀ x : ℝ, |x| * Real.exp (-x ^ 2 / N) ≤ √N := fun x => by
    have h2 : |x| ≤ √N * Real.exp (x ^ 2 / N) := by
      have h := Real.add_one_le_exp (x ^ 2 / N)
      have h' : |x| ≤ √N * (x ^ 2 / N + 1) := by
        have h3 : √N * (x ^ 2 / N + 1) * √N = x ^ 2 + N := by
          calc √N * (x ^ 2 / N + 1) * √N = √N ^ 2 * (x ^ 2 / N + 1) := by ring
            _ = x ^ 2 + N := by rw [hsq, mul_add, mul_div_cancel₀ _ hN0.ne', mul_one]
        nlinarith [sq_nonneg (|x| - √N), sq_abs x, Real.sqrt_pos.2 hN0,
          mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg N)]
      exact h'.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N))
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x ^ 2 / N)).le
    rwa [mul_assoc, ← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero,
      mul_one] at h4
  refine ⟨.ofNormedAddCommGroup (fun x => (Real.exp (-x ^ 2 / N) : ℂ)) (by fun_prop) 1
      fun x => ?_, .ofNormedAddCommGroup
        (fun x : ℝ => ((-2 * x / N * Real.exp (-x ^ 2 / N) : ℝ) : ℂ)) (by fun_prop) (2 / √N)
      fun x => ?_, .ofNormedAddCommGroup (fun x : ℝ => (x : ℂ) * (Real.exp (-x ^ 2 / N) : ℂ))
      (by fun_prop) (√N) fun x => ?_, ?_, ?_, fun x => rfl, fun x => ?_, fun x => rfl⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact hexp x
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_div, abs_mul,
      abs_of_pos hN0]
    calc |(-2 : ℝ)| * |x| / N * Real.exp (-x ^ 2 / N)
        = 2 / N * (|x| * Real.exp (-x ^ 2 / N)) := by rw [abs_neg, abs_two]; ring
      _ ≤ 2 / N * √N := mul_le_mul_of_nonneg_left (hxe x) (by positivity)
      _ = 2 / √N := by field_simp; rw [hsq]
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp]
    exact hxe x
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
  · have h := ((((hasDerivAt_pow 2 x).neg).div_const N).exp).ofReal_comp
    convert h using 1
    · rfl
    · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.neg_apply]
      push_cast
      ring

/-- **The common domain is a core**: for groups with `U s (V t) = exp (i c s t) V t (U s)`, a
vector in the domain of the generator of the product group is approximated in the graph norm by
vectors in both domains. -/
theorem exists_approx_weyl_sum (hU : UnitaryGroup U) (hV : UnitaryGroup V) (c : ℝ)
    (hcomm : ∀ s t v, U s (V t v) = Complex.exp ((c * (s * t) : ℝ) * Complex.I) • V t (U s v))
    {x z : H}
    (hz : HasDerivAt (fun t : ℝ =>
      Complex.exp ((-(c / 2) * t ^ 2 : ℝ) * Complex.I) • U t (V t x)) z 0) :
    ∃ y a b : ℕ → H, (∀ n, HasDerivAt (fun t => U t (y n)) (a n) 0) ∧
      (∀ n, HasDerivAt (fun t => V t (y n)) (b n) 0) ∧ Tendsto y atTop (𝓝 x) ∧
        Tendsto (fun n => a n + b n) atTop (𝓝 z) := by
  choose g g' xg hg1 hg'1 hgx hgd hxg using exists_cutoff
  have hVU : ∀ t s v, V t (U s v) = Complex.exp ((-c * t * s : ℝ) * Complex.I) • U s (V t v) :=
    fun t s v => by
      rw [hcomm, smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show -c * t * s + c * (s * t) = 0 by ring]
      simp
  have hUg : ∀ n t v, U t (hU.calculus (g n) v) = hU.calculus (TrigPoly.char t * g n) v :=
    fun n t v => by rw [_root_.map_mul, hU.calculus_char, mul_apply_eq_comp]
  have hchar : ∀ (n : ℕ) (t : ℝ), ‖TrigPoly.char t * g n - TrigPoly.char 0 * g n‖ ≤
      ‖xg n‖ * |t| := fun n t => by
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))).2 fun u => ?_
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.mul_apply,
      TrigPoly.char_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, ← sub_one_mul,
      norm_mul]
    calc ‖Complex.exp ((t * u : ℝ) * Complex.I) - 1‖ * ‖g n u‖ ≤ |t * u| * ‖g n u‖ := by
          gcongr
          rw [mul_comm _ Complex.I]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = ‖xg n u‖ * |t| := by
          rw [hxg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((xg n).norm_coe_le_norm u) (abs_nonneg _)
  have hdU : ∀ {X : ℝ → H →L[ℂ] H} (hX : UnitaryGroup X) (n : ℕ) (w : H),
      HasDerivAt (fun t => X t (hX.calculus (g n) w)) (hX.calculus (Complex.I • xg n) w) 0 := by
    intro X hX n w
    have h := hX.hasDerivAt_calculus (F := fun t => TrigPoly.char t * g n)
      (F' := Complex.I • xg n) (C := ‖xg n‖) (hchar n) (fun u => ?_) (hasDerivAt_const (0 : ℝ) w)
    · simpa [_root_.map_mul, hX.calculus_char] using h
    · simp only [BoundedContinuousFunction.mul_apply, TrigPoly.char_apply,
        BoundedContinuousFunction.coe_smul, hxg, smul_eq_mul]
      have h2 := (((((hasDerivAt_id (0 : ℝ)).mul_const u).ofReal_comp).mul_const
        Complex.I).cexp).mul_const (g n u)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  set y : ℕ → H := fun n => hU.calculus (g n) (hV.calculus (g n) x) with hydef
  set a : ℕ → H := fun n => hU.calculus (Complex.I • xg n) (hV.calculus (g n) x) with hadef
  set b : ℕ → H := fun n => hU.calculus (((-c : ℝ) : ℂ) • g' n) (hV.calculus (g n) x) +
    hU.calculus (g n) (hV.calculus (Complex.I • xg n) x) with hbdef
  have ha : ∀ n, HasDerivAt (fun t => U t (y n)) (a n) 0 := fun n => hdU hU n _
  have hb : ∀ n, HasDerivAt (fun t => V t (y n)) (b n) 0 := fun n => by
    have h := hU.hasDerivAt_calculus_shift (g n) (g' n) (hgd n) (-c) (hdU hV n x)
    rw [hV.zero_apply] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact hU.weyl_calculus (-c * t) (V t) (fun s v => hVU t s v) (g n) _
  have h1 : ∀ v, Tendsto (fun n => hV.calculus (g n) v) atTop (𝓝 v) := fun v => by
    simpa using hV.tendsto_calculus (f := 1) hg1 (fun u => tendsto_cutoff hgx u) v
  have h1U : ∀ {w : ℕ → H} {w₀ : H}, Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun n => hU.calculus (g n) (w n)) atTop (𝓝 w₀) := fun {w w₀} hw => by
    have h := hU.tendsto_calculus (f := 1) hg1 (fun u => tendsto_cutoff hgx u) w₀
    have h2 : Tendsto (fun n => hU.calculus (g n) (w n - w₀)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hU.norm_calculus_apply_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hg1 n) (norm_nonneg _)).trans_eq (one_mul _)))
        (tendsto_iff_norm_sub_tendsto_zero.1 hw)
    simpa [map_sub] using h2.add h
  have hsmall : ∀ {X : ℝ → H →L[ℂ] H} (hX : UnitaryGroup X) (κ : ℝ) {w : ℕ → H} {C : ℝ},
      (∀ n, ‖w n‖ ≤ C) → Tendsto (fun n => hX.calculus ((κ : ℂ) • g' n) (w n)) atTop (𝓝 0) := by
    intro X hX κ w C hw
    refine squeeze_zero_norm (fun n => (hX.norm_calculus_apply_le _ _).trans
      (mul_le_mul ((norm_smul_le (κ : ℂ) (g' n)).trans (mul_le_mul_of_nonneg_left (hg'1 n)
        (norm_nonneg _))) (hw n) (norm_nonneg _) (by positivity))) ?_
    have h2 : Tendsto (fun n : ℕ => 2 / √((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    simpa using (h2.const_mul ‖(κ : ℂ)‖).mul_const C
  refine ⟨y, a, b, ha, hb, h1U (h1 x), ?_⟩
  have hWd : ∀ n, a n + b n = hU.calculus (((-c : ℝ) : ℂ) • g' n) (hV.calculus (g n) x) +
      hU.calculus (g n) (hV.calculus ((c : ℂ) • g' n) x + hV.calculus (g n) z) := by
    intro n
    refine (hU.hasDerivAt_weyl_sum hV (-(c / 2)) (ha n) (hb n)).unique ?_
    have h := hU.hasDerivAt_calculus_shift (g n) (g' n) (hgd n) (-c)
      (hV.hasDerivAt_calculus_shift (g n) (g' n) (hgd n) c hz)
    simp only [hU.zero_apply, hV.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, add_zero] at h
    convert! h using 2 with t
    · have hVV : V t (hU.calculus (g n) (hV.calculus (g n) x)) = hU.calculus
          ((g n).compContinuous ⟨fun u => u + -c * t, by fun_prop⟩)
          (V t (hV.calculus (g n) x)) :=
        hU.weyl_calculus (-c * t) (V t) (fun s v => hVU t s v) (g n) _
      have hUU : ∀ (f : ℝ →ᵇ ℂ) v, U t (hU.calculus f v) = hU.calculus f (U t v) := fun f v =>
        hU.intertwine_calculus hU (U t) (fun s w => by
          rw [hU.apply_apply, hU.apply_apply, add_comm]) f v
      have hVV' : ∀ (f : ℝ →ᵇ ℂ) v, V t (hV.calculus f v) = hV.calculus f (V t v) := fun f v =>
        hV.intertwine_calculus hV (V t) (fun s w => by
          rw [hV.apply_apply, hV.apply_apply, add_comm]) f v
      have hUV : ∀ v, U t (hV.calculus (g n) v) = hV.calculus
          ((g n).compContinuous ⟨fun u => u + c * t, by fun_prop⟩) (U t v) := fun v =>
        hV.weyl_calculus (c * t) (U t) (fun s w => by rw [hcomm]; ring_nf) (g n) v
      rw [hVV, hUU, hVV', hUV]
      simp only [map_smul]
  simp only [hWd]
  have hbd : ∀ n, ‖hV.calculus (g n) x‖ ≤ ‖x‖ := fun n =>
    (hV.norm_calculus_apply_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hg1 n) (norm_nonneg _)).trans_eq (one_mul _))
  simpa using (hsmall hU (-c) hbd).add
    (h1U ((hsmall hV c (w := fun _ => x) (fun _ => le_rfl)).add (h1 z)))
where
  /-- The cut-offs converge to `1` pointwise. -/
  tendsto_cutoff {g : ℕ → ℝ →ᵇ ℂ}
      (hgx : ∀ (n : ℕ) x, g n x = (Real.exp (-x ^ 2 / ((n : ℝ) + 1)) : ℂ)) (u : ℝ) :
      Tendsto (fun n => g n u) atTop (𝓝 ((1 : ℝ →ᵇ ℂ) u)) := by
    simp only [hgx, BoundedContinuousFunction.coe_one, Pi.one_apply]
    have h0 : Tendsto (fun n : ℕ => -u ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto 0).comp h0)
    rw [Real.exp_zero, Complex.ofReal_one] at h
    exact h

end UnitaryGroup
