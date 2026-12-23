/-
The smoothings of a node, as necks.
-/
import Canon.Lemmas.BareCurves.Node.LaurentSeries
import Canon.Lemmas.BareCurves.Node.Quadratic
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# The necks of a smoothed node

The smoothings of a node are one curve of solutions of an equation.  Here each of them is brought to
the form of a neck: the square of the difference `D` of its sheets is the product of a square and of
the quadratic polynomial `(s - m) ^ 2 + 4 * r`, and the number `r` is a parameter of the curve.

## Main results

* `BareCurves.Series.exists_necks`
-/

open Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Series

/-- The values of the quadratic polynomials. -/
theorem inner_quadratic {s : ℂ} (hs : ‖s‖ ≤ 1) (m ρ : ℝ) :
    (quadratic m ρ).inner s = (s - m) ^ 2 + 4 * ρ := by
  rw [inner_eq_sum hs, quadratic, map_add, map_sub, map_smul, map_smul, sum_monomial, sum_monomial,
    sum_monomial, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem quadratic_apply_zero (m ρ : ℝ) : quadratic m ρ 0 = m ^ 2 + 4 * ρ := by
  rw [← constantTerm_apply, quadratic, map_add, map_sub, map_smul, map_smul,
    constantTerm_monomial, constantTerm_monomial, constantTerm_monomial]
  simp

/-- The outer part of a product with `1 / (2 s)`. -/
theorem crossOuter_monomial_zero (a : Series) : crossOuter a (monomial 0) = a 0 • monomial 0 := by
  have h : crossOuter.flip (monomial 0) = constantTerm.smulRight (monomial 0) :=
    ext_monomial fun i => by
      rw [ContinuousLinearMap.flip_apply, crossOuter, product_monomial,
        ContinuousLinearMap.smulRight_apply, constantTerm_monomial]
      rcases i with - | i <;> simp
  exact DFunLike.congr_fun h a

/-- The inner part of a product with `1 / (2 s)`. -/
theorem crossInner_monomial_zero (a : Series) :
    crossInner a (monomial 0) = (2 : ℝ)⁻¹ • shift a := by
  have h : crossInner.flip (monomial 0) = (2 : ℝ)⁻¹ • shift := ext_monomial fun i => by
    rw [ContinuousLinearMap.flip_apply, crossInner, product_monomial, smul_apply, shift_monomial]
    rcases i with - | i <;> simp
  exact DFunLike.congr_fun h a

/-- A function on the ring has only one inner and one outer part. -/
theorem eq_of_inner_add_outer_eq {a b a' b' : Series} (h : ∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
    a.inner s + b.outer s = a'.inner s + b'.outer s) : a = a' ∧ b = b' := by
  have h1 := eq_zero_of_inner_add_outer_eq_zero (a := a - a') (b := b - b') fun s _ hs hs' => by
    have h2 := h s hs hs'
    rw [inner_eq_sum hs', outer_eq_sum hs, inner_eq_sum hs', outer_eq_sum hs] at h2
    rw [inner_eq_sum hs', outer_eq_sum hs, map_sub, map_sub]
    linear_combination h2
  exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩

/-- The parts of a product. -/
theorem inner_mul_inner_add_outer {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (hs' : ‖s‖ ≤ 1) (B P T : Series) :
    B.inner s * (P.inner s + T.outer s) =
      (mulInner B P + crossInner B T).inner s + (crossOuter B T).outer s := by
  rw [mul_add, ← inner_mulInner hs', ← inner_crossInner_add hs hs', inner_eq_sum hs' (_ + _),
    map_add, ← inner_eq_sum hs', ← inner_eq_sum hs', add_assoc]

/-- The parts of a square. -/
theorem inner_add_outer_sq {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (hs' : ‖s‖ ≤ 1) (P T : Series) :
    (P.inner s + T.outer s) ^ 2 = (mulInner P P + (2 : ℝ) • crossInner P T).inner s +
      (crossOuter ((2 : ℝ) • P) T + mulOuter T T).outer s := by
  have h1 := inner_crossInner_add hs hs' P T
  rw [inner_eq_sum hs' (_ + _), outer_eq_sum hs (_ + _), map_add, map_add, map_smul, map_smul,
    smul_apply, map_smul, ← inner_eq_sum hs', ← inner_eq_sum hs', ← outer_eq_sum hs,
    ← outer_eq_sum hs,
    inner_mulInner hs', outer_mulOuter hs, Complex.real_smul, Complex.real_smul]
  push_cast
  linear_combination 2 * -h1

theorem norm_crossInner_apply_le (a b : Series) : ‖crossInner a b‖ ≤ ‖a‖ * ‖b‖ :=
  (crossInner.le_of_opNorm₂_le_of_le (norm_product_le _) le_rfl le_rfl).trans_eq (by rw [one_mul])

/-- The inner part of the product determines the factor. -/
theorem norm_le_mulInner_add_crossInner {P T : Series} (hP : ‖P - monomial 1‖ ≤ 1 / 4)
    (hT : ‖T‖ ≤ 1 / 4) (b : Series) : ‖b‖ ≤ 2 * ‖mulInner b P + crossInner b T‖ := by
  have h1 : ‖b‖ ≤ ‖mulInner b (monomial 1)‖ := by
    nth_rw 1 [← shift_mulInner b, mulInner_comm]
    exact (shift.le_of_opNorm_le norm_shift_le _).trans_eq (one_mul _)
  have h2 : mulInner b (monomial 1) =
      mulInner b P + crossInner b T - mulInner b (P - monomial 1) - crossInner b T := by
    rw [map_sub]
    abel
  have h3 := (norm_mulInner_apply_le b (P - monomial 1)).trans
    (mul_le_mul_of_nonneg_left hP (norm_nonneg b))
  have h4 := (norm_crossInner_apply_le b T).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg b))
  have h5 := norm_sub_le (mulInner b P + crossInner b T - mulInner b (P - monomial 1))
    (crossInner b T)
  have h6 := norm_sub_le (mulInner b P + crossInner b T) (mulInner b (P - monomial 1))
  rw [h2] at h1
  linarith

variable {F : ℝ × Series × Series → Series × Series} {t₀ : ℝ} {β : Series}

/-- **The smoothings of a node, as necks.**  Those times and tails near the node for which the
square of `D` is a power series, and the other coordinate is a multiple of `D`, are one curve with
the parameter `r`, and `D ^ 2 = U ^ 2 * ((s - m) ^ 2 + 4 * r)`. -/
theorem exists_necks (hF : ∀ᶠ x in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ F x)
    (hP : ‖(F (t₀, 0, 0)).1 - monomial 1‖ ≤ 1 / 8) (hP0 : (F (t₀, 0, 0)).1 0 = 0)
    (hQ : (F (t₀, 0, 0)).2 = mulInner β (F (t₀, 0, 0)).1)
    (hk : (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).2 0 ≠ β 0 * (fderiv ℝ F (t₀, 0, 0) (1, 0, 0)).1 0) :
    ∃ δ > 0, ∃ (e : ℝ → ℝ × Series × Series) (m : ℝ → ℝ) (U B : ℝ → Series),
      ContDiffOn ℝ ∞ (fun r => (e r, m r, U r, B r)) (ball 0 δ) ∧ e 0 = (t₀, 0, 0) ∧ m 0 = 0 ∧
      mulInner (U 0) (monomial 1) = (F (t₀, 0, 0)).1 ∧ B 0 = β ∧
      (∀ r ∈ ball 0 δ, ∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
        ((F (e r)).1.inner s + (e r).2.1.outer s) ^ 2 =
          (U r).inner s ^ 2 * ((s - m r) ^ 2 + 4 * r) ∧
        (F (e r)).2.inner s + (e r).2.2.outer s =
          (B r).inner s * ((F (e r)).1.inner s + (e r).2.1.outer s)) ∧
      ∀ η ∈ Ioc 0 δ, ∀ᶠ x in 𝓝 (t₀, 0, 0), ∀ G B' : Series, (∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
        ((F x).1.inner s + x.2.1.outer s) ^ 2 = G.inner s ∧ (F x).2.inner s + x.2.2.outer s =
          B'.inner s * ((F x).1.inner s + x.2.1.outer s)) → ∃ r ∈ ball 0 η, x = e r := by
  obtain ⟨γ, hγs, hγ0, hγe, hγu⟩ := exists_smoothings hF hP hP0 hQ hk
  have hγ := hγs.and hγe
  set P₀ := (F (t₀, 0, 0)).1 with hP₀
  set U₀ := shift P₀ with hU₀
  have hPU : mulInner U₀ (monomial 1) = P₀ := by
    have h := mulInner_shift_add P₀
    rwa [hP0, zero_smul, add_zero, mulInner_comm] at h
  have hU : ‖U₀ - monomial 0‖ ≤ 1 / 8 := by
    have h3 : monomial 0 = shift (monomial 1) := by
      rw [shift_monomial, if_neg one_ne_zero]
    rw [h3, ← map_sub]
    exact (shift.le_of_opNorm_le norm_shift_le _).trans (by rwa [one_mul])
  -- the time and the tails of the smoothing `r`, and the square of `D`
  let W (r : ℝ) : ℝ × Series × Series := ((γ r).1, (γ r).2.1, crossOuter (γ r).2.2 (γ r).2.1)
  let D (r : ℝ) : Series :=
    mulInner (F (W r)).1 (F (W r)).1 + (2 : ℝ) • crossInner (F (W r)).1 (γ r).2.1
  have hW0 : W 0 = (t₀, 0, 0) := by simp [W, hγ0]
  have hbs {f g : ℝ → Series} {r : ℝ} (B : Series →L[ℝ] Series →L[ℝ] Series)
      (hf : ContDiffAt ℝ ∞ f r) (hg : ContDiffAt ℝ ∞ g r) :
      ContDiffAt ℝ ∞ (fun r => B (f r) (g r)) r :=
    (B.contDiff.contDiffAt.comp r hf).clm_apply hg
  have hWs {r : ℝ} (hr : ContDiffAt ℝ ∞ γ r) : ContDiffAt ℝ ∞ W r := by
    have h1 := hr.snd.fst
    exact hr.fst.prodMk (h1.prodMk (hbs crossOuter hr.snd.snd h1))
  have hFW : ∀ᶠ r in 𝓝 0, ContDiffAt ℝ ∞ F (W r) :=
    (hWs hγ.self_of_nhds.1).continuousAt.eventually (hW0 ▸ hF)
  have hDs {r : ℝ} (hr : ContDiffAt ℝ ∞ γ r) (hr' : ContDiffAt ℝ ∞ F (W r)) :
      ContDiffAt ℝ ∞ D r := by
    have h1 := (hr'.comp r (hWs hr)).fst
    exact (hbs mulInner h1 h1).add ((hbs crossInner h1 hr.snd.fst).const_smul (2 : ℝ))
  have hD0 : D 0 = mulInner (mulInner U₀ U₀) (monomial 2) := by
    change mulInner (F (W 0)).1 (F (W 0)).1 + (2 : ℝ) • crossInner (F (W 0)).1 (γ 0).2.1 = _
    rw [hW0, hγ0, map_zero, smul_zero, add_zero, ← hP₀, ← hPU, mulInner_assoc, mulInner_assoc,
      mulInner_comm (monomial 1), mulInner_assoc, mulInner_monomial]
  obtain ⟨q, hqc, hq0, hqe, -⟩ := exists_eq_mulInner_quadratic hU
  have hqD : ∀ᶠ r in 𝓝 0, ContDiffAt ℝ ∞ q (D r) ∧
      D r = mulInner (mulInner (q (D r)).1 (q (D r)).1) (quadratic (q (D r)).2.1 (q (D r)).2.2) :=
    (hDs hγ.self_of_nhds.1 hFW.self_of_nhds).continuousAt.eventually (hD0 ▸ hqc.and hqe)
  have hqs {r : ℝ} (hr : ContDiffAt ℝ ∞ γ r) (hr' : ContDiffAt ℝ ∞ F (W r))
      (hr'' : ContDiffAt ℝ ∞ q (D r)) : ContDiffAt ℝ ∞ (fun r => q (D r)) r :=
    hr''.comp r (hDs hr hr')
  -- the size of the quadratic polynomial is a parameter
  let ρ (r : ℝ) : ℝ := (q (D r)).2.2
  have hρ0 : ρ 0 = 0 := by simp [ρ, hD0, hq0]
  have hρ : deriv ρ 0 ≠ 0 := by
    have hγd := (hγ.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    set γ' := deriv γ 0
    obtain ⟨P', hPd⟩ : ∃ P', HasDerivAt (fun r => (F (W r)).1) P' 0 :=
      ⟨_, ((hFW.self_of_nhds.comp 0 (hWs hγ.self_of_nhds.1)).fst.differentiableAt
        (by simp)).hasDerivAt⟩
    have hbd {f g : ℝ → Series} {f' g' : Series} (B : Series →L[ℝ] Series →L[ℝ] Series)
        (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
        HasDerivAt (fun r => B (f r) (g r)) (B f' (g 0) + B (f 0) g') 0 :=
      (B.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg
    have hTd : HasDerivAt (fun r => (γ r).2.1) γ'.2.1 0 := hγd.snd.fst
    have hT : γ'.2.1 = monomial 0 := by
      have h1 := (hbd crossOuter (hPd.const_smul (2 : ℝ)) hTd).add (hbd mulOuter hTd hTd)
      have h2 := h1.unique ((hasDerivAt_const 0 (0 : Series)).congr_of_eventuallyEq
        (by filter_upwards [hγ] with r hr using congrArg Prod.fst hr.2))
      have h3 := (constantTerm.hasFDerivAt.comp_hasDerivAt 0 hTd).unique
        ((hasDerivAt_id 0).congr_of_eventuallyEq
          (by filter_upwards [hγ] with r hr using congrArg (fun y => y.2.2) hr.2))
      simp only [Pi.smul_apply, hW0, hγ0, map_zero, zero_apply, add_zero, zero_add] at h2
      refine (existsUnique_crossOuter_eq hP 0 1).unique ⟨h2, h3⟩ ⟨?_, ?_⟩
      · rw [crossOuter_monomial_zero]
        change (2 * P₀ 0) • _ = _
        rw [hP0, mul_zero, zero_smul]
      · rw [← constantTerm_apply, constantTerm_monomial, if_pos rfl]
    have h1 : HasDerivAt (fun r => constantTerm (D r)) (P₀ 1) 0 := by
      refine (constantTerm.hasFDerivAt.comp_hasDerivAt 0 ((hbd mulInner hPd hPd).add
        ((hbd crossInner hPd hTd).const_smul (2 : ℝ)))).congr_deriv ?_
      rw [hW0, hγ0, hT, crossInner_monomial_zero, ← hP₀, map_zero, zero_add, smul_smul,
        mul_inv_cancel₀ two_ne_zero, one_smul, map_add, map_add, constantTerm_apply,
        constantTerm_apply, constantTerm_apply, mulInner_apply_zero, mulInner_apply_zero, hP0,
        shift_apply]
      ring
    intro h0
    have hd := (hqs hγ.self_of_nhds.1 hFW.self_of_nhds hqD.self_of_nhds.1).differentiableAt
      (by simp)
    have hu : DifferentiableAt ℝ (fun r => constantTerm (q (D r)).1) 0 :=
      constantTerm.differentiableAt.comp 0 hd.fst
    have hm : DifferentiableAt ℝ (fun r => (q (D r)).2.1) 0 := hd.snd.fst
    have hr : HasDerivAt ρ 0 0 := hd.snd.snd.hasDerivAt.congr_deriv h0
    have h2 := (hu.hasDerivAt.mul hu.hasDerivAt).mul
      ((hm.hasDerivAt.mul hm.hasDerivAt).add (hr.const_mul 4))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [hqD] with r hr
      nth_rw 1 [hr.2]
      rw [constantTerm_apply, mulInner_apply_zero, mulInner_apply_zero, quadratic_apply_zero]
      simp only [Pi.mul_apply, Pi.add_apply, constantTerm_apply]
      ring))
    have h4 := (lp.norm_apply_le_norm one_ne_zero (P₀ - monomial 1) 1).trans hP
    have h5 : (P₀ - monomial 1) 1 = P₀ 1 - 1 := by
      simp [monomial]
    have h6 : P₀ 1 = 0 := by
      rw [h3]
      simp [hD0, hq0, hρ0]
    rw [h5, h6] at h4
    norm_num at h4
  have hall : ∀ᶠ r in 𝓝 0, (ContDiffAt ℝ ∞ γ r ∧ nodeMap F (γ r) = (0, 0, r)) ∧
      ContDiffAt ℝ ∞ F (W r) ∧ ContDiffAt ℝ ∞ q (D r) ∧
        D r = mulInner (mulInner (q (D r)).1 (q (D r)).1)
          (quadratic (q (D r)).2.1 (q (D r)).2.2) := hγ.and (hFW.and hqD)
  have hρs : ∀ᶠ r in 𝓝 0, ContDiffAt ℝ ∞ ρ r := hall.mono fun r hr =>
    (hqs hr.1.1 hr.2.1 hr.2.2.1).snd.snd
  obtain ⟨V, hV : ∀ r ∈ V, ContDiffAt ℝ ∞ ρ r, hVo, hV0⟩ := _root_.mem_nhds_iff.1 hρs
  obtain ⟨Γ, hΓ0, -, hΓ, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hVo hV0
    (fun r hr => (hV r hr).contDiffWithinAt)
    ((hρs.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hρ)
  have hΓ0' : Γ.symm 0 = 0 := by
    nth_rw 1 [← hρ0, ← hΓ, Γ.left_inv hΓ0]
  have hT0 : Γ.target ∈ 𝓝 0 := by
    rw [← hρ0, ← hΓ]
    exact Γ.open_target.mem_nhds (Γ.map_source hΓ0)
  have hΓc : ContinuousAt Γ.symm 0 := (hΓs.contDiffAt hT0).continuousAt
  obtain ⟨δ, hδ, h⟩ := eventually_nhds_iff_ball.1 (hΓc.eventually (hΓ0'.symm ▸ hall) |>.and hT0)
  refine ⟨δ, hδ, fun r => W (Γ.symm r), fun r => (q (D (Γ.symm r))).2.1,
    fun r => (q (D (Γ.symm r))).1, fun r => (γ (Γ.symm r)).2.2, fun r hr => ?_, ?_, ?_, ?_, ?_,
    fun r hr s hs hs' => ?_, fun η hη => ?_⟩
  · obtain ⟨⟨⟨h1, -⟩, h2, h3, -⟩, h4⟩ := h r hr
    have h5 := hqs h1 h2 h3
    exact (ContDiffAt.comp (g := fun r => (W r, (q (D r)).2.1, (q (D r)).1, (γ r).2.2)) r
      ((hWs h1).prodMk (h5.snd.fst.prodMk (h5.fst.prodMk h1.snd.snd)))
        (hΓs.contDiffAt (Γ.open_target.mem_nhds h4))).contDiffWithinAt
  · simp only [hΓ0', hW0]
  · simp only [hΓ0', hD0, hq0]
  · simp only [hΓ0', hD0, hq0, hPU]
  · simp only [hΓ0', hγ0]
  · obtain ⟨⟨⟨-, h1⟩, -, -, h2⟩, h4⟩ := h r hr
    have h5 : (q (D (Γ.symm r))).2.2 = r := (hΓ _).symm.trans (Γ.right_inv h4)
    rw [h5] at h2
    have h6 : crossOuter ((2 : ℝ) • (F (W (Γ.symm r))).1) (γ (Γ.symm r)).2.1 +
      mulOuter (γ (Γ.symm r)).2.1 (γ (Γ.symm r)).2.1 = 0 := congrArg Prod.fst h1
    have h7 : (F (W (Γ.symm r))).2 - mulInner (γ (Γ.symm r)).2.2 (F (W (Γ.symm r))).1 -
      crossInner (γ (Γ.symm r)).2.2 (γ (Γ.symm r)).2.1 = 0 := congrArg (fun y => y.2.1) h1
    rw [sub_sub, sub_eq_zero] at h7
    constructor
    · change ((F (W (Γ.symm r))).1.inner s + (γ (Γ.symm r)).2.1.outer s) ^ 2 = _
      rw [inner_add_outer_sq hs hs', h6, outer_eq_sum hs, map_zero, add_zero]
      change (D (Γ.symm r)).inner s = _
      nth_rw 1 [h2]
      rw [inner_mulInner hs', inner_mulInner hs', inner_quadratic hs']
      ring
    · change _ + (crossOuter (γ (Γ.symm r)).2.2 (γ (Γ.symm r)).2.1).outer s =
        _ * (_ + (γ (Γ.symm r)).2.1.outer s)
      rw [inner_mul_inner_add_outer hs hs', ← h7]
  · -- the other factor is near `β`
    obtain ⟨ε, hε, hεu⟩ := eventually_nhds_iff_ball.1 hγu
    have hFc : ContinuousAt F (t₀, 0, 0) := hF.self_of_nhds.continuousAt
    have h1 : ∀ᶠ x : ℝ × Series × Series in 𝓝 (t₀, 0, 0), ‖(F x).1 - monomial 1‖ < 1 / 4 ∧
        ‖x.2.1‖ < 1 / 4 ∧ ‖x.1 - t₀‖ < ε ∧ ‖x.2.1‖ < ε ∧
        ‖(F x).2 - mulInner β (F x).1 - crossInner β x.2.1‖ < ε / 2 := by
      have h2 : ContinuousAt (fun x : ℝ × Series × Series => x.2.1) (t₀, 0, 0) := by fun_prop
      refine ((hFc.fst.sub continuousAt_const).norm.eventually_lt_const ?_).and
        ((h2.norm.eventually_lt_const ?_).and
          (((continuousAt_fst.sub continuousAt_const).norm.eventually_lt_const ?_).and
            ((h2.norm.eventually_lt_const ?_).and
              (((hFc.snd.sub ((mulInner β).continuous.continuousAt.comp hFc.fst)).sub
                ((crossInner β).continuous.continuousAt.comp h2)).norm.eventually_lt_const ?_))))
      · exact hP.trans_lt (by norm_num)
      · simp
      · simpa using hε
      · simpa using hε
      · simpa [hQ, hP₀] using hε
    have h2 : ∀ᶠ x : ℝ × Series × Series in 𝓝 (t₀, 0, 0), x.2.1 0 ∈ Γ.source ∧
        ρ (x.2.1 0) ∈ ball 0 η := by
      have h3 : ContinuousAt (fun x : ℝ × Series × Series => constantTerm x.2.1) (t₀, 0, 0) := by
        fun_prop
      refine h3.eventually (?_ : ∀ᶠ r in 𝓝 (constantTerm 0), r ∈ Γ.source ∧ ρ r ∈ ball 0 η)
      rw [map_zero]
      exact Eventually.and (Γ.open_source.mem_nhds hΓ0)
        (hρs.self_of_nhds.continuousAt.eventually (hρ0.symm ▸ ball_mem_nhds 0 hη.1))
    filter_upwards [h1, h2] with x ⟨hx1, hx2, hx3, hx4, hx5⟩ ⟨hx6, hx7⟩ G B' hx
    obtain ⟨-, h3⟩ := eq_of_inner_add_outer_eq (a' := G) (b' := 0) fun s hs hs' => by
      rw [← inner_add_outer_sq hs hs' (F x).1 x.2.1, (hx s hs hs').1, outer_eq_sum hs, map_zero,
        add_zero]
    obtain ⟨h4, h5⟩ := eq_of_inner_add_outer_eq fun s hs hs' =>
      (hx s hs hs').2.trans (inner_mul_inner_add_outer hs hs' B' (F x).1 x.2.1)
    have h6 : ‖B' - β‖ < ε := by
      refine (norm_le_mulInner_add_crossInner hx1.le hx2.le (B' - β)).trans_lt ?_
      rw [map_sub, map_sub, sub_apply, sub_apply, sub_add_sub_comm, ← h4, ← sub_sub]
      linarith
    have h7 := hεu (x.1, x.2.1, B') (by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rwa [dist_eq_norm]
      · rwa [dist_zero_right]
      · rwa [dist_eq_norm]) (x.2.1 0) (by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change crossOuter ((2 : ℝ) • (F (x.1, x.2.1, crossOuter B' x.2.1)).1) x.2.1 + _ = 0
        rwa [← h5]
      · change (F (x.1, x.2.1, crossOuter B' x.2.1)).2 -
          mulInner B' (F (x.1, x.2.1, crossOuter B' x.2.1)).1 - _ = 0
        rw [← h5, sub_sub, sub_eq_zero]
        exact h4)
    refine ⟨ρ (x.2.1 0), hx7, ?_⟩
    rw [← hΓ, Γ.left_inv hx6]
    change x = (_, _, crossOuter (γ (x.2.1 0)).2.2 (γ (x.2.1 0)).2.1)
    rw [← h7, ← h5]

end BareCurves.Series
