/-
Right-hand sides of a strip moved to an outer end of the triangle.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Splice
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceStrip
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField

/-!
# Borders of a strip read at an outer end of the triangle

A right-hand side of the strip moved to the time `2 σ T` and cut off before the time zero is a
good right-hand side of the triangle.  Deep in the end the weight and the scale tend to one, so it
is close in `L^p` to the right-hand side inserted by the cut-off of a wide window before it.

## Main definitions

* `FarFloer.Signs.movedTarget`: the moved right-hand side.
* `FarFloer.Signs.sideBorder`: a border of the strip read at an outer end.

## Main results

* `FarFloer.Signs.sideBorder_neg_one`, `FarFloer.Signs.sideBorder_one`: the borders of gluing at
  the first and at the last corner.
* `FarFloer.Signs.exists_norm_movedTarget_sub_le`: the closeness.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets stripShift StripBorder ConvergesAtEnd)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleTargets cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder)
open scoped ENNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℤˣ} {T : ℝ}

/-- A right-hand side of the strip moved to the time `2 σ T` and cut off before the time zero. -/
def movedTarget (σ : ℤˣ) (T : ℝ) (f : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ := fun q =>
  Real.smoothTransition (((σ : ℤ) : ℝ) * q.2) • stripShift (sideShift σ T) f q

/-- A border of the strip read at the end `σ` of the triangle. -/
def sideBorder (σ : ℤˣ) (f : StripBorder d) (T : ℝ) : StripBorder d :=
  f.transport (movedTarget σ T) (stripShift (-sideShift σ T))

/-- At the first corner this is the incoming border. -/
theorem sideBorder_neg_one (f : StripBorder d) (T : ℝ) :
    sideBorder (-1) f T = incomingBorder f T := by
  have h : sideShift (-1) T = -(2 * T) := by simp [sideShift]
  rw [sideBorder, incomingBorder, h, neg_neg,
    show movedTarget (d := d) (-1) T =
      fun f p => Real.smoothTransition (-p.2) • f (p.1, p.2 + 2 * T) from
      funext₂ fun f q => by simp [movedTarget, stripShift, h, sub_eq_add_neg]]

/-- At the last corner this is the outgoing border. -/
theorem sideBorder_one (f : StripBorder d) (T : ℝ) :
    sideBorder 1 f T = outgoingBorder f T := by
  have h : sideShift 1 T = 2 * T := by simp [sideShift]
  rw [sideBorder, outgoingBorder, h,
    show movedTarget (d := d) 1 T = fun f p => Real.smoothTransition p.2 • f (p.1, p.2 - 2 * T) from
      funext₂ fun f q => by simp [movedTarget, stripShift, h]]

/-- The moved right-hand side is good. -/
theorem movedTarget_mem {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) (σ : ℤˣ) (T : ℝ) :
    movedTarget σ T f ∈ triangleTargetSubmodule d := by
  set g := stripShift (sideShift σ T) f
  have hg : g ∈ stripTargets d := stripShift_mem_stripTargets _ hf
  have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (((σ : ℤ) : ℝ) * q.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  refine mem_triangleTargets_iff.2 ⟨fun q hq => ?_,
    hst.contDiffOn.smul (hg.2.1.mono fun q hq => hq.1), fun η => ?_, ?_⟩
  · show _ • g q = 0
    by_cases hs : q ∈ strip
    · have : q = 0 := by_contra fun h => hq ⟨hs, h⟩
      simp [this]
    · rw [hg.1 q hs, smul_zero]
  · rcases eq_or_ne η σ with rfl | hη
    · have hc : ConvergesAtEnd g (fun _ => 0) η := fun n => by
        obtain ⟨k, hk, C, hC⟩ := hg.2.2 n
        exact ⟨k, hk, C, 0, fun q hq _ => by simpa using hC q hq⟩
      refine (endLimit_of_convergesAtEnd (R := 0) (hg.2.1.mono fun q hq => hq.1) contDiffOn_const
        hc).congr (T₀ := 1) fun q _ hq => ?_
      simp [movedTarget, g, Real.smoothTransition.one_of_one_le hq]
    · refine (EndLimit.const 0 η).congr (T₀ := 0) fun q _ hq => ?_
      have e : ((σ : ℤ) : ℝ) = -((η : ℤ) : ℝ) := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          rcases Int.units_eq_one_or η with rfl | rfl <;>
          simp at hη ⊢
      simp [movedTarget, e, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hq)]
  · obtain ⟨F, hF, hFg⟩ := TR.exists_extension_strip hg.2.1
    refine ((endLimit_cornerPoint.comp_contDiff (hst.smul hF)).congr_limit fun s _ => by
      simp).congr (T₀ := 1) fun q hq hq1 => ?_
    have hq2 : q.2 < 0 := by simp at hq1; linarith
    show _ • g (cornerPoint q) = _
    rw [← (hFg _ ((cornerPoint_mem hq hq2).1.1)).1]
    rfl

/-- The transition grows at most linearly. -/
theorem smoothTransition_le {x : ℝ} (hx : 0 ≤ x) :
    Real.smoothTransition x ≤ Real.exp 2 * x := by
  have he : (1 : ℝ) + 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rcases le_or_gt x (1 / 2) with h | h
  · rcases eq_or_lt_of_le hx with rfl | h0
    · simp
    have h1 : (0 : ℝ) < 1 - x := by linarith
    rw [Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg h0.not_ge, if_neg h1.not_ge,
      div_le_iff₀ (by positivity)]
    have a : Real.exp (-x⁻¹) ≤ x := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ h0 (by linarith [Real.add_one_le_exp x⁻¹])
    have b : 1 ≤ Real.exp 2 * Real.exp (-(1 - x)⁻¹) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 - x by linarith)
      norm_num at this ⊢
      linarith
    nlinarith [mul_nonneg hx (Real.exp_pos 2).le, Real.exp_pos (-x⁻¹),
      mul_le_mul_of_nonneg_left b hx]
  · nlinarith [Real.smoothTransition.le_one x]

/-- The weight is at least a multiple of the time near the origin. -/
theorem abs_le_mul_triangleWeight {x : ℝ × ℝ} (hx : x ∈ strip) (ht : |x.2| ≤ 6) :
    |x.2| ≤ 7 * triangleWeight x := by
  set u := x.1 ^ 2 + x.2 ^ 2 with hu
  have h1 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
  have hu37 : u ≤ 37 := by nlinarith [sq_abs x.2, hx.1.1, hx.1.2, abs_nonneg x.2]
  have hu0 : 0 ≤ u := by positivity
  have h2 : u / 38 ≤ 1 - Real.exp (-u) := by
    have : u / 38 ≤ u / (1 + u) := by gcongr; linarith
    have : u / (1 + u) = 1 - 1 / (1 + u) := by field_simp; ring
    linarith
  rw [triangleWeight, ← hu]
  refine (Real.le_sqrt (y := 49 * (1 - Real.exp (-u))) (abs_nonneg _) (by linarith)).2 ?_
    |>.trans_eq ?_
  · rw [sq_abs]
    nlinarith [sq_nonneg x.1]
  · rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Late in an end the weight is close to one. -/
theorem inv_triangleWeight_sub_one_le {x : ℝ × ℝ} (ht : 1 ≤ |x.2|) :
    (triangleWeight x)⁻¹ ≤ 2 ∧ |(triangleWeight x)⁻¹ - 1| ≤ 2 * Real.exp (-|x.2|) := by
  set u := x.1 ^ 2 + x.2 ^ 2 with hu
  set ρ := triangleWeight x with hρ
  have he : Real.exp (-u) ≤ Real.exp (-|x.2|) :=
    Real.exp_le_exp.2 (by nlinarith [sq_abs x.2, sq_nonneg x.1])
  have h34 : Real.exp (-|x.2|) ≤ 3 / 4 := by
    refine (Real.exp_le_exp.2 (show -|x.2| ≤ -1 by linarith)).trans ?_
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp (1 : ℝ)])).trans (by norm_num)
  have hsq : ρ ^ 2 = 1 - Real.exp (-u) := Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h2 : 1 / 2 ≤ ρ := by nlinarith
  have h1 : ρ ≤ 1 := by nlinarith [Real.exp_pos (-u)]
  have hi : ρ⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  refine ⟨hi, ?_⟩
  have e : ρ⁻¹ - 1 = (1 - ρ) * ρ⁻¹ := by field_simp
  rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  calc (1 - ρ) * ρ⁻¹ ≤ Real.exp (-|x.2|) * 2 :=
        mul_le_mul (by nlinarith) hi (by positivity) (Real.exp_pos _).le
    _ = 2 * Real.exp (-|x.2|) := mul_comm _ _

/-- Near the origin the transition of the time is bounded by an integrable function. -/
theorem exists_smoothTransition_le_endWeight :
    ∃ k > 0, ∃ K, ∀ x ∈ triangleStrip, ∀ σ : ℤˣ, ((σ : ℤ) : ℝ) * x.2 ≤ 6 →
      Real.smoothTransition (((σ : ℤ) : ℝ) * x.2) ≤ K * Real.exp (-k * endWeight x) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨7, 8, by norm_num, by norm_num⟩
  have hmem := indicator_weight_smul_mem_targets (d := 1) (g := fun x _ => ((b x : ℝ) : ℂ))
    (b.hasCompactSupport.comp_left (g := fun (r : ℝ) (_ : Fin 1) => (r : ℂ)) (by ext; simp))
    ((contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff.comp b.contDiff))
  obtain ⟨k, hk, K, hK⟩ := exists_le_exp_endWeight hmem
  refine ⟨k, hk, Real.exp 2 * 7 * |K|, fun x hx σ ht => ?_⟩
  set u := ((σ : ℤ) : ℝ) * x.2 with hu
  rcases le_or_gt u 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0]
    positivity
  have habs : |x.2| = u := by
    rw [← abs_of_pos h0, hu, abs_mul, abs_coe_units, one_mul]
  have hb : b x = 1 := b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨by rw [abs_of_nonneg hx.1.1.1]; linarith [hx.1.1.2], by rw [habs]; linarith⟩)
  have h := hK x
  rw [indicator_of_mem hx, hb, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ triangleWeight x from Real.sqrt_nonneg _)] at h
  simp only [Complex.ofReal_one, pi_norm_const, norm_one, mul_one] at h
  calc Real.smoothTransition u ≤ Real.exp 2 * |x.2| := habs.symm ▸ smoothTransition_le h0.le
    _ ≤ Real.exp 2 * (7 * triangleWeight x) := mul_le_mul_of_nonneg_left
        (abs_le_mul_triangleWeight hx.1 (habs.trans_le ht)) (Real.exp_pos _).le
    _ ≤ Real.exp 2 * (7 * (|K| * Real.exp (-k * endWeight x))) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
    _ = _ := by ring

/-- A class dominated by three others is short when they are. -/
theorem norm_le_of_ae_le_three {X E₁ E₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : Lp E₁ q μ} {g₁ g₂ : Lp E₂ q μ} {g₃ : Lp ℝ q μ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g₁ x‖ + b * ‖g₂ x‖ + c * ‖g₃ x‖) :
    ‖f‖ ≤ a * ‖g₁‖ + b * ‖g₂‖ + c * ‖g₃‖ := by
  set N₁ : Lp ℝ q μ := (Lp.memLp g₁).norm.toLp _
  set N₂ : Lp ℝ q μ := (Lp.memLp g₂).norm.toLp _
  set N₃ : Lp ℝ q μ := (Lp.memLp g₃).norm.toLp _
  have n₁ : ‖N₁‖ = ‖g₁‖ := by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have n₂ : ‖N₂‖ = ‖g₂‖ := by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have n₃ : ‖N₃‖ = ‖g₃‖ := by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  refine (Lp.norm_le_norm_of_ae_le (g := a • N₁ + b • N₂ + c • N₃) ?_).trans ?_
  · filter_upwards [h, Lp.coeFn_add (a • N₁ + b • N₂) (c • N₃), Lp.coeFn_add (a • N₁) (b • N₂),
      Lp.coeFn_smul a N₁, Lp.coeFn_smul b N₂, Lp.coeFn_smul c N₃, (Lp.memLp g₁).norm.coeFn_toLp,
      (Lp.memLp g₂).norm.coeFn_toLp, (Lp.memLp g₃).norm.coeFn_toLp]
      with x hx e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
    rw [e₁, Pi.add_apply, e₂, Pi.add_apply, e₃, e₄, e₅, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, e₆, e₇, e₈]
    exact hx.trans (Real.le_norm_self _)
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp [norm_smul, n₁, n₂, n₃, abs_of_nonneg, ha, hb, hc]

/-- A right-hand side of the strip read without punctures. -/
theorem coeFn_spacedStrip_tgt (hp : 2 < p) (hp' : p ≠ ⊤) (f : targetSubmodule d) :
    (spacedStripRealisation (p := p) hp hp').tgt f =ᵐ[puncturedMeasure (∅ : Finset ℝ)]
      (f : ℝ × ℝ → Fin d → ℂ) :=
  (coeFn_stripTargetEquiv _).trans (ae_empty_iff.2 (targetEmb_ae_eq hp' f))

/-- Tails of a right-hand side of the strip. -/
theorem exists_norm_stripTail_le (hp' : p ≠ ⊤)
    (e : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ r' ≥ r, ∃ u : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)), ‖u‖ ≤ δ ∧
      ∀ᵐ y ∂puncturedMeasure (∅ : Finset ℝ), r' < |y.2| → u y = e y := by
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' e (A := fun r => {t : ℝ | r < |t|})
    (fun r => measurableSet_lt measurable_const continuous_abs.measurable)
    fun t => (eventually_gt_atTop |t|).mono fun r hr => by simp [hr.le]
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const hδ)
  exact ⟨max r 0, le_max_right _ _, fun r' hr' =>
    ⟨u r', hr r' ((le_max_left _ _).trans hr'), hue r'⟩⟩

/-- **Deep in an end the moved right-hand side is the inserted one.** -/
theorem exists_norm_movedTarget_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) (f : targetSubmodule d) {δ : ℝ}
    (hδ : 0 < δ) : ∃ L : ℝ, ∀ σ : ℤˣ, ∀ U T : ℝ, L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T),
      ‖(triangleRealisation hp hp').tgt ⟨movedTarget σ U f.1, movedTarget_mem f.2 σ U⟩ -
        shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT)
          ((spacedStripRealisation hp hp').tgt f)‖ ≤ δ := by
  set e := (spacedStripRealisation (p := p) hp hp').tgt f
  obtain ⟨k₀, hk₀, K₀, hK₀⟩ := exists_decay_one f.2
  obtain ⟨k, hk, K, hK⟩ := exists_smoothTransition_le_endWeight
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  have hG := memLp_exp_endWeight (p := p) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' hk K
  set G : Lp ℝ p (puncturedMeasure ({0} : Finset ℝ)) := hG.toLp _
  obtain ⟨r, hr0, hr⟩ := exists_norm_stripTail_le hp' e (show 0 < δ / 100 by positivity)
  have hlim : Tendsto (fun T : ℝ => 2 * Real.exp (-T) * (10 * ‖e‖) +
      |M| * |K₀| * Real.exp (-k₀ * (2 * T - 6)) * ‖G‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun T : ℝ => Real.exp (-k₀ * (2 * T - 6))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-6)
        (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop_of_neg (neg_neg_iff_pos.2 hk₀))
    simpa using ((h1.const_mul 2).mul_const (10 * ‖e‖)).add
      ((h2.const_mul (|M| * |K₀|)).mul_const ‖G‖)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hlim.eventually_le_const (show 0 < δ / 2 by positivity))
  refine ⟨max (max 13 L₁) (4 * r), fun σ U T hTL hU hT => ?_⟩
  have hT13 : 13 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hTL
  have hrT : r ≤ T / 4 := by linarith [(le_max_right (max 13 L₁) (4 * r)).trans hTL]
  have hTL₁ : L₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hTL
  obtain ⟨u, hu, hue⟩ := hr (T / 4) hrT
  have h₀ : IsShiftCut (∅ : Finset ℝ) {0} (sideCut σ 4 4 true) (sideShift σ U) :=
    isShiftCut_empty (isCutoff_side (isCutoff_insCut 4 true) σ _) _ fun _ ht =>
      (side_eq_near le_rfl le_rfl ht).2.1
  have hS : ∀ v : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)),
      ‖shiftValue h₀ v‖ ≤ 10 * ‖v‖ := fun v => by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le h₀) v).trans_eq ?_
    norm_num
  refine (norm_le_of_ae_le_three (g₁ := shiftValue h₀ e) (g₂ := shiftValue h₀ u) (g₃ := G)
    (a := 2 * Real.exp (-T)) (b := 3) (c := |M| * |K₀| * Real.exp (-k₀ * (2 * T - 6)))
    (by positivity) (by positivity) (by positivity) ?_).trans ?_
  swap
  · have := hL₁ T hTL₁
    nlinarith [hS e, hS u, hu, norm_nonneg (shiftValue h₀ u), Real.exp_pos (-T),
      mul_le_mul_of_nonneg_left (hS e) (show 0 ≤ 2 * Real.exp (-T) by positivity)]
  filter_upwards [Lp.coeFn_sub
      ((triangleRealisation hp hp').tgt ⟨movedTarget σ U f.1, movedTarget_mem f.2 σ U⟩)
      (shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT) e),
    triangleTargetEmb_ae_eq (p := p) hp' ⟨movedTarget σ U f.1, movedTarget_mem f.2 σ U⟩,
    coeFn_shiftValue_smul (isShiftCut_sideCut_strip (σ := σ) hU hT) e, coeFn_shiftValue_smul h₀ e,
    coeFn_shiftValue_smul h₀ u, hG.coeFn_toLp, ae_mem_openStrip,
    ae_moveTime hue {0} (sideShift σ U),
    ae_moveTime (coeFn_spacedStrip_tgt hp hp' f) {0} (sideShift σ U)]
    with x e₁ e₂ e₃ e₄ e₅ e₆ hx e₇ e₈
  have hx' := openStrip_subset_triangleStrip hx
  have hρ : 0 < triangleWeight x := triangleWeight_pos hx'.2
  set s := scale ({0} : Finset ℝ) x
  have hsr : scaleRatio x = s * (triangleWeight x)⁻¹ := div_eq_mul_inv _ _
  have hun : Punctured.scaleRatio (∅ : Finset ℝ) {0} (sideShift σ U) x = s := by
    simp [Punctured.scaleRatio, unscale, puncturedDensity, s]
  set y := moveTime (sideShift σ U) x
  have hg : f.1 y = stripShift (sideShift σ U) f.1 x := rfl
  rw [e₁, Pi.sub_apply, e₃, e₄, e₅, e₆, hun, e₈,
    show (((triangleRealisation hp hp').tgt ⟨movedTarget σ U f.1,
      movedTarget_mem f.2 σ U⟩ : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
        ℝ × ℝ → Fin d → ℂ) x =
      scaleRatio x • movedTarget σ U f.1 x from e₂, movedTarget, ← hg]
  set t := ((σ : ℤ) : ℝ) * x.2 with ht
  have hy2 : |y.2| = |t - 2 * U| := by
    rw [ht, ← mul_sideShift σ U, ← mul_sub, abs_mul, abs_coe_units, one_mul]; rfl
  have hn0 : 0 ≤ K * Real.exp (-k * endWeight x) ∨ 6 < t := by
    rcases le_or_gt t 6 with h | h
    · exact Or.inl ((Real.smoothTransition.nonneg _).trans (hK x hx' σ h))
    · exact Or.inr h
  rcases le_or_gt t 6 with h6 | h6
  · rw [(side_of_lt hT (by linarith : ((σ : ℤ) : ℝ) * x.2 < 2 * U - 3 * T / 2)).2.1,
      zero_smul, sub_zero,
      norm_smul, norm_smul, Real.norm_of_nonneg (scaleRatio_pos hx').le,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [Real.norm_of_nonneg (hn0.resolve_right (by linarith))]
    have hf := (hK₀ y ⟨hx'.1.1, mem_univ _⟩).1
    calc scaleRatio x * (Real.smoothTransition t * ‖f.1 y‖)
        ≤ |M| * ((K * Real.exp (-k * endWeight x)) * (|K₀| * Real.exp (-k₀ * (2 * T - 6)))) := by
          refine mul_le_mul ((hM x hx').trans (le_abs_self M)) (mul_le_mul (hK x hx' σ h6)
            (hf.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (abs_nonneg _))) (norm_nonneg _) (hn0.resolve_right (by linarith)))
            (mul_nonneg (Real.smoothTransition.nonneg _) (norm_nonneg _)) (abs_nonneg _)
          rw [hy2, abs_of_nonpos (by linarith)]
          nlinarith
      _ = _ := by ring
  · have h1 : sideCut σ 4 4 true x.2 = 1 := (side_of_gt le_rfl (by linarith [ht])).2.1
    have habs : t = |x.2| := by
      rw [← one_mul |x.2|, ← abs_coe_units σ, ← abs_mul, ← ht, abs_of_pos (by linarith)]
    obtain ⟨hi, hi'⟩ := inv_triangleWeight_sub_one_le (show 1 ≤ |x.2| by linarith)
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, h1, one_smul, one_smul, hsr,
      mul_comm s, mul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    by_cases hwin : |y.2| ≤ T / 4
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have ha : 2 * U - T / 2 < t := by
        rw [hy2] at hwin
        linarith [(abs_le.1 hwin).1]
      rw [(side_of_gt hT ha).2.1]
      refine mul_le_mul_of_nonneg_right (hi'.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith)) zero_le_two)) (norm_nonneg _)
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [e₇ (not_le.1 hwin), e₈]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      have := (isCutoff_side (isCutoff_insCut T true) σ (2 * (U - T))).abs_le_one x.2
      rw [abs_of_pos (inv_pos.2 hρ)]
      exact (add_le_add hi this).trans_eq (by norm_num)

end FarFloer.Signs
