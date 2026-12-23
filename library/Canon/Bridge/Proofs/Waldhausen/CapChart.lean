/-
A move that shrinks the cap of a handle model.
-/
import Canon.Lemmas.Schoenflies.Smooth.Presented
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscInjective

/-!
# Shrinking the cap of a handle model

Above the middle plane the cap of the handle model is a graph over the plane in the coordinate
`exp t • z`.  So a compactly supported diffeomorphism that keeps the signs of the model moves a
bounded piece of the cap into any neighbourhood of a point near its centre.

## Main results

* `WaldhausenSphere.exists_planeSqueeze`: the squeeze of the plane, height by height.
* `WaldhausenSphere.exists_capMove`: the move of the cap.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace WaldhausenSphere

/-- A diffeomorphism of `ℂ × ℝ` keeping the heights, fixed outside a thin box, that at height zero
is a homothety about a point. -/
theorem exists_planeSqueeze {a b δ ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (q₀ : ℂ) :
    ∃ g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ x, (g x).2 = x.2) ∧
      (∀ q ∈ closedBall q₀ a, g (q, 0) = (q₀ + δ • (q - q₀), 0)) ∧
      ∀ x ∉ closedBall q₀ b ×ˢ Icc (-ε) ε, g x = x := by
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hb : 0 < b := ha.trans_lt hab
  set c : ℝ → ℝ := fun u => δ + (1 - δ) * Real.smoothTransition ((u - a ^ 2) / (b ^ 2 - a ^ 2))
    with hcdef
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hcmono : Monotone c := fun u v huv => by
    have h := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right huv (a ^ 2)) hd.le)
    simp only [hcdef]
    nlinarith
  have hcpos : ∀ u, 0 < c u := fun u => by
    have := Real.smoothTransition.nonneg ((u - a ^ 2) / (b ^ 2 - a ^ 2))
    simp only [hcdef]
    nlinarith
  have hcout : ∀ u, b ^ 2 ≤ u → c u = 1 := fun u hu => by
    simp only [hcdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))]
    ring
  set k : ℝ := (b / ε) ^ 2
  set M : ℂ × ℝ → ℝ := fun x => ‖x.1 - q₀‖ ^ 2 + k * x.2 ^ 2 with hMdef
  set f : ℂ × ℝ → ℂ × ℝ := fun x => (q₀ + c (M x) • (x.1 - q₀), x.2) with hfdef
  have hM : ContDiff ℝ ∞ M := ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
    (contDiff_const.mul (contDiff_snd.pow 2))
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add ((hc.comp hM).smul (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd
  have hout : ∀ x ∉ closedBall q₀ b ×ˢ Icc (-ε) ε, f x = x := fun x hx => by
    have hb2 : b ^ 2 ≤ M x := by
      rw [mem_prod, not_and_or, mem_closedBall_iff_norm, not_le, mem_Icc, ← abs_le, not_le] at hx
      rcases hx with hx | hx
      · have h1 := pow_le_pow_left₀ hb.le hx.le 2
        have h2 : 0 ≤ k * x.2 ^ 2 := by positivity
        simp only [hMdef]
        linarith
      · have h1 : ε ^ 2 ≤ x.2 ^ 2 := by
          rw [← sq_abs x.2]
          exact pow_le_pow_left₀ hε.le hx.le 2
        have h2 : b ^ 2 ≤ k * x.2 ^ 2 := by
          calc b ^ 2 = k * ε ^ 2 := by simp only [k]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        simp only [hMdef]
        linarith [sq_nonneg ‖x.1 - q₀‖]
    simp [hfdef, hcout _ hb2]
  have hinj : Injective f := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    refine Prod.ext ?_ h2
    have hlt : ∀ {p q : ℂ}, ‖p‖ < ‖q‖ →
        ‖c (‖p‖ ^ 2 + k * x.2 ^ 2) • p‖ < ‖c (‖q‖ ^ 2 + k * x.2 ^ 2) • q‖ := fun {p q} h => by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hcpos _).le,
        Real.norm_of_nonneg (hcpos _).le]
      exact (mul_le_mul_of_nonneg_right (hcmono (add_le_add_left
        (pow_le_pow_left₀ (norm_nonneg _) h.le 2) _)) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left h (hcpos _))
    have h3 := add_left_cancel h1
    simp only [hMdef, ← h2] at h3
    have hn : ‖x.1 - q₀‖ = ‖y.1 - q₀‖ := le_antisymm
      (not_lt.1 fun h => (hlt h).ne (by rw [h3])) (not_lt.1 fun h => (hlt h).ne (by rw [h3]))
    rw [hn] at h3
    exact sub_left_inj.1 (smul_right_injective _ (hcpos _).ne' h3)
  have hsurj : Surjective f := fun y => by
    set w := y.1 - q₀ with hwdef
    rcases eq_or_ne w 0 with hw | hw
    · have h : y.1 = q₀ := sub_eq_zero.1 hw
      exact ⟨y, Prod.ext (by simp [hfdef, h]) rfl⟩
    set R := ‖w‖ + b + 1
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hR : 0 ≤ R := by positivity
    have hφ : Continuous fun r : ℝ => c (r ^ 2 + k * y.2 ^ 2) * r :=
      ((hc.continuous.comp (by fun_prop)).mul continuous_id)
    have hend : c (R ^ 2 + k * y.2 ^ 2) = 1 := hcout _ (by
      have h1 : b ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hb.le (by linarith) 2
      have h2 : 0 ≤ k * y.2 ^ 2 := by positivity
      linarith)
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc hR hφ.continuousOn
      (show ‖w‖ ∈ Icc (c (0 ^ 2 + k * y.2 ^ 2) * 0) (c (R ^ 2 + k * y.2 ^ 2) * R) from
        ⟨by simp, by rw [hend, one_mul]; linarith⟩)
    refine ⟨(q₀ + (r / ‖w‖) • w, y.2), Prod.ext ?_ rfl⟩
    have hn : ‖(r / ‖w‖) • w‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwpos.ne']
    simp only [hfdef, hMdef, add_sub_cancel_left, hn, smul_smul]
    rw [show c (r ^ 2 + k * y.2 ^ 2) * (r / ‖w‖) = 1 by
      rw [← mul_div_assoc, div_eq_one_iff_eq hwpos.ne']; exact hr, one_smul, hwdef]
    abel
  have hfd : ∀ x, Injective (fderiv ℝ f x) := fun x => by
    have hw : HasFDerivAt (fun x : ℂ × ℝ => x.1 - q₀) (ContinuousLinearMap.fst ℝ ℂ ℝ) x :=
      hasFDerivAt_fst.sub_const q₀
    have hMd := (hw.norm_sq).add ((hasFDerivAt_snd (p := x).pow 2).const_mul k)
    have hd' := ((((hc.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hMd).smul
      hw).const_add q₀).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := x))
    rw [show fderiv ℝ f x = _ from hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨u, s⟩ := v
    obtain ⟨h1, rfl⟩ : _ ∧ s = 0 := Prod.mk.inj hv
    replace h1 : c (M x) • u +
        (deriv c (M x) * (2 * ⟪x.1 - q₀, u⟫)) • (x.1 - q₀) = 0 := by
      simpa [hMdef, inner_sub_left, -Complex.real_smul, -Complex.inner] using h1
    have hk : 0 ≤ deriv c (M x) := hcmono.deriv_nonneg
    have h3 := congrArg (⟪x.1 - q₀, ·⟫) h1
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h3
    have h2 : ⟪x.1 - q₀, u⟫ = 0 := by
      have h4 : ⟪x.1 - q₀, u⟫ * (c (M x) + deriv c (M x) * 2 * ‖x.1 - q₀‖ ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.1 h4).resolve_right
        (add_pos_of_pos_of_nonneg (hcpos _) (by positivity)).ne'
    rw [h2] at h1
    simpa [(hcpos _).ne'] using h1
  obtain ⟨g, hg⟩ := exists_diffeomorph_of_bijective hf ⟨hinj, hsurj⟩ hfd
  refine ⟨g, fun x => by rw [hg], fun q hq => ?_, fun x hx => by rw [hg, hout x hx]⟩
  have hq2 : M (q, 0) ≤ a ^ 2 := by
    simp only [hMdef]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hq) 2]
  have : Real.smoothTransition ((M (q, 0) - a ^ 2) / (b ^ 2 - a ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  simp [hg, hfdef, hcdef, this]

/-- Above the middle plane the model does not fall along `exp t • z` constant, and rises where it
is below one half. -/
theorem fderiv_handleModel_slide {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : 0 < p.2) :
    0 ≤ fderiv ℝ (handleModel τ) p (-p.1, 1) ∧
      (handleModel τ p < 1 / 2 → 0 < fderiv ℝ (handleModel τ) p (-p.1, 1)) := by
  set x := 1 - (p.2 / τ) ^ 2
  have hG : HasDerivAt expNegInvGlue (deriv expNegInvGlue x) x :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hG0 : 0 ≤ deriv expNegInvGlue x := expNegInvGlue_mono.deriv_nonneg
  have hz : HasDerivAt (fun u : ℝ => 1 - ((p.2 + u) / τ) ^ 2) (-(2 * (p.2 / τ) * (1 / τ))) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add p.2).div_const τ).pow 2).const_sub 1
  have hn : HasDerivAt (fun u : ℝ => ‖((1 : ℝ) - u) • p.1‖ ^ 2) (-(2 * ‖p.1‖ ^ 2)) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const p.1).norm_sq
    simpa [inner_neg_right] using h
  have hfull := (hn.const_sub 1).sub
    ((hG.comp_of_eq 0 hz (by simp [x])).const_mul (2 * Real.exp 1))
  have hl : HasDerivAt (fun u : ℝ => ((((1 : ℝ) - u) • p.1, p.2 + u) : ℂ × ℝ)) (-p.1, 1) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => ((1 : ℝ) - u) • p.1) (-p.1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const p.1
    exact h1.prodMk ((hasDerivAt_id' (0 : ℝ)).const_add p.2)
  have hline := ((contDiff_handleModel τ).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hl (by simp)
  have key := hline.unique hfull
  have hc : 0 < 2 * Real.exp 1 * (2 * (p.2 / τ) * (1 / τ)) := by positivity
  have hval : fderiv ℝ (handleModel τ) p (-p.1, 1) =
      2 * ‖p.1‖ ^ 2 + deriv expNegInvGlue x * (2 * Real.exp 1 * (2 * (p.2 / τ) * (1 / τ))) := by
    rw [key]
    ring
  refine ⟨hval.ge.trans' (by positivity), fun hm => ?_⟩
  rw [hval]
  by_cases hw : p.1 = 0
  · have hx : 0 < x := not_le.1 fun hle => by
      simp only [handleModel, hw, norm_zero] at hm
      rw [show expNegInvGlue (1 - (p.2 / τ) ^ 2) = 0 from expNegInvGlue.zero_of_nonpos hle] at hm
      linarith
    have h1 : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
        simpa using ((hasDerivAt_inv hx.ne').neg).exp
      exact h1.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun y hy => by
        simp [expNegInvGlue, hy.not_ge])
    rw [h1.deriv]
    positivity
  · have := norm_pos_iff.2 hw
    positivity

/-- The model in the coordinate `exp t • z` is a chart, above the middle plane and below one
half. -/
theorem exists_capChart {τ T : ℝ} (hτ : 0 < τ) :
    ∃ X : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      X.source = {p | 0 < p.2 ∧ p.2 < T ∧ ‖p.1‖ < 1 + T ∧ handleModel τ p < 1 / 2} ∧
      (∀ p, X p = (Real.exp p.2 • p.1, handleModel τ p)) ∧
      ContDiffOn ℝ ∞ X X.source ∧ ContDiffOn ℝ ∞ X.symm X.target := by
  have hm := contDiff_handleModel τ
  set s := {p : ℂ × ℝ | 0 < p.2 ∧ p.2 < T ∧ ‖p.1‖ < 1 + T ∧ handleModel τ p < 1 / 2}
  set V : ℂ × ℝ → ℂ × ℝ := fun p => (Real.exp p.2 • p.1, handleModel τ p)
  have hs : IsOpen s := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter ((isOpen_lt continuous_fst.norm
      continuous_const).inter (isOpen_lt hm.continuous continuous_const)))
  have hV : ContDiff ℝ ∞ V := ((Real.contDiff_exp.comp contDiff_snd).smul contDiff_fst).prodMk hm
  -- along a fixed first coordinate the model rises
  have hslide : ∀ q : ℂ, ∀ u : ℝ, HasDerivAt (fun r => handleModel τ (Real.exp (-r) • q, r))
      (fderiv ℝ (handleModel τ) (Real.exp (-u) • q, u) (-(Real.exp (-u) • q), 1)) u := fun q u => by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-r) • q) (-(Real.exp (-u) • q)) u := by
      simpa [neg_smul] using (((hasDerivAt_id' u).neg).exp).smul_const q
    exact (hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (h1.prodMk (hasDerivAt_id' u))
  have hinv : ∀ p : ℂ × ℝ, Real.exp (-p.2) • (Real.exp p.2 • p.1) = p.1 := fun p => by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hlt : ∀ p ∈ s, ∀ p' ∈ s, p.2 < p'.2 → V p ≠ V p' := fun p hp p' hp' hlt he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    set q := Real.exp p.2 • p.1
    set r := fun u => handleModel τ (Real.exp (-u) • q, u)
    have hr : Continuous r := hm.continuous.comp (by fun_prop)
    have hr1 : r p.2 = handleModel τ p := by simp only [r, q, hinv p]
    have hr2 : r p'.2 = handleModel τ p' := by
      simp only [r]
      rw [h1, hinv p']
    have hmono : MonotoneOn r (Icc p.2 p'.2) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      hr.continuousOn (fun u _ => (hslide q u).differentiableAt.differentiableWithinAt)
      fun u hu => by
        rw [interior_Icc] at hu
        rw [(hslide q u).deriv]
        exact (fderiv_handleModel_slide hτ (p := (_, u)) (hp.1.trans hu.1)).1
    have hstrict : StrictMonoOn r (Icc p.2 p'.2) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hr.continuousOn fun u hu => by
        rw [interior_Icc] at hu
        rw [(hslide q u).deriv]
        exact (fderiv_handleModel_slide hτ (p := (_, u)) (hp.1.trans hu.1)).2
          ((hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hlt.le) hu.2.le).trans_lt
            (hr2.trans_lt hp'.2.2.2))
    exact (hstrict (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne
      (hr1.trans (h2.trans hr2.symm))
  have hinj : InjOn V s := fun p hp p' hp' he => by
    rcases lt_trichotomy p.2 p'.2 with h | h | h
    · exact absurd he (hlt p hp p' hp' h)
    · refine Prod.ext ?_ h
      rw [← hinv p, (Prod.mk.inj he).1, h, hinv p']
    · exact absurd he.symm (hlt p' hp' p hp h)
  obtain ⟨X, hXs, hXV, hX⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hs
    hV.contDiffOn hinj fun p hp => by
      refine ((LinearMap.isUnit_iff_isUnit_det _).1 ?_).ne_zero
      rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hd : HasFDerivAt V _ p :=
        (hasFDerivAt_snd.exp.smul hasFDerivAt_fst).prodMk (hm.differentiable (by simp)
            p).hasFDerivAt
      rw [hd.fderiv] at hv
      obtain ⟨u, t⟩ := v
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      have hu : u = -(t • p.1) := by
        replace h1 : Real.exp p.2 • u + (Real.exp p.2 * t) • p.1 = 0 := by
          simpa [-Complex.real_smul] using h1
        rw [mul_smul, ← smul_add, smul_eq_zero] at h1
        exact eq_neg_of_add_eq_zero_left (h1.resolve_left (Real.exp_ne_zero _))
      have h3 : ((u, t) : ℂ × ℝ) = t • (-p.1, (1 : ℝ)) := by simp [hu]
      rw [h3, map_smul, smul_eq_mul, mul_eq_zero] at h2
      rw [h3, h2.resolve_right ((fderiv_handleModel_slide hτ hp.1).2 hp.2.2.2).ne', zero_smul]
  exact ⟨X, hXs, fun p => congrFun hXV p, fun z hz => (hX.1 z hz).contDiffWithinAt,
    fun z hz => (hX.2 z hz).contDiffWithinAt⟩

/-- A move supported over the positive heights that keeps the signs of the model and shrinks the
cap below a height into a given neighbourhood of a given point near its centre. -/
theorem exists_capMove {τ T T₂ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T₂) (hT : T₂ < T) :
    ∃ ρ > (0 : ℝ), ∀ p : ℂ × ℝ, 0 < p.2 → p.2 < T → handleModel τ p = 0 → ‖p.1‖ < ρ →
      ∀ U : Set (ℂ × ℝ), IsOpen U → p ∈ U →
        ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧
          C ⊆ ball 0 (1 + T) ×ˢ Ioo 0 T ∧ (∀ x ∉ C, g x = x) ∧
          (∀ x, (0 < handleModel τ (g x) ↔ 0 < handleModel τ x) ∧
            (handleModel τ (g x) = 0 ↔ handleModel τ x = 0)) ∧
          ∀ x : ℂ × ℝ, 0 < x.2 → x.2 ≤ T₂ → handleModel τ x = 0 → g x ∈ U := by
  obtain ⟨X, hXs, hX, hXd, hXd'⟩ := exists_capChart (T := T) hτ
  set T₃ := (T₂ + T) / 2 with hT₃
  have hT₂ : 0 < T₂ := hτ.trans_le hτT
  have hgap : Real.exp T₂ < Real.exp T₃ := Real.exp_lt_exp.2 (by linarith)
  set ε := min (1 / 4) (min (T / 2) ((1 - Real.exp (2 * (T₃ - T))) / 2))
  have hε : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (by linarith) ?_)
    have : Real.exp (2 * (T₃ - T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεT : ε ≤ T / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεe : ε ≤ (1 - Real.exp (2 * (T₃ - T))) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the image of the chart contains a box
  have hbox : ∀ x : ℂ × ℝ, ‖x.1‖ ≤ Real.exp T₃ → |x.2| ≤ ε → x ∈ X.target := fun x hx1 hx2 => by
    have hr : Continuous fun u => handleModel τ (Real.exp (-u) • x.1, u) :=
      (contDiff_handleModel τ).continuous.comp (by fun_prop)
    obtain ⟨hv1, hv2⟩ := abs_le.1 hx2
    have hdrop : ∀ u, handleModel τ (Real.exp (-u) • x.1, u) ≤
        1 - (Real.exp (-u) * ‖x.1‖) ^ 2 := fun u => by
      refine (handleModel_le τ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 : handleModel τ (Real.exp (-0) • x.1, (0 : ℝ)) < x.2 := by
      have h1 : expNegInvGlue (1 - ((0 : ℝ) / τ) ^ 2) = Real.exp (-1) := by simp [expNegInvGlue]
      rw [handleModel, h1]
      have h2 : 2 * Real.exp 1 * Real.exp (-1) = 2 := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith [sq_nonneg ‖Real.exp (-0) • x.1‖]
    have h1 : x.2 < handleModel τ (Real.exp (-T) • x.1, T) := by
      rw [handleModel_of_le hτ (by rw [abs_of_pos (by linarith)]; linarith), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : (Real.exp (-T) * ‖x.1‖) ^ 2 ≤ (Real.exp (-T) * Real.exp T₃) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx1 (Real.exp_pos _).le) 2
      rw [← Real.exp_add, sq (Real.exp (-T + T₃)), ← Real.exp_add,
        show -T + T₃ + (-T + T₃) = 2 * (T₃ - T) by ring] at h2
      linarith
    obtain ⟨u, ⟨hu0, huT⟩, hu⟩ := intermediate_value_Ioo (by linarith) hr.continuousOn ⟨h0, h1⟩
    have hmem : ((Real.exp (-u) • x.1, u) : ℂ × ℝ) ∈ X.source := by
      rw [hXs]
      refine ⟨hu0, huT, ?_, hu.trans_lt (by linarith)⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (abs_lt_of_sq_lt_sq ?_ (by linarith)).trans_le' (le_abs_self _)
      nlinarith [hdrop u]
    convert X.map_source hmem
    rw [hX, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      show handleModel τ (Real.exp (-u) • x.1, u) = x.2 from hu]
  refine ⟨(Real.exp T₃ - Real.exp T₂) / (3 * Real.exp T),
    div_pos (by linarith) (by positivity), fun p hp0 hpT hp hpρ U hU hpU => ?_⟩
  set q₀ := Real.exp p.2 • p.1 with hq₀
  have hsrc : ∀ y : ℂ × ℝ, 0 < y.2 → y.2 < T → handleModel τ y = 0 → y ∈ X.source :=
    fun y h0 hT' hy => by
      rw [hXs]
      exact ⟨h0, hT', by nlinarith [handleModel_le τ y, norm_nonneg y.1], hy.trans_lt (by norm_num)⟩
  have hn : ∀ y : ℂ × ℝ, ‖Real.exp y.2 • y.1‖ = Real.exp y.2 * ‖y.1‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq : ‖q₀‖ * 3 < Real.exp T₃ - Real.exp T₂ := by
    rw [lt_div_iff₀ (by positivity)] at hpρ
    rw [hq₀, hn]
    nlinarith [Real.exp_le_exp.2 hpT.le, norm_nonneg p.1]
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1
    (X.isOpen_image_of_subset_source (hU.inter X.open_source) inter_subset_right)
    (q₀, 0) ⟨p, ⟨hpU, hsrc p hp0 hpT hp⟩, by rw [hX, hp]⟩
  set a := Real.exp T₂ + ‖q₀‖ with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨γ, hγ2, hγ0, hγout⟩ := exists_planeSqueeze (a := a) (b := Real.exp T₃ - ‖q₀‖)
    (δ := min 1 (η / (2 * a))) (ε := ε) ha0.le (by linarith [norm_nonneg q₀])
    (lt_min one_pos (by positivity)) (min_le_left _ _) hε q₀
  set B : Set (ℂ × ℝ) := closedBall q₀ (Real.exp T₃ - ‖q₀‖) ×ˢ Icc (-ε) ε
  have hBX : B ⊆ X.target := fun x ⟨h1, h2⟩ => hbox x (by
    rw [mem_closedBall_iff_norm] at h1
    linarith [norm_le_norm_add_norm_sub' x.1 q₀]) (abs_le.2 h2)
  have hBc : IsCompact B := (isCompact_closedBall _ _).prod isCompact_Icc
  have hXm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ X.symm X.symm.source := hXd'.contMDiffOn
  obtain ⟨G, hG, hGout⟩ := exists_diffeomorph_supported (F := ℂ × ℝ) X.symm hXm
    hXd.contMDiffOn γ hBc hBX hγout
  refine ⟨G, X.symm '' B, hBc.image_of_continuousOn (X.continuousOn_symm.mono hBX), ?_, hGout,
    fun x => ?_, fun x hx0 hxT hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hXs ▸ X.map_target (hBX hy)
    exact ⟨mem_ball_zero_iff.2 this.2.2.1, this.1, this.2.1⟩
  · by_cases hx : x ∈ X.symm '' B
    · obtain ⟨y, hy, rfl⟩ := hx
      have hy' : γ y ∈ X.target := hBX (by
        by_contra h
        have e : γ y = y := γ.injective (hγout _ h)
        exact h (e.symm ▸ hy))
      have hval : ∀ w ∈ X.target, handleModel τ (X.symm w) = w.2 := fun w hw => by
        conv_rhs => rw [← X.right_inv hw, hX]
      rw [hG y (hBX hy), hval _ hy', hγ2, hval _ (hBX hy)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hGout x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · have hxs := hsrc x hx0 (hxT.trans_lt hT) hx
    have hXx : X x = (Real.exp x.2 • x.1, 0) := by rw [hX, hx]
    have hmem : Real.exp x.2 • x.1 ∈ closedBall q₀ a := by
      have h1 : ‖Real.exp x.2 • x.1‖ ≤ Real.exp T₂ := by
        rw [hn]
        calc Real.exp x.2 * ‖x.1‖ ≤ Real.exp T₂ * 1 := mul_le_mul (Real.exp_le_exp.2 hxT)
              (by nlinarith [handleModel_le τ x, norm_nonneg x.1]) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (Real.exp x.2 • x.1) q₀]
    have hball' : γ (X x) ∈ X '' (U ∩ X.source) := by
      refine hball ?_
      rw [hXx, hγ0 _ hmem, mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
      refine max_lt ?_ hη
      calc min 1 (η / (2 * a)) * ‖Real.exp x.2 • x.1 - q₀‖ ≤ η / (2 * a) * a :=
            mul_le_mul (min_le_right _ _) (mem_closedBall_iff_norm.1 hmem) (norm_nonneg _)
              (by positivity)
        _ < η := by field_simp; linarith
    obtain ⟨w, ⟨hwU, hws⟩, hw⟩ := hball'
    have : G x = X.symm (γ (X x)) := by
      rw [← hG (X x) (X.map_source hxs), X.left_inv hxs]
    rw [this, ← hw, X.left_inv hws]
    exact hwU

end WaldhausenSphere
