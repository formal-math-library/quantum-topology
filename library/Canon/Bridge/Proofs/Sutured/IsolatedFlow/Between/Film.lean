/-
The level zero between the edges, away from the middle of the slab.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Increase
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The level zero away from the middle of the slab

Between the edges of a thin cut, on the level zero and outside the middle part `|τ| < 3` of a
narrow slab, the level and the gauge times the height have independent differentials.  Next to the
sheet this is read along the base field and the field across, as the barrier and the slope have
opposite signs there; away from it the height and the sign are small and independent.  So one can
move along the level towards the edge of the side or to `|τ| = 3`.

## Main results

* `Sutured.SlabProfile.mul_barrier_le`
* `Canon.Sutured.BetweenData.exists_film_submersive`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Sutured.SlabProfile

/-- Outside the outer zeros the slope times the barrier is at most minus one. -/
theorem mul_barrier_le {τ : ℝ} (h : 3 ≤ |τ|) : τ * barrier τ ≤ -1 := by
  have h9 : 9 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
  have h0 : τ ≠ 0 := fun e => by subst e; norm_num at h9
  rcases le_or_gt (τ ^ 2) (289 / 25) with hle | hgt
  · have hw : τ * wave τ ≤ -1 := by
      have e : τ * wave τ = τ ^ 2 * ((τ ^ 2) ^ 2 / 5 - 10 / 3 * τ ^ 2 + 9) := by unfold wave; ring
      have h1 : (τ ^ 2) ^ 2 / 5 - 10 / 3 * τ ^ 2 + 9 ≤ -1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 hle)]
      rw [e]
      nlinarith
    have e : τ * barrier τ = (1 - blend τ) * (τ * wave τ) + blend τ * -1 := by
      rw [barrier, mul_add, mul_left_comm τ (blend τ), mul_neg, mul_inv_cancel₀ h0]; ring
    rw [e]
    nlinarith [blend_nonneg τ, blend_le_one τ]
  · have hb : blend τ = 1 := blend_eq_one (by nlinarith [sq_abs τ, abs_nonneg τ])
    rw [barrier, hb]
    simp [h0]

end Sutured.SlabProfile

namespace Canon.Sutured.BetweenData

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Two functions with a non-zero minor of rates along two fields are jointly submersive. -/
theorem surjective_of_rates {f g : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (X Y : N → EuclideanSpace ℝ (Fin 3))
    (hd : rateAlong X f x * rateAlong Y g x - rateAlong Y f x * rateAlong X g x ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) := by
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
  refine surjective_mfderiv_pair hf hg (fun h0 => hd ?_)
    (v := (A (Y x) • X x - A (X x) • Y x : EuclideanSpace ℝ (Fin 3))) ?_ ?_
  · have hA : A = 0 := h0
    show A (X x) * B (Y x) - A (Y x) * B (X x) = 0
    simp [hA]
  · show A (A (Y x) • X x - A (X x) • Y x) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  · show B (A (Y x) • X x - A (X x) • Y x) ≠ 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    intro h0
    refine hd ?_
    show A (X x) * B (Y x) - A (Y x) * B (X x) = 0
    linarith

include B in
/-- The gauge times the height is smooth. -/
theorem contMDiff_gauge_height :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Complex.normSq (φ y - 1) * h y := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp B.contMDiff_map
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp B.contMDiff_map
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero]
  exact (((hre.sub contMDiff_const).mul (hre.sub contMDiff_const)).add (him.mul him)).mul
    B.contMDiff_height

/-- The level is smooth. -/
theorem contMDiff_level {r : ℝ} (hr : r ≠ 0) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B.level r) :=
  B.contMDiff_sign.add
    (B.contMDiff_height.mul ((SlabAngle.contDiff_edgeFactor hr).comp_contMDiff B.contMDiff_map))

include B in
/-- The rate of the gauge times the height on the side. -/
theorem rateAlong_gauge_height (X : N → EuclideanSpace ℝ (Fin 3)) {x : N} (hx : 0 ≤ h x) :
    rateAlong X (fun y => Complex.normSq (φ y - 1) * h y) x =
      (2 - 2 * (φ x).re) * rateAlong X h x + h x * (2 * (φ x).im * turnRate X φ x) := by
  have e : rateAlong X (fun y => Complex.normSq (φ y - 1) * h y) x =
      rateAlong X (fun y => (2 + -2 * (φ y).re) * h y) x := by
    have ev : (fun y => Complex.normSq (φ y - 1) * h y) =ᶠ[𝓝 x]
        fun y => (2 + -2 * (φ y).re) * h y := by
      filter_upwards [B.re_sq_add_im_sq hx] with y hy
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]
      linear_combination h y * hy
    rw [rateAlong, rateAlong, ev.mfderiv_eq]
    rfl
  have hc : ∀ c : ℝ, rateAlong X (fun _ : N => c) x = 0 := fun c => by
    rw [rateAlong, mfderiv_const]; rfl
  have hre := B.mdifferentiableAt_re x
  have hh := B.contMDiff_height.mdifferentiable (by simp) x
  rw [e, rateAlong_mul _ (u := fun y => 2 + -2 * (φ y).re)
      (mdifferentiableAt_const.add (mdifferentiableAt_const.mul hre)) hh,
    rateAlong_add _ (u := fun _ => (2 : ℝ)) (v := fun y => -2 * (φ y).re) mdifferentiableAt_const
      (mdifferentiableAt_const.mul hre),
    rateAlong_mul _ mdifferentiableAt_const hre, hc, hc, (B.rateAlong_re_im _ hx).1]
  ring

/-- Next to the sheet and the edge, on the level zero outside the middle of the slab, the level and
the gauge times the height are jointly submersive. -/
theorem surjective_near {δ η C r : ℝ} (hr : 0 < r) {x : N} (hx : 0 < h x) (hh : h x < η)
    (hηd : η ≤ B.depth) (hz : B.zone ≤ (φ x).re) (hτ : 3 ≤ |SlabAngle.slope r (φ x)|)
    (hu : B.level r x = 0) (hδ : 0 < δ) (hηC : η * (C + δ) ≤ δ ^ 2)
    (hC : |rateAlong B.base s x| ≤ C) (hsign : |s x| < δ → δ ≤ rateAlong B.base s x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y)) x) := by
  have hx0 := hx.le
  have hhd := hh.trans_le hηd
  have hz' : (1 / 2 : ℝ) < (φ x).re := B.zone_mem.1.trans_le hz
  refine surjective_of_rates ((B.contMDiff_level hr.ne').mdifferentiable (by simp) x)
    (B.contMDiff_gauge_height.mdifferentiable (by simp) x) B.across B.base ?_
  have hlev : ∀ X : N → EuclideanSpace ℝ (Fin 3), rateAlong X (B.level r) x = rateAlong X s x +
      (h x * rateAlong X (fun y => SlabAngle.edgeFactor r (φ y)) x +
        SlabAngle.edgeFactor r (φ x) * rateAlong X h x) := fun X => by
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => SlabAngle.edgeFactor r (φ y)) x :=
      (((SlabAngle.contDiff_edgeFactor hr.ne').comp_contMDiff B.contMDiff_map).mdifferentiable
        (by simp) x)
    have hh' := B.contMDiff_height.mdifferentiable (by simp) x
    rw [show B.level r = fun y => s y + h y * SlabAngle.edgeFactor r (φ y) from rfl,
      rateAlong_add _ (v := fun y => h y * SlabAngle.edgeFactor r (φ y))
        (B.contMDiff_sign.mdifferentiable (by simp) x) (hh'.mul hm), rateAlong_mul _ hh' hm]
  obtain ⟨ea, es⟩ := B.edge_across x hx0 hhd hz
  rw [hlev, hlev, B.rateAlong_gauge_height _ hx0, B.rateAlong_gauge_height _ hx0, ea, es,
    B.edge_base x hx0 hhd hz, B.turn_across x hx0 hz, B.turn_base x hx0 hz,
    B.rateAlong_edgeFactor_inner _ hr.ne' hx0 hz', B.rateAlong_edgeFactor_inner _ hr.ne' hx0 hz',
    B.turn_across x hx0 hz, B.turn_base x hx0 hz]
  set m := SlabAngle.edgeFactor r (φ x) with hm
  set τ := SlabAngle.slope r (φ x) with hτd
  set S := rateAlong B.base s x
  have hs : s x = -(h x * m) := by
    rw [level, ← hm] at hu; linarith
  have hre1 : 0 < 1 + (φ x).re := by linarith
  -- the sign of the barrier against the imaginary part
  have him : 0 < τ * (φ x).im := by
    have h0 : (φ x).im ≠ 0 := fun e => by rw [hτd, SlabAngle.slope, e] at hτ; norm_num at hτ
    rw [hτd, SlabAngle.slope, show 2 * (φ x).im / (r * (1 + (φ x).re)) * (φ x).im =
      2 * (φ x).im ^ 2 / (r * (1 + (φ x).re)) by ring]
    positivity
  have hmτ : τ * m ≤ 0 := by
    rw [hm, SlabAngle.edgeFactor_eq_barrier hz'.le, ← hτd, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg ((SlabProfile.mul_barrier_le hτ).trans (by norm_num)) hr.le
  have hS : 0 < S + h x * m ^ 2 := by
    rcases lt_or_ge |s x| δ with hsδ | hsδ
    · nlinarith [hsign hsδ, mul_nonneg hx0 (sq_nonneg m)]
    · rw [hs, abs_neg] at hsδ
      have hsq : δ ^ 2 ≤ h x * (h x * m ^ 2) := by
        calc δ ^ 2 ≤ |h x * m| ^ 2 := pow_le_pow_left₀ hδ.le hsδ 2
          _ = h x * (h x * m ^ 2) := by rw [sq_abs]; ring
      have : C + δ ≤ h x * m ^ 2 := by
        by_contra hlt
        have h1 := mul_le_mul_of_nonneg_left (not_le.1 hlt).le hx0
        have h2 : h x * (C + δ) < η * (C + δ) :=
          mul_lt_mul_of_pos_right hh (by linarith [(abs_nonneg S).trans hC])
        linarith
      linarith [(abs_le.1 hC).1]
  set D := deriv SlabProfile.barrier τ * (2 / (r * (1 + (φ x).re))) / r with hD
  have hD0 : 0 ≤ D := by
    have hb : 0 ≤ deriv SlabProfile.barrier τ := by
      have h1 := SlabProfile.deriv_barrier_mul_speed_nonneg τ
      rcases eq_or_lt_of_le hτ with he | hlt
      · have : |τ| < 31 / 10 := by rw [← he]; norm_num
        rw [(SlabProfile.barrier_eventuallyEq this).deriv_eq, (SlabProfile.hasDerivAt_wave τ).deriv]
        have : τ ^ 2 = 9 := by rw [← sq_abs, ← he]; norm_num
        rw [this]; norm_num
      · have hsp : 0 < SlabProfile.speed τ := by
          have hne : SlabProfile.speed τ ≠ 0 := fun e => by
            rcases SlabProfile.speed_eq_zero.1 e with e | e | e | e <;> rw [e] at hlt <;>
              norm_num at hlt
          have h9 : 9 < τ ^ 2 := by nlinarith [sq_abs τ]
          by_contra hn
          exact (SlabProfile.wave_mul_speed_pos hne).not_ge (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith) (by linarith)) (not_lt.1 hn))
        exact nonneg_of_mul_nonneg_left h1 hsp
    positivity
  intro hdet
  have key : h x * (τ * (D * (2 - 2 * (φ x).re) * h x * m) -
      2 * (τ * (φ x).im) * (S + h x * m ^ 2)) = 0 := by
    refine (mul_eq_zero.2 (Or.inl hdet : _ ∨ τ = 0)).symm.trans ?_ |>.symm
    rw [hD, hs]
    ring
  have hg : 0 ≤ 2 - 2 * (φ x).re := by linarith [(abs_le.1 (B.abs_re_le hx0).1).2]
  have h1 : τ * (D * (2 - 2 * (φ x).re) * h x * m) ≤ 0 := by
    rw [show τ * (D * (2 - 2 * (φ x).re) * h x * m) = D * (2 - 2 * (φ x).re) * h x * (τ * m) by
      ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hD0 hg) hx0) hmτ
  rcases mul_eq_zero.1 key with h0 | h0
  · exact hx.ne' h0
  · nlinarith [mul_pos him hS]

/-- The outer formula for the level, where the slab does not reach. -/
theorem level_eventuallyEq_outer {r : ℝ} (hr : 0 < r) (hrz : (10 * r) ^ 2 ≤ 1 - B.zone ^ 2)
    {x : N} (hx : 0 < h x) (hz : (φ x).re < B.zone) :
    B.level r =ᶠ[𝓝 x] fun y => s y + h y * (-(φ y).im / (2 * (1 - (φ y).re))) := by
  have hre : Continuous fun y => (φ y).re := Complex.continuous_re.comp B.contMDiff_map.continuous
  filter_upwards [B.re_sq_add_im_sq hx.le, (isOpen_lt hre continuous_const).mem_nhds hz]
    with y hy (hy' : (φ y).re < B.zone)
  rw [level, SlabAngle.edgeFactor_outer hy hr.ne' ((le_or_gt (φ y).re (1 / 4)).imp_right fun h4 =>
    le_trans (by norm_num) (SlabAngle.five_le_abs_slope hy hr hy'.le (by linarith) hrz))]

/-- **The level zero away from the middle of the slab** is cut transversally by the gauge times the
height, between the edges of a thin cut and for a narrow slab. -/
theorem exists_film_submersive (hK : IsCompact {x | 0 ≤ h x})
    (hsut : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x)) :
    ∃ ε₀ > 0, ∃ r₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r ∈ Ioc 0 r₀, ∀ x, 0 < h x →
      Complex.normSq (φ x - 1) * h x ≤ ε → B.level r x = 0 →
      (B.zone ≤ (φ x).re → 3 ≤ |SlabAngle.slope r (φ x)|) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y)) x) := by
  obtain ⟨C, hC0, hC⟩ := B.exists_rate_bound hK
  obtain ⟨δ, hδ, hsign⟩ := B.exists_sign_rate hK
  obtain ⟨C', hC'⟩ := hK.bddAbove_image (f := fun x => |rateAlong B.base s x|)
    (contMDiff_rateAlong B.contMDiff_sign B.contMDiff_base).continuous.abs.continuousOn
  set C₁ := max C' 0
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  have hz3 : 0 < 1 - B.zone ^ 2 := sub_pos.2 (pow_lt_one₀ (by linarith) hz2 two_ne_zero)
  set η := min (min B.depth δ) (δ ^ 2 / (C₁ + δ)) with hη
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hη0 : 0 < η := lt_min (lt_min B.depth_pos hδ) (by positivity)
  -- where the slab does not reach the two functions are submersive for small height and sign
  have hre : Continuous fun y => (φ y).re := Complex.continuous_re.comp B.contMDiff_map.continuous
  set W := {y : N | (φ y).re < 1}
  have hW : IsOpen W := isOpen_lt hre continuous_const
  set u₀ : N → ℝ := fun y => s y + h y * (-(φ y).im / (2 * (1 - (φ y).re))) with hu₀
  have hu₀W : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u₀ W := by
    intro y hy
    refine ((B.contMDiff_sign y).add ((B.contMDiff_height y).mul ?_)).contMDiffWithinAt
    have hq : ContDiffAt ℝ ∞ (fun w : ℂ => -w.im / (2 * (1 - w.re))) (φ y) :=
      Complex.imCLM.contDiff.contDiffAt.neg.div
        (contDiffAt_const.mul (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt))
        (mul_ne_zero two_ne_zero (sub_ne_zero.2 (ne_of_gt hy)))
    exact hq.comp_contMDiffAt (B.contMDiff_map y)
  set pair : N → ℝ × ℝ := fun y => (u₀ y, Complex.normSq (φ y - 1) * h y)
  set V := {y | y ∈ W ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) pair y)}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun y hy => Filter.inter_mem (hW.mem_nhds hy.1)
    (eventually_surjective_mfderiv_of_contMDiffOn hW
      (hu₀W.prodMk_space B.contMDiff_gauge_height.contMDiffOn) hy.1 hy.2)
  have hsutV : ∀ y, h y = 0 → s y = 0 → (φ y).re ≤ B.zone → y ∈ V := by
    intro y hy hsy hzy
    have hyW : y ∈ W := lt_of_le_of_lt hzy hz2
    refine ⟨hyW, ?_⟩
    have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u₀ y :=
      (hu₀W.contMDiffAt (hW.mem_nhds hyW)).mdifferentiableAt (by simp)
    have hG := B.contMDiff_gauge_height.mdifferentiable (by simp) y
    have hhd := B.contMDiff_height.mdifferentiable (by simp) y
    have hsd := B.contMDiff_sign.mdifferentiable (by simp) y
    -- vectors along which the height and the sign move independently
    obtain ⟨v, hv⟩ := hsut y hy hsy ((1 : ℝ), (0 : ℝ))
    obtain ⟨w, hw⟩ := hsut y hy hsy ((0 : ℝ), (1 : ℝ))
    have hv' := (mfderiv_pair_apply hhd hsd v).symm.trans hv
    have hw' := (mfderiv_pair_apply hhd hsd w).symm.trans hw
    have hrate : ∀ z : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => z) u₀ y =
        rateAlong (fun _ => z) s y +
          -(φ y).im / (2 * (1 - (φ y).re)) * rateAlong (fun _ => z) h y := by
      intro z
      have hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
          (fun y => -(φ y).im / (2 * (1 - (φ y).re))) y :=
        ((Complex.imCLM.contDiff.contDiffAt.neg.div
          (contDiffAt_const.mul (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt))
          (mul_ne_zero two_ne_zero (sub_ne_zero.2 (ne_of_gt hyW))) :
            ContDiffAt ℝ ∞ (fun w : ℂ => -w.im / (2 * (1 - w.re))) (φ y)).comp_contMDiffAt
          (B.contMDiff_map y)).mdifferentiableAt (by simp)
      rw [hu₀, rateAlong_add _ (v := fun y => h y * (-(φ y).im / (2 * (1 - (φ y).re)))) hsd
        (hhd.mul hq), rateAlong_mul _ hhd hq, hy, zero_mul, zero_add]
    set v' : EuclideanSpace ℝ (Fin 3) := v
    set w' : EuclideanSpace ℝ (Fin 3) := w
    have e1 : rateAlong (fun _ => v') h y = 1 := congrArg Prod.fst hv'
    have e2 : rateAlong (fun _ => v') s y = 0 := congrArg Prod.snd hv'
    have e3 : rateAlong (fun _ => w') h y = 0 := congrArg Prod.fst hw'
    have e4 : rateAlong (fun _ => w') s y = 1 := congrArg Prod.snd hw'
    refine surjective_of_rates hu hG (fun _ => v') (fun _ => w') ?_
    rw [hrate, hrate, B.rateAlong_gauge_height _ hy.ge, B.rateAlong_gauge_height _ hy.ge,
      e1, e2, e3, e4, hy]
    simp only [zero_mul, add_zero, mul_one, mul_zero, zero_add, zero_sub, neg_ne_zero]
    linarith
  obtain ⟨d, hd, hdV⟩ : ∃ d > 0, ∀ y, 0 ≤ h y → h y ≤ d → |s y| ≤ d → (φ y).re ≤ B.zone →
      y ∈ V := by
    have hK' : IsCompact (({y | 0 ≤ h y} ∩ {y | (φ y).re ≤ B.zone}) \ V) :=
      (hK.inter_right (isClosed_le hre continuous_const)).diff hV
    rcases (({y | 0 ≤ h y} ∩ {y | (φ y).re ≤ B.zone}) \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ _ hzy => by_contra fun hV' => he.le ⟨⟨hy, hzy⟩, hV'⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK'.exists_isMinOn hne
      (B.contMDiff_height.continuous.add B.contMDiff_sign.continuous.abs).continuousOn
    have hpos : 0 < h y₀ + |s y₀| := by
      by_contra hle
      have h0 : (0 : ℝ) ≤ h y₀ := hy₀.1.1
      have ha := abs_nonneg (s y₀)
      exact hy₀.2 (hsutV y₀ (by linarith) (abs_eq_zero.1 (by linarith)) hy₀.1.2)
    refine ⟨(h y₀ + |s y₀|) / 3, by linarith, fun y hy h1 h2 hzy => by_contra fun hV' => ?_⟩
    have : h y₀ + |s y₀| ≤ h y + |s y| := hmin ⟨⟨hy, hzy⟩, hV'⟩
    linarith
  set k := 1 / (2 * (1 - B.zone)) with hk
  have hk0 : 0 < k := div_pos one_pos (by linarith)
  set M := (C + 1) / η with hM
  have hM0 : 0 < M := by positivity
  set ε₀ := min (min (η * (1 - B.zone)) (η / (4 * (2 * M ^ 2 + 1))))
    (min (d / (k + 1)) (d / (k + 1) ^ 2))
  have hε0 : 0 < ε₀ :=
    lt_min (lt_min (mul_pos hη0 (by linarith)) (by positivity)) (lt_min (by positivity)
      (by positivity))
  refine ⟨ε₀, hε0, min (Real.sqrt (1 - B.zone ^ 2) / 10) (1 / (2 * M * 4)),
    lt_min (by have := Real.sqrt_pos.2 hz3; positivity) (by positivity),
    fun ε hε r hr x hx hxε hu hmid => ?_⟩
  rw [B.gauge_eq hx.le] at hxε
  have hrz : (10 * r) ^ 2 ≤ 1 - B.zone ^ 2 := by
    have h1 : r ≤ Real.sqrt (1 - B.zone ^ 2) / 10 := hr.2.trans (min_le_left _ _)
    rw [← Real.sq_sqrt hz3.le]
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith) 2
  rcases le_or_gt B.zone (φ x).re with hz | hz
  · have hηd : η ≤ B.depth := (min_le_left _ _).trans (min_le_left _ _)
    have hh : h x < η := by
      by_contra hbig
      obtain ⟨hcirc, hre', him'⟩ :=
        And.intro (B.re_sq_add_im_sq hx.le).self_of_nhds (B.abs_re_le hx.le)
      have hτ := hmid hz
      set g := 2 - 2 * (φ x).re
      have hg0 : 0 ≤ g := by simp only [g]; linarith [(abs_le.1 hre').2]
      have hgη : g * η ≤ ε := (mul_le_mul_of_nonneg_left (not_lt.1 hbig) hg0).trans hxε
      have hsM : |SlabAngle.edgeFactor r (φ x)| ≤ M := by
        refine le_of_mul_le_mul_right ?_ hη0
        have hhm : |h x * SlabAngle.edgeFactor r (φ x)| ≤ C := by
          rw [show h x * SlabAngle.edgeFactor r (φ x) = -s x by rw [level] at hu; linarith, abs_neg]
          exact (hC x hx.le).1
        rw [div_mul_cancel₀ _ hη0.ne']
        calc |SlabAngle.edgeFactor r (φ x)| * η ≤ |SlabAngle.edgeFactor r (φ x)| * h x :=
              mul_le_mul_of_nonneg_left (not_lt.1 hbig) (abs_nonneg _)
          _ = |h x * SlabAngle.edgeFactor r (φ x)| := by
              rw [abs_mul, abs_of_pos hx, mul_comm]
          _ ≤ C + 1 := by linarith
      have hrM : r * M ≤ 1 / 8 := by
        have := hr.2.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have hbar : 1 / 4 ≤ |SlabProfile.barrier (SlabAngle.slope r (φ x))| ∨
          4 ≤ |SlabAngle.slope r (φ x)| := by
        rcases le_or_gt 4 |SlabAngle.slope r (φ x)| with h4 | h4
        · exact Or.inr h4
        · refine Or.inl ?_
          set t := SlabAngle.slope r (φ x)
          have h1 : 1 ≤ |t| * |SlabProfile.barrier t| := by
            rw [← abs_mul]
            exact le_trans (by linarith [SlabProfile.mul_barrier_le hτ]) (neg_le_abs _)
          nlinarith [abs_nonneg (SlabProfile.barrier t)]
      rcases hbar with hb | hb
      · have e := SlabAngle.edgeFactor_eq_barrier (r := r) (w := φ x) (by linarith)
        rw [e, abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1] at hsM
        linarith
      · have him0 : (φ x).im ≠ 0 := fun e => by rw [SlabAngle.slope, e] at hb; norm_num at hb
        have hne : 0 < 1 - (φ x).re := by
          rcases lt_or_eq_of_le (abs_le.1 hre').2 with h1 | h1
          · linarith
          · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h1] at hcirc; linarith)) him0
        have e : 4 * (1 - (φ x).re) * SlabAngle.edgeFactor r (φ x) ^ 2 = 1 + (φ x).re := by
          rw [SlabAngle.edgeFactor_outer hcirc hr.1.ne' (Or.inr hb)]
          field_simp
          linear_combination 4 * hcirc
        have h2 : SlabAngle.edgeFactor r (φ x) ^ 2 ≤ M ^ 2 :=
          sq_le_sq' (abs_le.1 hsM).1 (abs_le.1 hsM).2
        have h3 : 4 * (1 - (φ x).re) * SlabAngle.edgeFactor r (φ x) ^ 2 * η ≤ 2 * ε * M ^ 2 := by
          calc 4 * (1 - (φ x).re) * SlabAngle.edgeFactor r (φ x) ^ 2 * η
              ≤ 4 * (1 - (φ x).re) * M ^ 2 * η := by gcongr
            _ = 2 * (g * η) * M ^ 2 := by simp only [g]; ring
            _ ≤ 2 * ε * M ^ 2 := by gcongr
        rw [e] at h3
        have h4 : ε * (4 * (2 * M ^ 2 + 1)) ≤ η :=
          (le_div_iff₀ (by positivity)).1 (hε.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
        nlinarith [hε.1, mul_pos hη0 (show (0 : ℝ) < (φ x).re by linarith)]
    refine B.surjective_near (C := C₁) hr.1 hx hh hηd hz (hmid hz) hu hδ ?_
      ((hC' (mem_image_of_mem _ (show x ∈ {y | 0 ≤ h y} from hx.le))).trans (le_max_left _ _))
      (hsign x hx.le (hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  · have hev := B.level_eventuallyEq_outer hr.1 hrz hx hz
    have hg : 2 * (1 - B.zone) ≤ 2 - 2 * (φ x).re := by linarith
    have hhk : h x ≤ ε * k := by
      rw [hk, ← div_eq_mul_one_div, le_div_iff₀ (by linarith)]
      exact ((mul_comm (h x) _).trans_le (mul_le_mul_of_nonneg_right hg hx.le)).trans hxε
    have hsk : |s x| ≤ ε * k * k := by
      have e : s x = -(h x * (-(φ x).im / (2 * (1 - (φ x).re)))) := by
        have := hev.self_of_nhds
        rw [hu] at this
        linarith
      have hmk : |-(φ x).im / (2 * (1 - (φ x).re))| ≤ k := by
        rw [hk, abs_div, abs_neg, abs_of_pos (show 0 < 2 * (1 - (φ x).re) by linarith)]
        exact div_le_div₀ zero_le_one (B.abs_re_le hx.le).2 (by linarith) (by linarith)
      rw [e, abs_neg, abs_mul, abs_of_pos hx]
      exact mul_le_mul hhk hmk (abs_nonneg _) (mul_nonneg hε.1.le hk0.le)
    have hd1 : ε * (k + 1) ≤ d := (le_div_iff₀ (by positivity)).1
      (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd2 : ε * (k + 1) ^ 2 ≤ d := (le_div_iff₀ (by positivity)).1
      (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmem := hdV x hx.le (by nlinarith [hε.1]) (hsk.trans (by nlinarith [hε.1])) hz.le
    have hev' : (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y)) =ᶠ[𝓝 x] pair :=
      hev.mono fun y hy => by simp only [pair, hy, hu₀]
    rw [hev'.mfderiv_eq]
    exact hmem.2

end Canon.Sutured.BetweenData
