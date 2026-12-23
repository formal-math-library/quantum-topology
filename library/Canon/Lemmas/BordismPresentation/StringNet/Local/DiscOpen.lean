/-
An embedded disc maps open parts of the open square to open sets.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Topology.Order.IntermediateValue

/-!
# Embedded discs are open on the open square

A positively homogeneous map of the plane which keeps the counterclockwise order meets every ray,
so it covers a neighbourhood of the origin.  Hence an embedded disc maps every open part of the
open square onto an open set of the surface.

## Main results

* `BordismPresentation.StringNets.exists_sameRay_image`: every direction is in the image.
* `BordismPresentation.StringNets.isOpen_image_disc`: the images of open sets are open.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A map keeping the counterclockwise order keeps the directions of two vectors apart. -/
theorem not_sameRay_of_ccwVec {F : ℂ → ℂ} (hF : ∀ u v w, CcwVec u v w → CcwVec (F u) (F v) (F w))
    {u v : ℂ} (h : ¬ SameRay ℝ u v) : ¬ SameRay ℝ (F u) (F v) := by
  have hu : u ≠ 0 := fun e => h (by rw [e]; exact SameRay.zero_left v)
  have hv : v ≠ 0 := fun e => h (by rw [e]; exact SameRay.zero_right u)
  -- a third direction, a quarter turn from `u`
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, ¬ SameRay ℝ u w ∧ ¬ SameRay ℝ v w := by
    have hq : ∀ {x : ℂ} {σ : ℝ}, x ≠ 0 → σ ≠ 0 → ¬ SameRay ℝ x (σ • (Complex.I * x)) := by
      intro x σ hx hσ hs
      obtain ⟨t, -, ht⟩ := hs.exists_nonneg_left hx
      have e : (t : ℂ) = (σ : ℂ) * Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, ← mul_assoc] at ht
        exact mul_right_cancel₀ hx ht
      exact hσ (by simpa using (congrArg Complex.im e).symm)
    by_cases hv' : SameRay ℝ v ((1 : ℝ) • (Complex.I * u))
    · refine ⟨(-1 : ℝ) • (Complex.I * u), hq hu (by norm_num), fun h2 => ?_⟩
      have h3 := hv'.symm.trans h2 (fun e => absurd e hv)
      obtain ⟨t, ht, e⟩ := h3.exists_nonneg_left (by simpa using hu)
      rw [one_smul] at e
      have := smul_left_injective ℝ (by simpa using hu : Complex.I * u ≠ 0) e
      linarith
    · exact ⟨_, hq hu one_ne_zero, hv'⟩
  rcases CcwVec.total h hw' hw with hc | hc
  · exact (hF _ _ _ hc).ne
  · exact fun e => (hF _ _ _ hc).rotate.rotate.ne e.symm

/-- **Every direction is met**: a continuous map keeping the counterclockwise order sends some
unit vector into each direction. -/
theorem exists_sameRay_image {F : ℂ → ℂ} (hFc : Continuous F)
    (hF : ∀ u v w, CcwVec u v w → CcwVec (F u) (F v) (F w)) {c : ℂ} (hc : c ≠ 0) :
    ∃ x : ℝ, SameRay ℝ (F (Circle.exp x)) c := by
  by_contra hne
  push Not at hne
  let g : ℝ → ℝ := fun x => (-(F (Circle.exp x) / c)).arg
  have hne0 : ∀ x, F (Circle.exp x) ≠ 0 := fun x e => hne x (by rw [e]; exact SameRay.zero_left c)
  have hslit : ∀ x, -(F (Circle.exp x) / c) ∈ Complex.slitPlane := by
    intro x
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Complex.neg_re, Complex.neg_im] at h1 h2
    refine hne x ?_
    have e : F (Circle.exp x) = (F (Circle.exp x) / c).re • c := by
      rw [Complex.real_smul, show ((F (Circle.exp x) / c).re : ℂ) = F (Circle.exp x) / c from
        Complex.ext rfl (by simpa using (neg_eq_zero.1 h2).symm), div_mul_cancel₀ _ hc]
    rw [e]
    exact SameRay.sameRay_nonneg_smul_left _ (by linarith)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (hslit x)).comp (f := fun x => -(F (Circle.exp x) / c))
      (by fun_prop : Continuous fun x => -(F (Circle.exp x) / c)).continuousAt
  -- equal values come from equal points of the circle
  have hinj : ∀ x y, g x = g y → Circle.exp x = Circle.exp y := by
    intro x y e
    by_contra hxy
    have hr : ¬ SameRay ℝ (Circle.exp x : ℂ) (Circle.exp y : ℂ) := fun hs => hxy (Circle.ext
      ((sameRay_iff_of_norm_eq (by simp)).1 hs))
    refine not_sameRay_of_ccwVec hF hr ?_
    have := Complex.norm_mul_exp_arg_mul_I (-(F (Circle.exp x) / c))
    have hy := Complex.norm_mul_exp_arg_mul_I (-(F (Circle.exp y) / c))
    simp only [g] at e
    rw [e] at this
    set P := -(Complex.exp ((-(F (Circle.exp y) / c)).arg * Complex.I)) * c with hP
    have eX : F (Circle.exp x) = ‖-(F (Circle.exp x) / c)‖ • P := by
      rw [hP, Complex.real_smul, neg_mul, mul_neg, ← mul_assoc, this]; field_simp
    have eY : F (Circle.exp y) = ‖-(F (Circle.exp y) / c)‖ • P := by
      rw [hP, Complex.real_smul, neg_mul, mul_neg, ← mul_assoc, hy]; field_simp
    have sX : SameRay ℝ (F (Circle.exp x)) P :=
      (congrArg (fun z => SameRay ℝ z P) eX).mpr
        (SameRay.sameRay_nonneg_smul_left _ (norm_nonneg _))
    have sY : SameRay ℝ P (F (Circle.exp y)) :=
      (congrArg (SameRay ℝ P) eY).mpr (SameRay.sameRay_nonneg_smul_right _ (norm_nonneg _))
    exact sX.trans sY fun h => absurd h
      (mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) hc)
  -- a middle value is taken twice on the circle
  have hper : g (2 * Real.pi) = g 0 := by simp [g]
  have h0π : g 0 ≠ g Real.pi := fun e => by
    have := congrArg ((↑) : Circle → ℂ) (hinj _ _ e)
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this
  set M := (g 0 + g Real.pi) / 2 with hM
  have hM1 : M ∈ uIcc (g 0) (g Real.pi) := by
    rw [mem_uIcc]; rcases le_total (g 0) (g Real.pi) with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, hga⟩ := intermediate_value_uIcc hgc.continuousOn hM1
  obtain ⟨b, hb, hgb⟩ := intermediate_value_uIcc (a := Real.pi) (b := 2 * Real.pi) hgc.continuousOn
    (show M ∈ uIcc (g Real.pi) (g (2 * Real.pi)) by rw [hper, uIcc_comm]; exact hM1)
  rw [uIcc_of_le Real.pi_pos.le] at ha
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hb
  have hab := hinj a b (hga.trans hgb.symm)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hab
  have hpi := Real.pi_pos
  have hk0 : (k : ℝ) ≤ 0 := by nlinarith [ha.2, hb.1]
  have hk1 : (-1 : ℝ) ≤ k := by nlinarith [ha.1, hb.2]
  rcases (show k = 0 ∨ k = -1 by
    have : k ≤ 0 := by exact_mod_cast hk0
    have : -1 ≤ k := by exact_mod_cast hk1
    omega) with rfl | rfl <;> push_cast at hk
  · have : a = Real.pi := by linarith [ha.2, hb.1]
    subst this
    exact h0π (by linarith)
  · have : a = 0 := by linarith [ha.1, hb.2]
    subst this
    exact h0π (by linarith)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- **An embedded disc is open on the open square.** -/
theorem isOpen_image_disc (hd : IsEmbeddedDisc σ U h) {V : Set ℂ} (hV : IsOpen V)
    (hVs : V ⊆ openUnitSquare) : IsOpen (h '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨e, he, hme⟩ := σ.exists_chart (h m)
  obtain ⟨ε, F, hε, hball, hom, hF, hFc, hccw⟩ := exists_discRayMap hd (hVs hm) he hme
  obtain ⟨r, hr, hrV, hrε⟩ : ∃ r, 0 < r ∧ Metric.ball m r ⊆ V ∧ r ≤ ε := by
    obtain ⟨r, hr, h'⟩ := Metric.isOpen_iff.1 hV m hm
    exact ⟨min r ε, lt_min hr hε, (Metric.ball_subset_ball (min_le_left _ _)).trans h',
      min_le_right _ _⟩
  have hF0 : ∀ x : ℝ, F (Circle.exp x) ≠ 0 := fun x => by
    intro e0
    refine not_sameRay_of_ccwVec hccw (u := (Circle.exp x : ℂ))
      (v := -(Circle.exp x : ℂ)) (fun hs => ?_) (by rw [e0]; exact SameRay.zero_left _)
    have := (sameRay_iff_of_norm_eq (by simp)).1 hs
    exact Circle.coe_ne_zero (Circle.exp x) (by linear_combination (1 / 2 : ℂ) * this)
  obtain ⟨x₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
    (f := fun x => ‖F (Circle.exp x)‖)
    (by fun_prop : Continuous fun x => ‖F (Circle.exp x)‖).continuousOn
  set μ := ‖F (Circle.exp x₀)‖ with hμdef
  have hμ : 0 < μ := norm_pos_iff.2 (hF0 x₀)
  have hsub : Metric.ball (e (h m)) (μ * r) ∩ e.target ⊆ e '' (e.source ∩ h '' V) := by
    rintro y ⟨hy, -⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    by_cases h0 : y - e (h m) = 0
    · exact ⟨h m, ⟨hme, mem_image_of_mem h hm⟩, (sub_eq_zero.1 h0).symm⟩
    obtain ⟨x, hx⟩ := exists_sameRay_image hFc hccw h0
    obtain ⟨t, ht, htx⟩ := hx.exists_nonneg_left (hF0 x)
    have ht' : 0 < t := ht.lt_of_ne fun e0 => h0 (by rw [← htx, ← e0, zero_smul])
    have htr : t < r := by
      obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ Icc 0 (2 * Real.pi), Circle.exp x' = Circle.exp x :=
        ⟨toIcoMod Real.two_pi_pos 0 x, Ico_subset_Icc_self (by
          simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x),
          Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 x, by
            rw [toIcoMod]; simp only [zsmul_eq_mul]; push_cast; ring⟩⟩
      have h1 : μ ≤ ‖F (Circle.exp x)‖ := hxx' ▸ hmin hx'
      rw [← htx, norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at hy
      nlinarith
    have hn : ‖t • (Circle.exp x : ℂ)‖ < r := by
      simpa [norm_smul, abs_of_pos ht'] using htr
    refine ⟨h (m + t • (Circle.exp x : ℂ)), ⟨(hball _ ?_).2, mem_image_of_mem h (hrV ?_)⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn.trans_le hrε
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn
    · rw [hF _ (hn.trans_le hrε), hom _ _ ht', htx, add_sub_cancel]
  refine mem_of_superset ?_ (inter_subset_right : e.source ∩ h '' V ⊆ h '' V)
  have hn : Metric.ball (e (h m)) (μ * r) ∩ e.target ∈ 𝓝 (e (h m)) :=
    inter_mem (Metric.ball_mem_nhds _ (mul_pos hμ hr)) (e.open_target.mem_nhds (e.map_source hme))
  filter_upwards [e.continuousAt hme hn, e.open_source.mem_nhds hme] with y hy hys
  obtain ⟨y', hy', e'⟩ := hsub hy
  exact e.injOn hy'.1 hys e' ▸ hy'

end BordismPresentation.StringNets
