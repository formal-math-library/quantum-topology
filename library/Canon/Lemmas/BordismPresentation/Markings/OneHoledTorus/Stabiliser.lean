/-
Homeomorphisms which fix the standard marking of the one-holed torus keep the class of its seam.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Seams

/-!
# The symmetries of the standard marking

A homeomorphism which fixes the boundary and the marking keeps both arcs, so on the triangle of
the seams the angle along the first circle grows from one end of the closed seam to the other as
before: the seam keeps its direction.

## Main results

* `BordismPresentation.OneHoledTorus.torusClass_seamLoop_of_isImage`
* `BordismPresentation.OneHoledTorus.torusClass_curveLoop_of_isImage`
-/

open scoped Manifold ContDiff Topology
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The first coordinate of the image of the triangle lifts to the line. -/
theorem exists_angle (h : Body ≃ₜ Body) :
    ∃ θ : C(ℝ × ℝ, ℝ), ∀ p, Circle.exp (θ p) = (toTorus (h (chart (fill p)))).1 := by
  let f : C(ℝ × ℝ, Circle) := ⟨fun p => (toTorus (h (chart (fill p)))).1,
    continuous_fst.comp (isEmbedding_toTorus.continuous.comp (h.continuous.comp
      (continuousOn_chart.comp_continuous continuous_fill fill_mem)))⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (0 : ℝ × ℝ) a ha
  exact ⟨θ, fun p => congrFun hθ p⟩

/-- The lift takes the same value along the edge which goes to the marked point. -/
theorem angle_top {h : Body ≃ₜ Body} {θ : C(ℝ × ℝ, ℝ)}
    (hθ : ∀ p, Circle.exp (θ p) = (toTorus (h (chart (fill p)))).1) (s : ℝ) :
    θ (s, 1) = θ (0, 1) := by
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s : ℝ => θ (s, 1))
    (G := fun _ : ℝ => θ (0, 1)) (by fun_prop) continuous_const fun s => by
      rw [hθ, hθ, fill_top, fill_top]
  have h0 := hm 0
  have hs := hm s
  linarith

variable {g : homeoGroup orientation (∅ : Set Body)}
  (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking)
include hg

/-- Along an arc the angle of the image grows as much as the angle. -/
theorem angle_edge {θ θ₀ : C(ℝ × ℝ, ℝ)}
    (hθ : ∀ p, Circle.exp (θ p) = (toTorus ((g : Body ≃ₜ Body) (chart (fill p)))).1)
    (hθ₀ : ∀ p, Circle.exp (θ₀ p) = (toTorus (chart (fill p))).1) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    θ (s, 1) - θ (s, 0) = θ₀ (s, 1) - θ₀ (s, 0) := by
  let e : Icc (0 : ℝ) 1 → Body := fun t => chart (fill (s, t))
  have hec : Continuous e :=
    continuousOn_chart.comp_continuous (continuous_fill.comp (by fun_prop)) fun _ => fill_mem _
  have hei : Injective e := fun t u h => Subtype.ext (injOn_arc hs t.2 u.2 h)
  have hρ : ∀ t, ∃ u, e u = (g : Body ≃ₜ Body) (e t) := fun t => by
    obtain ⟨u, hu, hue⟩ := (image_arc_of_isImage hg hs).subset
      (mem_image_of_mem _ (mem_image_of_mem (fun t => chart (fill (s, t))) t.2))
    exact ⟨⟨u, hu⟩, hue⟩
  choose ρ hρ using hρ
  have hρc : Continuous ρ := by
    refine (hec.isClosedEmbedding hei).isInducing.continuous_iff.2 ?_
    rw [show e ∘ ρ = _ from funext hρ]
    exact (g : Body ≃ₜ Body).continuous.comp hec
  have hend : ∀ t : Icc (0 : ℝ) 1, (g : Body ≃ₜ Body) (e t) = e t → ρ t = t := fun t h =>
    hei ((hρ t).trans h)
  have h0 : e ⟨0, left_mem_Icc.2 zero_le_one⟩ = basePoint := by
    rcases hs with rfl | rfl
    exacts [(congrArg chart fill_ends.1).trans chart_ends.1,
      (congrArg chart fill_ends.2).trans chart_ends.2]
  have h1 : e ⟨1, right_mem_Icc.2 zero_le_one⟩ = chart outerPoint := congrArg chart (fill_top s)
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t : Icc (0 : ℝ) 1 => θ (s, t))
    (G := fun t => θ₀ (s, ρ t)) (by fun_prop) (by fun_prop) fun t => by
      rw [hθ, hθ₀]
      exact congrArg (fun x => (toTorus x).1) (hρ t).symm
  have a := hm ⟨0, left_mem_Icc.2 zero_le_one⟩
  have b := hm ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [hend _ (by rw [h0]; exact apply_basePoint hg)] at a
  rw [hend _ (by rw [h1]; exact apply_outer)] at b
  simp only at a b
  linarith

/-- The seam keeps its class. -/
theorem torusClass_seamLoop_of_isImage :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp
      ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) = ![1, 0] := by
  set δ : C(Circle, Circle × Circle) := inclusion.comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp
    ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) with hδ
  have hseam : ∀ z : Circle, ((δ z).2 : ℂ) = Complex.I := fun z => by
    have h : (g : Body ≃ₜ Body) (seamLoop z) ∈ seam :=
      (image_seam_of_isImage hg).subset (mem_image_of_mem _ (range_seamLoop ▸ mem_range_self z))
    exact h
  have hsnd : ContinuousMap.snd.comp δ = ContinuousMap.const Circle (Circle.exp (Real.pi / 2)) :=
    ContinuousMap.ext fun z => Subtype.ext ((hseam z).trans coe_exp_pi_div_two.symm)
  obtain ⟨θ, hθ⟩ := exists_angle (g : Body ≃ₜ Body)
  obtain ⟨θ₀, hθ₀⟩ := exists_angle (Homeomorph.refl Body)
  simp only [Homeomorph.refl_apply, id_eq] at hθ₀
  obtain ⟨L, hL⟩ := Circle.exists_lift (ContinuousMap.fst.comp δ)
  have hpt : ∀ s, chart (fill (s, 0)) = seamLoop (Circle.exp (θ₀ (s, 0))) := fun s => by
    refine injective_toTorus ?_
    rw [toTorus_seamLoop, hθ₀]
    exact Prod.ext rfl (Subtype.ext ((chart_seam (fill_bottom_mem s)).trans
      coe_exp_pi_div_two.symm))
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s : ℝ => θ (s, 0))
    (G := fun s => L (θ₀ (s, 0))) (by fun_prop) (by fun_prop) fun s => by
      rw [hL, hθ, hpt]
      rfl
  -- the closed seam goes round
  have hends : Circle.exp (θ₀ (1, 0)) = Circle.exp (θ₀ (0, 0)) := by
    rw [hθ₀, hθ₀, fill_ends.1, fill_ends.2, chart_ends.1, chart_ends.2]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hends
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    have hhalf : θ₀ (1 / 2, 0) ≠ θ₀ (0, 0) := by
      intro e
      have h := congrArg Circle.exp e
      rw [hθ₀, hθ₀, fill_ends.1, chart_ends.1] at h
      have h' : (chart (fill (1 / 2, 0)) : ℂ × ℂ).1 = -1 :=
        congrArg (fun u : Circle => (u : ℂ)) h
      rw [chart_fst_eq_iff (fill_mem _)] at h'
      norm_num [fill, weight, clamp] at h'
    set v := (θ₀ (0, 0) + θ₀ (1 / 2, 0)) / 2 with hv
    have hcont : Continuous fun s : ℝ => θ₀ (s, 0) := by fun_prop
    have hmid : v ∈ uIcc (θ₀ (0, 0)) (θ₀ (1 / 2, 0)) := by
      rw [mem_uIcc]
      rcases le_total (θ₀ (0, 0)) (θ₀ (1 / 2, 0)) with h | h
      exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
    obtain ⟨a, ha, hav⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2)
      hcont.continuousOn hmid
    obtain ⟨b, hb, hbv⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 1 / 2)
      hcont.continuousOn (show v ∈ uIcc (θ₀ (1, 0)) (θ₀ (1 / 2, 0)) by rw [hk]; exact hmid)
    rw [uIcc_of_le (by norm_num)] at ha
    rw [uIcc_of_ge (by norm_num)] at hb
    simp only at hav hbv
    have hin : ∀ x ∈ Icc (0 : ℝ) 1, θ₀ (x, 0) = v → x ≠ 1 / 2 ∧
        weight (fill (x, 0)) ≠ 2 * |(fill (x, 0)).re| := by
      intro x hx hxv
      have ne : ∀ y, θ₀ (y, 0) = θ₀ (0, 0) → x ≠ y := fun y hy e => by
        subst e
        exact hhalf (by linarith)
      refine ⟨fun e => hhalf (by subst e; linarith), fun e => ?_⟩
      have h0 : 0 < x := lt_of_le_of_ne hx.1 (ne 0 rfl).symm
      have h1 : x < 1 := lt_of_le_of_ne hx.2 (ne 1 hk)
      simp only [fill, weight, clamp_of_mem hx,
        clamp_of_mem (left_mem_Icc.2 (zero_le_one' ℝ))] at e
      norm_num at e
      nlinarith [sq_abs (2 * x - 1), abs_lt.2 (show -1 < 2 * x - 1 ∧ 2 * x - 1 < 1 by
        constructor <;> linarith)]
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hb.1, hb.2⟩
    have e : fill (a, 0) = fill (b, 0) := by
      rw [← back_chart (fill_mem _) (hin a ha' hav).2, hpt, hav, ← hbv, ← hpt,
        back_chart (fill_mem _) (hin b hb' hbv).2]
    have e' := congrArg Complex.re e
    simp only [fill, clamp_of_mem ha', clamp_of_mem hb',
      clamp_of_mem (left_mem_Icc.2 (zero_le_one' ℝ))] at e'
    exact (hin a ha' hav).1 (le_antisymm ha.2 (by linarith [hb.1]))
  have hd : (θ (1, 0) - θ (0, 0)) = θ₀ (1, 0) - θ₀ (0, 0) := by
    have e0 := angle_edge hg hθ hθ₀ (Or.inl rfl)
    have e1 := angle_edge hg hθ hθ₀ (Or.inr rfl)
    have t := angle_top hθ 1
    have t₀ := angle_top (h := Homeomorph.refl Body) hθ₀ 1
    linarith
  have hdeg : Circle.degree (ContinuousMap.fst.comp δ) = 1 := by
    have h0 := hm 0
    have h1 := hm 1
    rw [hk, Circle.lift_add_int_mul L.continuous hL] at h1
    have e : (k : ℝ) * Circle.degree (ContinuousMap.fst.comp δ) * (2 * Real.pi) =
        k * 1 * (2 * Real.pi) := by linarith
    have := mul_left_cancel₀ (Int.cast_ne_zero.2 hk0)
      (mul_right_cancel₀ Real.two_pi_pos.ne' e)
    exact_mod_cast this
  show Torus.loopClass δ = _
  unfold Torus.loopClass
  rw [hdeg, hsnd, Circle.degree_const]

/-- The curve keeps a class along itself. -/
theorem torusClass_curveLoop_of_isImage :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp
      ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) 0 = 0 := by
  have h : ContinuousMap.fst.comp (inclusion.comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp
      ⟨curveLoop, isEmbedding_curveLoop.continuous⟩)) = ContinuousMap.const Circle negOne :=
    ContinuousMap.ext fun w => Subtype.ext
      ((image_curve_of_isImage hg).subset
        (mem_image_of_mem _ (range_curveLoop ▸ mem_range_self w)))
  show Circle.degree _ = 0
  rw [h, Circle.degree_const]

end BordismPresentation.OneHoledTorus
