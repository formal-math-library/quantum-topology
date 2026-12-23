/-
The turns of a seam of the pair of pants under isotopies and under twists of the boundary circles.
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.SeamTurn
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The turns of a seam under isotopies and twists

The number of turns of an arc between the two holes of the pair of pants is kept by isotopies
relative to the boundary.  A full turn of the collar of a hole changes it by one, and a full turn of
the collar of the outer circle does not change it.

## Main results

* `AdditionalLemmas.Lego.isSeamTurn_image_of_isotopicThrough`: isotopies.
* `AdditionalLemmas.Lego.isSeamTurn_image_holeTurn`, `AdditionalLemmas.Lego.isSeamTurn_image_outerTurn`:
  twists.
-/

open scoped Manifold
open Metric Set Complex Surface Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph

noncomputable section

namespace AdditionalLemmas.Lego

variable {A : Set Pants} {n : ℤ} {g : Pants ≃ₜ Pants}

/-- The number of turns of the image of an arc under a homeomorphism which fixes the lowest points
of the holes: it is read off from a continuous logarithm of the change of the angle. -/
theorem isSeamTurn_image (h : IsSeamTurn A n) (hl : g (lift leftPoint) = lift leftPoint)
    (hr : g (lift rightPoint) = lift rightPoint) {F : Pants → ℂ} (hF : ContinuousOn F A)
    (he : ∀ x ∈ A, ((g x : ℂ) + 1) * (x - 1) = exp (F x) * ((x + 1) * (g x - 1))) {m : ℤ}
    (hm : (F (lift rightPoint) - F (lift leftPoint)).im = 2 * Real.pi * m) :
    IsSeamTurn (g '' A) (n + m) := by
  obtain ⟨hlA, hrA, θ, hθ, hθe, hn⟩ := h
  have hs : ∀ {x}, g x = x → g.symm x = x := fun h => g.symm_apply_eq.2 h.symm
  refine ⟨⟨_, hlA, hl⟩, ⟨_, hrA, hr⟩, fun y => θ (g.symm y) + F (g.symm y), ?_, ?_, ?_⟩
  · refine (hθ.add hF).comp g.symm.continuous.continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [g.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    beta_reduce
    rw [g.symm_apply_apply, exp_add]
    refine mul_right_cancel₀ (ne_centre x).2 ?_
    rw [he x hx, hθe x hx]
    ring
  · beta_reduce
    rw [hs hl, hs hr]
    push_cast
    rw [mul_add, ← hn, ← hm, ← add_im]
    congr 1
    ring

/-- The lowest points of the circles are fixed. -/
theorem apply_lift_vertex (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) {v : ℂ}
    (hv : v ∈ vertices 2 pantsHoles) : g (lift v) = lift v :=
  hg _ (by rw [boundary_eq, mem_preimage, val_lift (vertices_subset hv).1]
           exact vertices_subset hv)

/-- **Isotopies relative to the boundary keep the number of turns.** -/
theorem isSeamTurn_image_of_isotopicThrough (h : IsSeamTurn A n)
    (hg : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) 1 g) :
    IsSeamTurn (g '' A) n := by
  obtain ⟨P, hP0, hP1, hP⟩ := Homeomorph.isotopicThrough_iff.1 hg
  have hfix : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := by
    obtain ⟨j, hj, hjP⟩ := hP 1
    have : j = g := Homeomorph.ext fun x => (hjP x).trans (hP1 x)
    exact this ▸ hj
  let H : C(unitInterval × Pants, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨((P p : ℂ) + 1) * (p.2 - 1) / ((p.2 + 1) * (P p - 1)),
      div_ne_zero (mul_ne_zero (ne_centre _).1 (ne_centre _).2)
        (mul_ne_zero (ne_centre _).1 (ne_centre _).2)⟩,
      Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun _ =>
        mul_ne_zero (ne_centre _).1 (ne_centre _).2) _⟩
  have H0 : ∀ x, H (0, x) = ⟨exp ((0 : C(Pants, ℂ)) x), exp_ne_zero _⟩ := fun x => by
    refine Subtype.ext ?_
    simp only [H, ContinuousMap.coe_mk, hP0, ContinuousMap.zero_apply, exp_zero,
      Homeomorph.one_apply]
    exact div_self (mul_ne_zero (ne_centre _).1 (ne_centre _).2)
  let L := isCoveringMap_exp.liftHomotopy H 0 H0
  have hL : ∀ p, exp (L p) = H p := fun p =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H 0 H0) p)
  have hend : ∀ x ∈ (𝓡∂ 2).boundary Pants, L (1, x) = 0 := by
    intro x hx
    refine (isCoveringMap_exp.const_of_comp (g := fun t => L (t, x)) (by fun_prop)
      (fun t t' => Subtype.ext ?_) 1 0).trans (isCoveringMap_exp.liftHomotopy_zero H 0 H0 _)
    have key : ∀ s, P (s, x) = x := fun s => by
      obtain ⟨j, hj, hjP⟩ := hP s
      rw [← hjP]
      exact hj _ hx
    change exp (L (t, x)) = exp (L (t', x))
    rw [hL, hL]
    simp [H, key]
  have hb : ∀ {v : ℂ}, v ∈ vertices 2 pantsHoles → lift v ∈ (𝓡∂ 2).boundary Pants := fun hv => by
    rw [boundary_eq, mem_preimage, val_lift (vertices_subset hv).1]
    exact vertices_subset hv
  simpa using isSeamTurn_image (m := 0) (F := fun x => L (1, x)) h
    (apply_lift_vertex hfix (by simp [vertices_eq]))
    (apply_lift_vertex hfix (by simp [vertices_eq]))
    (by fun_prop) (fun x _ => by
      rw [hL]
      simp only [H, ContinuousMap.coe_mk, hP1]
      rw [div_mul_cancel₀ _ (mul_ne_zero (ne_centre _).1 (ne_centre _).2)])
    (by rw [hend _ (hb (by simp [vertices_eq])), hend _ (hb (by simp [vertices_eq]))]; simp)

/-- The quotient of two numbers with positive real part is not on the negative real axis. -/
theorem div_mem_slitPlane {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : z / w ∈ slitPlane := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  rw [mem_slitPlane_iff_not_le_zero, Complex.le_def]
  rintro ⟨h1, h2⟩
  have h := congrArg re (div_mul_cancel₀ z hw0)
  rw [mul_re, h2] at h
  simp only [zero_re, zero_im, zero_mul, sub_zero] at h h1
  nlinarith

/-- **The twist of a hole adds one turn.**  The collar of a hole is turned clockwise. -/
theorem isSeamTurn_image_holeTurn (h : IsSeamTurn A n) {a : ℂ} (ha : a = -1 ∨ a = 1)
    (hg : ∀ x : Pants, (g x : ℂ) = turn a (-(2 * Real.pi)) (1 / 2) (3 / 5) x) :
    IsSeamTurn (g '' A) (n + 1) := by
  have hp := continuous_profile (1 / 2) (3 / 5)
  have hfix : ∀ {x : Pants}, ‖(x : ℂ) - a‖ ≤ 1 / 2 ∨ 3 / 5 ≤ ‖(x : ℂ) - a‖ → g x = x := by
    rintro x (hx | hx) <;> refine Subtype.ext ((hg x).trans ?_)
    · rw [turn_of_le (by norm_num) hx]
      simp [exp_neg, exp_two_pi_mul_I]
    · exact turn_of_ge (by norm_num) hx
  have hexp : ∀ x : Pants, (g x : ℂ) - a =
      (x - a) * exp ((-(2 * Real.pi) * profile (1 / 2) (3 / 5) ‖(x : ℂ) - a‖ : ℝ) * I) :=
    fun x => by
    rw [hg, turn]
    ring
  have hne : ∀ x : Pants, (x : ℂ) + a ≠ 0 := fun x => by
    rcases ha with rfl | rfl
    · simpa [sub_eq_add_neg] using (ne_centre x).2
    · exact (ne_centre x).1
  have hslit : ∀ x : Pants, ((g x : ℂ) + a) / (x + a) ∈ slitPlane := fun x => by
    rcases le_or_gt (3 / 5) ‖(x : ℂ) - a‖ with hx | hx
    · rw [hfix (.inr hx), div_self (hne x)]
      exact one_mem_slitPlane
    · have hx' : ‖(g x : ℂ) - a‖ < 3 / 5 := by rwa [hg, norm_turn_sub]
      have h1 := (abs_le.1 (abs_re_le_norm ((x : ℂ) - a)))
      have h2 := (abs_le.1 (abs_re_le_norm ((g x : ℂ) - a)))
      rcases ha with rfl | rfl
      · rw [← neg_div_neg_eq]
        simp only [sub_re, neg_re, one_re] at h1 h2
        refine div_mem_slitPlane ?_ ?_ <;> simp <;> linarith
      · simp only [sub_re, one_re] at h1 h2
        refine div_mem_slitPlane ?_ ?_ <;> simp <;> linarith
  have hlog : Continuous fun x : Pants => log (((g x : ℂ) + a) / (x + a)) :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.clog
      (ContinuousAt.div (by fun_prop) (by fun_prop) (hne x)) (hslit x)
  have hθ : Continuous fun x : Pants =>
      ((-(2 * Real.pi) * profile (1 / 2) (3 / 5) ‖(x : ℂ) - a‖ : ℝ) : ℂ) * I := by fun_prop
  have hl : (lift leftPoint : ℂ) = leftPoint := val_lift (vertex_mem (by simp))
  have hr : (lift rightPoint : ℂ) = rightPoint := val_lift (vertex_mem (by simp))
  have hnear : ‖-(I / 2)‖ = 1 / 2 := by simp
  have hfar : (3 / 5 : ℝ) ≤ ‖2 - I / 2‖ := le_trans (by simp; norm_num) (abs_re_le_norm _)
  rcases ha with rfl | rfl
  · have e1 : (lift leftPoint : ℂ) - -1 = -(I / 2) := by rw [hl, leftPoint]; ring
    have e2 : (lift rightPoint : ℂ) - -1 = 2 - I / 2 := by rw [hr, rightPoint]; ring
    have g1 : g (lift leftPoint) = lift leftPoint := hfix (.inl (e1 ▸ hnear.le))
    have g2 : g (lift rightPoint) = lift rightPoint := hfix (.inr (e2 ▸ hfar))
    refine isSeamTurn_image h g1 g2 (hθ.sub hlog).continuousOn (fun x _ => ?_) (m := 1) ?_
    · have h1 := (ne_centre (g x)).2
      rw [Pi.sub_apply, exp_sub, exp_log (slitPlane_ne_zero (hslit x)),
        show (g x : ℂ) + 1 = (x - -1) * _ by rw [← hexp]; ring]
      simp only [sub_neg_eq_add, ← sub_eq_add_neg]
      field_simp
    · rw [Pi.sub_apply, Pi.sub_apply, g1, g2, div_self (hne _), div_self (hne _), e1, e2, hnear,
        profile_eq_one (by norm_num) le_rfl, profile_eq_zero (by norm_num) hfar]
      simp
  · have e1 : (lift leftPoint : ℂ) - 1 = -(2 - I / 2) - I := by rw [hl, leftPoint]; ring
    have e2 : (lift rightPoint : ℂ) - 1 = -(I / 2) := by rw [hr, rightPoint]; ring
    have hfar' : (3 / 5 : ℝ) ≤ ‖-(2 - I / 2) - I‖ :=
      le_trans (by simp; norm_num) (abs_re_le_norm _)
    have g1 : g (lift leftPoint) = lift leftPoint := hfix (.inr (e1 ▸ hfar'))
    have g2 : g (lift rightPoint) = lift rightPoint := hfix (.inl (e2 ▸ hnear.le))
    refine isSeamTurn_image h g1 g2 (hlog.sub hθ).continuousOn (fun x _ => ?_) (m := 1) ?_
    · have h1 := (ne_centre x).1
      have h2 := (ne_centre x).2
      rw [Pi.sub_apply, exp_sub, exp_log (slitPlane_ne_zero (hslit x)), hexp]
      field_simp
    · rw [Pi.sub_apply, Pi.sub_apply, g1, g2, div_self (hne _), div_self (hne _), e1, e2, hnear,
        profile_eq_one (by norm_num) le_rfl, profile_eq_zero (by norm_num) hfar']
      simp

/-- **The twist of the outer circle adds no turn.** -/
theorem isSeamTurn_image_outerTurn (h : IsSeamTurn A n)
    (hg : ∀ x : Pants, (g x : ℂ) = turn 0 (-(2 * Real.pi)) (8 / 5) 2 x) :
    IsSeamTurn (g '' A) n := by
  have hfix : ∀ {x : Pants}, ‖(x : ℂ)‖ ≤ 8 / 5 → g x = x := fun {x} hx => by
    refine Subtype.ext ((hg x).trans ?_)
    rw [turn_of_le (by norm_num) (by rwa [sub_zero])]
    simp [exp_neg, exp_two_pi_mul_I]
  have hre : ∀ {x : Pants}, 8 / 5 < ‖(x : ℂ)‖ → 0 < (((x : ℂ) + 1) / (x - 1)).re := fun {x} hx => by
    have h1 := normSq_pos.2 (ne_centre x).2
    have h2 : 1 < normSq (x : ℂ) := by
      rw [normSq_eq_norm_sq]
      nlinarith
    rw [normSq_apply] at h2
    rw [div_re, ← add_div]
    refine div_pos ?_ h1
    simp
    nlinarith
  have hslit : ∀ x : Pants, ((g x : ℂ) + 1) / (g x - 1) / ((x + 1) / (x - 1)) ∈ slitPlane :=
    fun x => by
    rcases le_or_gt ‖(x : ℂ)‖ (8 / 5) with hx | hx
    · rw [hfix hx, div_self (div_ne_zero (ne_centre x).1 (ne_centre x).2)]
      exact one_mem_slitPlane
    · refine div_mem_slitPlane (hre ?_) (hre hx)
      have := norm_turn_sub 0 (-(2 * Real.pi)) (8 / 5) 2 x
      rw [sub_zero, sub_zero, ← hg] at this
      rwa [this]
  have hend : ∀ {v : ℂ}, ‖v‖ ≤ 8 / 5 → v ∈ pants.carrier → g (lift v) = lift v := fun hv hc =>
    hfix (by rwa [val_lift hc])
  have hl := hend (v := leftPoint)
    ((norm_le_abs_re_add_abs_im _).trans (by simp [leftPoint, abs_of_pos]; norm_num))
    (vertex_mem (by simp))
  have hr := hend (v := rightPoint)
    ((norm_le_abs_re_add_abs_im _).trans (by simp [rightPoint, abs_of_pos]; norm_num))
    (vertex_mem (by simp))
  have h0 : ∀ x : Pants, ((x : ℂ) + 1) / (x - 1) ≠ 0 := fun x =>
    div_ne_zero (ne_centre x).1 (ne_centre x).2
  rw [← add_zero n]
  refine isSeamTurn_image h hl hr (F := fun x => log (((g x : ℂ) + 1) / (g x - 1) /
    ((x + 1) / (x - 1)))) (Continuous.continuousOn (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.clog (ContinuousAt.div (ContinuousAt.div (by fun_prop) (by fun_prop)
        (ne_centre _).2) (ContinuousAt.div (by fun_prop) (by fun_prop) (ne_centre _).2) (h0 x))
          (hslit x))) (fun x _ => ?_) ?_
  · have h1 := ne_centre x
    have h2 := ne_centre (g x)
    have h3 := h1.1
    have h4 := h1.2
    have h5 := h2.1
    have h6 := h2.2
    rw [exp_log (slitPlane_ne_zero (hslit x))]
    field_simp
  · rw [hl, hr, div_self (h0 _), div_self (h0 _)]
    simp

end AdditionalLemmas.Lego
