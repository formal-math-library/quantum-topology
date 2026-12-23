/-
A finger of a plane curve with one transversal double point, in the coordinates of the model.
-/
import Canon.Lemmas.Diagram.KinkModel
import Canon.Lemmas.Diagram.KinkPattern
import Canon.Lemmas.Diagram.FrameChart
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet

/-!
# The data of a kink from a finger with one double point

A smooth plane curve whose coordinate `⟪v, ·⟫` decreases up to a parameter, the tip, and
increases afterwards, and which has exactly one double point, a transversal one, becomes the
data of a kink in the sense of `Diagram.IsKinkData` in suitable affine coordinates of the plane:
the first coordinate is `⟪v, ·⟫` scaled so that the tip is at `-4` and the double point at `6`,
the second coordinate is `planeDet v ·` at any scale at which the part of the curve up to `3.3`
loop lengths is flat.

## Main results

* `Diagram.hasDerivAt_inner_comp`, `Diagram.hasDerivAt_planeDet_comp`: the derivatives of the two
  coordinates of a curve.
* `Diagram.inner_mul_planeDet_sub`: the determinant of two vectors in the two coordinates.
* `Diagram.exists_isKinkData_of_finger`: the data of a kink from a finger with one transversal
  double point.
-/

open scoped Topology ContDiff
open Set Filter

noncomputable section

namespace Diagram

/-- The derivative of the coordinate `⟪v, ·⟫` of a plane curve. -/
theorem hasDerivAt_inner_comp {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hw : DifferentiableAt ℝ w s) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => inner ℝ v (w t)) (inner ℝ v (deriv w s)) s :=
  (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s hw.hasDerivAt

/-- The derivative of the coordinate `planeDet v ·` of a plane curve. -/
theorem hasDerivAt_planeDet_comp {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hw : DifferentiableAt ℝ w s) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => planeDet v (w t)) (planeDet v (deriv w s)) s := by
  have h := (Reidemeister.Smooth.planeDetL v).hasFDerivAt.comp_hasDerivAt s hw.hasDerivAt
  have h2 : (⇑(Reidemeister.Smooth.planeDetL v) ∘ w) = fun t => planeDet v (w t) := by
    funext t
    simp
  rw [h2] at h
  simpa using h

/-- The determinant of two vectors in the coordinates `⟪v, ·⟫` and `planeDet v ·`. -/
theorem inner_mul_planeDet_sub (v p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v p * planeDet v q - inner ℝ v q * planeDet v p = ‖v‖ ^ 2 * planeDet p q := by
  rw [inner_eq_coord, inner_eq_coord, norm_sq_eq_coord]
  simp only [planeDet]
  ring

/-- A vector of the plane whose coordinates `⟪v, ·⟫` and `planeDet v ·` vanish is zero. -/
theorem eq_zero_of_inner_eq_zero_of_planeDet_eq_zero {v d : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (h1 : inner ℝ v d = 0) (h2 : planeDet v d = 0) : d = 0 := by
  have h := inner_sq_add_planeDet_sq v d
  rw [h1, h2] at h
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  have h3 : ‖d‖ ^ 2 = 0 := by nlinarith
  exact norm_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 h3)

/-- **A finger with a kink in the coordinates of the model.**  Let `γ` be a smooth plane curve
on the window `(α, β)` and `v` a nonzero vector such that the coordinate `⟪v, γ s⟫` decreases
before `σ` and increases after it; let `γ` have exactly one double point in the window, at the
parameters `a < b`, which is transversal, and let the coordinate `planeDet v (γ s)` move in the
direction `τ = ±1` at the tip `σ`.  Write `ℓ = ⟪v, γ a⟫ - ⟪v, γ σ⟫` for the length of the loop.
Suppose that the first coordinate exceeds that of the tip by at least `3.3 ℓ` at the parameters
`α' < σ < β'`, and that the part of the curve on which it exceeds it by at most `3.3 ℓ` is flat
at the scale `μ`.  Then there are affine coordinates `x ↦ L (x - q)` of the plane, preserving
the orientation, with first coordinate `10 (⟪v, x⟫ - ⟪v, γ σ⟫) / ℓ - 4` and second coordinate
`μ (planeDet v x - planeDet v (γ a))`, in which `γ`, together with any curve `W₁` whose
coordinate `planeDet v ·` moves in the direction `-τ`, is the data of a kink in the sense of
`Diagram.IsKinkData`. -/
theorem exists_isKinkData_of_finger {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {α β α' β' σ a b μ : ℝ} {τ : ℤ} (hv : v ≠ 0)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo α β)) (hα' : α' ∈ Ioo α σ) (hβ' : β' ∈ Ioo σ β)
    (hl : ∀ s ∈ Ioo α σ, inner ℝ v (deriv γ s) < 0)
    (hr : ∀ s ∈ Ioo σ β, 0 < inner ℝ v (deriv γ s))
    (ha : a ∈ Ioo α β) (hb : b ∈ Ioo α β) (hab : a < b) (hγab : γ a = γ b)
    (huniq : ∀ s ∈ Ioo α β, ∀ s' ∈ Ioo α β, s < s' → γ s = γ s' → s = a ∧ s' = b)
    (hdet : planeDet (deriv γ a) (deriv γ b) ≠ 0) (hτ : τ = 1 ∨ τ = -1)
    (htip : 0 < (τ : ℝ) * planeDet v (deriv γ σ)) (hμ : 0 < μ)
    (hαl : 33 / 10 * (inner ℝ v (γ a) - inner ℝ v (γ σ)) ≤
      inner ℝ v (γ α') - inner ℝ v (γ σ))
    (hβl : 33 / 10 * (inner ℝ v (γ a) - inner ℝ v (γ σ)) ≤
      inner ℝ v (γ β') - inner ℝ v (γ σ))
    (hflat : ∀ s ∈ Ioo α β,
      inner ℝ v (γ s) - inner ℝ v (γ σ) ≤ 33 / 10 * (inner ℝ v (γ a) - inner ℝ v (γ σ)) →
      μ * |planeDet v (γ s) - planeDet v (γ a)| ≤ 1) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (q : EuclideanSpace ℝ (Fin 2)),
      0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) ∧
      (∀ x, L x = !₂[10 / (inner ℝ v (γ a) - inner ℝ v (γ σ)) * inner ℝ v x,
        μ * planeDet v x]) ∧
      (∀ z, inner ℝ v (q + L.symm z) = inner ℝ v (γ σ) +
          (z 0 + 4) * (inner ℝ v (γ a) - inner ℝ v (γ σ)) / 10 ∧
        planeDet v (q + L.symm z) = planeDet v (γ a) + z 1 / μ) ∧
      ∀ W₁ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ W₁ (Ioo α β) →
        (∀ s ∈ Ioo α β, (τ : ℝ) * planeDet v (deriv W₁ s) < 0) →
        IsKinkData (fun s => (L (γ s - q)) 0) (fun s => (L (γ s - q)) 1)
          (fun s => (L (W₁ s - q)) 1) α β α' β' σ a b τ := by
  set ξ : ℝ → ℝ := fun s => inner ℝ v (γ s) with hξ
  set η : ℝ → ℝ := fun s => planeDet v (γ s) with hη
  have hσ : σ ∈ Ioo α β := ⟨hα'.1.trans hα'.2, hβ'.1.trans hβ'.2⟩
  have hdγ : ∀ s ∈ Ioo α β, DifferentiableAt ℝ γ s := fun s hs =>
    (hγ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hξd : ∀ s ∈ Ioo α β, HasDerivAt ξ (inner ℝ v (deriv γ s)) s := fun s hs =>
    hasDerivAt_inner_comp (hdγ s hs) v
  have hηd : ∀ s ∈ Ioo α β, HasDerivAt η (planeDet v (deriv γ s)) s := fun s hs =>
    hasDerivAt_planeDet_comp (hdγ s hs) v
  have hξc : ContinuousOn ξ (Ioo α β) := fun s hs => (hξd s hs).continuousAt.continuousWithinAt
  -- the first coordinate is monotone on both sides of the tip
  have hanti : StrictAntiOn ξ (Ioc α σ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc α σ)
      (hξc.mono fun s hs => ⟨hs.1, hs.2.trans_lt hσ.2⟩) fun s hs => ?_
    rw [interior_Ioc] at hs
    rw [(hξd s ⟨hs.1, hs.2.trans hσ.2⟩).deriv]
    exact hl s hs
  have hmono : StrictMonoOn ξ (Ico σ β) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico σ β)
      (hξc.mono fun s hs => ⟨hσ.1.trans_le hs.1, hs.2⟩) fun s hs => ?_
    rw [interior_Ico] at hs
    rw [(hξd s ⟨hσ.1.trans hs.1, hs.2⟩).deriv]
    exact hr s hs
  have hξab : ξ a = ξ b := by simp only [hξ, hγab]
  have hηab : η a = η b := by simp only [hη, hγab]
  have haσ : a < σ := by
    by_contra h
    have h' : σ ≤ a := not_lt.1 h
    exact (hmono ⟨h', ha.2⟩ ⟨h'.trans hab.le, hb.2⟩ hab).ne hξab
  have hσb : σ < b := by
    by_contra h
    have h' : b ≤ σ := not_lt.1 h
    exact (hanti ⟨ha.1, hab.le.trans h'⟩ ⟨hb.1, h'⟩ hab).ne' hξab
  have hℓ : 0 < ξ a - ξ σ := sub_pos.2 (hanti ⟨ha.1, haσ.le⟩ ⟨hσ.1, le_rfl⟩ haσ)
  set ℓ : ℝ := ξ a - ξ σ with hℓdef
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  obtain ⟨L, q, hLx, hLq, hLz, hLdet⟩ := exists_frame_chart hv (a := 10 / ℓ) (b := μ)
    (by positivity) hμ (ξ σ + 4 * ℓ / 10) (η a)
  have hX : ∀ x, (L (x - q)) 0 = 10 / ℓ * (inner ℝ v x - ξ σ) - 4 := by
    intro x
    rw [hLq]
    simp only [Matrix.cons_val_zero]
    field_simp
    ring
  have hY : ∀ x, (L (x - q)) 1 = μ * (planeDet v x - η a) := by
    intro x
    rw [hLq]
    simp
  refine ⟨L, q, hLdet, hLx, fun z => ?_, fun W₁ hW₁ hW₁' => ?_⟩
  · obtain ⟨h1, h2⟩ := hLz z
    refine ⟨?_, h2⟩
    rw [h1]
    field_simp
    ring
  -- the three coordinate functions
  have hXf : (fun s => (L (γ s - q)) 0) = fun s => 10 / ℓ * (ξ s - ξ σ) - 4 :=
    funext fun s => hX _
  have hYf : (fun s => (L (γ s - q)) 1) = fun s => μ * (η s - η a) := funext fun s => hY _
  have hY5f : (fun s => (L (W₁ s - q)) 1) = fun s => μ * (planeDet v (W₁ s) - η a) :=
    funext fun s => hY _
  rw [hXf, hYf, hY5f]
  have hXd : ∀ s ∈ Ioo α β, HasDerivAt (fun s => 10 / ℓ * (ξ s - ξ σ) - 4)
      (10 / ℓ * inner ℝ v (deriv γ s)) s := fun s hs =>
    (((hξd s hs).sub_const _).const_mul _).sub_const _
  have hYd : ∀ s ∈ Ioo α β, HasDerivAt (fun s => μ * (η s - η a))
      (μ * planeDet v (deriv γ s)) s := fun s hs => ((hηd s hs).sub_const _).const_mul _
  have hdW : ∀ s ∈ Ioo α β, DifferentiableAt ℝ W₁ s := fun s hs =>
    (hW₁.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hY5d : ∀ s ∈ Ioo α β, HasDerivAt (fun s => μ * (planeDet v (W₁ s) - η a))
      (μ * planeDet v (deriv W₁ s)) s := fun s hs =>
    ((hasDerivAt_planeDet_comp (hdW s hs) v).sub_const _).const_mul _
  -- smoothness
  have hξs : ContDiffOn ℝ ∞ ξ (Ioo α β) := (innerSL ℝ v).contDiff.comp_contDiffOn hγ
  have hηs : ContDiffOn ℝ ∞ η (Ioo α β) := by
    have h := (Reidemeister.Smooth.planeDetL v).contDiff.comp_contDiffOn (n := ∞) hγ
    have h2 : (⇑(Reidemeister.Smooth.planeDetL v) ∘ γ) = η := by
      funext t
      simp [hη]
    rwa [h2] at h
  have hWs : ContDiffOn ℝ ∞ (fun s => planeDet v (W₁ s)) (Ioo α β) := by
    have h := (Reidemeister.Smooth.planeDetL v).contDiff.comp_contDiffOn (n := ∞) hW₁
    have h2 : (⇑(Reidemeister.Smooth.planeDetL v) ∘ W₁) = fun s => planeDet v (W₁ s) := by
      funext t
      simp
    rwa [h2] at h
  have hXs : ContDiffOn ℝ ∞ (fun s => 10 / ℓ * (ξ s - ξ σ) - 4) (Ioo α β) :=
    (contDiffOn_const.mul (hξs.sub contDiffOn_const)).sub contDiffOn_const
  have hYs : ContDiffOn ℝ ∞ (fun s => μ * (η s - η a)) (Ioo α β) :=
    contDiffOn_const.mul (hηs.sub contDiffOn_const)
  have hY5s : ContDiffOn ℝ ∞ (fun s => μ * (planeDet v (W₁ s) - η a)) (Ioo α β) :=
    contDiffOn_const.mul (hWs.sub contDiffOn_const)
  -- the sign of the velocity of the tip
  have hpσ : planeDet v (deriv γ σ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at htip
    exact lt_irrefl _ htip
  have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by
    rcases hτ with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have hsgn : ∀ Z : ℝ, 0 < μ * planeDet v (deriv γ σ) * Z → 0 < (τ : ℝ) * Z := by
    intro Z hZ
    rcases hτ' with h | h
    · rw [h, one_mul] at htip ⊢
      exact (mul_pos_iff_of_pos_left (mul_pos hμ htip)).1 hZ
    · rw [h] at htip ⊢
      have h1 : μ * planeDet v (deriv γ σ) < 0 := mul_neg_of_pos_of_neg hμ (by linarith)
      nlinarith [neg_pos_of_neg h1, (neg_pos.2 (neg_of_mul_pos_right hZ h1.le) : 0 < -Z)]
  -- the pattern of the two sides
  obtain ⟨hma, hmb, hin, hout, hdp⟩ := kink_pattern hXs hYs hσ
    (fun s hs => by
      rw [(hXd s ⟨hs.1, hs.2.trans hσ.2⟩).deriv]
      exact mul_neg_of_pos_of_neg (by positivity) (hl s hs))
    (fun s hs => by
      rw [(hXd s ⟨hσ.1.trans hs.1, hs.2⟩).deriv]
      exact mul_pos (by positivity) (hr s hs))
    (by
      rw [(hYd σ hσ).deriv]
      exact mul_ne_zero hμ.ne' hpσ)
    ha hb hab (by simp only [hξab]) (by simp only [hηab])
    (fun s hs s' hs' hss hXe hYe => by
      refine huniq s hs s' hs' hss ?_
      have h1 : ξ s = ξ s' := by
        have h2 : 10 / ℓ * (ξ s - ξ σ) = 10 / ℓ * (ξ s' - ξ σ) := by linarith
        have h3 := mul_left_cancel₀ (by positivity : (10 / ℓ : ℝ) ≠ 0) h2
        linarith
      have h4 : η s = η s' := by
        have h5 := mul_left_cancel₀ hμ.ne' hYe
        linarith
      have h6 : γ s - γ s' = 0 := by
        refine eq_zero_of_inner_eq_zero_of_planeDet_eq_zero hv ?_ ?_
        · rw [inner_sub_right]
          exact sub_eq_zero.2 h1
        · have h7 : planeDet v (γ s - γ s') = η s - η s' := by
            simp only [hη, planeDet, PiLp.sub_apply]
            ring
          rw [h7]
          exact sub_eq_zero.2 h4
      exact sub_eq_zero.1 h6)
    (by
      rw [(hXd a ha).deriv, (hXd b hb).deriv, (hYd a ha).deriv, (hYd b hb).deriv]
      have h1 := inner_mul_planeDet_sub v (deriv γ a) (deriv γ b)
      have h2 : 10 / ℓ * inner ℝ v (deriv γ a) * (μ * planeDet v (deriv γ b)) -
          10 / ℓ * inner ℝ v (deriv γ b) * (μ * planeDet v (deriv γ a)) =
          10 / ℓ * μ * (‖v‖ ^ 2 * planeDet (deriv γ a) (deriv γ b)) := by
        rw [← h1]
        ring
      rw [h2]
      have hv' : 0 < ‖v‖ ^ 2 := by positivity
      exact mul_ne_zero (by positivity) (mul_ne_zero hv'.ne' hdet))
  have hXσ : 10 / ℓ * (ξ σ - ξ σ) - 4 = -4 := by simp
  have hXa : 10 / ℓ * (ξ a - ξ σ) - 4 = 6 := by
    rw [← hℓdef]
    field_simp
    norm_num
  rw [(hYd σ hσ).deriv] at hin hout hdp
  exact
    { contDiffOn_fst := hXs
      contDiffOn_snd := hYs
      contDiffOn_cap := hY5s
      mem_left := hα'
      mem_right := hβ'
      deriv_neg := fun s hs => by
        rw [(hXd s ⟨hs.1, hs.2.trans hσ.2⟩).deriv]
        exact mul_neg_of_pos_of_neg (by positivity) (hl s hs)
      deriv_pos := fun s hs => by
        rw [(hXd s ⟨hσ.1.trans hs.1, hs.2⟩).deriv]
        exact mul_pos (by positivity) (hr s hs)
      tip := hXσ
      le_left := by
        have h1 : 10 / ℓ * (ξ α' - ξ σ) ≥ 10 / ℓ * (33 / 10 * ℓ) :=
          mul_le_mul_of_nonneg_left hαl (by positivity)
        have h2 : 10 / ℓ * (33 / 10 * ℓ) = 33 := by field_simp
        show 29 ≤ 10 / ℓ * (ξ α' - ξ σ) - 4
        linarith
      le_right := by
        have h1 : 10 / ℓ * (ξ β' - ξ σ) ≥ 10 / ℓ * (33 / 10 * ℓ) :=
          mul_le_mul_of_nonneg_left hβl (by positivity)
        have h2 : 10 / ℓ * (33 / 10 * ℓ) = 33 := by field_simp
        show 29 ≤ 10 / ℓ * (ξ β' - ξ σ) - 4
        linarith
      mem_fst := hma
      mem_snd := hmb
      crossing := ⟨hXa, by rw [← hXa]; simp only [hξab], by simp, by simp [hηab]⟩
      sign := hτ'
      tip_pos := by
        rw [(hYd σ hσ).deriv]
        have := mul_pos hμ htip
        nlinarith
      det_pos := hsgn _ hdp
      inside := fun s hs s' hs' hXe hlt => hsgn _ (hin s hs s' hs' hXe (by rw [hXa]; exact hlt))
      outside := fun s hs s' hs' hXe hlt => by
        have h1 := hout s hs s' hs' hXe (by rw [hXa]; exact hlt)
        have h2 := hsgn (-((fun s => μ * (η s - η a)) s' - (fun s => μ * (η s - η a)) s))
          (by linarith)
        linarith
      flat := fun s hs hle => by
        have h1 : ξ s - ξ σ ≤ 33 / 10 * ℓ := by
          have h2 : 10 / ℓ * (ξ s - ξ σ) ≤ 33 := by
            have : 10 / ℓ * (ξ s - ξ σ) - 4 ≤ 29 := hle
            linarith
          have h3 : 10 / ℓ * (ξ s - ξ σ) = 10 * (ξ s - ξ σ) / ℓ := by ring
          rw [h3, div_le_iff₀ hℓ] at h2
          linarith
        have h4 := hflat s hs h1
        show |μ * (η s - η a)| ≤ 1
        rw [abs_mul, abs_of_pos hμ]
        exact h4
      cap_neg := fun s hs => by
        rw [(hY5d s hs).deriv]
        have h1 := hW₁' s hs
        nlinarith [mul_pos hμ (neg_pos.2 h1)] }

end Diagram
