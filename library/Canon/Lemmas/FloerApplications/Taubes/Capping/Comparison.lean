/-
The equation of an end on the cylinder and on its capping plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.Capping.Operator
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.EndDecay
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming

/-!
# Solutions on the cylinder and on the capping plane

Let `f` be a function on the cylinder whose image under the operator of an end comes from a smooth
right-hand side on the plane.  In the frame of the capping plane `f` solves a Cauchy-Riemann
equation near the origin and grows less than `1 / |w|`.  So it extends to a smooth function on the
plane.

## Main results

* `FarFloer.Taubes.exists_norm_le_exp_neg_half`: slow growth at the origin.
* `FarFloer.Taubes.IsSwitched.exists_planeSection`: the extension.
-/

open Complex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

open HyperboloidPlane

variable {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {σ : ℝ → ℝ} {f : CylinderField} {k : ℤ}
  {c : ℝ}

/-- Bounded functions that decay at the right end. -/
theorem mem_cylinderFields_of_bounded (hf : IsPeriodicField f)
    (h1 : ∃ δ > 0, ∃ C : ℝ, ∀ s ≥ 0, ∀ t, ‖f s t‖ ≤ C * Real.exp (-δ * s))
    (h2 : ∃ C : ℝ, ∀ s ≤ 0, ∀ t, ‖f s t‖ ≤ C) : f ∈ cylinderFields := by
  obtain ⟨C, hC⟩ := h2
  refine ⟨hf.smooth, hf.periodic, h1, fun η hη => ⟨C, fun s hs t => (hC s hs t).trans ?_⟩⟩
  exact le_mul_of_one_le_right ((norm_nonneg _).trans (hC s hs t))
    (Real.one_le_exp (by nlinarith))

/-- The product with the frame. -/
theorem IsSwitched.mul_mem_cylinderFields (hV : IsSwitched V S σ) (hk : mean σ ≤ 2 * Real.pi * k)
    (hf : f ∈ cylinderFields) :
    (fun s t => cappingFrame σ k s t * f s t) ∈ cylinderFields := by
  obtain ⟨h1, h2, ⟨δ, hδ, C, hC⟩, h3⟩ := hf
  have hu := hV.isPeriodicField k
  have key (s t : ℝ) : ‖cappingFrame σ k s t * f s t‖ ≤ ‖f s t‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cappingFrame_le hk s t))
  exact ⟨hu.smooth.mul h1, fun s => (hu.periodic s).mul (h2 s),
    ⟨δ, hδ, C, fun s hs t => (key s t).trans (hC s hs t)⟩,
      fun η hη => (h3 η hη).imp fun C hC s hs t => (key s t).trans (hC s hs t)⟩

/-- **Growth at the left end** improves up to the next exponent. -/
theorem exists_norm_le_exp_neg_half (hf : IsPeriodicField f) (hc : c < 2 * Real.pi)
    (h1 : ∃ C, ∀ s ≤ 0, ∀ t, ‖f s t‖ ≤ C * Real.exp (-c * s))
    (h2 : ∃ C, ∀ s < -1, ∀ t, ‖dbarField f s t‖ ≤ C) :
    ∃ C, ∀ s t, s ≤ 0 → ‖f s t‖ ≤ C * Real.exp (-(1 / 2) * s) := by
  obtain ⟨C, hC⟩ := h1
  rcases le_total c (1 / 2) with h | h
  · refine ⟨C, fun s t hs => (hC s hs t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith)) ?_)⟩
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC s hs t)) (Real.exp_pos _)
  obtain ⟨D, hD⟩ := h2
  have h3 : ∃ C, ∀ s > 1, ∀ t, ‖f (-s) (-t)‖ ≤ C * Real.exp (-(-(1 / 2)) * s) := by
    refine exists_decay (A := fun _ => 0) (S := fun _ _ => 0) (a := -c) contDiff_const
      (fun _ => rfl) (fun _ _ _ => by simp) (neg_le_neg h) (fun x hx => ?_)
      (fun ε hε => ⟨0, fun s _ t => by simpa using hε.le⟩)
      (hf.smooth.comp contDiff_neg).contDiffOn (fun s _ t => ?_)
      ⟨C, fun s hs t => by simpa using hC (-s) (by linarith) (-t)⟩ ⟨D, fun s hs t => ?_⟩
    · refine (congrArg IsNondegeneratePotential (funext fun t => ?_)).mp
        (isNondegeneratePotential_const (c := -x) fun n hn => ?_)
      · ext1 v
        simp
      · have h4 : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith [hx.2]) Real.two_pi_pos.le
        have h5 : (1 : ℝ) ≤ n := by exact_mod_cast h4
        nlinarith [hx.1, Real.pi_pos]
    · have h4 := hf.periodic (-s) (-(t + 1))
      rw [neg_add_rev, neg_add_cancel_comm] at h4
      rw [neg_add_rev]
      exact h4.symm
    · have h4 : cylinderOperator (fun _ _ => 0) (fun s t => f (-s) (-t)) s t =
          -dbarField f (-s) (-t) := by
        have h5 : deriv (fun s' => f (-s') (-t)) s = -deriv (fun s' => f s' (-t)) (-s) :=
          deriv_comp_neg (fun s' => f s' (-t)) s
        have h6 : deriv (fun t' => f (-s) (-t')) t = -deriv (f (-s)) (-t) :=
          deriv_comp_neg (f (-s)) t
        rw [cylinderOperator, h5, h6, dbarField, timeDerivative, circleDerivative, zero_apply]
        ring
      rw [h4, norm_neg]
      have h5 := hD (-s) (by linarith) (-t)
      exact h5.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h5)
        (Real.one_le_exp (by linarith)))
  obtain ⟨E, hE⟩ := h3
  obtain ⟨K, hK⟩ := hf.exists_bound 1
  refine ⟨max E K, fun s t hs => ?_⟩
  rcases lt_or_ge s (-1) with h4 | h4
  · have h5 := hE (-s) (by linarith) (-t)
    rw [neg_neg, neg_neg, neg_neg, mul_neg, ← neg_mul] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h5 := hK s t (abs_le.2 ⟨h4, by linarith⟩)
    exact (h5.trans (le_max_right _ _)).trans (le_mul_of_one_le_right
      (((norm_nonneg _).trans h5).trans (le_max_right _ _)) (Real.one_le_exp (by linarith)))

/-- A periodic field divided by the frame. -/
theorem isPeriodicField_inv_mul (hV : IsSwitched V S σ) (hf : IsPeriodicField f) :
    IsPeriodicField fun s t => (cappingFrame σ k s t)⁻¹ * f s t := by
  have hu := hV.isPeriodicField k
  refine ⟨(hu.smooth.inv fun q => cappingFrame_ne_zero σ k q.1 q.2).mul hf.smooth, fun s t => ?_⟩
  simp only [hu.periodic s t, hf.periodic s t]

/-- **Solutions on the cylinder** with a right-hand side from the plane come from the plane. -/
theorem IsSwitched.exists_planeSection (hV : IsSwitched V S σ) (hk : mean σ ≤ 2 * Real.pi * k)
    (hk' : 2 * Real.pi * k < mean σ + 2 * Real.pi) (hf : f ∈ cylinderFields) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (h : cylinderOperator V f = fun s t => cappingFrame σ k s t * pullbackTarget g s t) :
    ∃ h ∈ planeSections, (fun s t => cappingFrame σ k s t * pullback h s t) = f := by
  have hu := hV.isPeriodicField k
  have hu0 := cappingFrame_ne_zero σ k
  set φ : CylinderField := fun s t => (cappingFrame σ k s t)⁻¹ * f s t
  have hφ : IsPeriodicField φ := isPeriodicField_inv_mul hV (isPeriodicField_of_mem hf)
  have hφf : (fun s t => cappingFrame σ k s t * φ s t) = f :=
    funext₂ fun s t => mul_inv_cancel_left₀ (hu0 s t) _
  have h1 (s t : ℝ) : dbarField φ s t + frameTerm V (cappingFrame σ k) (φ s t) s t =
      pullbackTarget g s t := by
    refine mul_left_cancel₀ (hu0 s t) ?_
    rw [← cylinderOperator_mul hu hu0 hφ, hφf, h]
  -- the right-hand side of the Cauchy-Riemann equation
  have h2 := isPeriodicField_pullbackTarget hg
  set ζ : CylinderField := fun s t => pullbackTarget g s t - dbarField φ s t
  have hζ : IsPeriodicField ζ := ⟨h2.smooth.sub hφ.dbarField.smooth, fun s =>
    (h2.periodic s).sub (hφ.dbarField.periodic s)⟩
  have hζ0 : ∀ s < -1, ∀ t, ζ s t = 0 := fun s hs t => by
    simp only [ζ, ← h1, frameTerm_of_lt hV hs, add_zero, sub_self]
  have h3 : pullbackTarget (g - planeTarget ζ) = dbarField φ := by
    have h4 := pullbackTarget_add (g - planeTarget ζ) (planeTarget ζ)
    rw [sub_add_cancel, pullbackTarget_planeTarget hζ] at h4
    exact (eq_sub_of_add_eq h4.symm).trans (sub_sub_cancel _ _)
  -- growth at the left end
  have h4 : ∃ C, ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖(2 * Real.pi : ℝ) * conj w * g w‖ ≤ C :=
    (isCompact_closedBall 0 1).exists_bound_of_continuousOn
      ((continuous_const.mul conjCLE.continuous).mul hg.continuous).continuousOn
  have hball (s t : ℝ) (hs : s ≤ 0) : phase (-s) (-t) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_cylinderPoint, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hs
  obtain ⟨C, hC⟩ := exists_norm_le_exp_neg_half hφ
    (c := (2 * Real.pi + (2 * Real.pi * k - mean σ)) / 2) (by linarith) (by
      obtain ⟨C, hC⟩ := hf.2.2.2 ((2 * Real.pi - (2 * Real.pi * k - mean σ)) / 2) (by linarith)
      refine ⟨C, fun s hs t => ?_⟩
      have h5 := inv_anti₀ (Real.exp_pos _) (exp_le_norm_cappingFrame hk hs t)
      rw [← Real.exp_neg] at h5
      rw [norm_mul, norm_inv]
      refine (mul_le_mul h5 (hC s hs t) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring) (h4.imp fun C hC s hs t => by
        rw [← add_zero (dbarField φ s t), ← frameTerm_of_lt hV hs t (φ s t), h1]
        exact hC _ (hball s t (by linarith)))
  obtain ⟨h, hh, hφh, -⟩ := exists_contDiff_of_cylinder (hg.sub (contDiff_planeTarget hζ hζ0))
    (μ := fun _ => 0) contDiff_const hφ one_half_pos.le le_rfl hC fun s t => by
      rw [← h3, zero_mul, sub_zero, pullbackTarget]
      rfl
  have h5 : pullback h = φ := funext₂ hφh
  refine ⟨h, ⟨hh, mem_cylinderFields_of_bounded (h5 ▸ hφ) ?_ ?_⟩, h5 ▸ hφf⟩
  · obtain ⟨δ, hδ, D, hD⟩ := hf.2.2.1
    refine ⟨δ, hδ, D, fun s hs t => ?_⟩
    rw [h5, norm_mul, norm_inv, cappingFrame_of_nonneg hs, norm_character, inv_one, one_mul]
    exact hD s hs t
  · obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hh.continuous.continuousOn
    exact ⟨D, fun s hs t => hD _ (hball s t hs)⟩

end FarFloer.Taubes
