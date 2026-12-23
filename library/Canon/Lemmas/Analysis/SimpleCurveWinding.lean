/-
The winding integral of a simple closed curve in the punctured plane.
-/
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Surface.SimpleLoopDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Simple closed curves and rotations

A closed curve `z` in the punctured plane with winding integral `w · 2πi` has a continuous
argument that grows by `w · 2π` over a period.  For a simple curve `|w| ≤ 1`; if `w ≠ 0` the curve
meets its rotation by every root of unity other than `1`; and a curve that a rotation of finite
order, not the identity, carries to itself has `w ≠ 0`.

* `WindingIntegral.abs_le_one_of_injective`
* `WindingIntegral.exists_rotation_eq`
* `WindingIntegral.ne_zero_of_rotation_eq`
-/

open Complex

namespace WindingIntegral

variable {z z' : ℝ → ℂ} {w : ℤ}

/-- A closed curve in the punctured plane has a continuous argument, and the argument grows over
a period by the winding integral. -/
theorem exists_argument (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (h0 : ∀ t, z t ≠ 0) (hper : Function.Periodic z (2 * Real.pi))
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi, z' t / z t = w * (2 * Real.pi * I)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ t, z t = ‖z t‖ * exp (F t * I)) ∧
      ∀ t, F (t + 2 * Real.pi) = F t + w * (2 * Real.pi) := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hq : Continuous fun t => z' t / z t := hz'.div hzc h0
  have hper' : Function.Periodic z' (2 * Real.pi) := fun t => by
    have h := (hz (t + 2 * Real.pi)).comp_add_const t (2 * Real.pi)
    rw [show (fun s => z (s + 2 * Real.pi)) = z from funext hper] at h
    exact h.unique (hz t)
  have hperq : Function.Periodic (fun t => z' t / z t) (2 * Real.pi) := fun t => by
    simp only [hper t, hper' t]
  refine ⟨fun t => (log (z 0) + ∫ s in (0 : ℝ)..t, z' s / z s).im,
    continuous_im.comp (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => hq.intervalIntegrable a b) 0)), fun t => ?_, fun t => ?_⟩
  · have h := LogIntegral.exp_integral_mul hz hz' (a := 0) (b := t) (q := 0)
      fun s _ => h0 s
    simp only [sub_zero] at h
    have he : exp (log (z 0) + ∫ s in (0 : ℝ)..t, z' s / z s) = z t := by
      rw [exp_add, exp_log (h0 0), mul_comm, h]
    dsimp only
    generalize hθ : log (z 0) + ∫ s in (0 : ℝ)..t, z' s / z s = θ at he ⊢
    rw [← he, norm_exp, ofReal_exp, ← exp_add, re_add_im]
  · dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 t)
      (hq.intervalIntegrable t (t + 2 * Real.pi)), hperq.intervalIntegral_add_eq t 0, zero_add,
      hw, ← add_assoc, add_im]
    congr 1
    simp

/-- The loop on the circle of a closed curve in the punctured plane and the degree of its
direction. -/
theorem exists_loop (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (h0 : ∀ t, z t ≠ 0) (hper : Function.Periodic z (2 * Real.pi))
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi, z' t / z t = w * (2 * Real.pi * I)) :
    ∃ (γ : C(_root_.Circle, ℂ)) (hγ : ∀ u, γ u ≠ 0), (∀ t, γ (Circle.exp t) = z t) ∧
      Circle.degree (Surface.Disc.directionFrom 0 γ hγ) = w := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hexp : ∀ t, z (arg (Circle.exp t : ℂ)) = z t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact hper.int_mul m t
  have hc : Continuous fun u : _root_.Circle => z (arg (u : ℂ)) := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact hzc.congr fun t => (hexp t).symm
  obtain ⟨F, hF, hzF, hFw⟩ := exists_argument hz hz' h0 hper hw
  refine ⟨⟨_, hc⟩, fun u => h0 _, hexp, Circle.degree_eq_of_lift hF (fun t => ?_) (t := 0) ?_⟩
  · apply Circle.ext
    rw [Circle.coe_exp, Surface.Disc.coe_directionFrom, sub_zero, ContinuousMap.coe_mk, hexp]
    have hne : (‖z t‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t))
    conv_rhs => rw [hzF t, norm_mul, norm_real, norm_norm, norm_exp_ofReal_mul_I, mul_one]
    rw [mul_div_cancel_left₀ _ hne]
  · exact hFw 0

/-- **A simple closed curve winds at most once.** -/
theorem abs_le_one_of_injective (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (h0 : ∀ t, z t ≠ 0) (hper : Function.Periodic z (2 * Real.pi))
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi, z' t / z t = w * (2 * Real.pi * I))
    (hinj : ∀ s t, z s = z t → ∃ m : ℤ, s = t + m * (2 * Real.pi)) : |w| ≤ 1 := by
  obtain ⟨γ, hγ, hγz, hdeg⟩ := exists_loop hz hz' h0 hper hw
  have h := Surface.SimpleLoop.natAbs_degree_directionFrom_zero_le_one γ (fun u v e => by
    rw [← Circle.exp_arg u, ← Circle.exp_arg v] at e ⊢
    rw [hγz, hγz] at e
    exact Circle.exp_eq_exp.2 (hinj _ _ e)) hγ
  rw [hdeg] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- **A curve that winds meets its rotations.** -/
theorem exists_rotation_eq (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (h0 : ∀ t, z t ≠ 0) (hper : Function.Periodic z (2 * Real.pi))
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi, z' t / z t = w * (2 * Real.pi * I)) (hne : w ≠ 0)
    {ζ : ℂ} {p : ℕ} (hp : p ≠ 0) (hζ : ζ ^ p = 1) : ∃ s t, ζ * z t = z s := by
  obtain ⟨γ, hγ, hγz, hdeg⟩ := exists_loop hz hz' h0 hper hw
  have hb : Bornology.IsBounded (connectedComponentIn (Set.range γ)ᶜ 0) := by
    by_contra hnb
    have hnull := Surface.SimpleLoop.nullhomotopic_directionFrom_of_not_isBounded γ hγ hnb
    rw [← Circle.degree_eq_zero_iff_nullhomotopic, hdeg] at hnull
    exact hne hnull
  have hζ0 : ζ ≠ 0 := fun e => by simp [e, zero_pow hp] at hζ
  obtain ⟨x, ⟨u, hu⟩, ⟨_, ⟨v, rfl⟩, hv⟩⟩ := Surface.SimpleLoop.nonempty_inter_image
    (isCompact_range γ.continuous) (isConnected_range γ.continuous)
    (fun ⟨u, hu⟩ => hγ u hu) hb (Homeomorph.mulLeft₀ ζ hζ0) (by simp) hp
    (fun u => by rw [Homeomorph.coe_mulLeft₀, mul_left_iterate_apply, hζ, one_mul])
  have hv' : ζ * γ v = x := hv
  refine ⟨arg (u : ℂ), arg (v : ℂ), ?_⟩
  rw [← hγz, ← hγz, Circle.exp_arg, Circle.exp_arg, hv', hu]

/-- **A curve carried to itself by a rotation of finite order winds.**  The curve is carried to
itself, through the change of parameter `φ`, by the rotation by `2π / p`, `p ≥ 2`. -/
theorem ne_zero_of_rotation_eq (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (h0 : ∀ t, z t ≠ 0) (hper : Function.Periodic z (2 * Real.pi))
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi, z' t / z t = w * (2 * Real.pi * I))
    {p : ℕ} (hp : 2 ≤ p) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hrot : ∀ t, exp (2 * Real.pi * I / p) * z t = z (φ t)) : w ≠ 0 := by
  rintro rfl
  obtain ⟨F, hF, hzF, hFw⟩ := exists_argument hz hz' h0 hper hw
  have he : exp (2 * Real.pi * I / p) = exp (((2 * Real.pi / p : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  have key : ∀ t, Circle.exp (F (φ t)) = Circle.exp (F t + 2 * Real.pi / p) := fun t => by
    apply Circle.ext
    have hn : ‖z (φ t)‖ = ‖z t‖ := by
      rw [← hrot t, norm_mul, he, norm_exp_ofReal_mul_I, one_mul]
    have e : exp (((2 * Real.pi / p : ℝ) : ℂ) * I) * (‖z t‖ * exp (F t * I)) =
        ‖z t‖ * exp (F (φ t) * I) := by
      rw [← hzF t, ← he, hrot t, ← hn]
      exact hzF _
    rw [Circle.coe_exp, Circle.coe_exp, ofReal_add, add_mul, exp_add]
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t))) ?_
    rw [← e]
    ring
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t => F (φ t))
    (G := fun t => F t + 2 * Real.pi / p) (hF.comp hφ) (hF.add continuous_const) key
  have hperF : Function.Periodic F (2 * Real.pi) := fun t => by simpa using hFw t
  have hbdd : IsCompact (Set.range F) :=
    hperF.compact_of_continuous (by positivity) hF
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbdd.exists_isGreatest (Set.range_nonempty F)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hbdd.exists_isLeast (Set.range_nonempty F)
  have h1 : F (φ a) ≤ F a := ha ⟨_, rfl⟩
  have h2 : F b ≤ F (φ b) := hb ⟨_, rfl⟩
  rw [hm] at h1 h2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h3 : ((1 + m * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi / p) = 0 := by
    push_cast
    rw [add_mul, one_mul, mul_assoc, mul_div_cancel₀ _ hp0.ne']
    linarith
  have h4 : (1 + m * (p : ℤ) : ℤ) = 0 := by
    have : (2 * Real.pi / p : ℝ) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right this
  have h5 : (p : ℤ) ∣ 1 := ⟨-m, by linarith⟩
  have := Int.le_of_dvd one_pos h5
  omega

end WindingIntegral
