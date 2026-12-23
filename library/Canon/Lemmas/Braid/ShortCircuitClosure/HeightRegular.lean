import Canon.Lemmas.Braid.ShortCircuitClosure.Model

/-!
# The round curve and the serpentine move in the same vertical direction

Where the first two coordinates of the round curve of the model of a short-circuit closure are
stationary, its height and the height of the serpentine move in the same direction
(`Braid.ShortCircuitClosure.deriv_radius_mul_cos_mul_deriv_Z_pos`).  This is the regularity that
is needed to move the height of the round curve to the height of the serpentine along segments.

The height of the serpentine is the cosine lowered by a multiple of the bulge of the way back.
On the way back the bulge is a function of the first coordinate, so its derivative vanishes where
the first coordinate is stationary (`Braid.ShortCircuitClosure.deriv_bulge_eq_zero`); and where
`ρ sin` is stationary, the derivative of `ρ cos` is `-π ρ / sin`.
-/

open scoped ContDiff Topology

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-- Where the first coordinate of the model is stationary, so is the bulge of the way back. -/
theorem deriv_bulge_eq_zero (hk : 1 ≤ k) {Γ : Fin (2 * k + 1) → ℝ → ℂ}
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {u : ℝ} (hX : deriv (fun u => model hk Γ u 0) u = 0) :
    deriv (bulge k) u = 0 := by
  obtain ⟨r, m, v, hr, hv1, hv2, rfl⟩ := exists_stage_open k u
  -- the time within the stage, as a function of the parameter
  have hcont : Continuous fun u' : ℝ => u' - r - m * (2 * (k : ℝ) + 2) := by fun_prop
  have hval : (r : ℝ) + v + m * (2 * (k : ℝ) + 2) - r - m * (2 * (k : ℝ) + 2) = v := by ring
  have hform : ∀ u' : ℝ, u' = r + (u' - r - m * (2 * (k : ℝ) + 2)) + m * (2 * (k : ℝ) + 2) :=
    fun u' => by ring
  -- near a point where the bulge vanishes identically, its derivative is zero
  have hzero : ∀ a b : ℝ, a < v → v < b →
      (∀ v' : ℝ, a < v' → v' < b → bulge k (r + v') = 0) →
      deriv (bulge k) (r + v + m * (2 * (k : ℝ) + 2)) = 0 := by
    intro a b ha hb hab
    have hev : bulge k =ᶠ[𝓝 ((r : ℝ) + v + m * (2 * (k : ℝ) + 2))] fun _ => (0 : ℝ) := by
      have hmem : (fun u' : ℝ => u' - r - m * (2 * (k : ℝ) + 2)) ⁻¹' Set.Ioo a b ∈
          𝓝 ((r : ℝ) + v + m * (2 * (k : ℝ) + 2)) :=
        hcont.continuousAt.preimage_mem_nhds (by rw [hval]; exact Ioo_mem_nhds ha hb)
      filter_upwards [hmem] with u' hu'
      rw [hform u', bulge_add_int_mul]
      exact hab _ hu'.1 hu'.2
    rw [hev.deriv_eq, deriv_const]
  by_cases hrk : r = 2 * k
  · rcases lt_or_ge v (3 / 4) with hv | hv
    · -- before the way back
      refine hzero (1 / 4) (3 / 4) hv1 hv fun v' h1 h2 => ?_
      rw [bulge_stage_last hrk h1.le (by linarith), T_of_le h2.le, zero_mul]
    · -- on the way back the bulge is a function of the first coordinate
      set φ : ℝ → ℝ := fun x =>
        ((2 * (k : ℝ) - x) / (2 * k + 1)) * (1 - (2 * (k : ℝ) - x) / (2 * k + 1)) with hφ
      have hev : bulge k =ᶠ[𝓝 ((r : ℝ) + v + m * (2 * (k : ℝ) + 2))]
          fun u' => φ (model hk Γ u' 0) := by
        have hmem : (fun u' : ℝ => u' - r - m * (2 * (k : ℝ) + 2)) ⁻¹' Set.Ioo (2 / 3) (4 / 3) ∈
            𝓝 ((r : ℝ) + v + m * (2 * (k : ℝ) + 2)) :=
          hcont.continuousAt.preimage_mem_nhds
            (by rw [hval]; exact Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hmem] with u' hu'
        obtain ⟨h1, h2⟩ := hu'
        set v' := u' - r - m * (2 * (k : ℝ) + 2) with hv'
        have hk1 : (0 : ℝ) < 2 * k + 1 := by positivity
        have hpt : model hk Γ (r + v') = pt k (r + v') := by
          refine model_of_notMem hk hΓ (pt_notMem_between hk (r := 2 * k) le_rfl ?_ ?_)
          · rw [hrk]
            push_cast
            linarith
          · rw [hrk]
            push_cast
            linarith
        have hx : model hk Γ (r + v') 0 = r - (2 * k + 1) * T v' := by
          rw [hpt]
          exact X_stage_last hrk (by linarith) (by linarith)
        have hT : (2 * (k : ℝ) - model hk Γ (r + v') 0) / (2 * k + 1) = T v' := by
          rw [hx, hrk]
          push_cast
          field_simp
          ring
        rw [hform u', bulge_add_int_mul, model_add_int_mul,
          bulge_stage_last hrk (by linarith) (by linarith)]
        simp only [hφ]
        rw [hT]
      have hg : DifferentiableAt ℝ (fun u => model hk Γ u 0)
          ((r : ℝ) + v + m * (2 * (k : ℝ) + 2)) :=
        ((contDiff_model_apply hk hΓ 0).differentiable (by simp)).differentiableAt
      have hφd : DifferentiableAt ℝ φ (model hk Γ ((r : ℝ) + v + m * (2 * (k : ℝ) + 2)) 0) := by
        simp only [hφ]
        fun_prop
      have hcomp := (HasDerivAt.comp (h := fun u => model hk Γ u 0)
        ((r : ℝ) + v + m * (2 * (k : ℝ) + 2)) hφd.hasDerivAt hg.hasDerivAt).deriv
      rw [hX, mul_zero] at hcomp
      rw [hev.deriv_eq]
      exact hcomp
  · -- the other stages
    refine hzero (1 / 4) (7 / 4) hv1 (by linarith) fun v' h1 h2 => ?_
    exact bulge_stage hk hr hrk h1.le h2.le

/-- **The heights of the round curve and of the serpentine move in the same direction** where the
first two coordinates of the round curve are stationary. -/
theorem deriv_radius_mul_cos_mul_deriv_Z_pos (hk : 1 ≤ k) {Γ : Fin (2 * k + 1) → ℝ → ℂ}
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {u : ℝ} (hX : deriv (fun u => model hk Γ u 0) u = 0)
    (hY : deriv (fun u => radius hk Γ u * Real.sin (π * u)) u = 0) :
    0 < deriv (fun u => radius hk Γ u * Real.cos (π * u)) u * deriv (OddSerpentine.Z k) u := by
  have hρ : HasDerivAt (radius hk Γ) (deriv (radius hk Γ) u) u :=
    ((contDiff_radius hk hΓ).differentiable (by simp) u).hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ => π * u) π u := by
    simpa using (hasDerivAt_id u).const_mul π
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (π * u)) (Real.cos (π * u) * π) u :=
    (Real.hasDerivAt_sin _).comp u hlin
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (π * u)) (-Real.sin (π * u) * π) u :=
    (Real.hasDerivAt_cos _).comp u hlin
  have hY' := (hρ.mul hsin).deriv
  have hZc := (hρ.mul hcos).deriv
  -- the derivative of the height of the serpentine
  have hb : HasDerivAt (bulge k) 0 u := by
    have h := ((contDiff_bulge k).differentiable (by simp) u).hasDerivAt
    rwa [deriv_bulge_eq_zero hk hΓ hX] at h
  have hZ : HasDerivAt (Z k) (-Real.sin (π * u) * π) u := by
    have h := ((hcos.const_add (1 / 2)).sub (hb.const_mul ((2 * (k : ℝ) + 1) ^ 2)))
    have e : -Real.sin (π * u) * π - (2 * (k : ℝ) + 1) ^ 2 * 0 = -Real.sin (π * u) * π := by ring
    rw [e] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => Z_eq k u')
  have h1 := one_le_radius hk hΓ u
  have hsc := Real.sin_sq_add_cos_sq (π * u)
  have hY0 : deriv (radius hk Γ) u * Real.sin (π * u) +
      radius hk Γ u * (Real.cos (π * u) * π) = 0 := by
    rw [← hY']
    exact hY
  have hval : deriv (fun u => radius hk Γ u * Real.cos (π * u)) u * deriv (Z k) u =
      π ^ 2 * radius hk Γ u := by
    have e : (fun u => radius hk Γ u * Real.cos (π * u)) =
        radius hk Γ * fun u : ℝ => Real.cos (π * u) := rfl
    rw [e, hZc, hZ.deriv]
    linear_combination (-π * Real.cos (π * u)) * hY0 + π ^ 2 * radius hk Γ u * hsc
  rw [hval]
  have hpi := Real.pi_pos
  positivity

end ShortCircuitClosure

end Braid
