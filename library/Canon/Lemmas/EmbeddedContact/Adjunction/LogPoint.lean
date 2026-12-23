/-
Logarithmic coordinates near a point of the plane.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.EmbeddedContact.Index.EndTurns

/-!
# Logarithmic coordinates near a point

Near a puncture one uses the height and the angle as coordinates: the logarithm of the distance from
the puncture and the angle of the circle there, both divided by `-2 π`.

## Main definitions

* `EmbeddedContact.polarPoint a t₀ z`: the point near `a` with the coordinates `z`.

## Main results

* `EmbeddedContact.hasOrder_of_polarPoint`: the order of a function from its winding numbers.
* `EmbeddedContact.modelDeriv_polarPoint`: the radial derivative of a map.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder exists_hasOrder)
open scoped Manifold

noncomputable section

namespace EmbeddedContact

/-- The point near `a` with the height `z.1` and the angle `z.2`, counted from `-t₀`. -/
def polarPoint (a : ℂ) (t₀ : ℝ) (z : ℝ × ℝ) : ℂ :=
  a + exp (-(2 * Real.pi * (z.1 + (z.2 + t₀) * I)))

theorem polarPoint_add_one (a : ℂ) (t₀ s t : ℝ) :
    polarPoint a t₀ (s, t + 1) = polarPoint a t₀ (s, t) := by
  have h1 : -(2 * Real.pi * ((s : ℂ) + ((t + 1 : ℝ) + t₀) * I)) =
      -(2 * Real.pi * (s + (t + t₀) * I)) - 2 * Real.pi * I := by
    push_cast
    ring
  rw [polarPoint, h1, exp_sub, exp_two_pi_mul_I, div_one, polarPoint]

/-- The coordinates are a local diffeomorphism. -/
theorem exists_polarPoint_inverse (a : ℂ) (t₀ : ℝ) (z : ℝ × ℝ) :
    ∃ (L : ℂ → ℝ × ℝ) (L' : ℂ →L[ℝ] ℝ × ℝ), L (polarPoint a t₀ z) = z ∧
      HasFDerivAt L L' (polarPoint a t₀ z) ∧ L' (polarPoint a t₀ z - a) = (-(2 * Real.pi)⁻¹, 0) ∧
        ∀ᶠ ζ in 𝓝 (polarPoint a t₀ z), polarPoint a t₀ (L ζ) = ζ := by
  set b := exp (-(2 * Real.pi * (z.1 + (z.2 + t₀) * I))) with hb
  have hb0 : b ≠ 0 := exp_ne_zero _
  let R : ℂ →L[ℝ] ℝ × ℝ := (-(2 * Real.pi)⁻¹) • reCLM.prod imCLM
  have hR (x : ℂ) : -(2 * Real.pi * ((z + R x).1 + ((z + R x).2 + t₀) * I)) =
      -(2 * Real.pi * (z.1 + (z.2 + t₀) * I)) + x := by
    have h1 : x = x.re + x.im * I := (re_add_im x).symm
    have h2 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp [R]
    field_simp
    nth_rw 3 [h1]
    ring
  have h1 : polarPoint a t₀ z - a = b := by simp [polarPoint, ← hb]
  have h2 : HasFDerivAt (fun ζ => log ((ζ - a) / b)) (b⁻¹ • ContinuousLinearMap.id ℝ ℂ)
      (polarPoint a t₀ z) := by
    have h3 : HasDerivAt (fun ζ => log ((ζ - a) / b)) b⁻¹ (polarPoint a t₀ z) := by
      simpa [h1, hb0] using (((hasDerivAt_id (polarPoint a t₀ z)).sub_const a).div_const b).clog
        (by simp [h1, hb0])
    exact (h3.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext x; simp [mul_comm])
  refine ⟨fun ζ => z + R (log ((ζ - a) / b)), R.comp (b⁻¹ • ContinuousLinearMap.id ℝ ℂ), ?_,
    (R.hasFDerivAt.comp _ h2).const_add z, ?_, ?_⟩
  · simp [h1, hb0]
  · simp [h1, hb0, R]
  · have h3 : polarPoint a t₀ z ≠ a := sub_ne_zero.1 (h1 ▸ hb0)
    filter_upwards [eventually_ne_nhds h3] with ζ hζ
    rw [polarPoint, hR, exp_add, exp_log (div_ne_zero (sub_ne_zero.2 hζ) hb0), ← hb,
      mul_div_cancel₀ _ hb0, add_sub_cancel]

/-- **The order of a function** from its winding numbers in logarithmic coordinates. -/
theorem hasOrder_of_polarPoint {G : ℂ → ℂ} {a : ℂ} {F : ℝ × ℝ → ℂ} {s₀ t₀ : ℝ}
    (hF : ∀ z : ℝ × ℝ, s₀ < z.1 → ContinuousAt F z ∧ G (polarPoint a t₀ z) = F z) {d : ℤ}
    (hd : ∀ᶠ s in atTop, Ends.HasWinding (fun t => F (s, t)) 1 d) : HasOrder G a (-d) := by
  have h1 : Tendsto (fun r => -Real.log r / (2 * Real.pi)) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const Real.two_pi_pos
  have h2 : ∀ᶠ ζ in 𝓝[≠] a, ContinuousAt G ζ ∧ G ζ ≠ 0 := by
    filter_upwards [(h1.comp (tendsto_norm_sub_self_nhdsNE a)).eventually
      (hd.and (eventually_gt_atTop s₀)), self_mem_nhdsWithin] with ζ hζ hne
    let z : ℝ × ℝ := (-Real.log ‖ζ - a‖ / (2 * Real.pi), -arg (ζ - a) / (2 * Real.pi) - t₀)
    have hz : s₀ < z.1 := hζ.2
    have h4 : polarPoint a t₀ z = ζ := by
      have h5 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h6 : -(2 * Real.pi * ((z.1 : ℂ) + (z.2 + t₀) * I)) = log (ζ - a) := by
        rw [log]
        push_cast [z]
        field_simp
        ring
      rw [polarPoint, h6, exp_log (sub_ne_zero.2 hne), add_sub_cancel]
    obtain ⟨h5, h6⟩ := hF z hz
    obtain ⟨L, L', hLz, hL, -, he⟩ := exists_polarPoint_inverse a t₀ z
    rw [h4] at h6 hLz hL he
    refine ⟨?_, h6.trans_ne (hζ.1.1 _)⟩
    rw [← hLz] at h5 hz
    refine (h5.comp hL.continuousAt).congr ?_
    filter_upwards [he, hL.continuousAt.eventually ((Ends.isOpen_lt_fst s₀).mem_nhds hz)]
      with y h7 h8
    rw [Function.comp_apply, ← (hF _ h8).2, h7]
  obtain ⟨k, hk⟩ := exists_hasOrder h2
  have h4 := order_eq_neg_mul hk 1 (d := d) (by
    filter_upwards [h1.eventually (hd.and (eventually_gt_atTop s₀)), self_mem_nhdsWithin]
      with r hr hr0
    have h5 := hr.1.comp_mul_add (fun t => by
      beta_reduce
      rw [← (hF (_, t) hr.2).2, ← (hF (_, t + 1) hr.2).2, polarPoint_add_one]) 1 (-t₀)
    rw [Nat.cast_one, Nat.cast_one, one_mul] at h5
    convert h5 using 2 with t
    have h6 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h7 : -(2 * Real.pi * (((-Real.log r / (2 * Real.pi) : ℝ) : ℂ) +
        ((1 * t + -t₀ : ℝ) + t₀) * I)) =
          (Real.log r : ℂ) + -(((1 : ℤˣ) : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * I := by
      push_cast
      field_simp
      ring
    rw [← (hF (_, _) hr.2).2, polarPoint, h7, exp_add, ← ofReal_exp, Real.exp_log hr0])
  rwa [h4, Units.val_one, one_mul] at hk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The radial derivative** of a map in logarithmic coordinates. -/
theorem modelDeriv_polarPoint {V : ℂ → M} {a : ℂ} {t₀ : ℝ} {g : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g z)
    (hV : ∀ᶠ y in 𝓝 z, V (polarPoint a t₀ y) = g y) :
    Ends.modelDeriv V (polarPoint a t₀ z) (polarPoint a t₀ z - a) =
      (-(2 * Real.pi)⁻¹) • Ends.modelDeriv g z (1, 0) := by
  obtain ⟨L, L', hLz, hL, hL', he⟩ := exists_polarPoint_inverse a t₀ z
  have h1 : V =ᶠ[𝓝 (polarPoint a t₀ z)] g ∘ L := by
    filter_upwards [he, hL.continuousAt.eventually (hLz.symm ▸ hV)] with ζ h1 h2
    rw [Function.comp_apply, ← h2, h1]
  rw [← hLz] at hg
  have h2 := ((hg.hasMFDerivAt.comp _ hL.hasMFDerivAt).congr_of_eventuallyEq h1).mfderiv
  refine (DFunLike.congr_fun h2 (polarPoint a t₀ z - a)).trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (L (polarPoint a t₀ z))) hL').trans ?_
  have h3 : ((-(2 * Real.pi)⁻¹, 0) : ℝ × ℝ) = (-(2 * Real.pi)⁻¹) • (1, 0) := by simp
  rw [hLz, h3]
  exact (Ends.modelDeriv g z).map_smul _ _

end EmbeddedContact
