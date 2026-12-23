/-
Elementary properties of holomorphic half-cylinders near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Half-cylinders near a closed orbit

A holomorphic half-cylinder over a cover of a closed orbit, composed with a holomorphic function of
the plane, is holomorphic in the coordinates of the orbit itself.

## Main results

* `EmbeddedContact.Ends.IsHalfCylinder.map_add_int`: the period.
* `EmbeddedContact.Ends.IsHalfCylinder.comp_holomorphic`
-/

open Complex Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {u : ℝ × ℝ → ℝ × ℝ × ℂ} {d : ℕ} {s₀ : ℝ}

theorem IsHalfCylinder.mono {s₁ : ℝ} (h : IsHalfCylinder K s₀ u) (hs : s₀ ≤ s₁) :
    IsHalfCylinder K s₁ u where
  contDiffOn := h.contDiffOn.mono fun _ hz => hs.trans_lt hz
  holomorphic z hz := h.holomorphic z (hs.trans_lt hz)
  map_add_one s t hs' := h.map_add_one s t (hs.trans_lt hs')
  tendsto := h.tendsto

theorem IsHalfCylinder.map_add_int (h : IsHalfCylinder K s₀ u) (z : ℝ × ℝ) (k : ℤ)
    (hz : s₀ < z.1) : u (z + (0, (k : ℝ))) = u z + (0, (k : ℝ), 0) := by
  have h1 : Function.Periodic (fun t => u (z.1, t) - (0, t, 0)) 1 := fun t => by
    simp only [h.map_add_one z.1 t hz]
    ext <;> simp
  have h2 := h1.int_mul k z.2
  rw [mul_one] at h2
  have h3 : z + (0, (k : ℝ)) = (z.1, z.2 + k) := by ext <;> simp
  rw [h3, ← sub_eq_zero, ← sub_eq_zero.2 h2]
  ext <;> simp
  ring

/-- A half-cylinder over a cover of the orbit in the coordinates of the orbit. -/
theorem IsHalfCylinder.fderiv_stretch (hK : IsTubeStructure K) (hd : 0 < d)
    (hu : IsHalfCylinder (pulledBack d K) s₀ u) {z : ℝ × ℝ} (hz : s₀ < z.1) :
    stretch d (fderiv ℝ u z (0, 1)) = K (stretch d (u z)).2 (stretch d (fderiv ℝ u z (1, 0))) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 := eq_neg_of_add_eq_zero_left (hu.holomorphic z hz)
  rw [h1, pulledBack_apply, Int.cast_natCast, map_neg, stretch_stretch_inv hd', map_neg]
  exact (neg_eq_iff_eq_neg.2 (hK.apply_apply _ _)).symm

/-- A half-cylinder after a holomorphic function of the plane. -/
theorem IsHalfCylinder.comp_holomorphic (hK : IsTubeStructure K) (hd : 0 < d)
    (hu : IsHalfCylinder (pulledBack d K) s₀ u) {V : Set ℂ} (hV : IsOpen V) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w V) (h0 : ∀ ζ ∈ V, s₀ < (w ζ).re) {f : ℂ → ℝ × ℝ × ℂ}
    (hf : ∀ ζ, f ζ = stretch d (u ((w ζ).re, (w ζ).im))) :
    ContDiffOn ℝ ∞ f V ∧ ∀ ζ ∈ V, fderiv ℝ f ζ I = K (f ζ).2 (fderiv ℝ f ζ 1) := by
  have hU : IsOpen {z : ℝ × ℝ | s₀ < z.1} := isOpen_lt continuous_const continuous_fst
  obtain rfl := funext hf
  refine ⟨(stretch (d : ℝ)).contDiff.comp_contDiffOn (hu.contDiffOn.comp
    (Complex.equivRealProdCLM.contDiff.comp_contDiffOn
      ((hw.contDiffOn hV).restrict_scalars ℝ)) h0), fun ζ hζ => ?_⟩
  have h1 : HasFDerivAt u (fderiv ℝ u ((w ζ).re, (w ζ).im)) ((w ζ).re, (w ζ).im) :=
    ((hu.contDiffOn.contDiffAt (hU.mem_nhds (h0 ζ hζ))).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hw.differentiableAt (hV.mem_nhds hζ)).hasDerivAt.complexToReal_fderiv
  have h3 := ((stretch (d : ℝ)).hasFDerivAt.comp ζ (h1.comp ζ
    (Complex.equivRealProdCLM.hasFDerivAt.comp ζ h2))).fderiv
  have h4 (v : ℂ) : fderiv ℝ (fun ζ => stretch d (u ((w ζ).re, (w ζ).im))) ζ v =
      (deriv w ζ * v).re • stretch d (fderiv ℝ u ((w ζ).re, (w ζ).im) (1, 0)) +
        (deriv w ζ * v).im • stretch d (fderiv ℝ u ((w ζ).re, (w ζ).im) (0, 1)) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine (DFunLike.congr_fun h3 v).trans ?_
    simp
  rw [h4, h4, hu.fderiv_stretch hK hd (h0 ζ hζ), map_add, map_smul, map_smul, hK.apply_apply]
  simp
  abel

/-- Points of the punctured disc as points of a half-cylinder. -/
theorem exists_exp_eq {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) : ∃ s t : ℝ, 0 < s ∧
    Complex.exp (-(2 * Real.pi * (s + t * I))) = ζ := by
  have h1 : ζ ≠ 0 := hζ.2
  refine ⟨-Real.log ‖ζ‖ / (2 * Real.pi), -arg ζ / (2 * Real.pi), ?_, ?_⟩
  · exact div_pos (neg_pos.2 (Real.log_neg (norm_pos_iff.2 h1) (mem_ball_zero_iff.1 hζ.1)))
      Real.two_pi_pos
  · conv_rhs => rw [← Complex.exp_log h1, Complex.log]
    congr 1
    push_cast
    have := Real.pi_ne_zero
    field_simp
    ring

end EmbeddedContact.Ends
