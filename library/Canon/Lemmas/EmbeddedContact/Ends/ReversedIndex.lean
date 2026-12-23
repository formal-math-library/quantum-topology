/-
The Conley–Zehnder index of a reversed closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PlaneFlow

/-!
# The index of the reversed orbit

Backwards in time each vector turns by minus the turns of its preimage, so that the Conley–Zehnder
index changes its sign.

## Main results

* `EmbeddedContact.Ends.conleyZehnderIndex_neg`
-/

open Complex Manifold3 Metric Set
open scoped Pointwise

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- Backwards in time a vector turns by minus the turns of its preimage. -/
theorem turns_neg (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    turns (fun t => Φ (-t)) k (Φ k w) = -turns Φ k w := by
  obtain ⟨φ, hφ, h⟩ := exists_argument (v := w) k.cast_nonneg
    (fun t _ => (hΦ t).continuousAt.continuousWithinAt) fun t _ h =>
      hw (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  have hk (t : ℝ) (ht : t ∈ Icc 0 (k : ℝ)) : (k : ℝ) - t ∈ Icc 0 (k : ℝ) :=
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  rw [turns_eq k.cast_nonneg (φ := fun t => φ (k - t))
    (hφ.comp (by fun_prop) hk) fun t ht => ?_, turns_eq k.cast_nonneg hφ h]
  · simp only [sub_self, sub_zero]
    ring
  · obtain ⟨r, hr, e⟩ := h _ (hk t ht)
    refine ⟨r, hr, ?_⟩
    rw [← e, sub_eq_neg_add]
    exact (flow_add_intCast hS h0 hΦ (-t) k w).symm

/-- **The Conley–Zehnder index of the reversed orbit.** -/
theorem conleyZehnderIndex_neg (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (k : ℕ) :
    conleyZehnderIndex (fun t => Φ (-t)) k = -conleyZehnderIndex Φ k := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  have hne {z : ℂ} (hz : z ≠ 0) (t : ℝ) : Φ t z ≠ 0 := fun h =>
    hz (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  have hs : turns (fun t => Φ (-t)) k '' sphere 0 1 = -(turns Φ k '' sphere 0 1) := by
    have h1 {z : ℂ} (hz : z ≠ 0) : (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz)
    have h2 {z : ℂ} (hz : z ≠ 0) : ‖z‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hz)
    ext x
    rw [mem_neg]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : v ≠ 0 := ne_of_mem_sphere hv one_ne_zero
      have hv1 : Φ k (Φ (-k) v) = v := by
        have := flow_add_intCast hS h0 hΦ k (-k) v
        simpa [h0] using this.symm
      refine ⟨_, h1 (hne hv0 (-k)), ?_⟩
      rw [turns_smul k.cast_nonneg hc.continuousOn (fun t _ => hne (hne hv0 _) t)
        (h2 (hne hv0 _)), ← neg_eq_iff_eq_neg, ← turns_neg hS h0 hΦ k (hne hv0 _), hv1]
    · rintro ⟨w, hw, h⟩
      have hw0 : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
      refine ⟨_, h1 (hne hw0 k), ?_⟩
      rw [turns_smul (Φ := fun t => Φ (-t)) k.cast_nonneg (hc.comp continuous_neg).continuousOn
        (fun t _ => hne (hne hw0 _) _) (h2 (hne hw0 _)), turns_neg hS h0 hΦ k hw0, h, neg_neg]
  have h1 := Real.sInf_def (turns Φ k '' sphere 0 1)
  have h2 := Real.sInf_def (-(turns Φ k '' sphere 0 1))
  rw [neg_neg] at h2
  rw [conleyZehnderIndex, conleyZehnderIndex, hs, h2, h1, Int.floor_neg, Int.floor_neg]
  ring

end EmbeddedContact.Ends
