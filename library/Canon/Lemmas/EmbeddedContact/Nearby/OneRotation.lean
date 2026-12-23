/-
The rotation number along a path of nondegenerate linear flows.
-/
import Canon.Lemmas.EmbeddedContact.Flat.LoopIndex
import Canon.Lemmas.EmbeddedContact.Flat.NearLinear
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding

/-!
# One rotation number

Almost complex structures near a closed orbit whose linearised flows lie on a path of nondegenerate
flows have the same rotation number, and all covers of the orbit are nondegenerate for them.

## Main result

* `EmbeddedContact.Flat.exists_hasRotation`
-/

open Complex EmbeddedContact.Ends Manifold3
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

/-- **One rotation number** for all structures whose linearised flows lie on a path of nondegenerate
flows. -/
theorem exists_hasRotation {T : ℝ} (hT : 0 < T) {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    (hB' : ∀ τ, IsNondegenerateLoop T fun t => B (τ, t)) : ∃ θ,
      ∀ K, IsTubeStructure K → (∃ τ, ∀ t, normalTerm K t = T • B (τ, T * t)) →
        HasRotation K θ ∧ ∀ N, IsNondegenerateTube N K := by
  choose Φ h0 hΦ using fun τ => Ends.exists_linearFlow (hB' τ).contDiff.continuous
  have hc (τ : ℝ) : Continuous (Φ τ) := continuous_iff_continuousAt.2 fun t => (hΦ τ t).continuousAt
  have hS (τ : ℝ) : IsSymmetricLoop fun t => T • B (τ, T * t) := by
    refine ⟨((hB' τ).contDiff.comp (contDiff_const.mul contDiff_id)).const_smul T, fun t => ?_,
      fun t v w => ?_⟩
    · simp only [mul_add, mul_one]
      exact congrArg (T • ·) ((hB' τ).periodic (T * t))
    · rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, (hB' τ).inner_right]
  have hΨ0 (τ : ℝ) : Φ τ (T * 0) = ContinuousLinearMap.id ℝ ℂ := by rw [mul_zero, h0]
  have hΨ (τ t : ℝ) : HasDerivAt (fun t => Φ τ (T * t)) (I • (T • B (τ, T * t)).comp
      (Φ τ (T * t))) t := by
    refine ((hΦ τ (T * t)).scomp t ((hasDerivAt_id t).const_mul T)).congr_deriv ?_
    rw [mul_one, smul_comm]
    rfl
  have hn (τ : ℝ) (k : ℕ) (hk : 0 < k) (v : ℂ) (hv : Φ τ (T * k) v = v) : v = 0 := by
    have h1 := (hB' τ).eq_zero_of_apply_eq hT (w := fun t => Φ τ t v) (fun t =>
      ((hΦ τ t).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)) hk
    simpa [h0, mul_comm (k : ℝ), hv] using h1
  have hi (τ : ℝ) (k : ℕ) (hk : 0 < k) :
      conleyZehnderIndex (fun t => Φ τ (T * t)) k = conleyZehnderIndex (Φ 0) (k * T) := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hinj (t : ℝ) : Function.Injective (Φ τ t) := by
      have h1 := injective_flow (hS τ) (hΨ0 τ) (hΨ τ) (t / T)
      rwa [mul_div_cancel₀ _ hT.ne'] at h1
    rw [← conleyZehnderIndex_eq_of_isNondegenerateLoop hT hB hB' h0 hΦ hk τ 0,
      ← conleyZehnderIndex_comp_mul (hc τ) hinj (mul_pos hk' hT),
      ← conleyZehnderIndex_comp_mul (Φ := fun t => Φ τ (T * t)) (by fun_prop)
        (fun t => hinj (T * t)) hk']
    exact congrArg (conleyZehnderIndex · 1) (funext fun t => congrArg (Φ τ) (by ring))
  obtain ⟨θ, hθ⟩ := exists_conleyZehnderIndex_eq_floor_add_ceil (hS 0) (hΨ0 0) (hΨ 0) (hn 0)
  refine ⟨θ, fun K hK ⟨τ, hτ⟩ => ?_⟩
  have h1 (t : ℝ) : HasDerivAt (fun t => Φ τ (T * t)) (I • (normalTerm K t).comp (Φ τ (T * t))) t :=
    hτ t ▸ hΨ τ t
  exact ⟨⟨fun t => Φ τ (T * t), hΨ0 τ, h1, fun k hk => by rw [hi τ k hk, ← hi 0 k hk, hθ k hk]⟩,
    fun N m hm _ h => injective_loopOperator_pulledBack hK (hΨ0 τ) h1 (hn τ m hm) h⟩

end EmbeddedContact.Flat
