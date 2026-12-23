/-
The rotation number of a closed orbit in two charts.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlanarIndex
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartTransition

/-!
# The rotation number in two charts

A change of coordinates near a closed orbit takes the linear flow across the orbit in one chart to
that in the other. The rotation numbers differ by the number of turns of one frame in the other.

## Main results

* `EmbeddedContact.Ends.IsTransition.hasDerivAt`: the linear equations.
* `EmbeddedContact.Ends.IsTransition.eq_add_of_hasWinding`: the rotation numbers.
-/

open Complex Filter Function Manifold3 Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {δ c θ θ' : ℝ} {G : ℝ → ℂ}
  {τ : ℝ × ℂ → ℝ × ℝ × ℂ}

/-- The change of coordinates takes the solutions of one linear equation to those of the other. -/
theorem IsTransition.hasDerivAt (h : IsTransition K K' δ c G τ) (hδ : 0 < δ)
    (hK : IsTubeStructure K) (hK' : IsTubeStructure K') {w : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt w (I * normalTerm K' t (w t)) t) :
    HasDerivAt (fun t => G t * w t) (I * normalTerm K (t + c) (G t * w t)) t := by
  have h0 : ContDiffAt ℝ ∞ τ (t, 0) := h.contDiffAt _ (by simpa using hδ)
  have h1 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (t, 0)) (t, 0) :=
    ((h0.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fderiv ℝ τ) (t, 0)
  have h2 : D (0, w t) (1, 0) = D (1, 0) (0, w t) :=
    h0.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out) _ _
  have h3 : HasDerivAt (fun t => fderiv ℝ τ (t, 0)) (D (1, 0)) t :=
    h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  have h4 : HasDerivAt (fun t => fderiv ℝ τ (t, 0) (0, w t))
      (D (1, 0) (0, w t) + fderiv ℝ τ (t, 0) (0, I * normalTerm K' t (w t))) t :=
    h3.clm_apply ((hasDerivAt_const t (0 : ℝ)).prodMk hw)
  have h5 := ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasFDerivAt.comp_hasDerivAt t h4
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun t => (h.fderiv_zero t (0, w t)).symm)
  have hk {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K) (q : ℝ × ℂ) :
      HasFDerivAt (fun q => (K q (1, 0, 0)).2) (fderiv ℝ (fun q => (K q (1, 0, 0)).2) q) q :=
    ((hK.contDiff.clm_apply contDiff_const).snd.differentiable (by simp) q).hasFDerivAt
  have h6 := (h1.clm_apply (hk hK' (t, 0))).snd.snd
  have h7 := ((hk hK (τ (t, 0)).2).comp (t, 0) (h0.differentiableAt (by simp)).hasFDerivAt.snd).snd
  have h8 := h6.unique (h7.congr_of_eventuallyEq ?_)
  · have h9 := DFunLike.congr_fun h8 (0, w t)
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_snd', hK'.apply_height, h.map_zero, Prod.snd_add, h.fderiv_zero,
      hK.fderiv_field, hK'.fderiv_field, h2] at h9 ⊢
    rw [← h9, add_comm]
  · filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ)] with q hq
    exact h.fderiv_field q hq

/-- The indices of all covers determine the rotation number. -/
theorem eq_of_forall_floor_add_ceil_eq {x y : ℝ}
    (h : ∀ k : ℕ, 0 < k → ⌊k * x⌋ + ⌈k * x⌉ = ⌊k * y⌋ + ⌈k * y⌉) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this (fun k hk => (h k hk).symm) (le_of_not_ge hxy)).symm
  by_contra! hne
  have h1 : 0 < y - x := sub_pos.2 (hxy.lt_of_ne hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (y - x)⁻¹
  have h2 : k * x + 1 ≤ k * y := by
    have := (inv_lt_iff_one_lt_mul₀ h1).1 hk
    linarith
  have h3 := Int.floor_le_floor h2
  have h4 := Int.ceil_le_ceil h2
  rw [Int.floor_add_one] at h3
  rw [Int.ceil_add_one] at h4
  have h5 := h k (Nat.cast_pos.1 ((inv_pos.2 h1).trans hk))
  lia

/-- **The rotation number** after a change of coordinates. -/
theorem IsTransition.eq_add_of_hasWinding (h : IsTransition K K' δ c G τ) (hδ : 0 < δ)
    (hK : IsTubeStructure K) (hK' : IsTubeStructure K') (hθ : HasRotation K θ)
    (hθ' : HasRotation K' θ') {m : ℤ} (hm : ∀ k : ℕ, HasWinding G k (k * m)) : θ = θ' + m := by
  obtain ⟨Φ, h0, hΦ, hθ⟩ := hθ
  obtain ⟨Φ', h0', hΦ', hθ'⟩ := hθ'
  have h1 (t : ℝ) (v : ℂ) : G t * Φ' t (((G 0)⁻¹ • Φ c) v) = Φ (t + c) v := by
    have h2 := eq_zero_of_apply_eq_zero (μ := 0) (t := c) hK.isSymmetricLoop
      (x := fun t => G (t - c) * Φ' (t - c) (((G 0)⁻¹ • Φ c) v) - Φ t v) (fun t => ?_) ?_
    · simpa [sub_eq_zero] using congrFun h2 (t + c)
    · have h3 := h.hasDerivAt hδ hK hK' (w := fun t => Φ' t (((G 0)⁻¹ • Φ c) v)) (t := t - c)
        (by simpa using hasDerivAt_flow_apply hΦ' (((G 0)⁻¹ • Φ c) v) (t - c))
      refine ((h3.comp_sub_const t c).sub (hasDerivAt_flow_apply hΦ v t)).congr_deriv ?_
      simp [mul_sub]
    · simp [h0', h.ne_zero]
  refine eq_of_forall_floor_add_ceil_eq fun k hk => ?_
  have h2 := conleyZehnderIndex_eq_sub (Φ := Φ) (Φ' := Φ') (T := k)
    (continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt)
    (injective_flow hK.isSymmetricLoop h0 hΦ) k.cast_nonneg
    (fun t v => flow_add_intCast hK.isSymmetricLoop h0 hΦ t k v) (hm k) h1
  rw [hθ k hk, hθ' k hk] at h2
  have h3 : (k : ℝ) * (θ' + m) = k * θ' + ((k * m : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h3, Int.floor_add_intCast, Int.ceil_add_intCast]
  lia

end EmbeddedContact.Ends
