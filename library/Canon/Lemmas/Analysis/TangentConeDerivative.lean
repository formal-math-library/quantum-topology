import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Derivatives within a set are determined on the tangent cone

A continuous linear map that vanishes on the tangent cone of a set at a point is small on the
differences of points of the set.  So a derivative within the set may be replaced by any continuous
linear map that agrees with it on the tangent cone.
-/

open Filter Topology Set Asymptotics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous linear map that vanishes on the tangent cone of a set is small on the differences
of points of the set. -/
theorem ContinuousLinearMap.isLittleO_sub_of_tangentConeAt {L : E →L[ℝ] F} {s : Set E} {x : E}
    (hL : ∀ v ∈ tangentConeAt ℝ s x, L v = 0) :
    (fun y => L (y - x)) =o[𝓝[s] x] fun y => y - x := by
  refine isLittleO_iff.2 fun c hc => ?_
  by_contra h
  have := frequently_iff_neBot.1 (not_eventually.1 h)
  let 𝒰 : Ultrafilter E := .of (𝓝[s] x ⊓ 𝓟 {y | ¬‖L (y - x)‖ ≤ c * ‖y - x‖})
  have h𝒰 : (𝒰 : Filter E) ≤ _ := Ultrafilter.of_le _
  have h₁ : ∀ᶠ y in 𝒰, ¬‖L (y - x)‖ ≤ c * ‖y - x‖ := (h𝒰.trans inf_le_right) (mem_principal_self _)
  have h₂ : (𝒰 : Filter E) ≤ 𝓝[s] x := h𝒰.trans inf_le_left
  let e : E → E := fun y => ‖y - x‖⁻¹ • (y - x)
  have he : ∀ y, e y ∈ Metric.closedBall (0 : E) 1 := fun y => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : E) 1).ultrafilter_le_nhds (𝒰.map e)
    (le_principal_iff.2 (mem_map.2 (univ_mem' he)))
  have hv : Tendsto e 𝒰 (𝓝 v) := hv
  have hmem : v ∈ tangentConeAt ℝ s x := by
    refine mem_tangentConeAt_of_seq (𝒰 : Filter E) (fun y => ‖y - x‖⁻¹) (fun y => y - x) ?_ ?_ hv
    · have : Tendsto (fun y => y - x) (𝒰 : Filter E) (𝓝 (x - x)) :=
        (tendsto_id.mono_left (h₂.trans nhdsWithin_le_nhds)).sub_const x
      rwa [sub_self] at this
    · filter_upwards [h₂ self_mem_nhdsWithin] with y hy
      rwa [add_sub_cancel]
  have hlim : Tendsto (fun y => ‖L (e y)‖) 𝒰 (𝓝 ‖L v‖) := ((L.continuous.tendsto v).comp hv).norm
  have hcv : c ≤ ‖L v‖ := by
    refine ge_of_tendsto hlim (h₁.mono fun y hy => ?_)
    have hy0 : 0 < ‖y - x‖ := by
      refine norm_pos_iff.2 fun h0 => hy ?_
      rw [h0, map_zero, norm_zero, norm_zero, mul_zero]
    rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hy0]
    exact (not_le.1 hy).le
  exact hc.not_ge (hcv.trans_eq (by rw [hL v hmem, norm_zero]))

/-- A derivative within a set may be replaced by any continuous linear map that agrees with it on
the tangent cone. -/
theorem HasFDerivWithinAt.congr_of_tangentConeAt {f : E → F} {L L' : E →L[ℝ] F} {s : Set E} {x : E}
    (h : HasFDerivWithinAt f L s x) (hL : ∀ v ∈ tangentConeAt ℝ s x, L v = L' v) :
    HasFDerivWithinAt f L' s x := by
  have h' := ContinuousLinearMap.isLittleO_sub_of_tangentConeAt (L := L - L') (s := s) (x := x)
    fun v hv => sub_eq_zero.2 (hL v hv)
  refine .of_isLittleO ((h.isLittleO.add h').congr_left fun y => ?_)
  simp only [sub_apply]
  abel
