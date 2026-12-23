import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strict differentiability on convex sets

A map that is strictly differentiable within a convex set of a finite-dimensional space, at each
point of a part of it, is of class `C¹` there.

## Main results

* `Canon.contDiffOn_of_strictWithin`: this statement.
-/

open Asymptotics Filter Metric Set
open scoped Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S : Set E} {u : E → F} {x : E}

/-- Near a point, the strict differentials of a map within a convex set agree with that at the
point, up to a small factor, in the directions of the set. -/
theorem StrictWithin.exists_norm_sub_le (hS : Convex ℝ S) {A : E →L[ℝ] F}
    (hA : StrictWithin u A S x) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y ∈ S ∩ ball x r, ∀ B : E →L[ℝ] F, StrictWithin u B S y → ∀ a ∈ S,
      ‖B (a - y) - A (a - y)‖ ≤ η * ‖a - y‖ := by
  obtain ⟨r, hr, h⟩ := hA.approx (half_pos hη)
  refine ⟨r, hr, fun y hy B hB a ha => ?_⟩
  obtain ⟨r', hr', h'⟩ := hB.approx (half_pos hη)
  have hc : Tendsto (fun s : ℝ => y + s • (a - y)) (𝓝[>] 0) (𝓝 y) := by
    have h : Continuous fun s : ℝ => y + s • (a - y) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs := (hc.eventually (ball_mem_nhds y hr')).and
    ((hc.eventually (isOpen_ball.mem_nhds hy.2)).and (Ioo_mem_nhdsGT one_pos))
  obtain ⟨s, h₁, h₂, h₀, hs⟩ := hs.exists
  have hb : y + s • (a - y) ∈ S := hS.add_smul_sub_mem hy.1 ha ⟨h₀.le, hs.le⟩
  have e₁ := h _ ⟨hb, h₂⟩ y hy
  have e₂ := h' _ ⟨hb, h₁⟩ y ⟨hy.1, mem_ball_self hr'⟩
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg h₀.le] at e₁ e₂
  have e : s • (B (a - y) - A (a - y)) = (u (y + s • (a - y)) - u y - s • A (a - y)) -
      (u (y + s • (a - y)) - u y - s • B (a - y)) := by
    rw [smul_sub]
    abel
  refine le_of_mul_le_mul_left ?_ h₀
  calc s * ‖B (a - y) - A (a - y)‖ = ‖s • (B (a - y) - A (a - y))‖ := by
        rw [norm_smul, Real.norm_of_nonneg h₀.le]
    _ ≤ η / 2 * (s * ‖a - y‖) + η / 2 * (s * ‖a - y‖) :=
      e ▸ (norm_sub_le _ _).trans (add_le_add e₁ e₂)
    _ = s * (η * ‖a - y‖) := by ring

/-- A map that is strictly differentiable within a convex set `S`, at each point of a part `T` of
it, is of class `C¹` on `T`. -/
theorem contDiffOn_of_strictWithin [FiniteDimensional ℝ E] {T : Set E} (hS : Convex ℝ S)
    (hT : T ⊆ S) (h : ∀ x ∈ T, ∃ A : E →L[ℝ] F, StrictWithin u A S x) : ContDiffOn ℝ 1 u T := by
  choose! A hA using h
  have hdir : ∀ a ∈ S, ContinuousOn (fun y => A y (a - y)) T := fun a ha x hx => by
    have hc : Tendsto (fun y => a - y) (𝓝[T] x) (𝓝 (a - x)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    have ho : (fun y => A y (a - y) - A x (a - y)) =o[𝓝[T] x] fun y => a - y :=
      isLittleO_iff.2 fun η hη => by
        obtain ⟨r, hr, h⟩ := (hA x hx).exists_norm_sub_le hS hη
        filter_upwards [inter_mem_nhdsWithin T (ball_mem_nhds x hr)] with y hy
        exact h y ⟨hT hy.1, hy.2⟩ _ (hA y hy.1) a ha
    simpa [ContinuousWithinAt] using ((isLittleO_one_iff ℝ).1 (ho.trans_isBigO
      (hc.isBigO_one ℝ))).add (((A x).continuous.tendsto _).comp hc)
  have hspan : ∀ v ∈ vectorSpan ℝ S, ContinuousOn (fun y => A y v) T := fun v hv => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ((hdir a ha).sub (hdir b hb)).congr fun y _ => by simp [← map_sub]
    · simpa using continuousOn_const
    · exact fun v w _ _ hv hw => (hv.add hw).congr fun y _ => map_add _ _ _
    · exact fun c v _ hv => (hv.const_smul c).congr fun y _ => map_smul _ _ _
  obtain ⟨P, hP⟩ := (vectorSpan ℝ S).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let π : E →L[ℝ] E := ((vectorSpan ℝ S).subtype ∘ₗ P).toContinuousLinearMap
  have hπ : ∀ v ∈ vectorSpan ℝ S, π v = v := fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨v, hv⟩)
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2 fun x hx => ⟨T, ?_, by simp,
    fun y => (A y).comp π, fun y hy => ?_, ?_⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · have hs : StrictWithin u ((A y).comp π) S y := .of_approx fun η hη => by
      obtain ⟨r, hr, h⟩ := (hA y hy).approx hη
      refine ⟨r, hr, fun a ha b hb => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hπ (a - b) (vsub_mem_vectorSpan ℝ ha.1 hb.1)]
      exact h a ha b hb
    have hd : HasFDerivWithinAt u ((A y).comp π) S y :=
      HasFDerivAtFilter.mono hs (prod_mono le_rfl (pure_le_nhdsWithin (hT hy)))
    exact hd.mono hT
  · exact contDiffOn_zero.2 (continuousOn_clm_apply.2 fun w => hspan (π w) (P w).2)

end Canon
