/-
Smooth Riemannian metrics exist on manifolds modelled on finite-dimensional spaces.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of Riemannian metrics

The energy of a disc is measured by a Riemannian metric on the symmetric product.  On a
σ-compact Hausdorff manifold modelled on a finite-dimensional normed space, an inner product of
the model pulled back by the charts and glued by a partition of unity gives one.

## Main results

* `FloerAnalysis.exists_riemannianMetric`: such a metric exists.
* `FloerAnalysis.exists_riemannianMetric_of_modelWithCorners`: so it does with boundary or corners.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The symmetric positive definite forms on the model space. -/
private def positiveForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] E →L[ℝ] ℝ) :=
  {B | (∀ v w, B v w = B w v) ∧ ∀ v, v ≠ 0 → 0 < B v v}

omit [FiniteDimensional ℝ E] in
/-- The positive definite forms are convex. -/
private theorem convex_positiveForms : Convex ℝ (positiveForms E) := by
  intro B ⟨hs, hp⟩ B' ⟨hs', hp'⟩ a b ha hb hab
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp [hs v w, hs' v w]
  · have h1 := hp v hv
    have h2 := hp' v hv
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp_all
    · positivity

/-- The model space has a positive definite form. -/
private theorem exists_mem_positiveForms : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B ∈ positiveForms E := by
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨(innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap,
    fun v w => ?_, fun v hv => ?_⟩
  · simp [ContinuousLinearMap.bilinearComp_apply, real_inner_comm]
  · simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply]
    exact real_inner_self_pos.2 fun h => hv (e.injective (by rw [h, map_zero]))

/-- The unit ball of a positive definite form is bounded. -/
private theorem isVonNBounded_setOf_lt_one {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B ∈ positiveForms E) :
    Bornology.IsVonNBounded ℝ {v : E | B v v < 1} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (Bornology.isVonNBounded_singleton (0 : E)).subset fun v _ => Subsingleton.elim v 0
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]⟩
  obtain ⟨v₁, hv₁, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
    (B.continuous.clm_apply continuous_id).continuousOn
  have hm : 0 < B v₁ v₁ := hB.2 v₁ fun h => by simp [h] at hv₁
  refine (NormedSpace.isVonNBounded_closedBall ℝ E (Real.sqrt (B v₁ v₁)⁻¹)).subset fun v hv => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [Real.sqrt_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 by
    simp [norm_smul, inv_mul_cancel₀ hn.ne'])
  simp only [id, map_smul, _root_.smul_apply, smul_eq_mul, mem_ofPred_eq] at h hv
  rw [← one_div, le_div_iff₀ hm]
  have h' : B v₁ v₁ * ‖v‖ ^ 2 ≤ B v v := by
    rw [← le_div_iff₀ (by positivity)]
    calc B v₁ v₁ ≤ _ := h
      _ = B v v / ‖v‖ ^ 2 := by field_simp
  linarith

section Corners

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A σ-compact Hausdorff manifold, with boundary or corners, modelled on a finite-dimensional space
has a smooth Riemannian metric. -/
theorem exists_riemannianMetric_of_modelWithCorners [T2Space M] [SigmaCompactSpace M] :
    Nonempty (ContMDiffRiemannianMetric I ∞ E fun p : M => TangentSpace I p) := by
  obtain ⟨Q, hQs, hQp⟩ := exists_mem_positiveForms (E := E)
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ f : M → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          y (f y)) U ∧ ∀ y ∈ U, f y ∈ positiveForms E := by
    intro x₀
    set e := trivializationAt E (TangentSpace I) x₀ with he
    set c : M → E →L[ℝ] E := fun y => e.continuousLinearMapAt ℝ y with hc
    refine ⟨(chartAt H x₀).source, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      fun y => Q.bilinearComp (c y) (c y), ?_, fun y hy => ⟨fun v w => ?_, fun v hv => ?_⟩⟩
    · rw [Trivialization.contMDiffOn_section_iff
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀)
        (chartAt H x₀).open_source (fun z hz => by simpa [hom_trivializationAt_baseSet] using hz)]
      refine (contMDiffOn_const (c := Q)).congr (fun z hz => ?_)
      have hz' : z ∈ e.baseSet := hz
      ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hc,
        Trivialization.linearMapAt_apply, TangentSpace, hz, ← he,
        ContinuousLinearMap.bilinearComp_apply]
      exact congrArg₂ (fun a b => Q a b) (e.continuousLinearMapAt_symmL hz' v)
        (e.continuousLinearMapAt_symmL hz' w)
    · simp only [ContinuousLinearMap.bilinearComp_apply]
      exact hQs _ _
    · simp only [ContinuousLinearMap.bilinearComp_apply]
      refine hQp _ fun h0 => hv ?_
      have h := e.symmL_continuousLinearMapAt (R := ℝ) (show y ∈ e.baseSet from hy) v
      change e.continuousLinearMapAt ℝ y v = 0 at h0
      rw [← h, h0, map_zero]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (fun _ => positiveForms E) (fun _ => convex_positiveForms) hloc
  exact ⟨⟨fun x => s x, fun x v w => (hs x).1 v w, fun x v hv => (hs x).2 v hv,
    fun x => isVonNBounded_setOf_lt_one (E := E) (hs x), s.contMDiff⟩⟩

end Corners

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A σ-compact Hausdorff manifold modelled on a finite-dimensional space has a smooth Riemannian
metric. -/
theorem exists_riemannianMetric [T2Space M] [SigmaCompactSpace M] :
    Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun p : M => TangentSpace 𝓘(ℝ, E) p) :=
  exists_riemannianMetric_of_modelWithCorners

end FloerAnalysis
