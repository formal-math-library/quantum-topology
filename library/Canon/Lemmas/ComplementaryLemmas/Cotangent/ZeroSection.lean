/-
The zero section of a cotangent bundle is a closed Lagrangian submanifold.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The zero section of a cotangent bundle

## Main results

* `ComplementaryLemmas.isLagrangianEmbedding_zeroSection`: the zero section is a Lagrangian submanifold.
* `ComplementaryLemmas.isClosed_range_zeroSection`: it is closed.
-/

open Set Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

/-- The derivative of a map in other linear coordinates on the model space. -/
theorem hasMFDerivAt_transContinuousLinearEquiv {E E' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H G M N : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N] (e : E ≃L[ℝ] E') {f : M → N} {x : M}
    {f' : E →L[ℝ] F} (h : HasMFDerivAt I J f x f') :
    HasMFDerivAt (I.transContinuousLinearEquiv e) J f x (f'.comp (e.symm : E' →L[ℝ] E)) := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  have h2 : HasFDerivWithinAt (writtenInExtChartAt I J x f ∘ e.symm)
      (f'.comp (e.symm : E' →L[ℝ] E)) (e '' range I) (e (extChartAt I x x)) := by
    refine HasFDerivWithinAt.comp (t := range I) _ ?_ e.symm.hasFDerivWithinAt ?_
    · rwa [e.symm_apply_apply]
    · rintro _ ⟨y, hy, rfl⟩
      rwa [e.symm_apply_apply]
  exact h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The zero section is smooth. -/
theorem contMDiff_cotangent_zeroSection : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    fun y : M => (⟨y, 0⟩ : CotangentBundle I M) :=
  Bundle.contMDiff_zeroSection ℝ fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x

/-- The derivative of the zero section. -/
theorem hasMFDerivAt_zeroSection (x : M) : HasMFDerivAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (fun y => (⟨y, 0⟩ : CotangentBundle I M)) x
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E →L[ℝ] ℝ)) := by
  refine ⟨contMDiff_cotangent_zeroSection.continuous.continuousAt, ?_⟩
  have h1 : ∀ z ∈ (extChartAt I x).target, writtenInExtChartAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x
      (fun y => (⟨y, 0⟩ : CotangentBundle I M)) z = (z, 0) := fun z hz => by
    refine Prod.ext ((extChartAt I x).right_inv hz) (ContinuousLinearMap.ext fun v => ?_)
    refine (covectorInChart_eq_tangentCoordChange I _ ?_ v).trans rfl
    exact (extChartAt_source I x).subset ((extChartAt I x).map_target hz)
  refine HasFDerivWithinAt.congr_of_eventuallyEq
    ((hasFDerivWithinAt_id _ _).prodMk (hasFDerivWithinAt_const 0 _ _)) ?_
      (h1 _ (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz using h1 z hz

/-- The zero section is closed. -/
theorem isClosed_range_zeroSection :
    IsClosed (range fun y : M => (⟨y, 0⟩ : CotangentBundle I M)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  set φ := chartAt (ModelProd H (E →L[ℝ] ℝ)) p
  have h1 : φ p ∈ {z : ModelProd H (E →L[ℝ] ℝ) | z.2 ≠ 0} := fun h => by
    have h1 : (p.2 : E →L[ℝ] ℝ) = 0 := (covectorInChart_self (I := I) p.proj _).symm.trans h
    exact hp ⟨p.proj, congrArg (Bundle.TotalSpace.mk p.proj) h1.symm⟩
  have h2 : IsOpen {z : ModelProd H (E →L[ℝ] ℝ) | z.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  filter_upwards [(φ.continuousAt (mem_chart_source _ p)).preimage_mem_nhds (h2.mem_nhds h1),
    chart_source_mem_nhds (ModelProd H (E →L[ℝ] ℝ)) p] with q hq hq1
  rintro ⟨y, rfl⟩
  refine hq (ContinuousLinearMap.ext fun v => ?_)
  exact covectorInChart_eq_tangentCoordChange I _ (mem_chartAt_cotangentBundle_source I |>.1 hq1) v

/-- **The zero section is Lagrangian.** -/
theorem isLagrangianEmbedding_zeroSection [FiniteDimensional ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (cotangentSymplecticForm I M).IsLagrangianEmbedding (I.transContinuousLinearEquiv e)
      fun y : M => (⟨y, 0⟩ : CotangentBundle I M) := by
  have h (x : M) :=
    (hasMFDerivAt_transContinuousLinearEquiv e (hasMFDerivAt_zeroSection (I := I) x)).mfderiv
  refine ⟨⟨?_, ?_, fun x => ?_⟩, ?_, fun x v w => ?_⟩
  · exact Function.LeftInverse.isEmbedding (f := Bundle.TotalSpace.proj) (fun _ => rfl)
      (FiberBundle.continuous_proj _ _) contMDiff_cotangent_zeroSection.continuous
  · exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left e).2
      contMDiff_cotangent_zeroSection
  · rw [h]
    exact fun v w hvw => e.symm.injective (congrArg Prod.fst hvw)
  · have h1 : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
        Subspace.dual_finrank_eq
    rw [Module.finrank_prod, h1, e.toLinearEquiv.finrank_eq, two_mul]
  · rw [h]
    refine (cotangentSymplecticForm_apply _ (e.symm v, 0) (e.symm w, 0)).trans ?_
    exact sub_self 0

end ComplementaryLemmas
