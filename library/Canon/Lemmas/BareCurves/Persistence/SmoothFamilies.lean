/-
Solutions of linear equations, and differentials, in smooth families.
-/
import Canon.Lemmas.BareCurves.Linear.FamilyEquation
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Smooth families of solutions and of differentials

## Main results

* `BareCurves.contMDiffAt_of_clm_apply`, `BareCurves.contMDiffAt_of_field_apply`: solutions of
  injective linear equations are smooth.
* `BareCurves.contMDiffAt_familyDeriv`: the differentials of a smooth family of maps are smooth.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Solutions

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {q₀ : N}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Solutions of injective linear equations** are smooth. -/
theorem contMDiffAt_of_clm_apply [FiniteDimensional ℝ W] {T : N → V →L[ℝ] W} {ρ : N → V}
    (hT : ∀ c, ContMDiffAt K 𝓘(ℝ, W) ∞ (fun q => T q c) q₀) (hi : ∀ v, T q₀ v = 0 → v = 0)
    (h : ContMDiffAt K 𝓘(ℝ, W) ∞ (fun q => T q (ρ q)) q₀) : ContMDiffAt K 𝓘(ℝ, V) ∞ ρ q₀ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Λ, hΛ⟩ := (T q₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hi)
  let A : W →L[ℝ] V := Λ.toContinuousLinearMap
  have hA : A.comp (T q₀) = ContinuousLinearEquiv.refl ℝ V :=
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun hΛ y
  have hP : ContMDiffAt K 𝓘(ℝ, V →L[ℝ] V) ∞ (fun q => A.comp (T q)) q₀ :=
    (ContinuousLinearMap.compL ℝ V W V A).contMDiff.contMDiffAt.comp q₀ (contMDiffAt_clm hT)
  have hI : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A.comp (T q₀)) := by
    rw [hA]
    exact contDiffAt_map_inverse _
  refine ((hI.contMDiffAt.comp q₀ hP).clm_apply
    (A.contMDiff.contMDiffAt.comp q₀ h)).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ P in 𝓝 (A.comp (T q₀)), P.IsInvertible := by
    rw [hA]
    exact ContinuousLinearEquiv.nhds _
  filter_upwards [hP.continuousAt.eventually h1] with q hq
  exact (hq.inverse_apply_self (ρ q)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {g : N → X}

/-- **Solutions of injective linear equations** with values in the tangent spaces are smooth. -/
theorem contMDiffAt_of_field_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {M : N → V →L[ℝ] E} {π : N → V →L[ℝ] W} {ρ : N → V}
    (hM : ∀ c, ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, M q c⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
    (hπ : ∀ c, ContMDiffAt K 𝓘(ℝ, W) ∞ (fun q => π q c) q₀)
    (hi : ∀ v, M q₀ v = 0 → π q₀ v = 0 → v = 0)
    (h : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, M q (ρ q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
    (h' : ContMDiffAt K 𝓘(ℝ, W) ∞ (fun q => π q (ρ q)) q₀) : ContMDiffAt K 𝓘(ℝ, V) ∞ ρ q₀ := by
  refine contMDiffAt_of_clm_apply (T := fun q => ((tangentCoordChange 𝓘(ℝ, E) (g q) (g q₀)
    (g q)).comp (M q)).prod (π q))
      (fun c => (contMDiffAt_field_iff.1 (hM c)).2.prodMk_space (hπ c)) (fun v hv => ?_)
      ((contMDiffAt_field_iff.1 h).2.prodMk_space h')
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hv
  exact hi v ((tangentCoordChange_self (mem_extChartAt_source (g q₀))).symm.trans h1) h2

end Solutions

variable {G' H' P : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [TopologicalSpace H']
  {K' : ModelWithCorners ℝ G' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold K' ∞ P]
  {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold K ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold K ∞ N] in
/-- The differential of a map in a chart of the target. -/
theorem mfderiv_extChartAt_comp {f : N → X} {n : N} {x₀ : X}
    (hf : MDifferentiableAt K 𝓘(ℝ, E) f n) (hx : f n ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : G) :
    (mfderiv K 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) n v : E) =
      tangentCoordChange 𝓘(ℝ, E) (f n) x₀ (f n) (mfderiv K 𝓘(ℝ, E) f n v) := by
  rw [extChartAt_source] at hx
  have h1 := ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx).hasMFDerivAt.comp n
    hf.hasMFDerivAt).mfderiv
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hx] at h1
  exact congrArg (fun L : G →L[ℝ] E => L v) h1

/-- **The differentials of a smooth family of maps** are a smooth family. -/
theorem contMDiffAt_familyDeriv {f : P → N → X} {v : P × TangentBundle K N}
    (hf : ContMDiffAt (K'.prod K) 𝓘(ℝ, E) ∞ (fun q : P × N => f q.1 q.2) (v.1, v.2.1)) :
    ContMDiffAt (K'.prod K.tangent) 𝓘(ℝ, E).tangent ∞ (fun w : P × TangentBundle K N =>
      (⟨f w.1 w.2.1, mfderiv K 𝓘(ℝ, E) (f w.1) w.2.1 w.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) v := by
  have h1 : ContMDiffAt (K'.prod K.tangent) (K'.prod K) ∞
      (fun w : P × TangentBundle K N => (w.1, w.2.1)) v :=
    contMDiffAt_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd v)
  refine contMDiffAt_field_iff.2 ⟨hf.comp v h1, ?_⟩
  refine (contMDiffAt_mfderiv_family (f := fun p n => extChartAt 𝓘(ℝ, E) (f v.1 v.2.1) (f p n))
    ((contMDiffAt_extChartAt (n := ∞)).comp (v.1, v.2.1) hf)).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1)
    (by simp)).1 (hf.of_le (by simp))), (hf.comp v h1).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f v.1 v.2.1))] with w hw hws
  refine (mfderiv_extChartAt_comp (K := K) (f := f w.1) ?_ hws w.2.2).symm
  exact (hw.comp w.2.1 (f := fun n => (w.1, n))
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

end BareCurves
