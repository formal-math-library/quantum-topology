/-
Pairings of continuous vector fields in the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.Compare

/-!
# Continuity of pairings

A smooth map of the manifold, the differential of a contact form and the pairing of the contact
planes depend continuously on continuous vector fields along a map.

## Main results

* `EmbeddedContact.continuousAt_planeMap`: the pairing of two continuous vector fields.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of a smooth map in a chart. -/
theorem diffAt_comp_coordChange {e : M → V} (he : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ e) {x y : M}
    (hx : x ∈ (extChartAt (𝓡 3) y).source) :
    (diffAt e x).comp (tangentCoordChange (𝓡 3) y x x) =
      fderiv ℝ (e ∘ (extChartAt (𝓡 3) y).symm) (extChartAt (𝓡 3) y x) := by
  have hz' := (extChartAt (𝓡 3) y).map_source hx
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) y).symm (extChartAt (𝓡 3) y x) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz'
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((he.mdifferentiable (by simp)) _) hs]
  have h := GaugeAnalysis.mfderiv_chart_symm y hz'
  rw [(extChartAt (𝓡 3) y).left_inv hx] at h ⊢
  exact congrArg (diffAt e x).comp h.symm

/-- The coordinates of a continuous vector field along a map are continuous. -/
theorem continuousAt_coordinates {X : Type*} [TopologicalSpace X] {f : X → M}
    {v : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hv : ContinuousAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) x) :
    ContinuousAt f x ∧
      ContinuousAt (fun x' => tangentCoordChange (𝓡 3) (f x') (f x) (f x') (v x')) x :=
  (FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).1 hv

/-- The differential of a smooth map on a continuous vector field. -/
theorem continuousAt_diffAt {e : M → V} (he : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ e) {X : Type*}
    [TopologicalSpace X] {f : X → M} {v : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hv : ContinuousAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) x) :
    ContinuousAt (fun x => diffAt e (f x) (v x)) x := by
  obtain ⟨hf, hc⟩ := continuousAt_coordinates hv
  have hy := mem_extChartAt_source (I := 𝓡 3) (f x)
  have hB : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ (extChartAt (𝓡 3) (f x)).symm))
      (extChartAt (𝓡 3) (f x)).target :=
    (contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm
      (f x)))).fderiv_of_isOpen (isOpen_extChartAt_target (f x)) (by simp)
  have h1 : ContinuousAt (fun x' => fderiv ℝ (e ∘ (extChartAt (𝓡 3) (f x)).symm)
      (extChartAt (𝓡 3) (f x) (f x'))) x :=
    ContinuousAt.comp (f := fun x' => extChartAt (𝓡 3) (f x) (f x'))
      (hB.continuousOn.continuousAt (extChartAt_target_mem_nhds (I := 𝓡 3) (f x)))
      ((continuousAt_extChartAt (I := 𝓡 3) (f x)).comp hf)
  refine (h1.clm_apply hc).congr ?_
  filter_upwards [hf.eventually_mem (extChartAt_source_mem_nhds (I := 𝓡 3) (f x))] with x' hx'
  rw [← diffAt_comp_coordChange he hx']
  exact congrArg (diffAt e (f x')) (GaugeAnalysis.coordChange_cancel hx' (v x'))

/-- The differential of the contact form on two continuous vector fields. -/
theorem continuousAt_curvatureAt (hα : Manifold.IsSmoothForm (𝓡 3) α) {X : Type*}
    [TopologicalSpace X] {f : X → M} {v w : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hv : ContinuousAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) x)
    (hw : ContinuousAt (fun x => (⟨f x, w x⟩ : TangentBundle (𝓡 3) M)) x) :
    ContinuousAt (fun x => GaugeAnalysis.curvatureAt α (f x) (v x) (w x)) x := by
  obtain ⟨hf, hc⟩ := continuousAt_coordinates hv
  have hc' := (continuousAt_coordinates hw).2
  have hB : ContDiffOn ℝ ∞ (fun z => GaugeAnalysis.bilinear (Manifold.formInChartB (𝓡 3) (f x)
      (Manifold.extDeriv (𝓡 3) α) z)) (extChartAt (𝓡 3) (f x)).target := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      ![v, w]).contDiff.comp_contDiffOn ((Manifold.IsSmoothForm.extDeriv hα) (f x))).congr
        fun z _ => GaugeAnalysis.bilinear_apply _ v w
  have h1 : ContinuousAt (fun x' => GaugeAnalysis.bilinear (Manifold.formInChartB (𝓡 3) (f x)
      (Manifold.extDeriv (𝓡 3) α) (extChartAt (𝓡 3) (f x) (f x')))) x :=
    ContinuousAt.comp (f := fun x' => extChartAt (𝓡 3) (f x) (f x'))
      (hB.continuousOn.continuousAt (extChartAt_target_mem_nhds (I := 𝓡 3) (f x)))
      ((continuousAt_extChartAt (I := 𝓡 3) (f x)).comp hf)
  refine ((h1.clm_apply hc).clm_apply hc').congr ?_
  filter_upwards [hf.eventually_mem (extChartAt_source_mem_nhds (I := 𝓡 3) (f x))] with x' hx'
  rw [GaugeAnalysis.bilinear_formInChart, (extChartAt (𝓡 3) (f x)).left_inv hx']
  exact congrArg₂ (fun a b => GaugeAnalysis.curvatureAt α (f x') a b)
    (GaugeAnalysis.coordChange_cancel hx' (v x')) (GaugeAnalysis.coordChange_cancel hx' (w x'))

variable {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

/-- The pairing of two continuous vector fields. -/
theorem continuousAt_planeMap (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e) {X : Type*}
    [TopologicalSpace X] {f : X → M} {v w : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hv : ContinuousAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) x)
    (hw : ContinuousAt (fun x => (⟨f x, w x⟩ : TangentBundle (𝓡 3) M)) x) :
    ContinuousAt (fun x => pairingMap α e (f x) (v x) (w x)) x := by
  have h1 := (continuousAt_diffAt he hv).inner (𝕜 := ℝ) (continuousAt_diffAt he hw)
  have h2 := continuousAt_curvatureAt hα hv hw
  refine ((Complex.continuous_ofReal.continuousAt.comp h1).add
    ((Complex.continuous_ofReal.continuousAt.comp h2).mul_const Complex.I)).congr
      (Eventually.of_forall fun x' => ?_)
  refine Complex.ext ?_ ?_
  · simp [planeMap_re]
  · simp [planeMap_im]

end EmbeddedContact
