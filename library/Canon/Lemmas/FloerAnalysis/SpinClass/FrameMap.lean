/-
The coordinates in a frame as a trivialisation of the tangent bundle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge

/-!
# The coordinates in a frame

The coordinates of a tangent vector in a smooth frame of a three-manifold are a linear
trivialisation of the tangent bundle, continuous on the bundle.

## Main results

* `FloerAnalysis.SpinClass.frameMap`, `FloerAnalysis.SpinClass.continuous_frameMap`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Bundle

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates in the frame as a linear map. -/
def frameMap (x : M) : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ × ℂ :=
  (he.coeff 0 x).prod ((Complex.ofRealCLM.toLinearMap.comp (he.coeff 1 x)) +
    ((Complex.I • Complex.ofRealCLM).toLinearMap.comp (he.coeff 2 x)))

/-- The linear map gives the coordinates. -/
theorem frameMap_apply (x : M) (u : TangentSpace (𝓡 3) x) :
    frameMap he x u = frameCoord he x u :=
  Prod.ext rfl (Complex.ext (by simp [frameMap, frameCoord]) (by simp [frameMap, frameCoord]))

include he in
/-- The coordinates determine the vector. -/
theorem injective_frameMap (x : M) : Function.Injective (frameMap he x) := fun u v h => by
  rw [frameMap_apply, frameMap_apply] at h
  rw [← frameVector_frameCoord he x u, h, frameVector_frameCoord he x v]

/-- The coordinates are continuous on the tangent bundle. -/
theorem continuous_frameMap :
    Continuous fun v : TangentBundle (𝓡 3) M => frameMap he v.1 v.2 := by
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  set t := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := M)) v₀.proj
  have hx₀ : v₀.proj ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' v₀.proj
  have hπ : ContinuousAt (TotalSpace.proj : TangentBundle (𝓡 3) M → M) v₀ :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) (M := M))).continuousAt
  have hW : ∀ i, ContinuousAt (fun v : TangentBundle (𝓡 3) M =>
      (t ⟨v.proj, e i v.proj⟩).2) v₀ := fun i => by
    have h := (continuousOn_univ.1 (he.contMDiffOn i).continuousOn).continuousAt.comp hπ
    exact (ContinuousAt.comp (g := t) (x := v₀)
      (f := fun v : TangentBundle (𝓡 3) M => (⟨v.proj, e i v.proj⟩ : TangentBundle (𝓡 3) M))
      (t.continuousAt (t.mem_source.2 hx₀)) h).snd
  let A : TangentBundle (𝓡 3) M → (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun v =>
    ∑ i, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (t ⟨v.proj, e i v.proj⟩).2
  have hA : ContinuousAt A v₀ := tendsto_finsetSum _ fun i _ =>
    (((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.proj i)).continuous.continuousAt).comp (hW i))
  let eqv : ∀ y, y ∈ t.baseSet → (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y hy =>
    (((he.toBasisAt (mem_univ y)).equivFun.symm).trans
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv
  have hAeq : ∀ v : TangentBundle (𝓡 3) M, ∀ hv : v.proj ∈ t.baseSet,
      A v = (eqv v.proj hv : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun v hv => by
    ext1 c
    show _ = t.continuousLinearEquivAt ℝ v.proj hv
      ((he.toBasisAt (mem_univ v.proj)).equivFun.symm c)
    simp [A, Module.Basis.equivFun_symm_apply, _root_.sum_apply]
  have hinv : ContinuousAt (fun v => ContinuousLinearMap.inverse (A v)) v₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hA
    rw [hAeq v₀ hx₀]
    exact (contDiffAt_map_inverse (n := 1) _).continuousAt
  have hc := hinv.clm_apply (t.continuousAt (t.mem_source.2 hx₀)).snd
  have hread : ∀ᶠ v in 𝓝 v₀,
      ContinuousLinearMap.inverse (A v) (t v).2 = fun i => he.coeff i v.proj v.snd := by
    filter_upwards [hπ.eventually (t.open_baseSet.mem_nhds hx₀)] with v hv
    rw [hAeq v hv, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_eq]
    show _ = t.continuousLinearEquivAt ℝ v.proj hv ((he.toBasisAt (mem_univ v.proj)).equivFun.symm
      fun i => he.coeff i v.proj v.snd)
    have hsum := (he.toBasisAt (mem_univ v.proj)).equivFun.symm_apply_apply v.snd
    rw [show (fun i => he.coeff i v.proj v.snd) = (he.toBasisAt (mem_univ v.proj)).equivFun v.snd
      from funext fun i => by simp [IsLocalFrameOn.coeff, Module.Basis.equivFun_apply], hsum]
    rfl
  have hcoord : ContinuousAt (fun v : TangentBundle (𝓡 3) M =>
      fun i => he.coeff i v.proj v.snd) v₀ := hc.congr hread
  refine ContinuousAt.congr (f := fun v : TangentBundle (𝓡 3) M =>
    ((he.coeff 0 v.proj v.snd, ⟨he.coeff 1 v.proj v.snd, he.coeff 2 v.proj v.snd⟩) : ℝ × ℂ))
    ?_ (Filter.Eventually.of_forall fun v => (frameMap_apply he v.proj v.snd).symm)
  exact ((continuous_apply 0).continuousAt.comp hcoord).prodMk
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (((continuous_apply 1).continuousAt.comp hcoord).prodMk
        ((continuous_apply 2).continuousAt.comp hcoord)))

end FloerAnalysis.SpinClass
