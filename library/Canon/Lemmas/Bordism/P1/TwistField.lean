/-
The field of bilinear maps which changes a trivialisation along a collar.
-/
import Canon.Lemmas.Bordism.P1.BlockEnd
import Canon.Lemmas.Manifold.ImmersionConnection
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Connection

/-!
# The field of bilinear maps of a change of trivialisation

Let `τ` be a frame of a three-manifold and `g` a map to the automorphisms of `ℂ³`.  Along the collar
of a bounding manifold the form `g⁻¹ dg`, written in the frame `τ` and cut off, has as real and
imaginary part two smooth fields of bilinear maps.

## Main definitions

* `BordismB.twistLift`: the map `g` on the collar.
* `BordismB.twistForm`: the form `g⁻¹ dg` on the collar.
* `BordismB.twistField`: the fields of bilinear maps.

## Main results

* `BordismB.isSmoothBilinear_twistField`: they are smooth.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

section

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem contMDiffAt_mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : W → F}
    {x : W} (hf : ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ f x)
    {v : (q : W) → TangentSpace boundingCorners q}
    (hv : ContMDiffAt boundingCorners boundingCorners.tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle boundingCorners W)) x) :
    ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ (fun q => mvfderiv boundingCorners f q (v q)) x := by
  have h1 : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] F) ∞
      (inTangentCoordinates boundingCorners 𝓘(ℝ, F) id f
        (fun y => mfderiv boundingCorners 𝓘(ℝ, F) f y) x) x := hf.mfderiv_const (by simp)
  refine (h1.clm_apply ((Bundle.contMDiffAt_section x).1 hv)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) x] with q hq
  rw [inTangentCoordinates_mvfderiv f (by simpa [extChartAt_source] using hq)]
  exact congrArg (mvfderiv boundingCorners f q) ((tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q))).symm

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  (τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
  (g : M → ComplexEnd 3)

/-- The map `g`, extended by the identity on the normal direction, on the collar of the bounding
manifold, and zero outside the collar. -/
def twistLift : W.carrier → ComplexEnd 4 := collarLift W fun p => extendEnd (g p.2)

/-- The form `g⁻¹ dg` on the collar of the bounding manifold, and zero outside the collar. -/
def twistForm (q : W.carrier) : BoundingModel →L[ℝ] ComplexEnd 4 :=
  (ContinuousLinearMap.compL ℝ (Fin 4 → ℂ) (Fin 4 → ℂ) (Fin 4 → ℂ)
    (Ring.inverse (twistLift W g q))).comp
      (show BoundingModel →L[ℝ] ComplexEnd 4 from mvfderiv boundingCorners (twistLift W g) q)

/-- A part of an endomorphism of `ℂ⁴`, written in the frame `F` with inverse `F'`. -/
def frameAction (φ : ℂ →L[ℝ] ℝ) (F F' : BoundingModel →L[ℝ] BoundingModel) :
    ComplexEnd 4 →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  (ContinuousLinearMap.compL ℝ BoundingModel (Fin 4 → ℂ) BoundingModel (F.comp (partVec φ))).comp
    ((ContinuousLinearMap.compL ℝ BoundingModel (Fin 4 → ℂ) (Fin 4 → ℂ)).flip (modelCoord.comp F'))

/-- A part of the form `g⁻¹ dg`, written in the frame `τ` and cut off along the collar. -/
def twistField (φ : ℂ →L[ℝ] ℝ) (ε : ℝ) (q : W.carrier) :
    TangentSpace boundingCorners q →ₗ[ℝ] TangentSpace boundingCorners q →ₗ[ℝ]
      TangentSpace boundingCorners q :=
  show BoundingModel →ₗ[ℝ] BoundingModel →ₗ[ℝ] BoundingModel from
    (ContinuousLinearMap.coeLM ℝ).comp (collarCut W ε q • (frameAction φ (collarFrameMap W τ q)
      (Ring.inverse (collarFrameMap W τ q))).comp (twistForm W g q)).toLinearMap

/-- The value of the field of bilinear maps. -/
theorem twistField_apply (φ : ℂ →L[ℝ] ℝ) (ε : ℝ) (q : W.carrier)
    (w s : TangentSpace boundingCorners q) :
    twistField W τ g φ ε q w s = collarCut W ε q • collarFrameMap W τ q
      (partEnd φ (twistForm W g q w) (Ring.inverse (collarFrameMap W τ q) s)) := rfl

variable {τ g}

/-- On the collar the lift is invertible. -/
theorem isUnit_twistLift (hgu : ∀ x, IsUnit (g x)) (p : EuclideanHalfSpace 1 × M) :
    IsUnit (twistLift W g (W.collar p)) := by
  rw [twistLift, collarLift_collar]
  exact isUnit_extendEnd (hgu p.2)

/-- On the collar the lift is smooth. -/
theorem contMDiffAt_twistLift (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    (p : EuclideanHalfSpace 1 × M) :
    ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞ (twistLift W g) (W.collar p) :=
  contMDiffAt_collarLift W ((contDiff_extendEnd.comp_contMDiff (hg.comp contMDiff_snd)) p)

/-- The components of a smooth vector field in a smooth frame are smooth. -/
theorem contMDiffAt_frame_inverse
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {s : (q : W.carrier) → TangentSpace boundingCorners q} {p : EuclideanHalfSpace 1 × M}
    (hs : ContMDiffAt boundingCorners boundingCorners.tangent ∞
      (fun q => (⟨q, s q⟩ : TangentBundle boundingCorners W.carrier)) (W.collar p)) :
    ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞
      (fun q => Ring.inverse (collarFrameMap W τ q) (s q)) (W.collar p) := by
  set q₀ := W.collar p
  have hS : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
      (fun y => Ring.inverse (frameCoord W τ q₀ y)) q₀ := by
    obtain ⟨u, hu⟩ := isUnit_of_bijective
      (bijective_frameCoord W τ (mem_extChartAt_source q₀) (mem_range_self p))
    exact (hu ▸ contDiffAt_ringInverse ℝ u :
      ContDiffAt ℝ ∞ Ring.inverse (frameCoord W τ q₀ q₀)).comp_contMDiffAt
      (contMDiffAt_frameCoord W hτ (mem_extChartAt_source q₀))
  refine (hS.clm_apply ((Bundle.contMDiffAt_section q₀).1 hs)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) q₀,
    (isOpen_range_collar W).mem_nhds (mem_range_self p)] with y hy hy'
  obtain ⟨u, hu⟩ := (bijective_collarFrameMap W τ hy').2 (s y)
  rw [← hu, ringInverse_apply (isUnit_of_bijective (bijective_collarFrameMap W τ hy'))]
  exact (ringInverse_apply (isUnit_of_bijective (bijective_frameCoord W τ hy hy')) u).symm

/-- **The fields of bilinear maps are smooth.** -/
theorem isSmoothBilinear_twistField [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (φ : ℂ →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) : IsSmoothBilinear (twistField W τ g φ ε) := by
  intro v s hv hs q₀
  by_cases hq : q₀ ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hq
    set q₀ := W.collar p
    have hinv : ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞
        (fun y => Ring.inverse (twistLift W g y)) q₀ := by
      obtain ⟨u, hu⟩ := isUnit_twistLift W hgu p
      exact (hu ▸ contDiffAt_ringInverse ℝ u :
        ContDiffAt ℝ ∞ Ring.inverse (twistLift W g q₀)).comp_contMDiffAt
          (contMDiffAt_twistLift W hg p)
    have hd := contMDiffAt_mvfderiv_apply (contMDiffAt_twistLift W hg p) (hv q₀)
    have hf : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞ (fun q => collarCut W ε q •
        partEnd φ (twistForm W g q (v q)) (Ring.inverse (collarFrameMap W τ q) (s q))) q₀ :=
      ((contMDiff_collarCut (W := W) hε) q₀).smul
        ((partVec φ).contDiff.comp_contMDiffAt (hinv.clm_apply (hd.clm_apply
          (modelCoord.contDiff.comp_contMDiffAt (contMDiffAt_frame_inverse W hτ (hs q₀))))))
    refine (contMDiffAt_coordinates (mem_extChartAt_source q₀) ((contMDiffAt_frameCoord W hτ
      (mem_extChartAt_source q₀)).clm_apply hf)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) q₀] with q hq
    refine congrArg (Bundle.TotalSpace.mk' BoundingModel q) (Eq.trans ?_
      (frameField_eq_coord W (τ := τ) hq _))
    exact (map_smul (collarFrameMap W τ q) _ _).symm
  · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace boundingCorners (M := W.carrier))
      q₀).congr_of_eventuallyEq ?_
    filter_upwards [collarCut_eventually_eq_zero W hε hq] with y hy
    refine congrArg (Bundle.TotalSpace.mk' BoundingModel y) ?_
    rw [twistField_apply, hy]
    exact zero_smul ℝ _

end BordismB

end
