/-
The planes of the oriented surface of an atlas, as maps of the plane of the atlas.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Canon.RibbonGraph.Surface.Oriented

/-!
# Embedded planes of the oriented surface of an atlas

An embedded plane of the oriented surface of a surface `M` with an oriented atlas is a map
`ℝ × ℝ → M`: smooth, an open embedding, with positive determinant in the charts of `M`. The
coordinate `ℂ` is identified with `ℝ × ℝ` so that the centre `0` becomes the centre of the unit
square, the real axis the second coordinate and the orientation is kept: the rows of discs along
the real axis become the rows of ribbon diagrams.

## Main definitions

* `RibbonGraphB.planeCoord`: the identification of `ℝ × ℝ` with `ℂ`.
* `RibbonGraphB.planeMap`: an embedded plane as a map of `ℝ × ℝ` to `M`.

## Main statements

* `RibbonGraphB.contMDiff_planeMap`, `isOpenEmbedding_planeMap`, `det_mfderiv_planeMap_pos`.
* `RibbonGraphB.planeMap_precomp`: planes after configurations of smaller discs.
-/

open CategoryTheory Set Filter Topology Function
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe u v

/-- The plane of an atlas read in the coordinate `ℂ`: the centre of the unit square at `0`, the
second coordinate along the real axis. -/
def planeCoord : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := ⟨p.2 - 1 / 2, 1 / 2 - p.1⟩
  invFun z := (1 / 2 - z.im, z.re + 1 / 2)
  left_inv p := by ext <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun := by
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℝ × ℝ => (p.2 - 1 / 2, 1 / 2 - p.1)) (by fun_prop)).congr fun p => ?_
    apply Complex.ext <;> simp
  continuous_invFun := by fun_prop

theorem planeCoord_centre : planeCoord (1 / 2, 1 / 2) = 0 := by
  apply Complex.ext <;> simp [planeCoord]

/-- The linear part of the identification, into the Euclidean plane. -/
def planeCoordLinear : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planePoint.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)))

theorem hasFDerivAt_planePoint_planeCoord (p : ℝ × ℝ) :
    HasFDerivAt (fun q => planePoint (planeCoord q)) planeCoordLinear p := by
  have h : (fun q => planePoint (planeCoord q)) =
      fun q => planePoint (planeCoord 0) + planeCoordLinear q := by
    funext q
    have : planeCoord q = planeCoord 0 + Complex.equivRealProdCLM.symm (q.2, -q.1) := by
      apply Complex.ext <;> simp [planeCoord] <;> ring
    rw [this, map_add]
    rfl
  rw [h]
  exact planeCoordLinear.hasFDerivAt.const_add _

theorem contDiff_planePoint_planeCoord : ContDiff ℝ ∞ fun q => planePoint (planeCoord q) := by
  have h : (fun q => planePoint (planeCoord q)) =
      fun q => planePoint (Complex.equivRealProdCLM.symm (q.2 - 1 / 2, 1 / 2 - q.1)) := by
    funext q
    apply congrArg planePoint
    apply Complex.ext <;> simp [planeCoord]
  rw [h]
  fun_prop

theorem det_planeEquiv_symm_planeCoordLinear :
    ((planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp planeCoordLinear).det = 1 := by
  rw [det_plane]
  simp [planeCoordLinear, planeEquiv]

variable {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The points of the oriented surface back in the surface. -/
def surfacePoint (x : orientedSurface.{u} M) : M :=
  ULift.down (x : ULift.{u} M)

theorem contMDiff_surfacePoint :
    ContMDiff (orientedSurface.{u} M).corners 𝓘(ℝ, ℝ × ℝ) ∞ (surfacePoint.{u} (M := M)) := by
  intro x
  refine contMDiffAt_iff.2 ⟨Homeomorph.ulift.continuous.continuousAt, ?_⟩
  have hs : (chartAt (ℝ × ℝ) (surfacePoint x)).target ∈
      𝓝 (planeEquiv.symm (extChartAt (orientedSurface.{u} M).corners x x)) := by
    refine (chartAt (ℝ × ℝ) (surfacePoint x)).open_target.mem_nhds ?_
    show planeEquiv.symm (planeEquiv (chartAt (ℝ × ℝ) (surfacePoint x) (surfacePoint x))) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_chart_target _ _
  refine planeEquiv.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (planeEquiv.symm.continuous.continuousAt.preimage_mem_nhds hs)] with y hy
    exact (chartAt (ℝ × ℝ) (surfacePoint x)).right_inv hy
  · exact (chartAt (ℝ × ℝ) (surfacePoint x)).right_inv (mem_of_mem_nhds hs)

/-- An embedded plane of the oriented surface as a map of the plane of the atlas to the
surface. -/
def planeMap (f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M) (p : ℝ × ℝ) : M :=
  surfacePoint (embeddedPlane f (planeCoord p))

variable (f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M)

theorem isOpenEmbedding_planeMap : IsOpenEmbedding (planeMap f) :=
  Homeomorph.ulift.isOpenEmbedding.comp
    ((isOpenEmbedding_embeddedPlane f).comp planeCoord.isOpenEmbedding)

theorem injective_planeMap : Injective (planeMap f) :=
  (isOpenEmbedding_planeMap f).injective

theorem range_planeMap : range (planeMap f) = surfacePoint '' range (embeddedPlane f) := by
  rw [← range_comp]
  exact planeCoord.surjective.range_comp fun z => surfacePoint (embeddedPlane f z)

theorem contMDiff_planeMap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeMap f) := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ planeCoord :=
    (contDiff_iff_contDiffAt.2 fun q => (planePoint.symm.contDiff.comp
      contDiff_planePoint_planeCoord).contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun p => (planePoint.symm_apply_apply _).symm)).contMDiff
  exact contMDiff_surfacePoint.comp ((contMDiff_embeddedPlane f).comp h)

/-- An embedded plane has positive determinant in the charts of the surface. -/
theorem det_mfderiv_planeMap_pos (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  let F : ModelDisk.{max u v} (Orthant (∅ : Finset (Fin 2))) → orientedSurface.{u} M :=
    ⇑(Surface.Hom.toContinuousMap f)
  let y : EuclideanSpace ℝ (Fin 2) := planePoint (planeCoord p)
  let x : ModelDisk.{max u v} (Orthant (∅ : Finset (Fin 2))) := ModelDisk.ofPlane y
  have hFd : MDifferentiableAt (orthantCorners ∅) (orientedSurface.{u} M).corners F x :=
    ((Surface.Hom.isEmbedding f).2.contMDiff x).mdifferentiableAt (by simp)
  obtain ⟨A, hA, ho⟩ := (Subtype.property
    (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).2 x
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.Orientation.euclidean 2).toFun 0
  have hdet : 0 < LinearMap.det
      (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (_root_.Orientation.map_eq_iff_det_pos oE A' (by simp)).1
      ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho)
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    extChartAt (orientedSurface.{u} M).corners (F x) (F (ModelDisk.ofPlane w))
  have hψd : DifferentiableAt ℝ ψ y := by
    have h₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (orientedSurface.{u} M).corners
        (F ∘ ModelDisk.ofPlane) y :=
      hFd.comp y (((ModelDisk.contMDiff_ofPlane ∞) _).mdifferentiableAt (by simp))
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (mem_chart_source _ (F x))).comp y h₁)
  have hmf : mfderiv (orthantCorners ∅) (orientedSurface.{u} M).corners F x =
      fderiv ℝ ψ y := by
    rw [hFd.mfderiv]
    have hw : writtenInExtChartAt (orthantCorners ∅) (orientedSurface.{u} M).corners x F = ψ :=
      funext fun w => by
        change extChartAt (orientedSurface.{u} M).corners (F x)
          (F (ModelDisk.up.{max u v} ((orthantCorners ∅).symm w))) = _
        rw [ModelDisk.orthantCorners_symm_apply]
        rfl
    rw [hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
    rfl
  have hψ : HasFDerivAt ψ (A'.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y :=
    hψd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w =>
      ((hA w).trans (DFunLike.congr_fun hmf w)).symm)
  have hcomp := planeEquiv.symm.hasFDerivAt.comp p
    (hψ.comp p (hasFDerivAt_planePoint_planeCoord p))
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p (planeMap f) =
      planeEquiv.symm ∘ ψ ∘ fun q => planePoint (planeCoord q) :=
    funext fun q => (planeEquiv.symm_apply_apply _).symm
  have hm : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f) p =
      (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
        ((A'.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp planeCoordLinear) := by
    rw [((contMDiff_planeMap f).mdifferentiableAt (by simp)).mfderiv, hwr,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact hcomp.fderiv
  have hconj : (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
        ((A'.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp planeCoordLinear) =
      ((planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
        ((A'.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))).comp
        ((planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp planeCoordLinear) :=
    ContinuousLinearMap.ext fun w => by simp
  have key : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, L = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f) p →
      0 < L.det := by
    rintro L hL
    rw [hL.trans (hm.trans hconj)]
    refine lt_of_lt_of_eq ?_ ((LinearMap.det_comp _ _).symm)
    refine mul_pos ?_ (one_pos.trans_eq det_planeEquiv_symm_planeCoordLinear.symm)
    exact lt_of_lt_of_eq hdet (LinearMap.det_conj
      (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      planeEquiv.symm.toLinearEquiv).symm
  exact key _ rfl

/-- A configuration of smaller discs in a disc, read on the plane of the atlas. -/
def configMap (a w : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  planeCoord.symm (spreadMap a w (planeCoord p))

theorem planeCoord_configMap (a w : ℂ) (p : ℝ × ℝ) :
    planeCoord (configMap a w p) = spreadMap a w (planeCoord p) :=
  planeCoord.apply_symm_apply _

/-- Planes after a configuration of smaller discs. -/
theorem planeMap_precomp {r s : ℕ} (g : PlanesInto (orientedSurface.{u} M) r)
    (c : Canon.DiscConfiguration s r) (i : Fin s) :
    planeMap ((g.precomp (spreadConfig c)).1 i) =
      planeMap (g.1 (c.target i)) ∘ configMap (c.centre i) (c.scale i) := by
  funext p
  simp only [planeMap, comp_apply, planeCoord_configMap, embeddedPlane_precomp,
    complexMap_spreadConfig]
  rfl

/-- The planes of a family have disjoint ranges. -/
theorem disjoint_range_planeMap {r : ℕ} (g : PlanesInto (orientedSurface.{u} M) r) {i j : Fin r}
    (hij : i ≠ j) : Disjoint (range (planeMap (g.1 i))) (range (planeMap (g.1 j))) := by
  rw [range_planeMap, range_planeMap,
    disjoint_image_iff (show Injective (surfacePoint.{u} (M := M)) from ULift.down_injective)]
  have h : Disjoint (range (Surface.Hom.toContinuousMap (g.1 i)))
      (range (Surface.Hom.toContinuousMap (g.1 j))) := g.2 hij
  have key : ∀ k, range (embeddedPlane (g.1 k)) ⊆ range (Surface.Hom.toContinuousMap (g.1 k)) :=
    fun k => range_subset_iff.2 fun z => ⟨ModelDisk.ofPlane (planePoint z), rfl⟩
  exact h.mono (key i) (key j)

end RibbonGraphB

end
