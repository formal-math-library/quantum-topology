/-
Framed points of embedded planes read as affine frames in other embedded planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneMap
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Embedding

/-!
# Frames read in embedded planes

A point of the plane with a tangent vector is carried by an embedded plane to a framed point of
the surface; read in another embedded plane around it, it is again a point with a vector. The
reading is smooth in the point and the vector and continuous in a tame family of planes.

## Main definitions

* `RibbonGraphB.planeEmbedding`: an embedded plane as an embedding of the plane of the atlas.
* `RibbonGraphB.readFrame`: the reading.

## Main statements

* `RibbonGraphB.tangentMap_readFrame`: the reading has the same framed point.
* `RibbonGraphB.readFrame_readFrame`, `contDiffOn_readFrame`, `continuousOn_readFrame`.
-/

open CategoryTheory Set Filter Topology Function Bundle
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe u v

/-- The linear part of `planeCoord`. -/
def planeCoordVec : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))).trans
    Complex.equivRealProdCLM.symm

theorem planeCoord_eq_add (p : ℝ × ℝ) : planeCoord p = planeCoord 0 + planeCoordVec p := by
  apply Complex.ext <;> simp [planeCoord, planeCoordVec, sub_eq_add_neg, add_comm]

theorem hasFDerivAt_planeCoord (p : ℝ × ℝ) :
    HasFDerivAt planeCoord (planeCoordVec : ℝ × ℝ →L[ℝ] ℂ) p :=
  ((planeCoordVec : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.const_add (planeCoord 0)).congr_of_eventuallyEq
    (Eventually.of_forall planeCoord_eq_add)

theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord := by
  rw [show (planeCoord : ℝ × ℝ → ℂ) = fun p => planeCoord 0 + planeCoordVec p from
    funext planeCoord_eq_add]
  exact contDiff_const.add planeCoordVec.contDiff

theorem contDiff_planeCoord_symm : ContDiff ℝ ∞ planeCoord.symm := by
  have h : (planeCoord.symm : ℂ → ℝ × ℝ) = fun z => planeCoordVec.symm (z - planeCoord 0) := by
    funext z
    refine (planeCoord.symm_apply_eq).2 ?_
    rw [planeCoord_eq_add, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [h]
  exact planeCoordVec.symm.contDiff.comp (contDiff_id.sub contDiff_const)

variable {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- An embedded plane of the oriented surface as an embedding of the plane of the atlas. -/
def planeEmbedding (f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M) :
    PlaneEmbedding M where
  toFun := planeMap f
  contMDiff := contMDiff_planeMap f
  injective := injective_planeMap f
  det_pos := det_mfderiv_planeMap_pos f

theorem tangentMap_planeMap (f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M)
    (p v : ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f)
        (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      tangentMap (orientedSurface.{u} M).corners 𝓘(ℝ, ℝ × ℝ) (surfacePoint.{u} (M := M))
        (planeTangent f (planeCoord p, planeCoordVec v)) := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) planeCoord p :=
    contDiff_planeCoord.contMDiff.mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) (orientedSurface.{u} M).corners (embeddedPlane f)
      (planeCoord p) :=
    (contMDiff_embeddedPlane f).mdifferentiableAt (by simp)
  have h : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) planeCoord
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      (⟨planeCoord p, planeCoordVec v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => (⟨planeCoord p, L v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
      (mfderiv_eq_fderiv.trans (hasFDerivAt_planeCoord p).fderiv)
  exact (tangentMap_comp_at (f := embeddedPlane f ∘ planeCoord) _
      (contMDiff_surfacePoint.mdifferentiableAt (by simp)) (he.comp p hc)).trans
    (congrArg _ ((tangentMap_comp_at (f := planeCoord) (g := embeddedPlane f) _ he hc).trans
      (congrArg _ h)))

variable {S : Surface.{u} false}

/-- A point with a vector of the plane of `f`, read in the plane of `χ`. -/
def readFrame (χ f : Surface.plane.{u} false ⟶ S) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (planeCoord.symm (planeRead χ f (planeCoord x.1)),
    planeCoordVec.symm (fderiv ℝ (planeRead χ f) (planeCoord x.1) (planeCoordVec x.2)))

theorem planeTangent_readFrame {χ f : Surface.plane.{u} false ⟶ S} {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ)) :
    planeTangent χ (planeCoord (readFrame χ f x).1, planeCoordVec (readFrame χ f x).2) =
      planeTangent f (planeCoord x.1, planeCoordVec x.2) := by
  rw [readFrame, Homeomorph.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact (planeTangent_eq hx _).symm

theorem embeddedPlane_readFrame {χ f : Surface.plane.{u} false ⟶ S} {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ)) :
    embeddedPlane χ (planeCoord (readFrame χ f x).1) = embeddedPlane f (planeCoord x.1) := by
  rw [readFrame, Homeomorph.apply_symm_apply]
  exact embeddedPlane_planeRead hx

/-- **Readings compose.** -/
theorem readFrame_readFrame {χ' χ f : Surface.plane.{u} false ⟶ S} {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ))
    (hx' : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ')) :
    readFrame χ' χ (readFrame χ f x) = readFrame χ' f x := by
  have h := congrArg (tangentCoords χ') ((planeTangent_readFrame (χ := χ')
    ((embeddedPlane_readFrame hx).symm ▸ hx')).trans
      ((planeTangent_readFrame hx).trans (planeTangent_readFrame hx').symm))
  rw [tangentCoords_planeTangent, tangentCoords_planeTangent, Prod.ext_iff] at h
  exact Prod.ext (planeCoord.injective h.1) (planeCoordVec.injective h.2)

/-- In its own plane a point with a vector reads as itself. -/
theorem readFrame_self (χ : Surface.plane.{u} false ⟶ S) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    readFrame χ χ x = x := by
  have h := congrArg (tangentCoords χ) (planeTangent_readFrame (χ := χ) (f := χ) (x := x)
    (mem_range_self _))
  rw [tangentCoords_planeTangent, tangentCoords_planeTangent, Prod.ext_iff] at h
  exact Prod.ext (planeCoord.injective h.1) (planeCoordVec.injective h.2)

/-- The reading is smooth. -/
theorem contDiffOn_readFrame (χ f : Surface.plane.{u} false ⟶ S) :
    ContDiffOn ℝ ∞ (readFrame χ f)
      {x | embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ)} := by
  have hs : ContDiffOn ℝ ∞ (planeRead χ f) (embeddedPlane f ⁻¹' range (embeddedPlane χ)) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_embeddedPlaneChart χ).comp (contMDiff_embeddedPlane f).contMDiffOn subset_rfl)
  have hc : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ) => planeCoord x.1 :=
    contDiff_planeCoord.comp contDiff_fst
  exact (contDiff_planeCoord_symm.comp_contDiffOn
    (hs.comp hc.contDiffOn fun _ hx => hx)).prodMk
      (planeCoordVec.symm.contDiff.comp_contDiffOn
        (((hs.fderiv_of_isOpen (isOpen_preimage_range χ f) (m := ∞) (by simp)).comp hc.contDiffOn
          fun _ hx => hx).clm_apply (planeCoordVec.contDiff.comp contDiff_snd).contDiffOn))

theorem isOpen_readable (χ f : Surface.plane.{u} false ⟶ S) :
    IsOpen {x : (ℝ × ℝ) × (ℝ × ℝ) | embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ)} :=
  (isOpen_preimage_range χ f).preimage (planeCoord.continuous.comp continuous_fst)

variable {r : ℕ} {T : Type*} [TopologicalSpace T] {F : T → TamePlanes S r}

/-- The reading is continuous in a tame family. -/
theorem continuousOn_readFrame (hF : Continuous F) (χ : Surface.plane.{u} false ⟶ S) (i : Fin r)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContinuousOn (fun t => readFrame χ ((F t).planes.1 i) x)
      {t | embeddedPlane ((F t).planes.1 i) (planeCoord x.1) ∈ range (embeddedPlane χ)} :=
  (planeCoord.symm.continuous.comp_continuousOn
    ((TamePlanes.continuousOn_planeRead (TamePlanes.continuous_planes.comp hF) χ i).comp
      (f := fun t => (t, planeCoord x.1)) (by fun_prop) fun _ ht => ht)).prodMk
    (planeCoordVec.symm.continuous.comp_continuousOn
      (((TamePlanes.continuousOn_fderiv_planeRead hF χ i).comp
        (f := fun t => (t, planeCoord x.1)) (by fun_prop) fun _ ht => ht).clm_apply
          continuousOn_const))

theorem tangentMap_readFrame {χ f : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M}
    {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ)) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap χ)
        (⟨(readFrame χ f x).1, (readFrame χ f x).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f)
        (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  rw [tangentMap_planeMap, tangentMap_planeMap, planeTangent_readFrame hx]

end RibbonGraphB

end
