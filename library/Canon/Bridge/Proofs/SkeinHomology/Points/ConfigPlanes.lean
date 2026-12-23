/-
The planes of configurations of smaller discs, inside the planes around them.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigFrames
import Canon.Bridge.Proofs.SkeinHomology.Points.NearbyPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.Value
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes

/-!
# Configurations inside planes

A configuration of smaller discs in `r` discs gives embedded planes inside `r` copies of the
plane. The planes of a family after the configuration are, at their framed centres, these planes
inside those of the family, and the points at them are the points of the copies placed inside
them.

## Main definitions

* `RibbonGraphB.configEmbedding`: a smaller disc as an embedded plane of the plane.
* `RibbonGraphB.configPointsIn`: points of the copies of the plane at a configuration.

## Main statements

* `RibbonGraphB.configPointsIn_comp_inPlanes`: points at the planes after a configuration.
-/

open CategoryTheory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w v u vM uS

/-- A smaller disc as an embedded plane of the plane. -/
def configEmbedding {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) : PlaneEmbedding (ℝ × ℝ) where
  toFun := configMap a w
  contMDiff := (contDiff_planeCoord_symm.comp
    ((isPlaneEmbedding_spreadMap hw h).contDiff.comp contDiff_planeCoord)).contMDiff
  injective := planeCoord.symm.injective.comp
    ((isPlaneEmbedding_spreadMap hw h).injective.comp planeCoord.injective)
  det_pos p := by
    have hs := isPlaneEmbedding_spreadMap hw h
    have hd : HasFDerivAt (configMap a w)
        (((planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).comp
          (fderiv ℝ (spreadMap a w) (planeCoord p))).comp (planeCoordVec : ℝ × ℝ →L[ℝ] ℂ)) p :=
      ((hasFDerivAt_planeCoord_symm _).comp _
        ((hs.contDiff.differentiable (by simp) _).hasFDerivAt)).comp p (hasFDerivAt_planeCoord p)
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det hd.hasMFDerivAt.mfderiv.symm)
    exact lt_of_lt_of_eq (hs.det_pos (planeCoord p))
      (LinearMap.det_conj (fderiv ℝ (spreadMap a w) (planeCoord p) : ℂ →ₗ[ℝ] ℂ)
        planeCoordVec.symm.toLinearEquiv).symm

/-- The framed centre of a smaller disc. -/
theorem framed_configEmbedding {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) :
    (configEmbedding hw h).framed = ⟨(configFrame a w).1, (configFrame a w).2⟩ := by
  rw [← configMap_frame hw h]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ =>
    (⟨configMap a w (1 / 2, 1 / 2), L (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    mfderiv_eq_fderiv

variable {s r : ℕ} (c : Canon.DiscConfiguration s r)

/-- The planes of a configuration. -/
def configPlane (i : Fin s) : PlaneEmbedding (ℝ × ℝ) :=
  configEmbedding (c.scale_ne_zero i) (c.inside i)

/-- The planes of a configuration in one disc are disjoint. -/
theorem disjoint_configPlane (i i' : Fin s) (hii' : i ≠ i') (ht : c.target i = c.target i') :
    _root_.Disjoint ((configPlane c i).range : Set (ℝ × ℝ)) (configPlane c i').range := by
  wlog h : i < i' generalizing i i'
  · exact (this i' i hii'.symm ht.symm ((not_lt.1 h).lt_of_ne hii'.symm)).symm
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine (spreadConfig c).apart i i' h ht (planeCoords (planeCoord p))
    (planeCoords (planeCoord q)) (congrArg planeCoords ?_)
  show spreadMap _ _ (planeCoords.symm (planeCoords _)) =
    spreadMap _ _ (planeCoords.symm (planeCoords _))
  rw [planeCoords.symm_apply_apply, planeCoords.symm_apply_apply]
  exact planeCoord.symm.injective hq.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)

/-- Points of copies of the plane at the planes of a configuration. -/
abbrev configPointsIn : (Fin s → C) ⥤ (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) :=
  SkeinCat.pointsIn k θ hθ c.target (κ := configPlane c) (disjoint_configPlane c)

variable {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The framed centres after a configuration. -/
theorem framed_planeFamily_precomp (g : TamePlanes (orientedSurface.{uS} M) r) (i : Fin s) :
    (planeFamily (g.precomp (spreadConfig c)) i).framed =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily g (c.target i)).toFun
        (configPlane c i).framed := by
  have e : (planeFamily (g.precomp (spreadConfig c)) i).toFun =
      planeMap (g.planes.1 (c.target i)) ∘ (configPlane c i).toFun :=
    planeMap_precomp g.planes c i
  show tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily (g.precomp (spreadConfig c)) i).toFun _ = _
  rw [e]
  exact tangentMap_comp_at _ ((contMDiff_planeMap _).mdifferentiableAt (by simp))
    ((configPlane c i).contMDiff.mdifferentiableAt (by simp))

variable {U : Opens M}

/-- **Points at the planes after a configuration** are points inside the planes. -/
theorem configPointsIn_comp_inPlanes {g : TamePlanes (orientedSurface.{uS} M) r}
    (hg : PlanesWithin U g) (hg' : PlanesWithin U (g.precomp (spreadConfig c))) :
    configPointsIn c k θ hθ ⋙ SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg =
      pointsAt k θ hθ hg' :=
  SkeinCat.pointsIn_comp_inPlanes k θ hθ (pairwiseDisjoint_planeFamily g) hg c.target
    (disjoint_configPlane c) (pairwiseDisjoint_planeFamily _) hg'
    (framed_planeFamily_precomp c g)

end RibbonGraphB

end
