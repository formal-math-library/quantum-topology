/-
The drawing of the glued pieces of a gluing pattern preserves orientation.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SurfaceMap
import Canon.Other.Proofs.FactorizationHomology.GluingPatternOrientation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DevelopedDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.PathSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected

/-!
# The drawing as a developing map

The glued pieces of a gluing pattern, sent to the surface of the pattern and projected to the
plane, are drawn by a local homeomorphism that preserves orientation: the disc and each band are
drawn injectively and somewhere by a positive affine map.

## Main definitions

* `FactorizationHomology.Bridge.planeDevelop`: the drawing.

## Main results

* `FactorizationHomology.Bridge.isDevelopingMap_planeDevelop`: it is a developing map.
* `FactorizationHomology.Bridge.planePoint_planeDevelop`: it is the projection of the surface.
-/

open Set Complex Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The glued pieces drawn in the plane. -/
def planeDevelop : C((ofPattern P).Surface, ℂ) :=
  ⟨fun x => planePoint.symm (GluingPattern.proj.{0} P (surfaceHomeomorph.{0} P x)).val,
    planePoint.symm.continuous.comp (continuous_subtype_val.comp
      ((GluingPattern.isLocalHomeomorph_proj P).continuous.comp
        (surfaceHomeomorph P).continuous))⟩

theorem planeDevelop_discMap (z : Canon.gluingDisc n) :
    planeDevelop P ((ofPattern P).discMap z) = discPlane z :=
  planePoint.symm_apply_apply _

theorem planeDevelop_bandMap (x : Fin n × Canon.handleBand) :
    planeDevelop P ((ofPattern P).bandMap x) = handlePlane P x.1 x.2 :=
  planePoint.symm_apply_apply _

theorem planePoint_planeDevelop (x : (ofPattern P).Surface) :
    planePoint (planeDevelop P x) = (GluingPattern.proj.{u} P (surfaceHomeomorph.{u} P x)).val := by
  rcases (ofPattern P).exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact (congrArg planePoint (planeDevelop_discMap P z)).trans
      (proj_surfaceHomeomorph_discMap P z).symm
  · exact (congrArg planePoint (planeDevelop_bandMap P (i, w))).trans
      (proj_surfaceHomeomorph_bandMap P (i, w)).symm

/-- Halving the horizontal coordinate preserves orientation. -/
theorem isPlaneOrientationPreservingAt_halve (a b : ℝ) (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt (fun z => ⟨z.re / 2 + a, z.im + b⟩) p := by
  let L : ℂ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨z.re / 2, z.im⟩
      invFun := fun z => ⟨2 * z.re, z.im⟩
      map_add' := fun z w => Complex.ext (by simp; ring) (by simp)
      map_smul' := fun c z => Complex.ext (by simp; ring) (by simp)
      left_inv := fun z => Complex.ext (by simp; ring) (by simp)
      right_inv := fun z => Complex.ext (by simp) (by simp) }
  have e : (fun z : ℂ => (⟨z.re / 2 + a, z.im + b⟩ : ℂ)) = fun z => L z + ⟨a, b⟩ :=
    funext fun z => Complex.ext rfl rfl
  rw [e, Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
    (L.hasFDerivAt.add_const _) (.of_forall fun z => by fun_prop)]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [L, LinearMap.toMatrix_apply]

theorem isPlaneOrientationPreservingAt_discPlane (z : ℂ) :
    Canon.IsPlaneOrientationPreservingAt discPlane z := by
  refine Canon.IsPlaneOrientationPreservingAt.of_isPreconnected isOpen_univ isPreconnected_univ
    continuous_discPlane.continuousOn injective_discPlane.injOn (p := -I) (mem_univ _) (mem_univ _)
    ((isPlaneOrientationPreservingAt_halve (1 / 4) 0 _).congr ?_)
  filter_upwards [(isOpen_lt continuous_im continuous_const).eventually_mem
    (show (-I : ℂ).im < 0 by simp)] with w hw
  rw [discPlane_of_im_nonpos (le_of_lt hw)]
  exact Complex.ext (by simp; ring) (by simp)

theorem isPlaneOrientationPreservingAt_handlePlane (i : Fin n) {w : ℂ}
    (hw : w ∈ Canon.handleBand) :
    Canon.IsPlaneOrientationPreservingAt (handlePlane P i) w := by
  have hp : (⟨1 / 2, 3 / 2⟩ : ℂ) ∈ Canon.handleBand :=
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩⟩
  refine Canon.IsPlaneOrientationPreservingAt.of_isPreconnected Canon.isOpen_handleBand
    (Canon.GluingPattern.isPreconnected_reProdIm_Ioo _ _ _ _)
    (continuous_bandPlane _ _).continuousOn
    (injOn_bandPlane (place_add_one_le P i)) hp hw
    ((isPlaneOrientationPreservingAt_halve ((P.toEquiv (Sum.inr i) : ℕ) + 1 / 4) (-2) _).congr ?_)
  filter_upwards [(isOpen_lt continuous_const continuous_im).eventually_mem
    (show (1 : ℝ) < (⟨1 / 2, 3 / 2⟩ : ℂ).im by norm_num)] with v hv
  refine (Eq.trans ?_ (bandPlane_of_one_le (P.toEquiv (Sum.inl i) : ℕ) _ (le_of_lt hv)).symm)
  exact Complex.ext (by simp; ring) (by simp; ring)

/-- The drawing of the glued pieces is a developing map. -/
theorem isDevelopingMap_planeDevelop :
    Canon.IsDevelopingMap (ofPattern P).orientation (planeDevelop P) where
  isLocalHomeomorph :=
    planePoint.symm.toHomeomorph.isLocalHomeomorph.comp
      (((Homeomorph.isLocalHomeomorph FactorizationHomology.planeHomeomorph.symm).comp
        (GluingPattern.isLocalHomeomorph_proj P)).comp (surfaceHomeomorph P).isLocalHomeomorph)
  manifoldInterior_eq := eq_univ_of_forall (ofPattern P).mem_manifoldInterior
  preserves := by
    rintro e (rfl | ⟨i, rfl⟩) x hx <;>
      simp only [Canon.GluingPattern.discChart, Canon.GluingPattern.bandChart,
        Canon.planeChart_source] at hx
    · obtain ⟨z, rfl⟩ := hx
      rw [Canon.GluingPattern.discChart, Canon.planeChart_apply]
      refine (isPlaneOrientationPreservingAt_discPlane z).congr ?_
      filter_upwards [(Canon.isOpen_gluingDisc n).eventually_mem z.2] with u hu
      change discPlane u = planeDevelop P ((ofPattern P).discChart.symm u)
      rw [(ofPattern P).discChart_symm_apply ⟨u, hu⟩, planeDevelop_discMap]
    · obtain ⟨w, rfl⟩ := hx
      rw [Canon.GluingPattern.bandChart, Canon.planeChart_apply]
      refine (isPlaneOrientationPreservingAt_handlePlane P i w.2).congr ?_
      filter_upwards [Canon.isOpen_handleBand.eventually_mem w.2] with u hu
      change handlePlane P i u = planeDevelop P (((ofPattern P).bandChart i).symm u)
      rw [(ofPattern P).bandChart_symm_apply i ⟨u, hu⟩, planeDevelop_bandMap]

end FactorizationHomology.Bridge

end
