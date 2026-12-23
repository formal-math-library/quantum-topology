/-
Smooth maps of the plane as oriented embeddings of the plane, as a surface, in itself.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.PlaneModelMap

/-!
# Oriented embeddings of the plane from smooth maps of `ℝ²`

The oriented plane `FactorizationHomology.Surface.plane or` is a copy, in any universe, of
`ℝ² = EuclideanSpace ℝ (Fin 2)` with its standard orientation.  A smooth injective map of `ℝ²`
whose Jacobian determinant is positive everywhere is an oriented embedding of the plane in
itself; this file builds these morphisms of surfaces.

* `Surface.planeHom F`: the oriented embedding given by a smooth injective map `F` with
  positive Jacobian determinant; `Surface.continuous_planeHom`: continuity in a parameter.
* `Surface.planeRot θ`: the rotation by the angle `θ` as an oriented embedding.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- The oriented embedding of the plane in itself given by a smooth injective map of `ℝ²`
whose Jacobian determinant is positive everywhere. -/
def planeHom (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ ∞ F)
    (hinj : Function.Injective F)
    (hdet : ∀ p, 0 < LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  (⟨⟨ModelDisk.planeMap.{u} F, ModelDisk.continuous_planeMap hF.continuous⟩,
    ⟨ModelDisk.planeMap_injective hinj,
      ModelDisk.isLocalDiffeomorph_planeMap hF fun p => (hdet p).ne'⟩,
    ModelDisk.preserves_planeMap (hF.of_le (by simp)) hdet _⟩ :
      OrientedEmbedding (Surface.plane.{u} false) (Surface.plane.{u} false))

theorem planeHom_id (hF hinj hdet) :
    planeHom.{u} id hF hinj hdet = 𝟙 (Surface.plane.{u} false) :=
  rfl

theorem planeHom_congr {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (h : F = G)
    (hF hinj hdet hG hinj' hdet') :
    planeHom.{u} F hF hinj hdet = planeHom G hG hinj' hdet' := by
  subst h
  rfl

/-- The underlying map of the embedding given by `F` is `F` in the coordinates of the
plane. -/
theorem forget_map_planeHom (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hF hinj hdet) (x : Surface.plane.{u} false) :
    (Surface.forget false).map (planeHom.{u} F hF hinj hdet) x = ModelDisk.planeMap F x :=
  rfl

theorem injective_forget_map_planeHom
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF hinj hdet) :
    Function.Injective ((Surface.forget false).map (planeHom.{u} F hF hinj hdet)) :=
  ModelDisk.planeMap_injective hinj

/-- Two maps of the plane without common value give embeddings with disjoint images. -/
theorem disjoint_range_forget_map_planeHom
    {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF hinj hdet hG hinj' hdet')
    (h : ∀ p q, F p ≠ G q) :
    Disjoint (Set.range ((Surface.forget false).map (planeHom.{u} F hF hinj hdet)))
      (Set.range ((Surface.forget false).map (planeHom.{u} G hG hinj' hdet'))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h _ _ (congrArg ModelDisk.toPlane hy).symm

/-- A family of oriented embeddings of the plane given by smooth maps of `ℝ²` that depend
continuously on a parameter is continuous. -/
theorem continuous_planeHom {T : Type*} [TopologicalSpace T]
    (F : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (hinj : ∀ t, Function.Injective (F t))
    (hdet : ∀ t p, 0 < LinearMap.det
      (fderiv ℝ (F t) p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hc : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => F q.1 q.2) :
    Continuous fun t => planeHom.{u} (F t) (hF t) (hinj t) (hdet t) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  change Continuous fun q : T × ModelDisk.{u} (Orthant ∅) =>
    ModelDisk.ofPlane (F q.1 (ModelDisk.toPlane q.2))
  exact ModelDisk.continuous_ofPlane.comp
    (hc.comp (continuous_fst.prodMk (ModelDisk.continuous_toPlane.comp continuous_snd)))

/-- The rotation of the plane by the angle `θ`, counterclockwise, as an oriented embedding. -/
def planeRot (θ : ℝ) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeHom (PlaneMap.rot θ) (PlaneMap.contDiff_rot θ) (PlaneMap.injective_rot θ) fun p => by
    rw [PlaneMap.det_fderiv_rot]
    exact one_pos

theorem planeRot_zero : planeRot.{u} 0 = 𝟙 _ :=
  (planeHom_congr PlaneMap.rot_zero _ _ _ contDiff_id Function.injective_id
    PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)

theorem planeRot_two_pi : planeRot.{u} (2 * Real.pi) = 𝟙 _ :=
  (planeHom_congr PlaneMap.rot_two_pi _ _ _ contDiff_id Function.injective_id
    PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)

/-- The rotations of the plane depend continuously on the angle. -/
theorem continuous_planeRot : Continuous fun θ : ℝ => planeRot.{u} θ :=
  continuous_planeHom PlaneMap.rot _ _ _ PlaneMap.continuous_rot

end Surface

end FactorizationHomology
