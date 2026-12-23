/-
Translations of the plane as framed embeddings of the plane, as a surface, in itself.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.PlaneModelMap

/-!
# Framed embeddings of the plane from translations of `ℝ²`

The framed plane `FactorizationHomology.Surface.plane fr` is a copy, in any universe, of
`ℝ² = EuclideanSpace ℝ (Fin 2)` with the framing given by the two coordinate vector fields.
The differential of a translation of `ℝ²` is the identity, so a translation preserves this
framing: with the constant homotopy of framings it is a framed embedding of the plane in
itself.  The translations are a continuous family of framed embeddings.

* `Surface.planeTranslation c`: the translation by the vector `c` as a framed embedding.
* `Surface.continuous_planeTranslation`: the translations depend continuously on the vector.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- A translation of the plane is smooth. -/
theorem contDiff_add_const (c : EuclideanSpace ℝ (Fin 2)) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) => x + c :=
  contDiff_id.add contDiff_const

/-- The derivative of a translation of the plane is the identity. -/
theorem fderiv_add_const_eq (c p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x + c) p =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (fderiv_add_const c).trans fderiv_fun_id

/-- The Jacobian determinant of a translation of the plane is not zero. -/
theorem det_fderiv_add_const_ne_zero (c p : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x + c) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  rw [fderiv_add_const_eq]
  exact (LinearMap.det_id (M := EuclideanSpace ℝ (Fin 2)) (A := ℝ)).symm ▸ one_ne_zero

/-- The translation of the plane by the vector `c`, as a continuous map of the plane, as a
surface, in itself. -/
def planeTranslationMap (c : EuclideanSpace ℝ (Fin 2)) :
    C(Surface.plane.{u} true, Surface.plane.{u} true) :=
  ⟨ModelDisk.planeMap.{u} fun x => x + c,
    ModelDisk.continuous_planeMap (continuous_id.add continuous_const)⟩

/-- The differential of a translation of the plane carries the framing of the plane to
itself. -/
theorem planeTranslationMap_homotopy_zero (c : EuclideanSpace ℝ (Fin 2))
    (p : Surface.plane.{u} true) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ((Surface.plane.{u} true).framing (planeTranslationMap c p)).symm
      (mfderiv (Surface.plane.{u} true).corners (Surface.plane.{u} true).corners
        (planeTranslationMap c) p ((Surface.plane.{u} true).framing p v)) := by
  have h : ∀ q : ModelDisk.{u} (Orthant ∅),
      mfderiv (orthantCorners ∅) (orthantCorners ∅)
        (ModelDisk.planeMap.{u} fun x => x + c) q v = v := fun q => by
    rw [ModelDisk.mfderiv_planeMap (contDiff_add_const c), fderiv_add_const_eq]
    rfl
  exact (h p).symm

/-- The translation of the plane by the vector `c`, as a framed embedding of the plane in
itself with the constant homotopy of framings. -/
def planeTranslation (c : EuclideanSpace ℝ (Fin 2)) :
    Surface.plane.{u} true ⟶ Surface.plane.{u} true :=
  (⟨(planeTranslationMap c, ContinuousMap.const _ 1),
    ⟨ModelDisk.planeMap_injective (add_left_injective c),
      ModelDisk.isLocalDiffeomorph_planeMap (contDiff_add_const c)
        (det_fderiv_add_const_ne_zero c)⟩,
    planeTranslationMap_homotopy_zero c, fun _ => rfl⟩ :
      FramedEmbedding (Surface.plane.{u} true) (Surface.plane.{u} true))

/-- The underlying map of the translation by `c` is the translation by `c` in the coordinates
of the plane. -/
theorem toPlane_forget_map_planeTranslation (c : EuclideanSpace ℝ (Fin 2))
    (x : Surface.plane.{u} true) :
    ModelDisk.toPlane ((Surface.forget true).map (planeTranslation.{u} c) x) =
      ModelDisk.toPlane x + c :=
  rfl

theorem injective_forget_map_planeTranslation (c : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective ((Surface.forget true).map (planeTranslation.{u} c)) :=
  ModelDisk.planeMap_injective (add_left_injective c)

/-- The translations of the framed plane depend continuously on the vector. -/
theorem continuous_planeTranslation :
    Continuous fun c : EuclideanSpace ℝ (Fin 2) => planeTranslation.{u} c := by
  refine Continuous.subtype_mk (Continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) continuous_const) _
  change Continuous fun q : EuclideanSpace ℝ (Fin 2) × ModelDisk.{u} (Orthant ∅) =>
    ModelDisk.ofPlane (ModelDisk.toPlane q.2 + q.1)
  exact ModelDisk.continuous_ofPlane.comp
    ((ModelDisk.continuous_toPlane.comp continuous_snd).add continuous_fst)

end Surface

end FactorizationHomology
