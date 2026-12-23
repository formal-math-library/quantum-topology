/-
One plane of a disjoint union of planes as a collar.
-/
import Canon.Lemmas.FactorizationHomology.CollarExtend
import Canon.Lemmas.FactorizationHomology.LargeSurface
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.FactorizationHomology.Collar

/-!
# A collar of a surface whose set of points is not small

Each of the planes of the disjoint union `Surface.copies I` is closed in it, so that the
inclusion of one of them is a collar of the end `x = +∞` of that plane.  For `I` the types of a
universe `v` this gives a collar of a surface whose set of points is not `v`-small.

## Main results

* `FactorizationHomology.Surface.isProperAtEnd_copiesIncl`: the inclusion of one plane is a
  collar.
* `FactorizationHomology.Surface.exists_isProperAtEnd_not_small`: a collar of a surface that is
  not small.
-/

universe u v

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

namespace Copies

variable {I : Type u} (i : I)

/-- The map of the copy of the plane onto the plane `{i} × ℝ²`. -/
def inclMap (x : ModelDisk.{u} (Orthant ∅)) : Copies I :=
  mk I i (ModelDisk.toPlane x)

/-- The inclusion of the plane `{i} × ℝ²` is smooth. -/
theorem contMDiff_inclMap (n : WithTop ℕ∞) (hn : n ≤ ∞) :
    ContMDiff (orthantCorners ∅) (𝓡 2) n (inclMap i) := by
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (mk I i) :=
    contMDiffOn_univ.1 (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := mk I i 0))
  exact (h.of_le hn).comp (ModelDisk.contMDiff_toPlane n)

/-- The differential of the inclusion of the plane `{i} × ℝ²` is the identity. -/
theorem mfderiv_inclMap (x : ModelDisk.{u} (Orthant ∅)) :
    mfderiv (orthantCorners ∅) (𝓡 2) (inclMap i) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hd : MDifferentiableAt (orthantCorners ∅) (𝓡 2) (inclMap i) x :=
    (contMDiff_inclMap i 1 (by simp) x).mdifferentiableAt one_ne_zero
  have hw : writtenInExtChartAt (orthantCorners ∅) (𝓡 2) x (inclMap i) = id := by
    funext y
    change ModelDisk.toPlane (ModelDisk.up.{u} ((orthantCorners ∅).symm y)) = y
    rw [ModelDisk.orthantCorners_symm_apply]
    rfl
  rw [hd.mfderiv, hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ, fderiv_id]

/-- The inclusion of the plane `{i} × ℝ²` is injective. -/
theorem injective_inclMap : Function.Injective (inclMap i) := fun x y h =>
  (ModelDisk.ofPlane_toPlane x).symm.trans
    ((congrArg (fun p => ModelDisk.ofPlane.{u} (coord I p)) h).trans (ModelDisk.ofPlane_toPlane y))

/-- The inclusion of the plane `{i} × ℝ²` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inclMap :
    IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ (inclMap i) := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contMDiff_inclMap i ∞ le_rfl y) ?_
  rw [mfderiv_inclMap]
  exact Function.bijective_id

end Copies

variable {I : Type u} (i : I)

/-- The inclusion of the plane `{i} × ℝ²` preserves the standard orientations. -/
theorem Copies.preserves_inclMap :
    (ModelDisk.orientation.{u} (orthantCorners ∅)
      ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves (Copies.orientation I)
        (Copies.inclMap i) := by
  intro x
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => ?_,
    (Manifold.Orientation.reindex_finCongr_self _ _).trans
      (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 2)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) _)⟩
  change v = mfderiv (orthantCorners ∅) (𝓡 2) (Copies.inclMap i) x v
  rw [Copies.mfderiv_inclMap]
  rfl

/-- The inclusion of the plane `{i} × ℝ²` in the disjoint union of `I` planes, as a morphism of
oriented surfaces. -/
def copiesIncl : plane.{u} false ⟶ copies I :=
  (⟨⟨Copies.inclMap i, (Copies.contMDiff_inclMap i ∞ le_rfl).continuous⟩,
    ⟨Copies.injective_inclMap i, Copies.isLocalDiffeomorph_inclMap i⟩,
    Copies.preserves_inclMap i⟩ : OrientedEmbedding (plane.{u} false) (copies I))

/-- The inclusion of one plane is a collar of the end `x = +∞` of that plane. -/
theorem isProperAtEnd_copiesIncl : IsProperAtEnd (copiesIncl i) := fun t => by
  have h : Hom.toContinuousMap (copiesIncl i) '' {p | t ≤ ModelDisk.toPlane p 0} =
      Copies.mk I i '' {q | t ≤ q 0} := by
    ext p
    exact ⟨fun ⟨x, hx, e⟩ => ⟨ModelDisk.toPlane x, hx, e⟩,
      fun ⟨q, hq, e⟩ => ⟨ModelDisk.ofPlane q, hq, e⟩⟩
  rw [h]
  exact (Topology.IsClosedEmbedding.sigmaMk (σ := fun _ : I => EuclideanSpace ℝ (Fin 2))
    (i := i)).isClosedMap _ (isClosed_le continuous_const
      ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)))

/-- Some oriented surface of the universe `v + 1` with a collar has a set of points that is not
`v`-small. -/
theorem exists_isProperAtEnd_not_small :
    ∃ (M : Surface.{v + 1} false) (c : plane.{v + 1} false ⟶ M),
      IsProperAtEnd c ∧ ¬ Small.{v} M :=
  ⟨copies (Type v), copiesIncl PUnit, isProperAtEnd_copiesIncl _,
    not_small_copies not_small_type.{v, v}⟩

end Surface

end FactorizationHomology
