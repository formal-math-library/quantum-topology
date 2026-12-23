import Canon.HigherFusion.Ribbon.Proofs.OneFramedTang
import Canon.TangleGeneral.Assembly.Proofs.OriginModel
import Canon.TangleGeneral.Higher.Proofs.SheetChart

/-!
# Planes along paths of frames that end at one

The planes along a path of frames that ends at one form a path that ends at the base plane, and
every such path lifts, with homotopies by crossing and sliding back to the given path.

## Main definitions

* `HigherFusion.onePlanes`, `HigherFusion.oneLift`: the planes of a path and its lift.

## Main results

* `HigherFusion.oneSliding_one`, `HigherFusion.onePlanes_oneLift`: the lift is inverse up to
  homotopy.
* `HigherFusion.isWeakEquivalence_toUnit_coherentNat_intN`: transformations out of the intervals.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit toUnit_unique)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled LabelledSimplex PathSpace pathStart baseMap)
open scoped unitInterval Matrix

noncomputable section

namespace HigherFusion

/-- The first two coordinates of space are the normal plane of the framed point. -/
theorem normalPlane_frameOfRotation_one :
    normalPlane 2 1 (frameOfRotation 1) = basePoint 0 2 1 := by
  refine TangleGeneral.Labels.eq_basePoint ?_
  rw [toSubmodule_normalPlane]
  have hk : (frameOfRotation 1).1.ker = (basePlane 0 2 1)ᗮ := by
    ext v
    rw [LinearMap.mem_ker, TangleGeneral.Higher.mem_orthogonal_basePlane]
    have e : (frameOfRotation 1).1 v = (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i => (crossMatrix (rotationRows 1) *ᵥ spaceCoords v) i.castSucc) := rfl
    have h : ∀ i : Fin 2, (crossMatrix (rotationRows 1) *ᵥ spaceCoords v) i.castSucc =
        v (Sum.inr (Fin.castAdd 1 i)) := fun i => by
      change crossMatrix (rotationRows 1) i.castSucc ⬝ᵥ spaceCoords v = _
      rw [crossMatrix_castSucc]
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) i.castSucc ⬝ᵥ spaceCoords v = _
      rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) i.castSucc = Pi.single i.castSucc 1 from
        funext fun j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], single_one_dotProduct]
      rfl
    simp [e, h, funext_iff]
  rw [hk, Submodule.orthogonal_orthogonal]

/-- The planes of a path ending at one end at the base plane. -/
theorem pathPlanes_one_eq (z : OneFramePath) : pathPlanes z.1 1 = basePoint 0 2 1 :=
  (congrArg (normalPlane 2 1) (frameOfPair_timePair_one z.1)).trans
    (z.2.symm ▸ normalPlane_frameOfRotation_one)

/-- The planes of a path ending at one, as a label of framed tangles. -/
def onePlanes : C(OneFramePath, PathSpace (baseMap 0 2 1)) where
  toFun z := ⟨(PUnit.unit, pathPlanes z.1), pathPlanes_one_eq z⟩
  continuous_toFun :=
    (continuous_const.prodMk (pathPlanes.continuous.comp continuous_subtype_val)).subtype_mk _

/-- A path of planes that ends at the base plane, as a label at the frame of one. -/
def baseLabel : C(PathSpace (baseMap 0 2 1), PathSpace (normalPlane 2 1)) where
  toFun y := ⟨(frameOfRotation 1, y.1.2), y.2.trans normalPlane_frameOfRotation_one.symm⟩
  continuous_toFun :=
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The lift of a path of planes that ends at the base plane. -/
def oneLift : C(PathSpace (baseMap 0 2 1), OneFramePath) where
  toFun y := ⟨ofPathLabel (baseLabel y), rotationOfFrame_frameOfRotation 1⟩
  continuous_toFun := (ofPathLabel.continuous.comp baseLabel.continuous).subtype_mk _

/-- Crossing, on the paths that end at one. -/
def oneCrossing : C(I × OneFramePath, OneFramePath) where
  toFun w := ⟨crossing (w.1, w.2.1), (frameRot_crossing _ _).trans w.2.2⟩
  continuous_toFun := (crossing.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Sliding, on the paths that end at one. -/
def oneSliding : C(I × OneFramePath, OneFramePath) where
  toFun w := ⟨sliding (w.1, w.2.1), (frameRot_sliding _ _).trans w.2.2⟩
  continuous_toFun := (sliding.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The lift of the planes of a path is the end of its sliding. -/
theorem oneSliding_one (z : OneFramePath) : oneSliding (1, z) = oneLift (onePlanes z) := by
  refine Subtype.ext ((sliding_one z.1).trans (congrArg ofPathLabel ?_))
  exact Subtype.ext (Prod.ext (congrArg frameOfRotation z.2) rfl)

/-- The planes of the lift of a path of planes are that path. -/
theorem onePlanes_oneLift (y : PathSpace (baseMap 0 2 1)) : onePlanes (oneLift y) = y :=
  Subtype.ext (Prod.ext rfl (pathPlanes_ofPathLabel (baseLabel y)))

/-- The crossed paths are those from which sliding starts. -/
theorem oneSliding_zero (z : OneFramePath) : oneSliding (0, z) = oneCrossing (1, z) :=
  Subtype.ext (sliding_zero z.1)

/-- Coherent transformations out of the intervals into a space with contractible zeroth level
form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat_intN {N : ℕ} {C : NUpleSimplicialSpace.{0} N}
    (hK : ∀ d, SSet.KanComplex (C.obj d))
    (h₀ : IsWeakEquivalence (toUnit (C.obj (op (zeroIndex N))))) :
    IsWeakEquivalence (toUnit (coherentNat (IntN N) C)) := by
  let P := (Functor.const (Fin N → SimplexCategory)ᵒᵖ).obj PUnit.{1}
  let u : IntN N ⟶ P ⋙ discrete :=
    { app := fun d => { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have hu : IsWeakEquivalence (coherentNat.precomp u C) :=
    isWeakEquivalence_precomp_intN u (fun d => by
      have : IsIso (toUnit ((P ⋙ discrete).obj d)) :=
        ⟨{ app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }, rfl,
          toUnit_unique _ _⟩
      exact isWeakEquivalence_of_isIso _) hK
  refine hu.of_comp_left ?_
  rw [toUnit_unique (coherentNat.precomp u C ≫ toUnit _)
    (coherentNat.evalAt (F := P ⋙ discrete) (G := C) _ (zeroUniversal N).elt ≫ toUnit _)]
  exact ((zeroUniversal N).isWeakEquivalence_evalAt C).comp h₀

end HigherFusion

end
