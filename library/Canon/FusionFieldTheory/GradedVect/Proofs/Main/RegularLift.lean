/-
The regular boundary lifted out of the unit of a part of a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedDualizable
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveEvaluation
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The regular boundary in a part

Let a part of a presented 3-category contain the classes of bimodule categories with adjoints.
Out of every point over no labels it has a 1-morphism to the object of a split separable tensor
category whose image is, up to invertible 1-morphisms, the regular boundary of that category. The
value of the rows of a theory of curves with that object as value is the component of the object.

## Main results

* `FusionFieldTheory.exists_regularLift`: **the regular boundary out of the unit.**
* `FusionFieldTheory.π₀_mk_rowObject_objMark`: the rows of a theory with a given value.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat CobordismLow
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (targetMap)
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Codiagonal (pointIndex unitLabel unitPoint rowObject labelMap_unitPoint)
open FusionFieldTheory.CircleValue (curves rowsTheory)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {ι : D ⟶ A} {F : Set (EdgeClasses A)} (hF : IsClosedEdges F)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hGF : adjointEdges P ⊆ F)
  (hv : idClass (SSet.π₀.mk (P.obj (FinTensorCat.vect k))) ∈ F)
  (hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

include hF hι hGF hv in
/-- **The regular boundary out of the unit**: a 1-morphism of the part from the unit to a lift of
a split separable tensor category, read as its regular boundary up to invertible 1-morphisms. -/
theorem exists_regularLift {B : FinTensorCat.{0, 0, 1} k} (hB : IsSplitSeparable B)
    (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)
    {y : LabelBicat hD₂ oneLabel}
    (hy : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt B) :
    ∃ (f : unitLabel p hD₂ oneLabel ⟶ y)
      (i : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
        (unitLabel p hD₂ oneLabel) ⟶ (labelReading P hA₂).pt (FinTensorCat.vect k))
      (j : (labelReading P hA₂).pt B ⟶
        (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y),
      IsInvertible i ∧ IsInvertible j ∧
        Nonempty ((targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map f ≅
          i ≫ (labelReading P hA₂).one (vectRegular B) ≫ j) := by
  let Φ := targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel
  obtain ⟨y₀, hy₀⟩ := exists_targetMap_obj_eq_pt hF hι hD₂ hA₂ P hv
  have : IsSemisimple (vectRegular B).carrier := hB.separable.2.1.toIsSemisimple
  obtain ⟨g, -, -, -, hg⟩ := exists_adjoint_lifts P hA₂ hF hι hD₂ hGF
    (labelEdge_mem_adjointEdges_fromVect P hB (vectRegular B) hB.scalar) hy₀ hy
  obtain ⟨o, ho⟩ := exists_π₀_unit_eq_of_vect hι hD₂ hA₂ P hy₀
  have hU : SSet.π₀.mk (unitLabel p hD₂ oneLabel).mark = SSet.π₀.mk y₀.mark :=
    (congrArg (fun a ↦ SSet.π₀.mk a.mark)
      (labelMap_unitPoint p hD₂ (SegalGamma.unitHom oneLabel)).symm).trans
      ((π₀_mk_app_eq (((Bridge.cellsMap 1 ((D ⋙ truncation 2 1).map
        (SegalGamma.unitHom oneLabel))).app (op ⦋0⦌)).app (op ⦋0⦌))
          (π₀_eq_of_noLabel ⟨unitPoint _ p noLabel⟩ o)).trans ho)
  obtain ⟨q, hq⟩ := exists_invertible_of_π₀_eq hU
  refine ⟨q ≫ g, Φ.map q ≫ eqToHom hy₀, eqToHom hy.symm,
    (isInvertible_map Φ hq).comp (isInvertible_eqToHom hy₀), isInvertible_eqToHom hy.symm, ?_⟩
  have key : ∀ {a b : LabelBicat hA₂ oneLabel} (hx : Φ.obj y₀ = a) (hz : Φ.obj y = b),
      Nonempty (Φ.map g ≅ eqToHom hx ≫ (Extension.targetHom (hC := hD₂) (hC' := hA₂)
        (Functor.whiskerRight ι (truncation 2 1)) hx hz).obj g ≫ eqToHom hz.symm) := by
    intro a b hx hz
    subst hx hz
    exact ⟨(λ_ _).symm ≪≫ Bicategory.whiskerLeftIso _ (ρ_ _).symm⟩
  obtain ⟨e⟩ := key hy₀ hy
  rw [hg] at e
  exact ⟨Φ.mapComp q g ≪≫ Bicategory.whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm⟩

/-- **The rows of a theory of curves with the value `d`** are at the point in the component of
the mark of `d`. -/
theorem π₀_mk_rowObject_objMark
    {u : (coherentNat (forgetLast ⋙ CobordismLow.Opens.fieldBord (Canon.Bordism.frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌} {d : (D.obj (1 : ℕ)).Obj}
    (hu : SSet.π₀.mk ((TwoDim.evalBase _).app (op ⦋0⦌) ((TwoDim.constantColour _).app (op ⦋0⦌)
        ((RotationSphere.smoothTheory _).app (op ⦋0⦌) u))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d)) :
    SSet.π₀.mk (rowObject (D ⋙ truncation 2 1) oneLabel
        (mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d))) =
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
        (rowsTheory u)) := by
  rw [CircleValue.evalAt_rowsTheory, ← NatTrans.comp_app_apply, TwoDim.constantColour_evalBase,
    ← NatTrans.comp_app_apply, RotationSphere.smoothTheory] at *
  let f : objectIndex 2 ⟶ CircleValue.rowLevel.obj (objectIndex 1) :=
    (𝟙 _, (toZero _).op)
  have hy : ((forgetLast ⋙ curves).map f).app (op ⦋0⦌)
      ((RotationSphere.continuousCurves.app (objectIndex 2)).app (op ⦋0⦌)
        (HigherBord.PBordFrGamma.point 1)) =
      (CircleValue.toRowLevel.app (objectIndex 1)).app (op ⦋0⦌) (framesPoint 1) := by
    have hf : forgetLast.map f = CircleValue.rowUnit.app (objectIndex 1) :=
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦
        Subsingleton.elim (α := (_ : SimplexCategory) ⟶ ⦋0⦌) _ _))
    have hp : (RotationSphere.continuousCurves.app (objectIndex 2)).app (op ⦋0⦌)
        (HigherBord.PBordFrGamma.point 1) = framesPoint 1 :=
      congrArg ((DimensionOne.framesFieldIso.hom.app (objectIndex 1)).app (op ⦋0⦌))
        (CobordismLow.toContinuousBord_app_point 1)
    change (curves.map (forgetLast.map f)).app (op ⦋0⦌) _ = _
    rw [hf, hp]
    rfl
  rw [← hy]
  refine Eq.trans ?_ (coherentNat.π₀_mk_evalAt_map u f _).symm
  have hu' := (congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) u))
    (coherentNat.precomp_evalAt RotationSphere.continuousCurves (objectIndex 2)
      (HigherBord.PBordFrGamma.point 1))).symm.trans hu
  let G := (Functor.uncurry.obj (D ⋙ truncation 2 1)).map f
  refine Eq.trans ?_ ((SSet.mapπ₀_mk G _).symm.trans ((congrArg (SSet.mapπ₀ G) hu').trans
    (SSet.mapπ₀_mk G _))).symm
  refine congrArg SSet.π₀.mk ?_
  have h : ∀ {a b c : Fin 3 → SimplexCategory} (φ : a ⟶ b) (ψ : b ⟶ c)
      (z : ((D.obj (1 : ℕ)).obj (op c)) _⦋0⦌),
      ((D.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) (((D.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) z) =
        ((D.obj (1 : ℕ)).map (φ ≫ ψ).op).app (op ⦋0⦌) z := fun φ ψ z ↦ by
    rw [op_comp, Functor.map_comp]
    rfl
  have eG : G = ((D ⋙ truncation 2 1).obj oneLabel).map f.2 := by
    change ((D ⋙ truncation 2 1).map (𝟙 oneLabel)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  rw [eG]
  refine ((congrArg _ (h _ _ _)).trans (h _ _ _)).trans (Eq.trans ?_ (h _ _ _).symm)
  exact congrArg (fun φ ↦ ((D.obj (1 : ℕ)).map (Quiver.Hom.op φ)).app (op ⦋0⦌) d)
    (funext fun i ↦ Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)

end FusionFieldTheory
