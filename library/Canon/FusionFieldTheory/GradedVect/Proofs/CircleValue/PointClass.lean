/-
The class of the value at the point of the strict values of a lifted theory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairClasses
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationTarget
import Canon.FusionFieldTheory.Proofs.Powers.FamilyValue
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable

/-!
# The value at the point

The strict value of a transformation at a simplex lies in the component of the unit of its
evaluation there. So the strict values of a lifted theory take the point to the class of the
object of the lift, carried to the replaced undercategory of the functor of the model; when this
object is realised from an object under the unit, that class is realised from its image.

## Main results

* `FusionFieldTheory.π₀_mk_strictHom_app`: strict values in components of evaluations.
* `FusionFieldTheory.CircleValue.nonempty_valueClass_iso`: **the class of the point.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding decalage
open CobordismLow
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (toModel targetMap)
open FusionFieldTheory.Codiagonal (decalage decalageMap realiseUnder unitPoint)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}

/-- The strict value at a simplex lies in the component of the unit of the evaluation. -/
theorem π₀_mk_strictHom_app (hG : ∀ d, SSet.KanComplex (G.obj d)) (v : coherentNat F G _⦋0⦌)
    (d : J) (q : (F.obj d) _⦋0⦌) :
    SSet.π₀.mk (((strictHom v).app d).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit G).app d).app (op ⦋0⦌)
        ((coherentNat.evalAt d q).app (op ⦋0⦌) v)) := by
  have h := (isHomotopic_strictHom_familyTheory hG (SSet.const v : Δ[0] ⟶ _) d q).π₀_mk_eq
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  rw [strictHom_familyTheory_const] at h
  simpa [Canon.mapSpace.proj] using h

namespace CircleValue

/-- Units of replacements are natural at the objects of levels. -/
theorem map_unit_app_objMap {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (α : D ⟶ D')
    (x : (D.obj (1 : ℕ)).Obj) :
    ((Canon.InjectiveReplacement.map (Functor.uncurry.map α)).app (DimensionOne.Index.mk 1 0)).app
        (op ⦋0⦌) (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app
          (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌) x) =
      NUpleSimplicialSpace.objMap ((DimensionOne.modelUnit D').app (1 : ℕ))
        (NUpleSimplicialSpace.objMap (α.app (1 : ℕ)) x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α))
      (DimensionOne.Index.mk 1 0)) (op ⦋0⦌)) x
  refine h.trans (Eq.symm ?_)
  change (((DimensionOne.modelUnit D').app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) _ = _
  rw [modelUnit_app]
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The class of the point.** The strict values of a transformation whose evaluation at the
point is in the component of a realised object take the point to the class realised from the
image of the object under the unit in the functor of the model. -/
theorem nonempty_valueClass_iso (hC : IsSymmetricMonoidalComplete C)
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    {pp : (((modelCells C).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    (hpp : (((toModel C).app (0 : ℕ)).app (op Codiagonal.pointIndex)).app (op ⦋0⦌) p = pp)
    {v : (coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) _⦋0⦌}
    {x : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj}
    (hv : SSet.π₀.mk ((coherentNat.evalAt (DimensionOne.Index.mk 1 0) (framesPoint 1)).app
      (op ⦋0⦌) v) = SSet.π₀.mk x)
    {a : LabelBicat hC (1 : ℕ)} {f : (⟨unitPoint C p (1 : ℕ)⟩ : LabelBicat hC (1 : ℕ)) ⟶ a}
    (hx : hoCat.mk x = (realiseUnder p hC (1 : ℕ)).obj ⟨a, f⟩)
    (hr : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel C) (1 : ℕ)).obj
      ⟨unitPoint C p (1 : ℕ)⟩ = ⟨unitPoint (modelCells C) pp (1 : ℕ)⟩) :
    Nonempty (valueClass (strictHom v ≫ underModel C) (framesPoint 1) ≅
      (hoCat.map ((DimensionOne.modelUnit
        (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))).obj
        ((realiseUnder pp (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)).obj
          ((BicatCoslice.map (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
            (toModel C) (1 : ℕ)) hr).obj ⟨a, f⟩))) := by
  rw [show (realiseUnder pp (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)).obj
      ((BicatCoslice.map _ hr).obj ⟨a, f⟩) =
    (hoCat.map ((Codiagonal.map (decalageMap (toModel C))).app (1 : ℕ))).obj (hoCat.mk x) from
      (Functor.congr_obj (Codiagonal.realiseUnder_target (toModel C) hpp hC _ (1 : ℕ) hr)
        ⟨a, f⟩).trans (congrArg
          (hoCat.map ((Codiagonal.map (decalageMap (toModel C))).app (1 : ℕ))).obj hx.symm)]
  refine CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq ?_
  have h := (π₀_mk_strictHom_app (fun d ↦ Codiagonal.kanComplex_obj
    (Codiagonal.isTarget_decalage (Local.isTarget_of_isSymmetricMonoidalComplete hC)) d) v
      (DimensionOne.Index.mk 1 0) (framesPoint 1))
  refine ((EdgePairs.π₀_mk_app_eq ((underModel C).app _) h).trans
    (EdgePairs.π₀_mk_app_eq ((underModel C).app _)
      (EdgePairs.π₀_mk_app_eq _ hv))).trans (congrArg SSet.π₀.mk ?_)
  exact map_unit_app_objMap (Codiagonal.map (decalageMap (toModel C))) x

end CircleValue

end FusionFieldTheory
