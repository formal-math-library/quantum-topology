import Canon.CobordismLow.DimensionOne.Proofs.Power.Duals
import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComplete

/-!
# Degenerate simplices on objects

The index of the simplices of the only direction maps to that of the objects, so objects have
degenerate simplices on them, and the point of the homotopy category given by an object is the
degenerate simplex on it.

## Main definitions and results

* `CobordismLow.DimensionOne.lineIndex`, `objectIndex`: the indices of simplices and of objects.
* `CobordismLow.DimensionOne.fromCore`: the degenerate simplices on objects.
* `CobordismLow.DimensionOne.toOtherHo_obj_pt`: they are the points of the homotopy category.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.DimensionOne

open Canon Canon.GammaSpace HigherCat.Bridge

/-- The index of the simplices in the only direction. -/
abbrev lineIndex (a : SimplexCategory) : MultiSimplex 1 :=
  (MultiSimplicialSpace.directionFunctor 0 fun _ => ⦋0⦌).obj a

/-- The index of the objects. -/
abbrev objectIndex : MultiSimplex 1 := fun _ => ⦋0⦌

/-- The only map to the index of the objects. -/
abbrev toObjectIndex (a : SimplexCategory) : lineIndex a ⟶ objectIndex :=
  fun _ => SimplexCategory.const _ ⦋0⦌ 0

/-- The degenerate simplices on the objects. -/
noncomputable def fromCore (A : GammaSpace.{0} 1) (m : SegalGamma) (a : SimplexCategory) :
    A.obj (m, op objectIndex) ⟶ (A.segalSpaces.obj m).obj (op a) :=
  A.map (X := (m, op objectIndex)) (Y := (m, op (lineIndex a))) (𝟙 m, (toObjectIndex a).op)

/-- Maps to the index of the objects agree. -/
theorem hom_objectIndex_ext {l : MultiSimplex 1} (f g : l ⟶ objectIndex) : f = g :=
  funext fun _ => Subsingleton.elim _ _

/-- The point of the homotopy category given by an object is the degenerate simplex on it. -/
theorem toOtherHo_obj_pt {A : GammaSpace.{0} 1} (hA : A.IsSymmetricMonoidalNFoldSegalSpace)
    (x : ((HigherCat.Bridge.ofGammaSpace A).obj (1 : ℕ)).Obj) :
    ((toOtherHo hA 1).obj (HigherCat.hoCat.mk x)).pt =
      (fromCore A (SegalGamma.mk 1) ⦋0⦌).app (op ⦋0⦌) x := by
  let X := A.levels.obj (SegalGamma.mk 1)
  have key : ∀ {G G' : SimplexCategoryᵒᵖ ⥤ (MultiSimplex 1)ᵒᵖ} (_ : G = G')
      (h : G ⋙ X = G' ⋙ X) (a : SimplexCategoryᵒᵖ) (u : op objectIndex ⟶ G.obj a)
      (u' : op objectIndex ⟶ G'.obj a) (y : (X.obj (op objectIndex)) _⦋0⦌),
      ((eqToHom h).app a).app (op ⦋0⦌) ((X.map u).app _ y) = (X.map u').app _ y := by
    rintro G G' rfl h a u u' y
    rw [Quiver.Hom.unop_inj (hom_objectIndex_ext u.unop u'.unop)]
    rfl
  have e := (congrArg Functor.op (HigherCat.sliceFunctor_zero_zeroIndex (n := 0))).symm
  exact key e (congrArg (· ⋙ X) e) _ _ (toObjectIndex ⦋0⦌).op x

end CobordismLow.DimensionOne
