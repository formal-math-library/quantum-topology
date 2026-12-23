import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Simplicial sets with an action of a simplicial group

The category of simplicial sets with an action of a simplicial group `G`, with its forgetful
functor. For `G = Sing GL(d)` it is the category of values of the functor `C_d`.
-/

open CategoryTheory

noncomputable section

namespace SimplicialGroupAction

/-- A simplicial set with an action of a simplicial group `G`: the group of `n`-simplices acts on
the `n`-simplices, and the simplicial operators respect the actions.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21 -/
structure SSetWithAction (G : SimplicialObject GrpCat.{0}) where
  /-- The underlying simplicial set. -/
  X : SSet.{0}
  /-- The action in each degree. -/
  smul (n : SimplexCategoryᵒᵖ) : G.obj n → X.obj n → X.obj n
  /-- The unit acts as the identity. -/
  one_smul (n : SimplexCategoryᵒᵖ) (x : X.obj n) : smul n 1 x = x
  /-- A product acts as the composite. -/
  mul_smul (n : SimplexCategoryᵒᵖ) (g h : G.obj n) (x : X.obj n) :
    smul n (g * h) x = smul n g (smul n h x)
  /-- The simplicial operators respect the actions. -/
  map_smul ⦃n m : SimplexCategoryᵒᵖ⦄ (f : n ⟶ m) (g : G.obj n) (x : X.obj n) :
    X.map f (smul n g x) = smul m (G.map f g) (X.map f x)

namespace SSetWithAction

variable {G : SimplicialObject GrpCat.{0}}

/-- An equivariant map.

See more: grady-pavlov-geometric-cobordism-hypothesis p.21 -/
@[ext] structure Hom (A B : SSetWithAction G) where
  /-- The map of simplicial sets. -/
  hom : A.X ⟶ B.X
  /-- It commutes with the actions. -/
  comm (n : SimplexCategoryᵒᵖ) (g : G.obj n) (x : A.X.obj n) :
    hom.app n (A.smul n g x) = B.smul n g (hom.app n x)

instance : Category (SSetWithAction G) where
  Hom A B := Hom A B
  id A := ⟨𝟙 A.X, fun _ _ _ => rfl⟩
  comp α β := ⟨α.hom ≫ β.hom, fun n g x => by
    change β.hom.app n (α.hom.app n _) = _
    rw [α.comm, β.comm]
    rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The functor forgetting the action. -/
def forget : SSetWithAction G ⥤ SSet.{0} where
  obj A := A.X
  map α := Hom.hom α

end SSetWithAction

end SimplicialGroupAction

end
