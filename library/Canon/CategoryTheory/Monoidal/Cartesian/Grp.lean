import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C]

section TensorLeftMonad

variable [MonoidalCategory C] (G : C) [MonObj G]

@[simps!]
def MonObj.tensorLeftMonad : Monad C where
  toFunctor := tensorLeft G
  η :=
    { app X := (λ_ X).inv ≫ MonObj.one (X := G) ▷ X
      naturality X Y f := by
        change f ≫ (λ_ Y).inv ≫ _ = ((λ_ X).inv ≫ _) ≫ G ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc] }
  μ :=
    { app X := (α_ G G X).inv ≫ MonObj.mul (X := G) ▷ X
      naturality X Y f := by
        change G ◁ G ◁ f ≫ (α_ G G Y).inv ≫ _ = ((α_ G G X).inv ≫ _) ≫ G ◁ f
        rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc] }
  assoc X := by
    dsimp
    calc _ = 𝟙 _ ⊗≫ (G ◁ MonObj.mul (X := G) ≫ MonObj.mul (X := G)) ▷ X := by monoidal
      _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal
  left_unit X := by
    dsimp
    calc _ = ((λ_ G).inv ≫ MonObj.one (X := G) ▷ G ≫ MonObj.mul (X := G)) ▷ X := by monoidal
      _ = _ := by rw [MonObj.one_mul]; simp only [Iso.inv_hom_id, id_whiskerRight]
  right_unit X := by
    dsimp
    calc _ = ((ρ_ G).inv ≫ G ◁ MonObj.one (X := G) ≫ MonObj.mul (X := G)) ▷ X := by monoidal
      _ = _ := by rw [MonObj.mul_one]; simp only [Iso.inv_hom_id, id_whiskerRight]

end TensorLeftMonad

section CechNerveTerminalFrom

variable [HasFiniteProducts C]

@[simps]
noncomputable def cechNerveTerminalFromFunctor : C ⥤ SimplicialObject C where
  obj X := cechNerveTerminalFrom X
  map f :=
    { app n := Limits.Pi.map fun _ => f
      naturality m n g := Limits.Pi.hom_ext _ _ fun j => by
        simp only [cechNerveTerminalFrom, Category.assoc, Pi.map_π, limit.lift_π_assoc, Fan.mk_pt,
          Discrete.functor_obj_eq_as, Fan.mk_π_app, limit.lift_π] }
  map_id X := by ext n; exact Limits.Pi.map_id (f := fun _ : Fin (n.unop.len + 1) => X)
  map_comp f g := by
    ext n; exact (Limits.Pi.map_comp_map (fun _ : Fin (n.unop.len + 1) => f) fun _ => g).symm

end CechNerveTerminalFrom

end CategoryTheory
