/-
Bimodules over a linear category as functors linear in each variable.
-/
import Canon.CategoryTheory.Linear.Bimodule
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Bimodules as functors linear in each variable

`CategoryTheory.Linear.IsBimodule` asks exactly that the two families of partial functors of a
functor `C ⥤ Cᵒᵖ ⥤ ModuleCat k` are additive and homogeneous, in Mathlib's sense.
-/

universe u v w w'

namespace CategoryTheory.Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A functor is a bimodule exactly when it is linear in the first variable with the second
fixed, and additive and homogeneous in the second with the first fixed. -/
theorem isBimodule_iff_linear (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k) :
    IsBimodule k M ↔
      (∀ x : Cᵒᵖ, (M.flip.obj x).Additive ∧ (M.flip.obj x).Linear k) ∧
        ∀ y : C, (M.obj y).Additive ∧ ∀ (a b : C) (f : a ⟶ b) (r : k),
          (M.obj y).map (r • f).op = r • (M.obj y).map f.op := by
  constructor
  · intro h
    refine ⟨fun x => ⟨⟨fun {a b f g} => h.map_add (X := x.unop) f g⟩,
      ⟨fun f r => h.map_smul (X := x.unop) r f⟩⟩,
      fun y => ⟨⟨fun {a b f g} => ?_⟩, fun a b f r => h.map_op_smul r f⟩⟩
    exact h.map_op_add f.unop g.unop
  · rintro ⟨h₁, h₂⟩
    exact
      { map_add := fun {X Y Y'} f g => (h₁ (.op X)).1.map_add
        map_smul := fun {X Y Y'} r f => (h₁ (.op X)).2.map_smul f r
        map_op_add := fun {X X' Y} f g => (h₂ Y).1.map_add (f := f.op) (g := g.op)
        map_op_smul := fun {X X' Y} r f => (h₂ Y).2 _ _ f r }

end CategoryTheory.Linear
