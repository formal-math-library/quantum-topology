/-
The category of simplices of the spaces of morphisms to an object of little cubes.
-/
import Canon.InfinityCat.LittleCubesOperad
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Simplices of morphisms over an object of the category of operators

Let `f` be a functor from a category `D` to the category of operators of the little cubes and `y`
an object there.  An object over `y` is an object `z` of `D` with a family, parametrised by a
standard simplex, of morphisms from `f z` to `y`; a morphism is a morphism of `D` with a map of
simplices under which the families agree.  The objects of `D` over `x` are among the objects
over `f x`, as the families with one member.

## Main definitions

* `FactorizationHomology.SimplicesOver f y`: the category.
* `FactorizationHomology.SimplicesOver.ofOver f x`: the inclusion of the objects over `x`.
* `FactorizationHomology.SimplicesOver.vertical W`: the morphisms over morphisms of a class.
-/

open CategoryTheory InfinityCat Simplicial

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {D : Type} [SmallCategory D]

/-- An object of `D` with a simplex of morphisms from its image to `y`. -/
structure SimplicesOver (f : D ⥤ CubeFam n) (y : CubeFam n) : Type where
  /-- The object of `D`. -/
  obj : D
  /-- The dimension of the simplex. -/
  dim : SimplexCategory
  /-- The morphisms, parametrised by the standard simplex. -/
  simplex : C(stdSimplex ℝ (Fin (dim.len + 1)), f.obj obj ⟶ y)

namespace SimplicesOver

variable {f : D ⥤ CubeFam n} {y : CubeFam n}

/-- A morphism of simplices over `y`: a morphism in `D` and a map of simplices under which the
families of morphisms agree. -/
@[ext]
structure Hom (a b : SimplicesOver f y) : Type where
  /-- The morphism in `D`. -/
  left : a.obj ⟶ b.obj
  /-- The map of simplices. -/
  dimMap : a.dim ⟶ b.dim
  /-- The families agree. -/
  w : ∀ t, f.map left ≫ b.simplex (stdSimplex.map dimMap t) = a.simplex t

/-- Simplices over `y` form a category. -/
instance category : SmallCategory (SimplicesOver f y) where
  Hom := Hom
  id a := ⟨𝟙 _, 𝟙 _, fun t => by simp⟩
  comp {a b c} p q := ⟨p.left ≫ q.left, p.dimMap ≫ q.dimMap, fun t => by
    rw [Functor.map_comp, Category.assoc, ← p.w t, ← q.w, stdSimplex.map_comp_apply]
    rfl⟩

/-- Morphisms of simplices over `y` with the same components are equal. -/
@[ext]
theorem hom_ext {a b : SimplicesOver f y} {p q : a ⟶ b} (h : p.left = q.left)
    (h' : p.dimMap = q.dimMap) : p = q :=
  Hom.ext h h'

@[simp]
theorem id_left (a : SimplicesOver f y) : Hom.left (𝟙 a) = 𝟙 a.obj :=
  rfl

@[simp]
theorem comp_left {a b c : SimplicesOver f y} (p : a ⟶ b) (q : b ⟶ c) :
    (p ≫ q).left = p.left ≫ q.left :=
  rfl

@[simp]
theorem id_dimMap (a : SimplicesOver f y) : Hom.dimMap (𝟙 a) = 𝟙 a.dim :=
  rfl

@[simp]
theorem comp_dimMap {a b c : SimplicesOver f y} (p : a ⟶ b) (q : b ⟶ c) :
    (p ≫ q).dimMap = p.dimMap ≫ q.dimMap :=
  rfl

variable (f) in
/-- The objects of `D` over `x`, as families with one member over `f x`. -/
def ofOver (x : D) : Over x ⥤ SimplicesOver f (f.obj x) where
  obj z := ⟨z.left, ⦋0⦌, ContinuousMap.const _ (f.map z.hom)⟩
  map {z z'} φ := ⟨φ.left, 𝟙 _, fun _ => by
    show f.map φ.left ≫ f.map z'.hom = f.map z.hom
    rw [← Functor.map_comp, Over.w]⟩
  map_id z := rfl
  map_comp φ ψ := rfl

variable (f y) in
/-- The morphisms whose morphism in `D` lies in a class `W`. -/
def vertical (W : MorphismProperty D) : MorphismProperty (SimplicesOver f y) :=
  fun _ _ p => W p.left

/-- The inclusion of the objects over `x` keeps the class `W`. -/
theorem vertical_ofOver_map {x : D} (W : MorphismProperty D) {z z' : Over x} (φ : z ⟶ z') :
    vertical f (f.obj x) W ((ofOver f x).map φ) ↔ W φ.left :=
  Iff.rfl

end SimplicesOver

end FactorizationHomology
