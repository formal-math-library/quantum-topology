import Mathlib.CategoryTheory.EqToHom

/-!
# Diagrams of equal maps

A diagram commutes if one of equal maps does, where the objects may be written in another way.  Then
only the maps are compared, and no composite is unfolded.

## Main results

* `CategoryTheory.comp_heq_comp`: composites in two forms of one category.
* `CategoryTheory.comp_eq_of_heq`: commutative triangles.
* `CategoryTheory.comp_eq_comp_of_heq`: commutative squares.
* `CategoryTheory.comp_eq_comp_of_category_heq`: commutative squares in two forms of one category.
-/

universe v v' u u'

namespace CategoryTheory

/-- Composites in two forms of one category agree when their parts do. -/
theorem comp_heq_comp {A B : Type u} [i : Category.{v} A] [j : Category.{v} B] (h : A = B)
    (hi : i ≍ j) {X Y Z : A} {X' Y' Z' : B} (hX : X ≍ X') (hY : Y ≍ Y') (hZ : Z ≍ Z') {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst h hi hX hY hZ hf hg
  rfl

/-- Commutative triangles in two forms of one category. -/
theorem comp_eq_of_category_heq {A B : Type u} [i : Category.{v} A] [j : Category.{v} B]
    {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {a : X ⟶ Z} {X' Y' Z' : B} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a' : X' ⟶ Z'} (w : f' ≫ g' = a') (h : A = B) (hi : i ≍ j) (hX : X ≍ X') (hY : Y ≍ Y')
    (hZ : Z ≍ Z') (hf : f ≍ f') (hg : g ≍ g') (ha : a ≍ a') : f ≫ g = a :=
  eq_of_heq ((comp_heq_comp h hi hX hY hZ hf hg).trans ((heq_of_eq w).trans ha.symm))

/-- Commutative squares in two forms of one category. -/
theorem comp_eq_comp_of_category_heq {A B : Type u} [i : Category.{v} A] [j : Category.{v} B]
    {X Y Z W : A} {f : X ⟶ Y} {g : Y ⟶ Z} {a : X ⟶ W} {b : W ⟶ Z} {X' Y' Z' W' : B} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} {a' : X' ⟶ W'} {b' : W' ⟶ Z'} (w : f' ≫ g' = a' ≫ b') (h : A = B) (hi : i ≍ j)
    (hX : X ≍ X') (hY : Y ≍ Y') (hZ : Z ≍ Z') (hW : W ≍ W') (hf : f ≍ f') (hg : g ≍ g')
    (ha : a ≍ a') (hb : b ≍ b') : f ≫ g = a ≫ b :=
  comp_eq_of_category_heq w h hi hX hY hZ hf hg (comp_heq_comp h hi hX hW hZ ha hb)

/-- Equal isomorphisms of functors have equal inverses at equal objects. -/
theorem Iso.inv_app_heq {C C' : Type u} {D D' : Type u'} [i : Category.{v} C] [i' : Category.{v} C']
    [j : Category.{v'} D] [j' : Category.{v'} D'] (hC : C = C') (hi : i ≍ i') (hD : D = D')
    (hj : j ≍ j') {F G : C ⥤ D} {F' G' : C' ⥤ D'} (hF : F ≍ F') (hG : G ≍ G') {α : F ≅ G}
    {α' : F' ≅ G'} (hα : α ≍ α') {X : C} {X' : C'} (hX : X ≍ X') :
    α.inv.app X ≍ α'.inv.app X' := by
  subst hC hi hD hj hF hG hα hX
  rfl

variable {C : Type*} [Category* C] {A B D E A' B' D' E' : C} {f : A ⟶ B} {g : B ⟶ D}

/-- Commutative triangles do not change along equalities. -/
theorem comp_eq_of_heq {h : A ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : A' ⟶ D'} (w : f' ≫ g' = h')
    (hA : A = A') (hB : B = B') (hD : D = D') (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') :
    f ≫ g = h :=
  eq_of_heq ((heq_comp hA hB hD hf hg).trans ((heq_of_eq w).trans hh.symm))

/-- Commutative squares do not change along equalities. -/
theorem comp_eq_comp_of_heq {h : A ⟶ E} {i : E ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : A' ⟶ E'}
    {i' : E' ⟶ D'} (w : f' ≫ g' = h' ≫ i') (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') (hi : i ≍ i') : f ≫ g = h ≫ i :=
  comp_eq_of_heq w hA hB hD hf hg (heq_comp hA hE hD hh hi)

/-- Composites of three maps do not change along equalities. -/
theorem comp_comp_eq_of_heq {h : D ⟶ E} {i : A ⟶ E} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : D' ⟶ E'}
    {i' : A' ⟶ E'} (w : f' ≫ g' ≫ h' = i') (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') (hi : i ≍ i') : f ≫ g ≫ h = i :=
  comp_eq_of_heq w hA hB hE hf (heq_comp hB hD hE hg hh) hi

/-- Two commutative squares side by side. -/
theorem comp_eq_comp_of_squares {r : A ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {r' : A' ⟶ D'}
    {a : A' ⟶ A} {b : B' ⟶ B} {d : D' ⟶ D} (hr : r = f ≫ g) (hr' : r' = f' ≫ g')
    (h : f' ≫ b = a ≫ f) (h' : g' ≫ d = b ≫ g) : r' ≫ d = a ≫ r := by
  rw [hr, hr', Category.assoc, h', ← Category.assoc, h, Category.assoc]

end CategoryTheory
