/-
Additive functors on idempotent completions of formal sums.
-/
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Additive functors on idempotent completions of formal sums

An additive functor acts on formal sums entry by entry, and hence on their idempotent
completions. The two categories may have morphisms in different universes.

## Main definitions

* `KTheory.karoubiMatMap`: the induced functor.
-/

universe v v' u u'

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace KTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The image of a matrix of morphisms, entry by entry. -/
def matMapHom {M N : Mat_ C} (f : M ⟶ N) :
    ({ ι := M.ι, X := fun i => F.obj (M.X i) } : Mat_ D) ⟶
      { ι := N.ι, X := fun i => F.obj (N.X i) } :=
  fun i j => F.map (f i j)

/-- The image of a product of matrices is the product. -/
theorem matMapHom_comp {M N K : Mat_ C} (f : M ⟶ N) (g : N ⟶ K) :
    matMapHom F (f ≫ g) = matMapHom F f ≫ matMapHom F g := by
  ext i j
  exact (F.map_sum _ _).trans (Finset.sum_congr rfl fun l _ => F.map_comp _ _)

/-- The functor of idempotent completions of formal sums. -/
def karoubiMatMap : Karoubi (Mat_ C) ⥤ Karoubi (Mat_ D) where
  obj P :=
    { X := ⟨P.X.ι, fun i => F.obj (P.X.X i)⟩
      p := matMapHom F P.p
      idem := by rw [← matMapHom_comp, P.idem] }
  map f :=
    { f := matMapHom F f.f
      comm := by
        show matMapHom F _ ≫ matMapHom F _ ≫ matMapHom F _ = matMapHom F _
        rw [← matMapHom_comp, ← matMapHom_comp, f.comm] }
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ (matMapHom_comp F f.f g.f)

instance : (karoubiMatMap F).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ <| by
    ext i j
    exact F.map_add (f := f.f i j) (g := g.f i j)

end KTheory
