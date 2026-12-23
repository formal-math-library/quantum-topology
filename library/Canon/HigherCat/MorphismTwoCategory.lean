import Canon.HigherCat.Adjoints
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.HoCat
import Mathlib.CategoryTheory.Category.Cat

/-!
# The homotopy 2-categories of a symmetric monoidal higher category

A symmetric monoidal `(∞, n)`-category has for each `-1 ≤ k ≤ n - 2` a 2-category of
`k`-morphisms. Here a symmetric monoidal `(∞, n)`-category is a functor `A` from Segal's category
`Γ` to n-uple simplicial spaces, and a 2-category is given in Tamsamani's way: as a simplicial
category whose value at `⦋0⦌` is the groupoid of objects, at `⦋1⦌` the category of 1-morphisms and
2-morphisms, and at `⦋m⦌` the category of chains of `m` composable 1-morphisms with their
composites.

All of them are read off the bar construction `deloopingSpace A`, whose `(k + 1)`-morphisms are
the `k`-morphisms of `A`. So the case `k = -1`, one object with the objects of `A` composed by the
monoidal product, needs no clause of its own.

## Main definitions

* `HigherCat.morphismTwoCategory j`: the functor sending `A` to the 2-category of its
  `(j - 1)`-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A simplicial space, read as a 1-uple simplicial space. -/
def lineFunctor : SimplicialObject SSet.{u} ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op

/-- The homotopy category, as a functor of the simplicial space. -/
noncomputable def lineHoCat : SimplicialObject SSet.{u} ⥤ Cat.{u, u} where
  obj S := Cat.of (hoCat (lineFunctor.obj S))
  map f := (hoCat.map (lineFunctor.map f)).toCatHom
  map_id S := by rw [CategoryTheory.Functor.map_id, hoCat.map_id]; rfl
  map_comp f g := by rw [CategoryTheory.Functor.map_comp, hoCat.map_comp]; rfl

/-- The homotopy 2-category of `k`-morphisms of a symmetric monoidal `(∞, n)`-category, for
`k = j - 1`, as a functor of it to simplicial categories. Its value at `⦋a⦌` is the homotopy
category of the simplicial space of `(j, a, •, 0, …, 0)` cells of the bar construction: the first
`j` entries are `1`, the entry `a` composes `(k + 1)`-morphisms and the remaining one
`(k + 2)`-morphisms. For `j = 0` the value at `⦋0⦌` is the homotopy category of `A⟨0⟩`, a
contractible space, and that at `⦋1⦌` that of the objects and 1-morphisms of `A`, composed in the
simplicial direction by the monoidal product. For `j > 0` they are the homotopy categories of
`k`-morphisms and of `(k + 1)`-morphisms and `(k + 2)`-morphisms of `A⟨1⟩`.

See more: dsps-dualizable-tensor-categories p.89
See more: dsps-dualizable-tensor-categories p.89

Convention: j is the source's k + 1; a 2-category is a simplicial category in Tamsamani's sense, so for complete Segal values objects are such up to equivalence of groupoids; equivalence of (k + 2)-morphisms is homotopy, which completeness makes equivalence; stated for every functor from Γ. -/
noncomputable def morphismTwoCategory {n : ℕ} (j : Fin n) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  deloopingSpaceFunctor n ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor ((j : ℕ) + 1) (n + 1)).op) ⋙
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lineHoCat

end HigherCat
