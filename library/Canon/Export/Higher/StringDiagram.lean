import Canon.HigherCat.NUple
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Simplicial double categories of strings and their spaces of strings

A simplicial family of double categories, each given as a simplicial category with the Segal
condition: the value at `([a], [b])` is read as the category of strings of length `b` in the
column `a`.  Applying Rezk's classifying diagram to every one of these categories gives a triple
simplicial space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace Export

section SegalFunctor

variable (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (m n : ℕ)

/-- The first `m` edges of a string of length `m + n` end where its last `n` edges start. -/
theorem subinterval_last_eq_zero :
    (C.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op).toFunctor ⋙
        (C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).toFunctor =
      (C.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op).toFunctor ⋙
        (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← C.map_comp, ← C.map_comp, ← op_comp,
    ← op_comp, SimplexCategory.const_subinterval_eq, SimplexCategory.const_subinterval_eq]
  congr 5
  simp

/-- The *Segal functor* of a simplicial category `C`: it cuts the objects of `C_{m + n}` into the
pairs of an object of `C_m` and one of `C_n` with an isomorphism in `C_0` from the last vertex of
the first to the first vertex of the second. -/
def segalFunctor :
    C.obj (op ⦋m + n⦌) ⥤ CategoricalPullback
      (C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).toFunctor
      (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).toFunctor :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    ⟨_, _, eqToIso (subinterval_last_eq_zero C m n)⟩

end SegalFunctor

/-- *String-diagram data*: a simplicial family of double categories.  It is a strict diagram `P` of
small categories over two opposite simplex categories, `P(a, b)` being the category of strings of
length `b` in the column `a`, whose columns satisfy the Segal condition: for all `a`, `m` and `n`,
cutting strings of length `m + n` into two parts is an equivalence from `P(a, m + n)` to the
homotopy fibre product of `P(a, m)` and `P(a, n)` over the category of points `P(a, 0)`.

See more: gepner-haugseng-enriched p.16
Convention: a double category is taken as in Remark 2.4.4, with categories for ∞-categories and as a strict diagram; the Segal condition is stated for cuts into two parts; a family has a second simplicial index, in which nothing is asked, and is a single double category where it is constant. -/
structure StringDiagram : Type (u + 1) where
  /-- The categories of strings. -/
  diagram : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}
  /-- Strings are glued from their parts. -/
  isEquivalence_segalFunctor : ∀ (a : SimplexCategoryᵒᵖ) (m n : ℕ),
    (segalFunctor (Prod.sectR a _ ⋙ diagram) m n).IsEquivalence

/-- The nerve of the groupoid of chains of a given length in a category, as a functor of both. -/
def chainGroupoidNerve : Cat.{u, u} × SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj p := nerve (Core (ComposableArrows p.1 p.2.unop.len))
  map {_ q} f := nerveMap ((Functor.whiskeringLeft _ _ _).obj
      (SimplexCategory.toCat.map f.2.unop).toFunctor ⋙
    f.1.toFunctor.mapComposableArrows q.2.unop.len).core
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The *space of strings* `S_P` of string-diagram data `P`: Rezk's classifying diagram of each
category `P(a, b)`, that is the triple simplicial space which at `([a], [b], [c])` is the nerve of
the groupoid of chains of length `c` in `P(a, b)`.

See more: standard textbooks
See more: rezk-model-homotopy-theory p.8
Convention: Rezk's construction, natural in the category, is applied at each pair `([a], [b])` of indices; they are the first two directions and Rezk's index is the third. -/
def StringDiagram.space (P : StringDiagram.{u}) : HigherCat.NUpleSimplicialSpace.{u} 3 :=
  (((Pi.eval (fun _ : Fin 3 ↦ SimplexCategory) 0).op.prod'
      (Pi.eval (fun _ : Fin 3 ↦ SimplexCategory) 1).op).prod'
    (Pi.eval (fun _ : Fin 3 ↦ SimplexCategory) 2).op) ⋙
    P.diagram.prod (𝟭 SimplexCategoryᵒᵖ) ⋙ chainGroupoidNerve

end Export
