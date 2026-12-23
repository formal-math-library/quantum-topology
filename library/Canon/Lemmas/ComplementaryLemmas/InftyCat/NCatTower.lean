import Canon.CategoryTheory.Omega.Basic.NCatTower
import Canon.Lemmas.ComplementaryLemmas.InftyCat.DiscreteCategoryObject

/-!
# The ∞-categories of n-categories

All stages of the tower `0Cat`, `1Cat`, `2Cat`, … are quasicategories. Every space is an
`n`-category, and every category gives an object of `1Cat` by its nerve.

## Main definitions

* `ComplementaryLemmas.NCat.const`, `ComplementaryLemmas.NCat.ofSpace`: constant diagrams, and spaces as
  `n`-categories.
* `ComplementaryLemmas.NCat.ofNerve`: the `1`-category of a category.

## Main results

* `ComplementaryLemmas.NCat.quasicategory_nCatTower`: `nCat` is a quasicategory.
* `ComplementaryLemmas.NCat.exists_not_isInvertibleEdge_degeneracy`: a `1`-category that is not a space.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.NCat

open CategoryObject

/-- The stages of the tower are quasicategories. -/
theorem quasicategory_nCatWithSpaces (n : ℕ) : Quasicategory (nCatWithSpaces.{u} n).1 := by
  induction n with
  | zero => exact quasicategory_infinityCategoryOfSpaces
  | succ n ih => exact InfinityCat.quasicategory_fullSubcomplex _

/-- **`nCat` is a quasicategory.** -/
theorem quasicategory_nCatTower (n : ℕ) : Quasicategory (NCatTower.{u} n) :=
  quasicategory_nCatWithSpaces n

/-- The constant diagram at an `n`-category that is a space, as an `(n + 1)`-category. -/
def const {n : ℕ} (c : NCatTower.{u} n _⦋0⦌) (hc : (nCatWithSpaces.{u} n).2 c) :
    NCatTower.{u} (n + 1) _⦋0⦌ :=
  have := quasicategory_nCatWithSpaces.{u} n
  ⟨diagramVertex (SSet.const c),
    diagramVertex_const_mem_catObjects (C := (nCatWithSpaces.{u} n).1) c hc⟩

/-- The constant diagram is a space again. -/
theorem const_isSpace {n : ℕ} (c : NCatTower.{u} n _⦋0⦌) (hc : (nCatWithSpaces.{u} n).2 c) :
    (nCatWithSpaces.{u} (n + 1)).2 (const c hc) :=
  (congrArg IsConstant (homOfVertex_diagramVertex_eq _)).mpr (isConstant_const _)

/-- Every space is an `n`-category all of whose cells are invertible. -/
def ofSpace (K : infinityCategoryOfSpaces.{u} _⦋0⦌) (n : ℕ) :
    {x : NCatTower.{u} n _⦋0⦌ // (nCatWithSpaces.{u} n).2 x} :=
  Nat.rec ⟨K, trivial⟩ (fun _ c => ⟨const c.1 c.2, const_isSpace c.1 c.2⟩) n

/-- The `1`-category of a category, given by its nerve: the spaces of objects and of morphisms are
discrete. -/
def ofNerve (X : SSet.{u}) [X.IsStrictSegal] : NCatTower.{u} 1 _⦋0⦌ :=
  ⟨diagramVertex (ofDiscrete X), mem_catObjects_iff.2 ⟨isSegalSquare_ofDiscrete X, trivial⟩⟩

/-- **A `1`-category that is not a space.** The degeneracy from the space of objects of the category
`0 ⟶ 1` to its space of morphisms is not an equivalence. -/
theorem exists_not_isInvertibleEdge_degeneracy : ∃ X : NCatTower.{u} 1 _⦋0⦌,
    ¬ InfinityCat.IsInvertibleEdge (edge (homOfVertex X.1) (SimplexCategory.σ (0 : Fin 1))) := by
  refine ⟨ofNerve (nerve (ULift.{u} (Fin 2))), ?_⟩
  have h := not_isInvertibleEdge_ofDiscrete_nerve (D := ULift.{u} (Fin 2))
    (homOfLE (show ULift.up 0 ≤ ULift.up 1 from Fin.zero_le _))
    (fun h => absurd (congrArg ULift.down h) (by decide))
  exact (congrArg (fun Y => ¬ InfinityCat.IsInvertibleEdge (edge Y (SimplexCategory.σ (0 : Fin 1))))
    (homOfVertex_diagramVertex_eq _)).mpr h

end ComplementaryLemmas.NCat
