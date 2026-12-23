import Canon.CategoryTheory.Omega.Basic.NCatTower
import Canon.Lemmas.ComplementaryLemmas.InftyCat.NCatTower

/-!
# Tests of the ∞-categories of n-categories

An `(n + 1)`-category satisfies the Segal condition, and its object of objects is a space. Spaces
and categories are examples, and a category need not be a space.
-/

namespace ComplementaryLemmas.NCatTower

universe u

open CategoryTheory Simplicial Opposite SSet SSet.NCatTower CategoryObject

/-- The small 0-categories are the spaces. -/
theorem zero_eq : SSet.NCatTower.{u} 0 = infinityCategoryOfSpaces.{u} := rfl

/-- `nCat` is a quasicategory. -/
theorem quasicategory (n : ℕ) : Quasicategory (SSet.NCatTower.{u} n) :=
  NCat.quasicategory_nCatTower n

/-- Chains of `k + 2` morphisms are a chain of `k + 1` morphisms and one that continues it. -/
theorem isSegalSquare (n : ℕ) (X : (SSet.NCatTower.{u} (n + 1)) _⦋0⦌) (k : ℕ) :
    IsSegalSquare (diagram X) k := by
  have h := (X.2 (𝟙 _)).1 k
  rwa [op_id, Functor.map_id_apply] at h

/-- The object of objects of an `(n + 2)`-category is a space: it is constant as a simplicial
object. -/
theorem isConstant_obj_zero :
    ∀ (n : ℕ) (X : (SSet.NCatTower.{u} (n + 2)) _⦋0⦌),
      IsConstant (diagram (obj (diagram X) 0)) := fun n X => by
  have h := (X.2 (𝟙 _)).2
  rwa [op_id, Functor.map_id_apply] at h

/-- Every space `K` is a 1-category, with `K` as the space of chains of `k` morphisms. -/
theorem exists_ofSpace :
    ∀ K : infinityCategoryOfSpaces.{u} _⦋0⦌,
      ∃ X : (SSet.NCatTower.{u} 1) _⦋0⦌, ∀ k, obj (diagram X) k = K := fun K =>
  ⟨(NCat.ofSpace K 1).1, fun k =>
    (congrArg (obj · k) (homOfVertex_diagramVertex_eq _)).trans (obj_const K k)⟩

/-- Every category is a 1-category, with the set of chains of `k` morphisms as the space of such
chains. -/
theorem exists_ofNerve (D : Type u) [SmallCategory D] :
    ∃ X : (SSet.NCatTower.{u} 1) _⦋0⦌, diagram X = ofDiscrete (nerve D) :=
  ⟨NCat.ofNerve (nerve D), homOfVertex_diagramVertex_eq _⟩

/-- Some 1-category is not a space: its morphisms are not all identities. -/
theorem exists_not_isInvertibleEdge_degeneracy : ∃ X : (SSet.NCatTower.{u} 1) _⦋0⦌,
    ¬ InfinityCat.IsInvertibleEdge (edge (diagram X) (SimplexCategory.σ (0 : Fin 1))) :=
  NCat.exists_not_isInvertibleEdge_degeneracy

/-- Some 1-category is not the object of objects of any 2-category. -/
theorem exists_obj_zero_ne : ∃ c : (SSet.NCatTower.{u} 1) _⦋0⦌,
    ∀ X : (SSet.NCatTower.{u} 2) _⦋0⦌, obj (diagram X) 0 ≠ c := by
  obtain ⟨c, hc⟩ := exists_not_isInvertibleEdge_degeneracy.{u}
  refine ⟨c, fun X h => hc ?_⟩
  subst h
  exact isConstant_obj_zero 0 X _

end ComplementaryLemmas.NCatTower
