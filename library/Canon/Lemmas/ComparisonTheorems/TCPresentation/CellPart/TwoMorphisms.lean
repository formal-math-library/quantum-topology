import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.PartTwoMorphisms
import Canon.TensorCat.TC.Presentation.CellPart

/-!
# The 2-morphisms of the part on given objects and 1-morphisms

Let `A` be a functor from Segal's category `Γ` to multi-simplicial spaces.  The part of `A` on a
class of objects and a class of 1-morphisms contains every 2-dimensional cell whose source and
target it contains.

## Main results

* `ComparisonTheorems.TCPresentation.isFullOnTwoMorphisms_cellPart`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace ComparisonTheorems.TCPresentation

variable {n : ℕ}

/-- A map from a multi-index with second entry `0` to `(1, 1, K)` factors through an end. -/
theorem exists_comp_twoEnd {M : Fin (n + 1 + 1) → SimplexCategory} (hM : M 1 = ⦋0⦌)
    {K : Fin n → SimplexCategory}
    (g : M ⟶ (consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋1⦌, K))) :
    ∃ j g', g' ≫ twoEnd K j = g := by
  refine ⟨(g 1).toOrderHom 0, fun i => Fin.cases
    (motive := fun i => M i ⟶ (consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋0⦌, K)) i)
    (g 0) (fun i => Fin.cases (motive := fun i => M i.succ ⟶ (consFunctor n).obj (⦋0⦌, K) i)
      (SimplexCategory.const _ _ 0) (fun i => g i.succ.succ) i) i, funext fun i => ?_⟩
  induction i using Fin.cases with
  | zero => exact Category.comp_id (g 0)
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have hx : x = 0 := by
        have : Subsingleton (Fin ((M 1).len + 1)) := by
          rw [hM]
          exact inferInstanceAs (Subsingleton (Fin 1))
        exact Subsingleton.elim (α := Fin ((M 1).len + 1)) _ _
      rw [hx]
      rfl
    | succ i => exact Category.comp_id (g i.succ.succ)

/-- The part on given objects and 1-morphisms contains every 2-dimensional cell whose source and
target it contains. -/
theorem isFullOnTwoMorphisms_cellPart (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1))
    (P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex (n + 1 + 1)))) _⦋0⦌ → Prop)
    (P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 (n + 1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop)
    (m : SegalGamma) : IsFullOnTwoMorphisms ((cellPart.inclusion A P₀ P₁).app m) := by
  refine fun K c hc => ⟨⟨c, fun φ v => ⟨fun g => ?_, fun g => ?_⟩⟩, rfl⟩
  · obtain ⟨j, g, rfl⟩ := exists_comp_twoEnd rfl g
    obtain ⟨z, hz⟩ := hc j
    have h := (z.2 φ v).1 g
    rw [show z.1 = _ from hz] at h
    exact (congrArg P₀ (picardSubgroupoid.part_index A φ _ g v c)).mp h
  · obtain ⟨j, g, rfl⟩ := exists_comp_twoEnd (by simp [cellIndexFunctor]) g
    obtain ⟨z, hz⟩ := hc j
    have h := (z.2 φ v).2 g
    rw [show z.1 = _ from hz] at h
    exact (congrArg P₁ (picardSubgroupoid.part_index A φ _ g v c)).mp h

end ComparisonTheorems.TCPresentation
