import Canon.Export.Higher.SegalAlong
import Canon.HigherCat.NFold
import Canon.Lemmas.Export.Higher.SegalAlongExamples
import Canon.Lemmas.Export.Higher.SegalAlongLevels

/-!
# Tests for the Segal condition along a set of directions

* A simplicial space placed in direction `i` satisfies the condition along `i` exactly when it is
  a Reedy fibrant Segal space; for a one-fold space this is the whole notion.
* The discrete nerve of a category in direction `i` satisfies it, a discrete inner horn does not,
  and neither does a Segal space that is not Reedy fibrant.
* In a direction in which discrete data are constant it always holds.
* Along all directions it is the n-uple Segal condition with Reedy fibrant slices, and a horn
  in one of two directions fails it.
* It may hold of the slice at level `0` of the other index and fail at level `1`.
-/

namespace Export.SegalAlongSanity

open CategoryTheory Simplicial Opposite

universe u

/-- In its own direction the condition is Reedy fibrancy and Rezk's Segal condition. -/
theorem isSegalAlong_eval_iff_isSegalSpace {n : ℕ} (i : Fin n) (Y : SimplicialObject SSet.{u}) :
    IsSegalAlong {i} ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ Y) ↔
      IsReedyFibrant Y ∧ HigherCat.IsSegalSpace Y :=
  isSegalAlong_eval_iff i Y

/-- The nerve of a category in the first of two directions satisfies the condition along it. -/
theorem isSegalAlong_nerve (C : Type) [SmallCategory C] :
    IsSegalAlong {(0 : Fin 2)} ((Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op ⋙
      nerve C ⋙ SimplicialObject.const Type) :=
  isSegalAlong_eval_nerve 0 C

/-- An inner horn in that direction does not: two composable arrows have no composite. -/
theorem not_isSegalAlong_horn :
    ¬ IsSegalAlong {(0 : Fin 2)} ((Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op ⋙
      (Λ[2, 1] : SSet.{0}) ⋙ SimplicialObject.const Type) :=
  not_isSegalAlong_eval_horn 0

/-- The same horn satisfies the condition along the direction in which it is constant. -/
theorem isSegalAlong_horn_constant_direction :
    IsSegalAlong {(1 : Fin 2)} ((Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op ⋙
      (Λ[2, 1] : SSet.{0}) ⋙ SimplicialObject.const Type) :=
  isSegalAlong_of_ne (by decide) _

/-- A Segal space that is not Reedy fibrant does not satisfy the condition. -/
theorem exists_segalSpace_not_isSegalAlong :
    ∃ Y : SimplicialObject SSet.{0}, HigherCat.IsSegalSpace Y ∧
      ¬ IsSegalAlong {(0 : Fin 1)} ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙ Y) :=
  exists_isSegalSpace_and_not_isSegalAlong 0

/-- A double space whose slice at level `0` of the second index is a point and at level `1` an
inner horn does not satisfy the condition along the first. -/
theorem not_isSegalAlong_symmetricFamilies : ¬ IsSegalAlong {0} symmetricFamilies := fun h ↦
  not_isStrictSegal_symmetricFamiliesSlice_one
    ((HigherCat.forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal
      (symmetricFamiliesSlice fun _ ↦ ⦋1⦌)).1 (h 0 rfl fun _ ↦ ⦋1⦌).2.2)

/-- Along all directions it is the n-uple Segal condition, together with Reedy fibrancy of all
slices. -/
theorem isSegalAlong_univ_iff_isNUpleSegal {n : ℕ} (X : HigherCat.NUpleSimplicialSpace.{u} n) :
    IsSegalAlong Set.univ X ↔
      HigherCat.IsNUpleSegal X ∧ ∀ i k, IsReedyFibrant (X.slice i k) :=
  ⟨fun h ↦ ⟨fun i k ↦ (h i trivial k).2, fun i k ↦ (h i trivial k).1⟩,
    fun h i _ k ↦ ⟨h.2 i k, h.1 i k⟩⟩

/-- A horn in the first of two directions does not satisfy the condition along both, although it
does along the second. -/
theorem not_isSegalAlong_univ_horn :
    ¬ IsSegalAlong Set.univ ((Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op ⋙
      (Λ[2, 1] : SSet.{0}) ⋙ SimplicialObject.const Type) := fun h ↦
  not_isSegalAlong_horn fun i _ ↦ h i trivial

/-- The nerve of a category is a one-fold Segal space with Reedy fibrant slices. -/
theorem isSegalAlong_univ_nerve (C : Type) [SmallCategory C] :
    IsSegalAlong Set.univ ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
      nerve C ⋙ SimplicialObject.const Type) := fun i _ ↦
  isSegalAlong_eval_nerve 0 C i (Subsingleton.elim i 0)

end Export.SegalAlongSanity
