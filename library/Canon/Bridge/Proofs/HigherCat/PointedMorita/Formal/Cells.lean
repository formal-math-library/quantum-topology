import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Paste
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# The bisimplicial spaces of cells of an n-uple Segal space

The bisimplicial space of `j`- and `(j + 1)`-morphisms of an n-uple Segal space, for
`0 < j < N`, is a Segal space in its second direction at every level of the first and in its
first direction at every level of the second. 

## Main results

* `HigherCat.IsNUpleSegal.isSegalSpace_cells_row`
* `HigherCat.IsNUpleSegal.isSegalSpace_cells_column`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N j : ℕ}

/-- With the first simplex fixed, the index of the cells varies at the place `j` only. -/
theorem sectR_comp_cellIndexFunctor (hj : j < N) (a : SimplexCategory) :
    Prod.sectR a SimplexCategory ⋙ cellIndexFunctor j N =
      sliceFunctor ⟨j, hj⟩ ((cellIndexFunctor j N).obj (a, ⦋0⦌)) := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [sliceFunctor, cellIndexFunctor, Functor.assoc, Functor.pi'_eval, Functor.pi'_eval]
  simp only [Functor.pi'_obj, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- With the second simplex fixed, the index of the cells varies at the place `j - 1` only. -/
theorem sectL_comp_cellIndexFunctor (hj₀ : 0 < j) (hj : j < N) (b : SimplexCategory) :
    Prod.sectL SimplexCategory b ⋙ cellIndexFunctor j N =
      sliceFunctor ⟨j - 1, by omega⟩ ((cellIndexFunctor j N).obj (⦋0⦌, b)) := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [sliceFunctor, cellIndexFunctor, Functor.assoc, Functor.pi'_eval, Functor.pi'_eval]
  simp only [Functor.pi'_obj, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

variable {X : NUpleSimplicialSpace.{u} N}

/-- The rows of the cells of an n-uple Segal space are Segal spaces. -/
theorem IsNUpleSegal.isSegalSpace_cells_row (hX : IsNUpleSegal X) (hj : j < N)
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((X.cells j).obj a) := by
  have h : IsSegalSpace ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor j N).op ⋙ X) := by
    rw [sectR_comp_cellIndexFunctor hj a.unop]
    exact hX _ _
  exact h

/-- The columns of the cells of an n-uple Segal space are Segal spaces. -/
theorem IsNUpleSegal.isSegalSpace_cells_column (hX : IsNUpleSegal X) (hj₀ : 0 < j) (hj : j < N)
    (b : SimplexCategoryᵒᵖ) : IsSegalSpace (X.cells j ⋙ (evaluation _ _).obj b) := by
  have h : IsSegalSpace ((Prod.sectL SimplexCategory b.unop ⋙ cellIndexFunctor j N).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor hj₀ hj b.unop]
    exact hX _ _
  exact h

end HigherCat
