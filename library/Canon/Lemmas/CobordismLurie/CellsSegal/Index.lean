import Canon.CobordismLurie.CellsSegal

/-!
# The space of cells through the index of cells

With the leading indices at `1` the bisimplicial space `cellsSpace j X` reads `X` through
`HigherCat.cellIndexFunctor`, the index of the library's `X.cells j`.

## Main results

* `CobordismLurie.cellsSpace_eq_comp`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismLurie

/-- With the leading indices at `1` the space of cells is `X` read through the index of cells. -/
theorem cellsSpace_eq_comp {N : ℕ} (j : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    cellsSpace j X = ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).prod'
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1) ⋙ cellIndexFunctor j N).op ⋙ X := by
  rw [cellsSpace, cellIndexFunctor]
  refine congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin N → SimplexCategory) => F.op ⋙ X) ?_
  refine Eq.trans (congrArg Functor.pi' (funext fun i => ?_))
    (show Functor.pi' (fun i => (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).prod'
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1) ⋙ _) = _ from rfl)
  split_ifs <;> rfl

end CobordismLurie
