import Canon.CobordismLurie.SimplexSpace

/-!
# The edges of a 2-simplex as maps of spaces of simplices

The edges of the 2-simplex over three objects act on the composition witnesses as the first arrow,
the second arrow and the composite.

## Main results

* `CobordismLurie.simplexMap_edge₀₁`, `simplexMap_edge₁₂`, `simplexMap_edge₀₂`.
-/

universe u

open Simplicial HigherCat

namespace CobordismLurie

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (a b c : X.Obj)

/-- The edge from 0 to 1 gives the first arrow of a witness. -/
theorem simplexMap_edge₀₁ : simplexMap X (edge₀₁ a b c) = X.compFirst a b c := by
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => X.curry.map θ.op)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  · ext : 1 <;> simp [tupleLift, tuplePr] <;> rfl

/-- The edge from 1 to 2 gives the second arrow of a witness. -/
theorem simplexMap_edge₁₂ : simplexMap X (edge₁₂ a b c) = X.compSecond a b c := by
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => X.curry.map θ.op)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  · ext : 1 <;> simp [tupleLift, tuplePr] <;> rfl

/-- The edge from 0 to 2 gives the composite arrow of a witness. -/
theorem simplexMap_edge₀₂ : simplexMap X (edge₀₂ a b c) = X.compComposite a b c := by
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => X.curry.map θ.op)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  · ext : 1 <;> simp [tupleLift, tuplePr] <;> rfl

end CobordismLurie
