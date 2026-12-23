/-
Path spaces of simplicial sets and their end point evaluations.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The path space of a simplicial set

The path space of a simplicial set `Z` is the internal hom `Z^{Δ[1]}`. It comes with the two
end point evaluations `Z^{Δ[1]} ⟶ Z` and with the map `Z ⟶ Z^{Δ[1]}` of constant paths.

## Main definitions

* `HigherCat.pathSpace Z`: the internal hom `Z^{Δ[1]}`.
* `HigherCat.pathSpace.ev Z i`: evaluation at the vertex `i` of `Δ[1]`.
* `HigherCat.pathSpace.const Z`: the constant paths.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The path space `Z^{Δ[1]}` of a simplicial set `Z`: the internal hom out of `Δ[1]`. Its
`n`-simplices correspond to maps `Δ[1] ⊗ Δ[n] ⟶ Z`. -/
noncomputable abbrev pathSpace (Z : SSet.{u}) : SSet.{u} :=
  (ihom Δ[1]).obj Z

/-- Evaluation of paths at the vertex `i` of `Δ[1]` (the start for `i = 0`, the end for
`i = 1`), as a map `Z^{Δ[1]} ⟶ Z`. -/
noncomputable def pathSpace.ev (Z : SSet.{u}) (i : Fin 2) : pathSpace Z ⟶ Z :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) ≫ (ihom.ev Δ[1]).app Z

/-- The map `Z ⟶ Z^{Δ[1]}` sending a simplex to the constant path at it. -/
noncomputable def pathSpace.const (Z : SSet.{u}) : Z ⟶ pathSpace Z :=
  MonoidalClosed.curry (snd Δ[1] Z)

/-- Both ends of a constant path are the point itself. -/
theorem pathSpace.const_ev (Z : SSet.{u}) (i : Fin 2) :
    pathSpace.const Z ≫ pathSpace.ev Z i = 𝟙 Z := by
  have h1 : pathSpace.const Z ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫
        (Δ[1] ◁ pathSpace.const Z) := by
    ext : 1 <;> simp [SSet.comp_const]
  have h2 : (Δ[1] ◁ pathSpace.const Z) ≫ (ihom.ev Δ[1]).app Z = snd Δ[1] Z := by
    rw [pathSpace.const, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, h2]
  simp

end HigherCat
