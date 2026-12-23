import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Cartesian closed categories, as a property

`CategoryTheory.IsCartesianClosed 𝒱` says that the category `𝒱` has finite products and that every
functor `v ⨯ -` has a right adjoint. Nothing is chosen. Mathlib's `MonoidalClosed` on a
`CartesianMonoidalCategory` is the corresponding structure, with chosen products and chosen right
adjoints.
-/

universe v u

namespace CategoryTheory

open Limits

/-- A category `𝒱` is *cartesian closed* if it has all finite products and, for every object `v`,
the functor `v ⨯ - : 𝒱 ⥤ 𝒱`, `w ↦ v ⨯ w`, has a right adjoint. This is a property of `𝒱`: neither
the products nor the right adjoints are chosen.
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.406.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Definition 6.3.15; Loregian, Coend
calculus, arXiv:1501.02503
See more: schwede-global-homotopy-theory p.727
Original citation: Riehl (2014), Categorical homotopy theory, p.45.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Definition 6.3.15; Loregian, Coend
calculus, arXiv:1501.02503 -/
class IsCartesianClosed (𝒱 : Type u) [Category.{v} 𝒱] : Prop extends HasFiniteProducts 𝒱 where
  /-- Every object `v` is exponentiable: the functor `v ⨯ -` has a right adjoint. -/
  exponentiable (v : 𝒱) : (prod.functor.obj v).IsLeftAdjoint

end CategoryTheory
