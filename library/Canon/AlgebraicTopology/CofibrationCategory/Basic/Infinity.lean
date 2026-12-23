import Canon.AlgebraicTopology.CofibrationCategory.Basic
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic

universe u

open CategoryTheory Simplicial

namespace SSet.FibrationData

variable {X : SSet.{u}}

/-- `(X, W, Cof)` is a *cofibration category*: given as data `S` on `X.op` (`S.final` an initial
object of `X`, `S.weakEquivalences = W`, `S.fibrations = Cof`), this means that `S` makes `X.op`
a fibration category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.12.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2 (applied to the opposite ∞-category).
Catalogue: ht-def-cofibration-category. -/
abbrev IsCofibrationCategory (S : FibrationData X.op) : Prop :=
  S.IsFibrationCategory

/-- `x` is *cofibrant*: some edge `∅ ⟶ x` of `X` (an edge `x ⟶ ∅` of `X.op`) is a cofibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.12.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2 (applied to the opposite ∞-category).
Catalogue: ht-def-cofibration-category. -/
abbrev IsCofibrant (S : FibrationData X.op) (x : X _⦋0⦌) : Prop :=
  S.IsFibrant x

end SSet.FibrationData
