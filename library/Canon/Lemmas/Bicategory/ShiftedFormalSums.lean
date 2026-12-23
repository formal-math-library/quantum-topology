/-
The additive structure of the formal direct sums of shifted 1-morphisms.
-/
import Canon.Bicategory.Shifted

/-!
# Formal direct sums of shifted 1-morphisms are additive

For a graded bicategory `B` the second component of `Shifted.bicategory` is a bicategory on
`FormalSums (Shifted B)`, whose categories of 1-morphisms are categories of formal direct sums.

* `Shifted.instPreadditiveFormalSumsHom`, `Shifted.instHasFiniteBiproductsFormalSumsHom`: the
  categories of 1-morphisms of `FormalSums (Shifted B)` are preadditive and have finite
  biproducts.
* `Shifted.instLocallyPreadditiveFormalSums`: horizontal composition in `FormalSums (Shifted B)`
  is additive in each variable.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace Shifted

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The categories of formal finite direct sums of shifted 1-morphisms are preadditive:
matrices of 2-morphisms are added entry by entry. -/
noncomputable instance instPreadditiveFormalSumsHom (a b : FormalSums (Shifted B)) :
    Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Mat_ (a.as ⟶ b.as)))

/-- The categories of formal finite direct sums of shifted 1-morphisms have finite
biproducts. -/
instance instHasFiniteBiproductsFormalSumsHom (a b : FormalSums (Shifted B)) :
    Limits.HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (Limits.HasFiniteBiproducts (Mat_ (a.as ⟶ b.as)))

/-- Horizontal composition of formal finite direct sums of shifted 1-morphisms is additive in
each variable. -/
instance instLocallyPreadditiveFormalSums : LocallyPreadditive (FormalSums (Shifted B)) :=
  FormalSums.locallyPreadditive

end Shifted

end CategoryTheory.Bicategory
