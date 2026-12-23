import Mathlib.CategoryTheory.Limits.Shapes.Products

universe w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- The copower (tensor) `S · A` of an object `A` by a set `S`: the coproduct of `S` copies of `A`.
Its bifunctoriality is Mathlib's `sigmaConst`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Riehl, Algebraic model structures, arXiv:0910.2733.
See more: Dugger, A primer on homotopy colimits, §13.1, unnumbered.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
noncomputable abbrev copower (S : Type w) (A : C) [HasCoproduct fun _ : S => A] : C :=
  ∐ fun _ : S => A

/-- The power (cotensor) `A ^ S` of an object `A` by a set `S`: the product of `S` copies of `A`.
Its bifunctoriality (contravariant in `S`) is Mathlib's `piConst`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Riehl, Algebraic model structures, arXiv:0910.2733.
See more: Dugger, A primer on homotopy colimits, §13.1, unnumbered.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
noncomputable abbrev power (S : Type w) (A : C) [HasProduct fun _ : S => A] : C :=
  ∏ᶜ fun _ : S => A

end CategoryTheory.Limits
