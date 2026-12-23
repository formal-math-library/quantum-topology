/-
The centre by right half-braidings.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The centre by right half-braidings

* `CategoryTheory.RightCenter C`: the centre whose objects are pairs `(V, γ)` with
  `γ_X : X ⊗ V ≅ V ⊗ X`.

Mathlib's `Center C` is the centre by half-braidings `V ⊗ X ≅ X ⊗ V`; the right centre is that of
the monoidal opposite of `C`, seen in the monoidal opposite, so that tensor products are those
of `C` and the braiding of `(U, γ)` with `(V, δ)` is `δ_U`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- The **Drinfeld centre by right half-braidings**: its objects are pairs `(V, γ)` of an object
and a natural isomorphism `γ_X : X ⊗ V ≅ V ⊗ X` compatible with tensor products, its tensor
product is `(V, γ) ⊗ (W, δ) = (V ⊗ W, (V ⊗ δ) (γ ⊗ W))` and its braiding is
`c_{(U,γ),(V,δ)} = δ_U`.

See more: egno-tensor-categories p.179
Convention: EGNO's half-braidings `X ⊗ V ≅ V ⊗ X`; these are Mathlib's half-braidings of `V` in the monoidal opposite of `C`, so the centre is written `(Center Cᴹᵒᵖ)ᴹᵒᵖ`, which keeps the order of tensor products of `C`. -/
abbrev RightCenter (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type (max u v) :=
  (Center Cᴹᵒᵖ)ᴹᵒᵖ

end CategoryTheory
