import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Monoidal.Braided.Reverse

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Objects `X`, `Y` *centralize each other* if the double braiding
`c_{Y,X} ∘ c_{X,Y} : X ⊗ Y → X ⊗ Y` is the identity.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 3.2.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.20.1.
Catalogue: qt-def-centralizing-objects-in-a-braided-category. -/
def Centralizes (X Y : C) : Prop := (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- `D≀`: the centralizer, in the Drinfeld centre `Z(C)`, of the image of `D` under the braided
embedding `C ⥤ Z(C)`, `X ↦ (X, c_{X,-})`; `C≀` is `centerCentralizer ⊤`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §3.6, unnumbered.
Catalogue: qt-not-centralizers-d-c-in-the-center-of-a-possibly-degenerate-brai. -/
def centerCentralizer (D : ObjectProperty C) : ObjectProperty (Center C) :=
  centralizer fun Z => ∃ X, D X ∧ (Center.ofBraided C).obj X = Z

variable [Preadditive C]

/-- The relation on `O(C)` attached to `D`: `Y ~ Z` if `Y` is a subobject of `Z ⊗ W` for some `W`
in the centralizer `D′`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §3.2, unnumbered
(prose, p.22).
Catalogue: qt-def-d-component. -/
def centralizerComponentRel (D : ObjectProperty C) (Y Z : SimpleClass C) : Prop :=
  ∃ W : C, centralizer D W ∧ ∃ f : Y.1.out ⟶ Z.1.out ⊗ W, Mono f

/-- The `D′`-component of `C` through `Z ∈ O(C)`: the full subcategory of objects every simple
subobject of which is related to `Z` by `centralizerComponentRel D`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §3.2, unnumbered
(prose, p.22).
Catalogue: qt-def-d-component. -/
def centralizerComponent (D : ObjectProperty C) (Z : SimpleClass C) : ObjectProperty C :=
  fun X => ∀ (Y : SimpleClass C) (f : Y.1.out ⟶ X), Mono f → centralizerComponentRel D Y Z

end BraidedCategory

namespace MonoidalCategory.DoubleDualIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)] (ψ : DoubleDualIso C)

open scoped Classical in
/-- The form `(f, g)_D = Σ_{X ∈ O(D)} |X|² f(X) g(X*)` on functions `O(D) → k`, with
`|X|² = d₊(X) d₋(X)`; `g(X*)` is summed over the classes of `D` isomorphic to `X*`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §3.4.1, unnumbered (p.29).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, equation (49).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.20, unnumbered, formula (8.79),
within the proof of Theorem 8.20.7.
Catalogue: qt-con-inner-product-on-functions-on-simple-objects-of-a-fusion-sub. -/
def sTildeInnerProduct (D : ObjectProperty C) (f g : {i : SimpleClass C // D i.1.out} → k) : k :=
  ∑ᶠ (X : {i : SimpleClass C // D i.1.out}) (Y : {i : SimpleClass C // D i.1.out}),
    if Nonempty (Y.1.1.out ≅ (X.1.1.out)ᘁ) then
      IsAbsolutelySimple.scalar k (ψ.dimPlus X.1.1.out) *
        IsAbsolutelySimple.scalar k (ψ.dimMinus X.1.1.out) * f X * g Y
    else 0

end MonoidalCategory.DoubleDualIso

end CategoryTheory
