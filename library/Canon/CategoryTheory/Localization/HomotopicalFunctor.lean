import Canon.CategoryTheory.Localization.HomotopicalCategory
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Category

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]

/-- A functor `F : C ⥤ D` between categories with weak equivalences is *homotopical* if it sends
weak equivalences to weak equivalences: `W_C f` implies `W_D (F f)`. Nothing is asked of `F` on
other morphisms, and `F` need not reflect weak equivalences. When the weak equivalences of `D`
are its isomorphisms (as for the localization `γ : M ⥤ Ho M`), homotopical means
`W_C`-inverting.

See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition B.7.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§4, prose before Definition 4.1.2.
Original citation: Riehl, Categorical Homotopy Theory, p. 15.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§4.1, prose before Definition 4.1.2; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194, Definition 2.1.
Catalogue: ht-def-homotopical-functor. -/
def PreservesWeakEquivalences (F : C ⥤ D) : Prop :=
  weakEquivalences C ≤ (weakEquivalences D).inverseImage F

/-- A functor `F : C ⥤ D` is *flat* (in the sense of
Hill–Hopkins–Ravenel) if it is homotopical and preserves all small colimits. This is not
Mathlib's representably flat functor (`RepresentablyFlat`).

See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition B.8.
Catalogue: ht-def-flat-functor. -/
def IsHomotopicallyFlat (F : C ⥤ D) : Prop :=
  F.PreservesWeakEquivalences ∧ PreservesColimits F

end WeakEquivalences

section Derived

variable [HomotopicalCategory C] [HomotopicalCategory D]
  {H₁ : Type u₃} [Category.{v₃} H₁] {H₂ : Type u₄} [Category.{v₄} H₂]

/-- A *total right derived functor* of `F : C ⥤ D` between homotopical categories, with
localizations `γ = L₁ : C ⥤ Ho C` and `δ = L₂ : D ⥤ Ho D`: a functor `RF : Ho C ⥤ Ho D` with
`α : δ F ⟹ RF γ` exhibiting `RF` as the left Kan extension `Lan_γ (δ F)` (Mathlib's
`IsRightDerivedFunctor` for the weak equivalences of `C`). This is the dual of
`Functor.IsTotalLeftDerivedFunctor`, obtained by reversing the direction of `α` and of the
universal property; `F` need be neither homotopical nor right deformable.

See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
p. 147, unnumbered (dual notions).
Catalogue: ht-def-right-deformable-functor. -/
def IsTotalRightDerivedFunctor {F : C ⥤ D} {L₁ : C ⥤ H₁} {L₂ : D ⥤ H₂}
    [L₁.IsLocalization (weakEquivalences C)] [L₂.IsLocalization (weakEquivalences D)]
    (RF : H₁ ⥤ H₂) (α : F ⋙ L₂ ⟶ L₁ ⋙ RF) : Prop :=
  RF.IsRightDerivedFunctor α (weakEquivalences C)

end Derived

end CategoryTheory.Functor

namespace HomotopicalAlgebra

variable (C : Type u₁) [Category.{v₁} C] [HomotopicalCategory C]

/-- In a homotopical category `C` with pushouts, a map `f : A ⟶ X` is *flat* if cobase change
along `f` preserves weak equivalences: for every `g : A ⟶ B` and every weak equivalence
`w : B ⟶ B'`, the induced map `X ∪_A B ⟶ X ∪_A B'` (identity on `X`, `w` on `B`) is
a weak equivalence. Flat maps form a class of morphisms of `C`.

See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition B.9.
Catalogue: ht-def-flat-map. -/
def flatMaps [HasPushouts C] : MorphismProperty C := fun A X f =>
  ∀ ⦃B B' : C⦄ (g : A ⟶ B) (w : B ⟶ B'), weakEquivalences C w →
    weakEquivalences C (pushout.map f g f (g ≫ w) (𝟙 X) w (𝟙 A)
      (by simp only [Category.comp_id, Category.id_comp])
      (by simp only [Category.comp_id, Category.id_comp]))

/-- In a monoidal homotopical category `C`, an object `X` is *flat* if the functor
`tensorLeft X` (tensoring with `X` on the left) is flat (`Functor.IsHomotopicallyFlat`): it is
homotopical and preserves colimits. Flat objects form an object property of `C` (a full
subcategory).

See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition B.15.
Catalogue: ht-def-flat-object. -/
def flatObjects [MonoidalCategory C] : ObjectProperty C := fun X =>
  (tensorLeft X).IsHomotopicallyFlat

end HomotopicalAlgebra
