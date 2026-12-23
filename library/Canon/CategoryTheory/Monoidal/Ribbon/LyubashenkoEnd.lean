/-
The end of a ribbon category with Lyubashenko's braided Hopf algebra structure.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The end `∫_X X ⊗ X*` of a ribbon category

For a ribbon category `C` the end `E` of `(X, Y) ↦ X ⊗ Y*` carries a product, a unit, a coproduct,
a counit, an antipode and a ribbon morphism, each fixed by its composites with the projections
`π_X : E ⟶ X ⊗ X*`.

## Main definitions

* `CategoryTheory.RibbonCategory.LyubashenkoEnd C`: such an end with these structure morphisms.
* `CategoryTheory.RibbonCategory.LyubashenkoEnd.IsTwoSidedIntegral`,
  `CategoryTheory.RibbonCategory.LyubashenkoEnd.IsTwoSidedCointegral`: two-sided integrals
  `E ⟶ 𝟙` and cointegrals `𝟙 ⟶ E`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.RibbonCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- An end `E = ∫_X X ⊗ X*` of a ribbon category, with Lyubashenko's Hopf algebra structure and
the ribbon morphism of the twist.

* The family `π_X : E ⟶ X ⊗ X*` is dinatural and universal.
* `mul ≫ π_X` evaluates the inner factors of `π_X ⊗ π_X`; `one ≫ π_X` is the coevaluation of `X`;
  `counit` is `π_𝟙` read through the invertible coevaluation of `𝟙`.
* `comul ≫ (π_X ⊗ π_Y)` is `π_{X ⊗ Y}` followed by the braiding of `Y ⊗ Y*` over `X*`.
* The antipode carries the twist, the braiding and the pivotal map of the category: composed with
  `π_X`, the inverse twist of `X`, the inverse braiding and the pivotal map, it is `π_{X*}`.
* `ribbon ≫ π_X` is `π_X` followed by the twist of `X`.

See more: bbrp-algebraic-presentation-4 p.8
See more: Lyubashenko, Invariants of 3-manifolds and representations of mapping class groups via quantum groups at finite roots of unity (1995), §2; Beliakova–De Renzi, Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies (2023), §4
Convention: `X*` is the right dual, with coevaluation `𝟙 ⟶ X ⊗ X*`; the product evaluates the inner factors and the coproduct takes the braiding, not its inverse, and is given by its composites with `π_X ⊗ π_Y`, which fix it when these are jointly monic, as in a finite tensor category. -/
structure LyubashenkoEnd where
  /-- The object `E`. -/
  obj : C
  /-- The projections `π_X : E ⟶ X ⊗ X*`. -/
  π : ∀ X : C, obj ⟶ X ⊗ Xᘁ
  /-- The projections form a wedge. -/
  dinatural : ∀ {X Y : C} (f : X ⟶ Y), π X ≫ f ▷ Xᘁ = π Y ≫ Y ◁ fᘁ
  /-- Every wedge factors through the projections by a unique morphism. -/
  universal : ∀ (M : C) (g : ∀ X : C, M ⟶ X ⊗ Xᘁ),
    (∀ {X Y : C} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ) →
      ∃! h : M ⟶ obj, ∀ X, h ≫ π X = g X
  /-- The product. -/
  mul : obj ⊗ obj ⟶ obj
  mul_π : ∀ X : C, mul ≫ π X =
    (π X ⊗ₘ π X) ≫ (α_ X Xᘁ (X ⊗ Xᘁ)).hom ≫ X ◁ (α_ Xᘁ X Xᘁ).inv ≫
      X ◁ (ε_ X Xᘁ ▷ Xᘁ) ≫ X ◁ (λ_ Xᘁ).hom
  /-- The unit. -/
  one : 𝟙_ C ⟶ obj
  one_π : ∀ X : C, one ≫ π X = η_ X Xᘁ
  /-- The counit. -/
  counit : obj ⟶ 𝟙_ C
  counit_π : π (𝟙_ C) = counit ≫ (RightRigidCategory.rightDual (𝟙_ C)).exact.coevaluation
  /-- The coproduct. -/
  comul : obj ⟶ obj ⊗ obj
  comul_π : ∀ X Y : C, comul ≫ (π X ⊗ₘ π Y) =
    π (X ⊗ Y) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫
      X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ (Y ⊗ Yᘁ) Xᘁ).hom ≫ (α_ X Xᘁ (Y ⊗ Yᘁ)).inv
  /-- The antipode. -/
  antipode : obj ⟶ obj
  antipode_π : ∀ X : C,
    antipode ≫ π X ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫
      Xᘁ ◁ canonicalPivotal X = π Xᘁ
  /-- The ribbon morphism. -/
  ribbon : obj ≅ obj
  ribbon_π : ∀ X : C, ribbon.hom ≫ π X = π X ≫ (BalancedCategory.twist X).hom ▷ Xᘁ

namespace LyubashenkoEnd

variable {C} (E : LyubashenkoEnd C)

/-- A morphism `E ⟶ 𝟙` is a two-sided integral: applied to either factor of the coproduct it
gives itself followed by the unit.

See more: bbrp-algebraic-presentation-4 p.19
See more: rggpr-3-dimensional-tqfts p.13
See more: habiro-bottom-tangles p.83
Convention: forms on the end are called integrals and elements cointegrals; the second source, working with the coend, calls them cointegrals and integrals. -/
def IsTwoSidedIntegral (l : E.obj ⟶ 𝟙_ C) : Prop :=
  E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one ∧
    E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one

/-- A morphism `𝟙 ⟶ E` is a two-sided cointegral: multiplied on either side it gives the counit
followed by itself.

See more: bbrp-algebraic-presentation-4 p.19
See more: rggpr-3-dimensional-tqfts p.13
See more: lyubashenko-invariants-mcg p.11
Convention: forms on the end are called integrals and elements cointegrals; the second and third source, working with the coend, call such elements two-sided integrals. -/
def IsTwoSidedCointegral (L : 𝟙_ C ⟶ E.obj) : Prop :=
  (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L ∧
    (ρ_ E.obj).inv ≫ E.obj ◁ L ≫ E.mul = E.counit ≫ L

end LyubashenkoEnd

end CategoryTheory.RibbonCategory
