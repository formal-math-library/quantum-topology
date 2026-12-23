import Canon.CategoryTheory.Dagger.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Finset.NatAntidiagonal

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- A *monoidal category with duals* (Baez–Dolan): a monoidal category `C` with a dagger, an
involution `X ↦ X*` on objects with `(X ⊗ Y)* = Y* ⊗ X*`, such that `(f ⊗ g)† = f† ⊗ g†`,
equipped with a unit `i_X = η_ : 𝟙_ ⟶ X ⊗ X*` and counit `e_X = ε_ : X* ⊗ X ⟶ 𝟙_` satisfying
the triangle identities, and `e_X† = i_{X*}`.

Not claimed: no field reads the source's word ⸢natural⸣ beyond the exact pairing, nothing ties the
unit of `X ⊗ Y` to the units of `X` and `Y`, and the associator and unitors need not be unitary;
the extension `RigidDaggerCategory` adds these.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, prose
(p. 25).
Catalogue: qt-def-rigid-monoidal-category-with-a-dagger-structure-compatible-w. -/
class MonoidalWithDuals (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] where
  /-- The dual `X*` of an object. -/
  star : C → C
  /-- The unit `i_X : 𝟙_ ⟶ X ⊗ X*` and counit `e_X : X* ⊗ X ⟶ 𝟙_` of the duality. -/
  exactPairing : ∀ X : C, ExactPairing X (star X)
  /-- Duality on objects is an involution. -/
  star_star : ∀ X : C, star (star X) = X
  /-- Duality on objects reverses tensor products. -/
  star_tensor : ∀ X Y : C, star (X ⊗ Y) = star Y ⊗ star X
  /-- The dagger is monoidal. -/
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), (f ⊗ₘ g)† = f† ⊗ₘ g†
  /-- `e_X† = i_{X*}`, relating the two levels of duality. -/
  evaluation_dagger : ∀ X : C, ((exactPairing X).evaluation')† =
    (exactPairing (star X)).coevaluation' ≫ (star X ◁ eqToHom (star_star X))

attribute [instance_reducible, instance] MonoidalWithDuals.exactPairing

/-- Auxiliary: the extension of a monoidal category with duals (`MonoidalWithDuals`) by three
clauses of ours, not printed on p. 25: the dagger commutes with the mate (`(fᘁ)† = (f†)ᘁ`, so
`f** = f`), the unit of `X ⊗ Y` is the nested unit `i_Y` inside `i_X`, and the coherence
isomorphisms are unitary. The first two are our readings of the source's ⸢natural⸣ unit and
counit and of its claim that the free structure on one object is the tangle category `C_{1,1}`;
the last is empty in a strict monoidal category.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, prose
(p. 25).
Catalogue: qt-def-rigid-monoidal-category-with-a-dagger-structure-compatible-w. -/
class RigidDaggerCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] where
  /-- The dual `X*` of an object. -/
  star : C → C
  /-- The unit `i_X : 𝟙_ ⟶ X ⊗ X*` and counit `e_X : X* ⊗ X ⟶ 𝟙_` of the duality. -/
  exactPairing : ∀ X : C, ExactPairing X (star X)
  /-- Duality on objects is an involution. -/
  star_star : ∀ X : C, star (star X) = X
  /-- Duality on objects reverses tensor products. -/
  star_tensor : ∀ X Y : C, star (X ⊗ Y) = star Y ⊗ star X
  /-- The unit of `X ⊗ Y` is the nested unit, `i_Y` inside `i_X`, transported along
  `(X ⊗ Y)* = Y* ⊗ X*`. -/
  coevaluation_tensor : ∀ X Y : C,
    (exactPairing (X ⊗ Y)).coevaluation' ≫ (X ⊗ Y) ◁ eqToHom (star_tensor X Y) =
      (exactPairing X).coevaluation' ≫
        X ◁ ((λ_ (star X)).inv ≫ (exactPairing Y).coevaluation' ▷ star X) ≫
        X ◁ (α_ Y (star Y) (star X)).hom ≫ (α_ X Y (star Y ⊗ star X)).inv
  /-- The dagger is monoidal. -/
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), (f ⊗ₘ g)† = f† ⊗ₘ g†
  /-- The associator is unitary. -/
  associator_isUnitary : ∀ X Y Z : C, IsUnitary (α_ X Y Z).hom
  /-- The left unitor is unitary. -/
  leftUnitor_isUnitary : ∀ X : C, IsUnitary (λ_ X).hom
  /-- The right unitor is unitary. -/
  rightUnitor_isUnitary : ∀ X : C, IsUnitary (ρ_ X).hom
  /-- `e_X† = i_{X*}`, relating the two levels of duality. -/
  evaluation_dagger : ∀ X : C, ((exactPairing X).evaluation')† =
    (exactPairing (star X)).coevaluation' ≫ (star X ◁ eqToHom (star_star X))
  /-- The unit and counit are natural: the dagger commutes with the right-dual mate,
  `(fᘁ)† = (f†)ᘁ`, so that `f** = f` and the adjoint `i_X†` of the unit is dinatural. -/
  dagger_rightAdjointMate : ∀ {X Y : C} (f : X ⟶ Y),
    letI : HasRightDual X := { rightDual := star X, exact := exactPairing X }
    letI : HasRightDual Y := { rightDual := star Y, exact := exactPairing Y }
    (fᘁ)† = (f†)ᘁ

attribute [instance_reducible, instance] RigidDaggerCategory.exactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The balancing `b_X : X ⟶ X` of Baez–Dolan (Figure 31): the curl
`X ⟶ X ⊗ X ⊗ X* ⟶ X ⊗ X ⊗ X* ⟶ X` formed from the unit `i_X`, the braiding `B_{X,X}` and the adjoint
`i_X†` of the unit, i.e. the trace of `B_{X,X}` over its right-hand factor. Here it is defined over
the extension `RigidDaggerCategory`.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, Figure 31
(p. 26).
Catalogue: qt-def-balancing-twist-of-a-braided-category. -/
def RigidDaggerCategory.balancing [DaggerCategory C] [BraidedCategory C] [RigidDaggerCategory C]
    (X : C) : X ⟶ X :=
  let Xs := RigidDaggerCategory.star X
  (ρ_ X).inv ≫ X ◁ η_ X Xs ≫ (α_ X X Xs).inv ≫ (β_ X X).hom ▷ Xs ≫ (α_ X X Xs).hom ≫
    X ◁ (η_ X Xs)† ≫ (ρ_ X).hom

/-- A *braided monoidal category with duals* (Baez–Dolan): a monoidal category with duals which is
braided, such that the braiding `B_{X,Y}` and the balancing `b_X` are unitary. Here the monoidal
category with duals is the extension `RigidDaggerCategory`, not the printed `MonoidalWithDuals`.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, prose
(pp. 25–26).
Catalogue: qt-def-ribbon-category-braided-rigid-category-with-compatible-duali. -/
class BraidedRigidDaggerCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [BraidedCategory C] [RigidDaggerCategory C] : Prop where
  /-- The braiding is unitary. -/
  braiding_isUnitary : ∀ X Y : C, IsUnitary (β_ X Y).hom
  /-- The balancing is unitary. -/
  balancing_isUnitary : ∀ X : C, IsUnitary (RigidDaggerCategory.balancing X)

/-- A *symmetric monoidal category with duals* (Baez–Dolan): a braided monoidal category with
duals which is symmetric, `B_{X,Y} ≫ B_{Y,X} = 𝟙`. The symmetry is Mathlib's
`SymmetricCategory C`, taken as a parameter; its braiding is the one required to be unitary.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, prose
(p. 26).
Catalogue: qt-def-rigid-symmetric-monoidal-category-with-compatible-dagger. -/
class SymmetricRigidDaggerCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [SymmetricCategory C] [RigidDaggerCategory C] : Prop
    extends BraidedRigidDaggerCategory C

/-- A *formal deformation of the braiding* of a symmetric monoidal category `C` with additive
hom groups and additive tensor product: a formal power series
`B_{X,Y} = σ_{X,Y} + ħ r₁ + ħ² r₂ + ⋯` of morphisms `rₙ : X ⊗ Y ⟶ Y ⊗ X` whose constant term is
the symmetry `σ = β_`, each `rₙ` natural in `X` and `Y`, such that `B` satisfies both hexagon
identities over `ℤ⟦ħ⟧`. Composites of series are Cauchy products, so the `ħⁿ`-coefficient of each
hexagon is a sum over `i + j = n`. Whiskering acts coefficientwise, which makes the `ħ`-adic
extension monoidal only because `⊗` is additive (`MonoidalPreadditive`).

This deforms the braiding with `⊗` and the associator held fixed: NARROWER than Baez–Dolan p. 31,
where the deformation considered is more general and deforming the braiding is given only as an
example. The wide notion, the associator a series as well, is
`BraidedDeformation`; this structure is its associator-fixed
case (`BraidingDeformation.toBraidedDeformation`). With `α` fixed, the `ħ²`-coefficient of the
reverse hexagon with naturality against `σ₁₂` forces `[t₁₃, t₂₃] = 0`, and that of the forward
hexagon with naturality against `σ₂₃` forces `[t₁₂, t₁₃] = 0` (the checks
`CategoryTheory.RigidDaggerSanity.hexagon_reverse_two_comm` and
`CategoryTheory.RigidDaggerSanity.hexagon_forward_two_comm`).

Not claimed: for simple `g` the first-order term is primitive in each slot (the `ħ¹`
hexagons), so a multiple of the Casimir, which the commutation above makes `0`; so the source's
example, the representations of `U_ħ g`
(Mattes–Reshetikhin), is not claimed as an instance.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, p. 31, prose.
Catalogue: qt-def-formal-deformation-of-a-braiding-quantization-of-a-symmetric. -/
structure BraidingDeformation (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [SymmetricCategory C] where
  /-- The coefficient `rₙ : X ⊗ Y ⟶ Y ⊗ X` of `ħⁿ`. -/
  coeff : ℕ → ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X
  /-- The constant term is the symmetry. -/
  coeff_zero : ∀ X Y : C, coeff 0 X Y = (β_ X Y).hom
  /-- Each coefficient is natural in the second variable. -/
  naturality_right : ∀ (n : ℕ) (X : C) {Y Z : C} (f : Y ⟶ Z),
    X ◁ f ≫ coeff n X Z = coeff n X Y ≫ f ▷ X
  /-- Each coefficient is natural in the first variable. -/
  naturality_left : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (Z : C),
    f ▷ Z ≫ coeff n Y Z = coeff n X Z ≫ Z ◁ f
  /-- The `ħⁿ`-coefficient of the first hexagon identity. -/
  hexagon_forward : ∀ (n : ℕ) (X Y Z : C),
    (α_ X Y Z).hom ≫ coeff n X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ coeff p.2 X Z
  /-- The `ħⁿ`-coefficient of the second hexagon identity. -/
  hexagon_reverse : ∀ (n : ℕ) (X Y Z : C),
    (α_ X Y Z).inv ≫ coeff n (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      ∑ p ∈ Finset.antidiagonal n, X ◁ coeff p.1 Y Z ≫ (α_ X Z Y).inv ≫ coeff p.2 X Z ▷ Y

end CategoryTheory
