import Canon.AlgebraicTopology.CofibrationCategory.Basic
import Canon.AlgebraicTopology.KTheory.Waldhausen.Cylinder

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasInitial C]

/-- A cofibration category in Schwede's sense: a category with cofibrations and weak
equivalences such that (C1) isomorphisms are cofibrations and weak equivalences, cofibrations
compose, there is an initial object `∅` and every `∅ ⟶ A` is a cofibration; (C2) weak
equivalences satisfy 2-out-of-3; (C3) pushouts along cofibrations exist, and cobase changes of
cofibrations (resp. acyclic cofibrations) are cofibrations (resp. acyclic cofibrations); (C4)
every morphism is a cofibration followed by a weak equivalence; (C5) every object `A` has an
acyclic cofibration `A ⟶ ωA` to a fibrant object (`HasTrivialCofibrationExtensions`).
See more: Schwede, Symmetric spectra, Ch. IV §1, Definition 1.6 (p. 388).
Catalogue: ht-def-cofibration-category-2. -/
class SchwedeCofibrationCategory : Prop where
  /-- (C1) isomorphisms are cofibrations -/
  isomorphisms_le_cofibrations : MorphismProperty.isomorphisms C ≤ cofibrations C
  /-- (C1) isomorphisms are weak equivalences -/
  isomorphisms_le_weakEquivalences : MorphismProperty.isomorphisms C ≤ weakEquivalences C
  /-- (C1) cofibrations are closed under composition -/
  isStableUnderComposition_cofibrations : (cofibrations C).IsStableUnderComposition
  /-- (C1) every morphism `∅ ⟶ A` is a cofibration -/
  isCofibrant (A : C) : IsCofibrant A
  /-- (C2) the weak equivalences have the 2-out-of-3 property -/
  twoOutOfThree : (weakEquivalences C).HasTwoOutOfThreeProperty
  /-- (C3) pushouts along cofibrations exist -/
  hasPushout {A B X : C} (i : A ⟶ B) (f : A ⟶ X) : cofibrations C i → HasPushout i f
  /-- (C3) cobase changes of cofibrations are cofibrations -/
  isStableUnderCobaseChange_cofibrations : (cofibrations C).IsStableUnderCobaseChange
  /-- (C3) cobase changes of acyclic cofibrations are acyclic cofibrations -/
  isStableUnderCobaseChange_trivialCofibrations :
    (trivialCofibrations C).IsStableUnderCobaseChange
  /-- (C4) every morphism is a cofibration followed by a weak equivalence -/
  hasFactorization : (cofibrations C).HasFactorization (weakEquivalences C)
  /-- (C5) every object has an acyclic cofibration to a fibrant object -/
  exists_fibrantReplacement (A : C) :
    ∃ (B : C) (j : A ⟶ B), trivialCofibrations C j ∧ HasTrivialCofibrationExtensions B

namespace CylinderData

variable {C : Type u} [Category.{v} C] (c : CylinderData C)

/-- The cylinder object `(IX, i₁, i₂, p)` of `X` for a cylinder functor restricted to identity
arrows: the object `IX`, the two canonical inclusions and the collapse map.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.5.1;
Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; May–Sigurdsson, Parametrized
Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-def-cylinder-object-3. -/
@[simps]
def cylinder (X : C) : Precylinder X where
  I := c.I.obj X
  i₀ := c.i₁.app X
  i₁ := c.i₂.app X
  π := c.p.app X
  i₀_π := c.i₁_p X
  i₁_π := c.i₂_p X

/-- A cylinder object of `X` is a quadruple `(W, j₁, j₂, q)` with `W = IX`, `q = p` and
`(j₁, j₂)` equal to `(i₁, i₂)` or to `(i₂, i₁)`: the precylinder `c.cylinder X` or its
symmetric `(c.cylinder X).symm`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.5.1;
Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; May–Sigurdsson, Parametrized
Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-def-cylinder-object-3. -/
def IsCylinderObject {X : C} (P : Precylinder X) : Prop :=
  P = c.cylinder X ∨ P = (c.cylinder X).symm

end CylinderData

end HomotopicalAlgebra
