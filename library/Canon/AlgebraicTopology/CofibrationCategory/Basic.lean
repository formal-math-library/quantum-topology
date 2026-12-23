import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

universe w v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- A category with weak equivalences and cofibrations: the weak equivalences form a
subcategory with the 2-out-of-3 property; the cofibrations contain the identities and are closed
under composition; a cofibration `i : y ⟶ x` between cofibrant objects has a pushout along any
`v : y ⟶ y'` with `y'` cofibrant, and its cobase change is a cofibration, which is moreover a weak
equivalence when `i` is; every map with cofibrant domain factors as a cofibration followed by a
weak equivalence. An object is cofibrant when `⊥_ C ⟶ x` is a cofibration (`IsCofibrant`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.12.
See more: Nguyen and Uemura, ∞-type theories, arXiv:2205.00798, Definition 6.4; Rădulescu-Banu,
Cofibrations in homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-cofibration-category-3. -/
class CofibrationCategory [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
    [HasInitial C] : Prop where
  /-- the weak equivalences form a subcategory -/
  isMultiplicative_weakEquivalences : (weakEquivalences C).IsMultiplicative
  /-- the weak equivalences have the 2-out-of-3 property -/
  twoOutOfThree : (weakEquivalences C).HasTwoOutOfThreeProperty
  /-- the cofibrations contain the identities and are closed under composition -/
  isMultiplicative_cofibrations : (cofibrations C).IsMultiplicative
  /-- pushouts of cofibrations between cofibrant objects along maps to cofibrant objects exist -/
  hasPushout {y x y' : C} (i : y ⟶ x) (v : y ⟶ y') (hy : IsCofibrant y) (hx : IsCofibrant x)
    (hy' : IsCofibrant y') (hi : cofibrations C i) : HasPushout i v
  /-- cofibrations between cofibrant objects are stable under cobase change -/
  cofibrations_inr {y x y' p : C} {i : y ⟶ x} {v : y ⟶ y'} {u : x ⟶ p} {i' : y' ⟶ p}
    (sq : IsPushout i v u i') (hy : IsCofibrant y) (hx : IsCofibrant x) (hy' : IsCofibrant y')
    (hi : cofibrations C i) : cofibrations C i'
  /-- trivial cofibrations between cofibrant objects have cobase changes in `W` -/
  weakEquivalences_inr {y x y' p : C} {i : y ⟶ x} {v : y ⟶ y'} {u : x ⟶ p} {i' : y' ⟶ p}
    (sq : IsPushout i v u i') (hy : IsCofibrant y) (hx : IsCofibrant x) (hy' : IsCofibrant y')
    (hi : trivialCofibrations C i) : weakEquivalences C i'
  /-- every map with cofibrant domain is a cofibration followed by a weak equivalence -/
  factorization {x y : C} (f : x ⟶ y) (hx : IsCofibrant x) :
    ∃ (z : C) (j : x ⟶ z) (q : z ⟶ y), cofibrations C j ∧ weakEquivalences C q ∧ j ≫ q = f

/-- A cylinder of a presheaf `X` of sets on a small category `A`: maps `∂₀, ∂₁ : X ⟶ IX` and
`σ : IX ⟶ X` with `∂₀ ≫ σ = ∂₁ ≫ σ = 𝟙 X`, such that `(∂₀, ∂₁) : X ⨿ X ⟶ IX` is a monomorphism.
No condition is imposed on `σ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.6.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.2;
Example 2.8 (left class = monomorphisms of presheaves); Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009, Definition 1.5.1; Riehl, Homotopical categories, arXiv:1904.00886,
Definition 3.3.4.
Catalogue: ht-def-cylinder-object-2. -/
structure PresheafCylinder {A : Type w} [SmallCategory A] (X : Aᵒᵖ ⥤ Type w)
    extends Precylinder X where
  /-- the map `(∂₀, ∂₁) : X ⨿ X ⟶ IX` is a monomorphism -/
  mono_i : Mono toPrecylinder.i

section

variable {C} [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]

/-- Two morphisms `f g : A ⟶ B` are left homotopic if there are a cylinder object
`(I, i₀, i₁, p)` for `A` (`p` a weak equivalence with `i₀ ≫ p = i₁ ≫ p = 𝟙 A` and
`i₀ + i₁ : A ⨿ A ⟶ I` a cofibration) and `H : I ⟶ B` with `i₀ ≫ H = f` and `i₁ ≫ H = g`.
See more: Schwede, Symmetric spectra, Ch. IV §1.1, unnumbered.
Catalogue: ht-def-left-homotopy-3. -/
def GoodLeftHomotopyRel [HasBinaryCoproducts C] : HomRel C :=
  fun X _ f g ↦ ∃ (P : Cylinder X), P.IsGood ∧ Nonempty (P.LeftHomotopy f g)

/-- `[A, B]`: the morphisms `A ⟶ B` modulo left homotopy (`GoodLeftHomotopyRel`).
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 390, before Proposition 1.11.
Catalogue: ht-not-notation-a-b-for-left-homotopy-classes-of-morphisms. -/
def GoodLeftHomotopyClass [HasBinaryCoproducts C] (A B : C) : Type v :=
  _root_.Quot (GoodLeftHomotopyRel (X := A) (Y := B))

/-- An object `Z` is fibrant (in a cofibration category) if every morphism `f : X ⟶ Z` extends
along every acyclic cofibration `j : X ⟶ Y`.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 392, before Definition 1.12.
Catalogue: ht-con-fibrant-replacement. -/
def HasTrivialCofibrationExtensions (Z : C) : Prop :=
  ∀ ⦃X Y : C⦄ (j : X ⟶ Y), trivialCofibrations C j → ∀ f : X ⟶ Z, ∃ g : Y ⟶ Z, j ≫ g = f

variable (C) in
/-- A chosen fibrant replacement: for every object `Y` an acyclic cofibration
`p_Y : Y ⟶ ωY` to a fibrant object, with `ωY = Y` and `p_Y = 𝟙 Y` whenever `Y` is fibrant.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 392, before Definition 1.12.
Catalogue: ht-con-fibrant-replacement. -/
structure FibrantReplacement where
  /-- the object `ωY` -/
  obj : C → C
  /-- the morphism `p_Y : Y ⟶ ωY` -/
  ι (Y : C) : Y ⟶ obj Y
  /-- `p_Y` is an acyclic cofibration -/
  trivialCofibrations_ι (Y : C) : trivialCofibrations C (ι Y)
  /-- `ωY` is fibrant -/
  hasTrivialCofibrationExtensions_obj (Y : C) : HasTrivialCofibrationExtensions (obj Y)
  /-- `ωY = Y` for fibrant `Y` -/
  obj_eq (Y : C) (hY : HasTrivialCofibrationExtensions Y) : obj Y = Y
  /-- `p_Y` is the identity for fibrant `Y` -/
  ι_eq (Y : C) (hY : HasTrivialCofibrationExtensions Y) : ι Y ≫ eqToHom (obj_eq Y hY) = 𝟙 Y

variable (C) in
/-- The category `cof C` of cofibrations: objects are the cofibrations `i : A ⟶ B` of `C`,
morphisms `i ⟶ i'` are pairs `(α, β)` with `β ∘ i = i' ∘ α` (commutative squares).
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.5.
Catalogue: ht-con-category-of-cofibrations-of-a-cofibration-category. -/
abbrev CofibrationArrow : Type (max u v) :=
  ObjectProperty.FullSubcategory (fun f : Arrow C ↦ cofibrations C f.hom)

/-- A morphism `(α, β)` of `cof C` is a weak equivalence when `α` and `β` are.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.5.
Catalogue: ht-con-category-of-cofibrations-of-a-cofibration-category. -/
instance CofibrationArrow.categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (CofibrationArrow C) where
  weakEquivalences _ _ φ := weakEquivalences C φ.hom.left ∧ weakEquivalences C φ.hom.right

/-- A morphism `(α, β) : (i : A ⟶ B) ⟶ (i' : A' ⟶ B')` of `cof C` is a cofibration when `α` is a
cofibration and, for a pushout `A' ⊔_A B`, the induced map `A' ⊔_A B ⟶ B'` is a cofibration.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.5.
Catalogue: ht-con-category-of-cofibrations-of-a-cofibration-category. -/
instance CofibrationArrow.categoryWithCofibrations :
    CategoryWithCofibrations (CofibrationArrow C) where
  cofibrations X Y φ := cofibrations C φ.hom.left ∧
    ∃ (P : C) (inl : X.obj.right ⟶ P) (inr : Y.obj.left ⟶ P)
      (sq : IsPushout X.obj.hom φ.hom.left inl inr),
      cofibrations C (sq.desc φ.hom.right Y.obj.hom (Arrow.w φ.hom).symm)

end

end HomotopicalAlgebra
