import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Quotient
import Mathlib.RingTheory.LocalRing.Defs

universe v u

namespace CategoryTheory

open Limits Opposite MonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- An additive category with finite biproducts is *Krull–Schmidt* if every object is
isomorphic to a finite biproduct of indecomposable objects, and an object is indecomposable
exactly when its endomorphism ring is local.
See more: Elias–Williamson, Soergel calculus, §6.6, unnumbered.
Catalogue: rt-def-krull-schmidt-category. -/
class IsKrullSchmidt [HasFiniteBiproducts C] : Prop where
  exists_iso_biproduct : ∀ X : C, ∃ (n : ℕ) (Y : Fin n → C),
    (∀ i, Indecomposable (Y i)) ∧ Nonempty (X ≅ ⨁ Y)
  indecomposable_iff_isLocalRing : ∀ X : C, Indecomposable X ↔ IsLocalRing (End X)

namespace ExactCategory

variable {C}

/-- Given a class `E` of short sequences, a morphism `i` is an `E`-inflation (admissible
monomorphism) if it is the first map of a sequence in `E`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-def-exact-category. -/
def IsInflation (E : ShortComplex C → Prop) {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (p : Y ⟶ Z) (w : i ≫ p = 0), E (ShortComplex.mk i p w)

/-- Given a class `E` of short sequences, a morphism `p` is an `E`-deflation (admissible
epimorphism) if it is the second map of a sequence in `E`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-def-exact-category. -/
def IsDeflation (E : ShortComplex C → Prop) {Y Z : C} (p : Y ⟶ Z) : Prop :=
  ∃ (X : C) (i : X ⟶ Y) (w : i ≫ p = 0), E (ShortComplex.mk i p w)

end ExactCategory

open ExactCategory in
/-- An exact category structure: an additive category with a class of *conflations*
`X₁ → X₂ → X₃`, each a kernel–cokernel pair, closed under isomorphism, containing the split
sequences, whose inflations and deflations are closed under composition, whose deflations
are stable under pullback along any morphism and whose inflations are stable under pushout
along any morphism. (Quillen's "obscure" condition follows from these, by Keller.)
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-def-exact-category. -/
structure ExactCategory [HasFiniteBiproducts C] where
  conflation : ShortComplex C → Prop
  kernel_cokernel : ∀ S, conflation S → Nonempty (IsLimit (KernelFork.ofι S.f S.zero)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))
  of_iso : ∀ {S T : ShortComplex C}, (S ≅ T) → conflation S → conflation T
  of_split : ∀ (S : ShortComplex C) (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂), S.f ≫ r = 𝟙 _ →
    s ≫ S.g = 𝟙 _ → r ≫ S.f + S.g ≫ s = 𝟙 _ → conflation S
  inflation_comp : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z), IsInflation conflation i →
    IsInflation conflation j → IsInflation conflation (i ≫ j)
  deflation_comp : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z), IsDeflation conflation p →
    IsDeflation conflation q → IsDeflation conflation (p ≫ q)
  deflation_pullback : ∀ {X Y Y' : C} (p : X ⟶ Y) (c : Y' ⟶ Y), IsDeflation conflation p →
    ∃ (P : C) (fst : P ⟶ X) (snd : P ⟶ Y'), IsPullback fst snd p c ∧ IsDeflation conflation snd
  inflation_pushout : ∀ {X Y X' : C} (i : X ⟶ Y) (c : X ⟶ X'), IsInflation conflation i →
    ∃ (P : C) (inl : Y ⟶ P) (inr : X' ⟶ P), IsPushout i c inl inr ∧ IsInflation conflation inr

namespace ExactCategory

variable {C} [HasFiniteBiproducts C] (E : ExactCategory C)

/-- A contravariant additive functor `F : A → Ab` is left exact for the exact structure `E` if it
sends every conflation `X₁ → X₂ → X₃` to an exact sequence `0 → F(X₃) → F(X₂) → F(X₁)`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-con-category-left-exact-contravariant-functors-exact-category. -/
def IsLeftExact (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) : Prop :=
  F.Additive ∧ ∀ S : ShortComplex C, E.conflation S → Function.Injective (F.map S.g.op) ∧
    ∀ y, F.map S.f.op y = 0 → ∃ x, F.map S.g.op x = y

/-- The property of presheaves of abelian groups of being left exact for `E`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-con-category-left-exact-contravariant-functors-exact-category. -/
def leftExactFunctors : ObjectProperty (Cᵒᵖ ⥤ AddCommGrpCat.{v}) :=
  fun F => E.IsLeftExact F

/-- The category `(A, E)~` of left exact contravariant functors `A → Ab`, a full subcategory of
the presheaves of abelian groups on `A`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 1.1.4.
Catalogue: rt-con-category-left-exact-contravariant-functors-exact-category. -/
abbrev LeftExactFunctors : Type _ :=
  E.leftExactFunctors.FullSubcategory

end ExactCategory

namespace Preadditive

variable {C}

/-- The radical of an additive category: `rad(X, Y)` consists of the `f : X ⟶ Y` such that
`𝟙 X - f ≫ g` is invertible for every `g : Y ⟶ X` (equivalently, in Etingof–Ostrik's form, the
`X ⟶ Y` component of the Jacobson radical of `End (X ⊞ Y)`).
The equivalence with Etingof–Ostrik's form is not proved here.
See more: Elias–Williamson, Hodge theory of Soergel bimodules, §6.1 (p. 29), citing Krause §1.8.
See more: Etingof–Ostrik, Semisimplification, within Theorem 3.10.
Catalogue: rt-def-radical-additive-category. -/
def radical (X Y : C) : Set (X ⟶ Y) :=
  {f | ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g)}

variable (C)

/-- Two parallel morphisms are related when their difference lies in the radical.
See more: Elias–Williamson, Hodge theory of Soergel bimodules, §6.1 (p. 29).
Catalogue: rt-def-semisimple-quotient-category-b-ss. -/
def radicalRel : HomRel C :=
  fun X Y f g => f - g ∈ radical X Y

end Preadditive

/-- The semisimple quotient `B^ss = B / rad(B)`: the same objects, morphisms taken modulo the
radical. (Semisimplicity is a theorem under finiteness hypotheses, not part of the definition.)
See more: Elias–Williamson, Hodge theory of Soergel bimodules, §6.1 (p. 29).
Catalogue: rt-def-semisimple-quotient-category-b-ss. -/
abbrev SemisimpleQuotient [HasFiniteBiproducts C] : Type u :=
  Quotient (Preadditive.radicalRel C)

/-- The quotient functor `q : B ⥤ B^ss`.
See more: Elias–Williamson, Hodge theory of Soergel bimodules, p. 30, prose.
Catalogue: rt-con-quotient-functor-q-b-b-ss. -/
def SemisimpleQuotient.functor [HasFiniteBiproducts C] : C ⥤ SemisimpleQuotient C :=
  Quotient.functor (Preadditive.radicalRel C)

/-- An antiinvolution of a monoidal category `D`: an identity-on-objects contravariant functor
`ι : D → Dᵒᵖ`, involutive, reversing composition but preserving the tensor product of morphisms,
and sending the structure isomorphisms to their inverses (so that it is monoidal).
See more: Elias–Williamson, Soergel calculus, Definition 6.21.
Catalogue: rt-def-antiinvolution. -/
structure AntiInvolution (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  map : ∀ {X Y : D}, (X ⟶ Y) → (Y ⟶ X)
  map_id : ∀ X : D, map (𝟙 X) = 𝟙 X
  map_comp : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map g ≫ map f
  map_map : ∀ {X Y : D} (f : X ⟶ Y), map (map f) = f
  map_tensorHom : ∀ {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y'), map (f ⊗ₘ g) = map f ⊗ₘ map g
  map_associator : ∀ X Y Z : D, map (α_ X Y Z).hom = (α_ X Y Z).inv
  map_leftUnitor : ∀ X : D, map (λ_ X).hom = (λ_ X).inv
  map_rightUnitor : ∀ X : D, map (ρ_ X).hom = (ρ_ X).inv

/-- The bundling device of the structure `AntiInvolution`: the underlying functor `D ⥤ Dᵒᵖ` of an
antiinvolution `ι`, the identity on objects, sending `f` to `(ι.map f).op`. It is a coercion of
the abstract structure to a functor into the opposite category, not Definition 6.21's `ι` itself.
That it is an isomorphism of categories and strict monoidal for
the monoidal structure on `Dᵒᵖ` is a theorem about it, not part of this definition.
See more: Elias–Williamson, Soergel calculus, Definition 6.21 (auxiliary; the printed notion is
the antiinvolution `ι`, rendered by the structure `AntiInvolution`).
Catalogue: rt-def-antiinvolution. -/
@[simps]
def AntiInvolution.toFunctor {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (ι : AntiInvolution D) : D ⥤ Dᵒᵖ where
  obj X := op X
  map f := (ι.map f).op
  map_id X := by rw [ι.map_id]; rfl
  map_comp f g := by rw [ι.map_comp]; rfl

end CategoryTheory
