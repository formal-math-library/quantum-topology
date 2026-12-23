import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Equivalences of linear monoidal and braided monoidal 2-categories

An equivalence of `k`-linear 2-categories is a pseudofunctor that is an equivalence of
bicategories and is `k`-linear on 2-morphisms.  A monoidal, respectively braided monoidal,
equivalence is a monoidal, respectively braided monoidal, homomorphism whose pseudofunctor is an
equivalence of `k`-linear 2-categories.

## Main definitions

* `HigherFusion.IsLinearBiequivalence k F`: equivalences of linear 2-categories.
* `HigherFusion.AreLinearlyBiequivalent k B B'`: equivalent linear 2-categories.
* `HigherFusion.AreMonoidallyEquivalent k MB MB'`: monoidally equivalent linear monoidal
  2-categories.
* `HigherFusion.AreBraidedEquivalent k Br Br'`: equivalent linear braided monoidal 2-categories.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)]

/-- A pseudofunctor `F` between 2-categories with `k`-vector spaces of 2-morphisms is an
*equivalence of `k`-linear 2-categories* when it is `k`-linear on 2-morphisms and an equivalence
of bicategories: some pseudofunctor in the other direction is inverse to it up to equivalence.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.38
Convention: 2-functors of linear 2-categories are linear on 2-morphisms; the inverse pseudofunctor is not asked to be linear, being so by itself when whiskering in `B'` is linear. -/
structure IsLinearBiequivalence (F : B ⥤ᵖ B') : Prop where
  /-- The pseudofunctor is linear on 2-morphisms. -/
  isLinear : F.IsLinear k
  /-- The pseudofunctor is an equivalence of bicategories. -/
  isEquivalence : F.IsEquivalence

variable (B B') in
/-- Two `k`-linear 2-categories are *equivalent* when some pseudofunctor between them is an
equivalence of `k`-linear 2-categories.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.38 -/
def AreLinearlyBiequivalent : Prop :=
  ∃ F : B ⥤ᵖ B', IsLinearBiequivalence k F

/-- Two monoidal structures `MB`, `MB'` on `k`-linear 2-categories are *monoidally equivalent*
when some monoidal homomorphism `H` from `MB` to `MB'` has as its underlying pseudofunctor an
equivalence of `k`-linear 2-categories.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.38
Convention: no monoidal structure is asked of an inverse, as it can be transported; linear means linear on 2-morphisms. -/
def AreMonoidallyEquivalent (MB : MonoidalBicategory B) (MB' : MonoidalBicategory B') : Prop :=
  ∃ H : MonoidalHomomorphism MB MB', IsLinearBiequivalence k H.toPseudofunctor

/-- Two braided monoidal structures `Br`, `Br'` on `k`-linear 2-categories are *equivalent as
braided monoidal 2-categories* when some braided monoidal homomorphism from `Br` to `Br'` has as
its underlying pseudofunctor an equivalence of `k`-linear 2-categories.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.77
Convention: no braided monoidal structure is asked of an inverse, as it can be transported; linear means linear on 2-morphisms. -/
def AreBraidedEquivalent {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors) : Prop :=
  ∃ H : BraidedMonoidalHomomorphism Br Br',
    IsLinearBiequivalence k H.toMonoidalHomomorphism.toPseudofunctor

end HigherFusion
