import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.CategoryTheory.Bicategory.Monad.Bimodule.Widening.ExampleClosureKleisli
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionMonad
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Tests for monads in a bicategory, their modules and bimodules, and maps between them

The unit and multiplication of a monad satisfy the two unit laws and associativity in the form
of the source; the identity 1-morphism is a monad.  A bimodule is given here by two one-sided
actions that commute; the tests assemble the single action `Q ∘ M ∘ P ⇒ M` of the source, prove
its associativity and unitality and recover the one-sided actions from it, give the trivial
bimodule and the bimodules over identity monads, and show that over identity monads the actions
are forced.  A bimodule map is a 2-morphism compatible with the single actions, and conversely.
For monads on one object, modules and bimodules are the module and bimodule objects of Mathlib.

In the bicategory of sets under the cartesian product a monad is a monoid, modules are sets with
an action, bimodules are sets with two commuting actions, and maps of modules and of bimodules
are equivariant functions; the constant function `1` on `ℤ/2` is not one.  The closure monad
`n ↦ max n 1` on the poset of natural numbers has a Kleisli morphism, and its regular module is
not one.  Every module is induced from a Kleisli morphism by a 1-morphism that is unique up to
isomorphism, and two Kleisli morphisms of one monad have equivalent codomains.

A separability section is a bimodule section of the multiplication: the identity monad has
exactly one, a monoid in sets has one only if it is trivial, and the algebra `ℚ × ℚ` of the
bicategory of rational vector spaces has the section `a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂`.  The
2-morphism `e` of a pair of modules over a separable monad is an idempotent that coequalises the
two actions and fixes every 2-morphism that does, so a relative composition is a coequaliser of
the two actions and does not depend on the section; `P ∘_P P` is `P` with its regular bimodule
structure, over the identity monad relative composition is composition, and over `ℚ × ℚ` the
idempotent kills `e₁ ⊗ e₂`.

A splitting of a monad is an adjunction with an isomorphism of monads from its monad: the monad
of an adjunction is split by it, the identity monad by the identity adjunction, and the
adjunction and the isomorphism determine the unit and the multiplication of the monad that they
split.  The closure monad `n ↦ max n 1` of the poset `ℕ` is split; the monad of a monoid in sets is
split only if the monoid is trivial.
-/

namespace CategoryTheory.Bicategory.MonadBimodSanity

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Unit law, on the left: `m_P · (u_P ∘ P) = 1_P`, with `P` identified with `1_A ∘ P`. -/
theorem monadUnit_whiskerRight_monadMul {a : B} (p : a ⟶ a) [MonObj p] :
    monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom :=
  MonObj.one_mul p

/-- Unit law, on the right: `m_P · (P ∘ u_P) = 1_P`, with `P` identified with `P ∘ 1_A`. -/
theorem whiskerLeft_monadUnit_monadMul {a : B} (p : a ⟶ a) [MonObj p] :
    p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom :=
  MonObj.mul_one p

/-- Associativity: `m_P · (m_P ∘ P) = m_P · (P ∘ m_P)` as 2-morphisms `P ∘ P ∘ P ⇒ P`. -/
theorem monadMul_whiskerRight_monadMul {a : B} (p : a ⟶ a) [MonObj p] :
    monadMul p ▷ p ≫ monadMul p = (α_ p p p).hom ≫ p ◁ monadMul p ≫ monadMul p :=
  MonObj.mul_assoc p

/-- The identity 1-morphism as a monad: the unit object of the monoidal category of
endomorphisms of `a`. -/
abbrev idMonad (a : B) : MonObj (𝟙 a) :=
  inferInstanceAs (MonObj (MonoidalCategory.tensorUnit (EndMonoidal a)))

attribute [local instance] idMonad

/-- Value: the unit of the identity monad is the identity 2-morphism. -/
theorem monadUnit_id (a : B) : monadUnit (𝟙 a) = 𝟙 (𝟙 a) := rfl

/-- Value: the multiplication of the identity monad is the unitor `1_A ∘ 1_A ⇒ 1_A`. -/
theorem monadMul_id (a : B) : monadMul (𝟙 a) = (λ_ (𝟙 a)).hom := rfl

/-- Instance of the source's kind: the trivial bimodule `_P P_P` over a monad `P`, with both
actions the multiplication. -/
def trivialBimod {a : B} (p : a ⟶ a) [MonObj p] : MonadBimod p p where
  X := p
  actDom := monadMul p
  one_actDom := by rw [monadUnit_whiskerRight_monadMul, Iso.inv_hom_id]
  mul_actDom := monadMul_whiskerRight_monadMul p
  actCod := monadMul p
  actCod_one := by rw [whiskerLeft_monadUnit_monadMul, Iso.inv_hom_id]
  actCod_assoc := by rw [monadMul_whiskerRight_monadMul, Iso.inv_hom_id_assoc]
  middle_assoc := monadMul_whiskerRight_monadMul p

/-- Instance: a 1-morphism `f : a ⟶ b` is a bimodule over the identity monads of `a` and `b`,
acted on by the unitors. -/
def ofHom {a b : B} (f : a ⟶ b) : MonadBimod (𝟙 a) (𝟙 b) :=
  { X := f
    actDom := (λ_ f).hom
    one_actDom := by
      rw [monadUnit_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    mul_actDom := by
      rw [monadMul_id]
      bicategory
    actCod := (ρ_ f).hom
    actCod_one := by
      rw [monadUnit_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    actCod_assoc := by
      rw [monadMul_id]
      bicategory
    middle_assoc := by bicategory }

/-- Over identity monads nothing else is a bimodule: the unit laws force both actions to be the
unitors, so a 1-morphism with any other pair of 2-morphisms is not a bimodule. -/
theorem actDom_eq_leftUnitor_and_actCod_eq_rightUnitor {a b : B}
    (M : MonadBimod (𝟙 a) (𝟙 b)) :
    M.actDom = (λ_ M.X).hom ∧ M.actCod = (ρ_ M.X).hom := by
  constructor
  · have h := M.one_actDom
    rw [monadUnit_id, id_whiskerRight, Category.id_comp] at h
    rw [← Category.comp_id (λ_ M.X).hom, ← h, Iso.hom_inv_id_assoc]
  · have h := M.actCod_one
    rw [monadUnit_id, whiskerLeft_id, Category.id_comp] at h
    rw [← Category.comp_id (ρ_ M.X).hom, ← h, Iso.hom_inv_id_assoc]

variable {a b : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]

/-- The single action `ρ : Q ∘ M ∘ P ⇒ M` of a bimodule, assembled from its two one-sided
actions. -/
def action (M : MonadBimod p q) : (p ≫ M.X) ≫ q ⟶ M.X := M.actDom ▷ q ≫ M.actCod

/-- The two bracketings of the action agree: acting first by `P` and then by `Q` is acting first
by `Q` and then by `P`. -/
theorem action_eq (M : MonadBimod p q) :
    action M = (α_ p M.X q).hom ≫ p ◁ M.actCod ≫ M.actDom :=
  M.middle_assoc

/-- Unitality of the action: `ρ · (u_Q ∘ M ∘ u_P) = 1_M`, with `M` identified with
`1_B ∘ M ∘ 1_A`. -/
theorem action_unit (M : MonadBimod p q) :
    (ρ_ M.X).inv ≫ (λ_ M.X).inv ▷ 𝟙 b ≫ (monadUnit p ▷ M.X) ▷ 𝟙 b ≫
      (p ≫ M.X) ◁ monadUnit q ≫ action M = 𝟙 M.X := by
  unfold action
  calc _ = (ρ_ M.X).inv ≫ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ M.actDom) ▷ 𝟙 b ≫
        M.X ◁ monadUnit q ≫ M.actCod := by
        rw [whisker_exchange_assoc]
        simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by rw [M.one_actDom, id_whiskerRight, Category.id_comp, M.actCod_one]

/-- Associativity of the action: `ρ · (m_Q ∘ M ∘ m_P) = ρ · (Q ∘ ρ ∘ P)` as 2-morphisms
`Q ∘ Q ∘ M ∘ P ∘ P ⇒ M`. -/
theorem action_assoc (M : MonadBimod p q) :
    (monadMul p ▷ M.X) ▷ (q ≫ q) ≫ (p ≫ M.X) ◁ monadMul q ≫ action M =
      (α_ ((p ≫ p) ≫ M.X) q q).inv ≫ ((α_ p p M.X).hom ▷ q ≫ (α_ p (p ≫ M.X) q).hom) ▷ q ≫
        (p ◁ action M) ▷ q ≫ action M := by
  unfold action
  calc _ = ((monadMul p ▷ M.X ≫ M.actDom) ▷ (q ≫ q)) ≫ (M.X ◁ monadMul q ≫ M.actCod) := by
        rw [whisker_exchange_assoc]
        simp only [comp_whiskerRight, Category.assoc]
    _ = (α_ ((p ≫ p) ≫ M.X) q q).inv ≫ ((α_ p p M.X).hom ▷ q) ▷ q ≫
          ((p ◁ M.actDom) ▷ q) ▷ q ≫ (M.actDom ▷ q ≫ M.actCod) ▷ q ≫ M.actCod := by
        rw [M.mul_actDom, M.actCod_assoc]
        bicategory
    _ = (α_ ((p ≫ p) ≫ M.X) q q).inv ≫ ((α_ p p M.X).hom ▷ q) ▷ q ≫
          ((p ◁ M.actDom) ▷ q) ▷ q ≫ ((α_ p M.X q).hom ≫ p ◁ M.actCod ≫ M.actDom) ▷ q ≫
          M.actCod := by
        rw [M.middle_assoc]
    _ = _ := by bicategory

/-- The one-sided action of `P` is the single action restricted along the unit of `Q`, so a
bimodule is determined by its 1-morphism and its single action. -/
theorem actDom_eq_action (M : MonadBimod p q) :
    M.actDom = (ρ_ (p ≫ M.X)).inv ≫ (p ≫ M.X) ◁ monadUnit q ≫ action M := by
  unfold action
  calc M.actDom = M.actDom ≫ (ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod := by
        rw [M.actCod_one, Category.comp_id]
    _ = _ := by
        rw [whisker_exchange_assoc]
        bicategory

/-- The one-sided action of `Q` is the single action restricted along the unit of `P`. -/
theorem actCod_eq_action (M : MonadBimod p q) :
    M.actCod = (λ_ M.X).inv ▷ q ≫ (monadUnit p ▷ M.X) ▷ q ≫ action M := by
  unfold action
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, M.one_actDom,
    id_whiskerRight, Category.id_comp]

/-! ### The one-action form of the source -/

section SingleAction

variable (X : a ⟶ b) (φ : (p ≫ X) ≫ q ⟶ X)

/-- The action of `P` that a single action `φ : Q ∘ M ∘ P ⇒ M` restricts to along `u_Q`. -/
abbrev domOfAction : p ≫ X ⟶ X := (ρ_ (p ≫ X)).inv ≫ (p ≫ X) ◁ monadUnit q ≫ φ
/-- The action of `Q` that a single action restricts to along `u_P`. -/
abbrev codOfAction : X ≫ q ⟶ X := (λ_ X).inv ▷ q ≫ (monadUnit p ▷ X) ▷ q ≫ φ

/-- Two copies of the unit multiply to the unit. -/
theorem monadUnit_comp_monadUnit_mul : (λ_ (𝟙 b)).inv ≫ monadUnit q ▷ 𝟙 b ≫ q ◁ monadUnit q ≫ monadMul q = monadUnit q := by
  rw [show q ◁ monadUnit q ≫ monadMul q = (ρ_ q).hom from MonObj.mul_one q]
  bicategory

variable (h : (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ =
      (α_ ((p ≫ p) ≫ X) q q).inv ≫ ((α_ p p X).hom ▷ q ≫ (α_ p (p ≫ X) q).hom) ▷ q ≫
        (p ◁ φ) ▷ q ≫ φ)
include h
/-- Associativity of a single action gives that of its restriction to `P`. -/
theorem mul_dom : monadMul p ▷ X ≫ domOfAction X φ = (α_ p p X).hom ≫ p ◁ domOfAction X φ ≫ domOfAction X φ := by
  have h' := congrArg (fun t => (ρ_ ((p ≫ p) ≫ X)).inv ≫
    ((p ≫ p) ≫ X) ◁ ((λ_ (𝟙 b)).inv ≫ monadUnit q ▷ 𝟙 b ≫ q ◁ monadUnit q) ≫ t) h
  have L : monadMul p ▷ X ≫ domOfAction X φ = (ρ_ ((p ≫ p) ≫ X)).inv ≫
    ((p ≫ p) ≫ X) ◁ ((λ_ (𝟙 b)).inv ≫ monadUnit q ▷ 𝟙 b ≫ q ◁ monadUnit q) ≫
      (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, monadUnit_comp_monadUnit_mul]
    simp only [domOfAction]
    bicategory
  rw [L, h']
  calc _ = (α_ p p X).hom ≫ (ρ_ (p ≫ p ≫ X)).inv ≫ ((ρ_ (p ≫ p ≫ X)).inv ≫ (α_ _ _ _).hom ≫ p ◁ ((α_ p X (𝟙 b)).hom ≫ (α_ p X (𝟙 b)).inv ≫ (p ≫ X) ◁ monadUnit q)  ≫ (α_ p (p ≫ X) q).inv) ▷ 𝟙 b ≫
      ((α_ p (p ≫ X) q).hom ▷ 𝟙 b) ≫ (p ≫ (p ≫ X) ≫ q) ◁ monadUnit q ≫ (p ◁ φ) ▷ q ≫ φ := by
        bicategory
    _ = _ := by
        rw [whisker_exchange_assoc]
        simp only [domOfAction]
        bicategory

/-- Associativity of a single action gives that of its restriction to `Q`. -/
theorem assoc_cod : X ◁ monadMul q ≫ codOfAction X φ = (α_ X q q).inv ≫ codOfAction X φ ▷ q ≫ codOfAction X φ := by
  have h' := congrArg (fun t => ((λ_ X).inv ≫ ((λ_ (𝟙 a)).inv ≫ monadUnit p ▷ 𝟙 a ≫ p ◁ monadUnit p) ▷ X) ▷ (q ≫ q) ≫ t) h
  have u : (λ_ (𝟙 a)).inv ≫ monadUnit p ▷ 𝟙 a ≫ p ◁ monadUnit p ≫ monadMul p = monadUnit p := by
    rw [show p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom from MonObj.mul_one p]
    bicategory
  have L : X ◁ monadMul q ≫ codOfAction X φ = ((λ_ X).inv ≫ ((λ_ (𝟙 a)).inv ≫ monadUnit p ▷ 𝟙 a ≫ p ◁ monadUnit p) ▷ X) ▷ (q ≫ q) ≫
      (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ := by
    rw [← comp_whiskerRight_assoc, Category.assoc, ← comp_whiskerRight, Category.assoc, Category.assoc, u,
      ← whisker_exchange_assoc]
    simp only [codOfAction, comp_whiskerRight, Category.assoc]
  rw [L, h']
  calc _ = (α_ X q q).inv ≫ ((λ_ (X ≫ q)).inv ≫ monadUnit p ▷ (X ≫ q) ≫ p ◁ codOfAction X φ) ▷ q ≫ φ := by
        simp only [codOfAction]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        simp only [codOfAction]
        bicategory

/-- A single action is its restriction to `P` followed by its restriction to `Q`. -/
theorem dom_cod : domOfAction X φ ▷ q ≫ codOfAction X φ = φ := by
  have h' := congrArg (fun t => ((λ_ p).inv ≫ monadUnit p ▷ p) ▷ X ▷ q ≫ (((p ≫ p) ≫ X) ◁ ((λ_ q).inv ≫ monadUnit q ▷ q)) ≫ t) h
  have L : φ = ((λ_ p).inv ≫ monadUnit p ▷ p) ▷ X ▷ q ≫ (((p ≫ p) ≫ X) ◁ ((λ_ q).inv ≫ monadUnit q ▷ q)) ≫
      (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Category.assoc, show monadUnit q ▷ q ≫ monadMul q = (λ_ q).hom from MonObj.one_mul q,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, Category.assoc, show monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom from MonObj.one_mul p]
    simp
  refine Eq.symm ?_
  calc φ = _ := L.trans h'
    _ = ((λ_ p).inv ▷ X ≫ (α_ (𝟙 a) p X).hom ≫ monadUnit p ▷ (p ≫ X) ≫ p ◁ ((ρ_ (p ≫ X)).inv ≫ (p ≫ X) ◁ monadUnit q ≫ φ)) ▷ q ≫ φ := by
      rw [whiskerLeft_comp, whiskerLeft_comp]
      calc _ = ((λ_ p).inv ▷ X ≫ (monadUnit p ▷ p) ▷ X ≫ (α_ p p X).hom ≫ (ρ_ _).inv ≫ (p ≫ p ≫ X) ◁ monadUnit q ≫ (α_ p (p ≫ X) q).hom ≫ p ◁ φ) ▷ q ≫ φ := by
            bicategory
        _ = _ := by bicategory
    _ = _ := by
      rw [← whisker_exchange]
      simp only [domOfAction, codOfAction]
      bicategory

/-- A single action is its restriction to `Q` followed by its restriction to `P`. -/
theorem cod_dom : (α_ p X q).hom ≫ p ◁ codOfAction X φ ≫ domOfAction X φ = φ := by
  have h' := congrArg (fun t => ((ρ_ p).inv ≫ p ◁ monadUnit p) ▷ X ▷ q ≫ (((p ≫ p) ≫ X) ◁ ((ρ_ q).inv ≫ q ◁ monadUnit q)) ≫ t) h
  have L : φ = ((ρ_ p).inv ≫ p ◁ monadUnit p) ▷ X ▷ q ≫ (((p ≫ p) ≫ X) ◁ ((ρ_ q).inv ≫ q ◁ monadUnit q)) ≫
      (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Category.assoc, show q ◁ monadUnit q ≫ monadMul q = (ρ_ q).hom from MonObj.mul_one q,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, Category.assoc, show p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom from MonObj.mul_one p]
    simp
  refine Eq.symm ?_
  calc φ = _ := L.trans h'
    _ = (α_ p X q).hom ≫ (p ◁ ((λ_ X).inv ▷ q ≫ (monadUnit p ▷ X) ▷ q)) ≫ (ρ_ _).inv ≫ (p ≫ (p ≫ X) ≫ q) ◁ monadUnit q ≫ (p ◁ φ) ▷ q ≫ φ := by
      calc _ = ((ρ_ p).inv ▷ X ≫ (p ◁ monadUnit p) ▷ X ≫ (α_ p p X).hom) ▷ q ≫ (α_ p (p ≫ X) q).hom ≫
            (ρ_ _).inv ≫ (p ≫ (p ≫ X) ≫ q) ◁ monadUnit q ≫ (p ◁ φ) ▷ q ≫ φ := by bicategory
        _ = _ := by bicategory
    _ = _ := by
      rw [whisker_exchange_assoc]
      simp only [domOfAction, codOfAction]
      bicategory
omit h

variable (hu : (ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙 b ≫ (monadUnit p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ φ = 𝟙 X)
include hu
/-- Unitality of a single action gives that of its restriction to `P`. -/
theorem unit_dom : (λ_ X).inv ≫ monadUnit p ▷ X ≫ domOfAction X φ = 𝟙 X := by
  refine Eq.trans ?_ hu
  simp only [domOfAction]
  bicategory
/-- Unitality of a single action gives that of its restriction to `Q`. -/
theorem unit_cod : (ρ_ X).inv ≫ X ◁ monadUnit q ≫ codOfAction X φ = 𝟙 X := by
  refine Eq.trans ?_ hu
  simp only [codOfAction]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]

end SingleAction

/-- Conversely every 1-morphism with one 2-morphism `Q ∘ M ∘ P ⇒ M` that is associative and unital,
a bimodule in the sense of the source, is the single action of exactly one bimodule on that
1-morphism. -/
theorem existsUnique_action_eq (X : a ⟶ b) (φ : (p ≫ X) ≫ q ⟶ X)
    (h : (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ φ =
      (α_ ((p ≫ p) ≫ X) q q).inv ≫ ((α_ p p X).hom ▷ q ≫ (α_ p (p ≫ X) q).hom) ▷ q ≫
        (p ◁ φ) ▷ q ≫ φ)
    (hu : (ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙 b ≫ (monadUnit p ▷ X) ▷ 𝟙 b ≫
      (p ≫ X) ◁ monadUnit q ≫ φ = 𝟙 X) :
    ∃! M : MonadBimod p q, ∃ e : M.X = X,
      action M = (p ◁ eqToHom e) ▷ q ≫ φ ≫ eqToHom e.symm := by
  refine ⟨{ X := X, actDom := domOfAction X φ, actCod := codOfAction X φ,
            one_actDom := unit_dom X φ hu, mul_actDom := mul_dom X φ h,
            actCod_one := unit_cod X φ hu, actCod_assoc := assoc_cod X φ h,
            middle_assoc := (dom_cod X φ h).trans (cod_dom X φ h).symm }, ⟨rfl, ?_⟩, ?_⟩
  · simpa [action] using dom_cod X φ h
  · rintro M ⟨rfl, hM⟩
    simp only [eqToHom_refl, whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id] at hM
    subst hM
    have h1 := actDom_eq_action M
    have h2 := actCod_eq_action M
    rcases M with ⟨⟨X, d, _, _⟩, c, _, _, _⟩
    simp only [MonadBimod.mk.injEq, MonadRMod.mk.injEq, domOfAction, codOfAction] at h1 h2 ⊢
    exact ⟨⟨trivial, heq_of_eq h1⟩, heq_of_eq h2⟩

/-! ### Bimodule maps -/

/-- The identity bimodule map is the identity 2-morphism. -/
theorem id_hom (M : MonadBimod p q) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X := rfl

/-- Bimodule maps compose as 2-morphisms. -/
theorem comp_hom {M N K : MonadBimod p q} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A bimodule map is compatible with the single actions, in the form of the source:
`f · ρ_M = ρ_N · (Q ∘ f ∘ P)`. -/
theorem action_hom {M N : MonadBimod p q} (f : M ⟶ N) :
    action M ≫ f.hom = (p ◁ f.hom) ▷ q ≫ action N := by
  unfold action
  rw [Category.assoc, f.commCod, ← comp_whiskerRight_assoc, f.commDom, comp_whiskerRight_assoc]

/-- Conversely a 2-morphism compatible with the single actions is a bimodule map: the one
condition of the source and the two one-sided conditions say the same. -/
def homOfAction {M N : MonadBimod p q} (f : M.X ⟶ N.X)
    (h : action M ≫ f = (p ◁ f) ▷ q ≫ action N) : M ⟶ N where
  hom := f
  commDom := by
    rw [actDom_eq_action M, actDom_eq_action N, Category.assoc, Category.assoc, h,
      whisker_exchange_assoc]
    bicategory
  commCod := by
    rw [actCod_eq_action M, actCod_eq_action N, Category.assoc, Category.assoc, h,
      ← comp_whiskerRight_assoc (monadUnit p ▷ M.X), ← whisker_exchange]
    bicategory

/-- The bimodule map made from a compatible 2-morphism is that 2-morphism. -/
theorem homOfAction_hom {M N : MonadBimod p q} (f : M.X ⟶ N.X)
    (h : action M ≫ f = (p ◁ f) ▷ q ≫ action N) : (homOfAction f h).hom = f := rfl

/-! ### Monoids acting on sets

In the bicategory with one object whose 1-morphisms are sets, composed by the cartesian product,
and whose 2-morphisms are functions, a monad is a monoid, a module is a set with an action, a
bimodule is a set with two commuting actions and a map of modules is an equivariant function. -/

/-- The one object of the bicategory of sets. -/
abbrev pt : MonoidalSingleObj (Type) := MonoidalSingleObj.star (Type)

/-- A set as a 1-morphism of the bicategory of sets. -/
abbrev asHom (P : Type) : pt ⟶ pt := P

/-- The function underlying a 2-morphism of the bicategory of sets. -/
def fn {X Y : Type} (f : asHom X ⟶ asHom Y) : X → Y :=
  (ConcreteCategory.hom (C := Type) f : TypeCat.Fun X Y)

/-- A function as a 2-morphism of the bicategory of sets. -/
def ofFn {X Y : Type} (f : X → Y) : asHom X ⟶ asHom Y := TypeCat.ofHom f

/-- The function underlying the 2-morphism of a function is that function. -/
theorem fn_ofFn {X Y : Type} (f : X → Y) : fn (ofFn f) = f := rfl

/-- A 2-morphism of the bicategory of sets is determined by its function. -/
theorem fn_injective {X Y : Type} : Function.Injective (fn (X := X) (Y := Y)) := fun f g h =>
  ConcreteCategory.hom_ext (C := Type) f g fun x => congrFun h x

/-- A monoid is a monad in the bicategory of sets. -/
abbrev monoidMonad (P : Type) [Monoid P] : MonObj (asHom P) where
  one := ofFn fun _ => (1 : P)
  mul := ofFn fun x : P × P => x.1 * x.2
  one_mul := fn_injective (funext fun x : PUnit × P => one_mul x.2)
  mul_one := fn_injective (funext fun x : P × PUnit => mul_one x.1)
  mul_assoc := fn_injective (funext fun x : (P × P) × P => mul_assoc x.1.1 x.1.2 x.2)

attribute [local instance] monoidMonad

section Sets

variable {P Q : Type} [Monoid P] [Monoid Q]

/-- Value: the unit of the monad of a monoid picks out `1`. -/
theorem fn_monadUnit (u : PUnit) : fn (monadUnit (asHom P)) u = 1 := rfl

/-- Value: the multiplication of the monad of a monoid is the multiplication. -/
theorem fn_monadMul (x y : P) : fn (monadMul (asHom P)) (x, y) = x * y := rfl

/-- In a module with the monad on the domain side, `1` acts as the identity. -/
theorem fn_actDom_one (M : MonadRMod (asHom P) pt) (x : M.X) : fn M.actDom (1, x) = x :=
  congrArg (fun f : M.X ⟶ M.X => fn f x) M.one_actDom

/-- In a module with the monad on the domain side, a product acts as its factors one after the
other. -/
theorem fn_actDom_mul (M : MonadRMod (asHom P) pt) (p₁ p₂ : P) (x : M.X) :
    fn M.actDom (p₁ * p₂, x) = fn M.actDom (p₁, fn M.actDom (p₂, x)) :=
  congrArg (fun f : (asHom P ≫ asHom P) ≫ M.X ⟶ M.X => fn f ((p₁, p₂), x)) M.mul_actDom

/-- In a module with the monad on the codomain side, `1` acts as the identity. -/
theorem fn_actCod_one (M : MonadLMod pt (asHom P)) (x : M.X) : fn M.actCod (x, 1) = x :=
  congrArg (fun f : M.X ⟶ M.X => fn f x) M.actCod_one

/-- In a module with the monad on the codomain side, a product acts as its factors one after
the other. -/
theorem fn_actCod_mul (M : MonadLMod pt (asHom P)) (x : M.X) (p₁ p₂ : P) :
    fn M.actCod (x, p₁ * p₂) = fn M.actCod (fn M.actCod (x, p₁), p₂) :=
  congrArg (fun f : M.X ≫ asHom P ≫ asHom P ⟶ M.X => fn f (x, (p₁, p₂))) M.actCod_assoc

/-- In a bimodule the two actions commute. -/
theorem fn_actCod_actDom (M : MonadBimod (asHom P) (asHom Q)) (p : P) (x : M.X) (q : Q) :
    fn M.actCod (fn M.actDom (p, x), q) = fn M.actDom (p, fn M.actCod (x, q)) :=
  congrArg (fun f : (asHom P ≫ M.X) ≫ asHom Q ⟶ M.X => fn f ((p, x), q)) M.middle_assoc

/-- A map of modules with the monad on the domain side is an equivariant function. -/
theorem fn_rmodHom {M N : MonadRMod (asHom P) pt} (f : M ⟶ N) (p : P) (x : M.X) :
    fn f.hom (fn M.actDom (p, x)) = fn N.actDom (p, fn f.hom x) :=
  congrArg (fun g : asHom P ≫ M.X ⟶ N.X => fn g (p, x)) f.comm

/-- A map of modules with the monad on the codomain side is an equivariant function. -/
theorem fn_lmodHom {M N : MonadLMod pt (asHom P)} (f : M ⟶ N) (x : M.X) (p : P) :
    fn f.hom (fn M.actCod (x, p)) = fn N.actCod (fn f.hom x, p) :=
  congrArg (fun g : M.X ≫ asHom P ⟶ N.X => fn g (x, p)) f.comm

/-- A bimodule map is equivariant for the action on the domain side. -/
theorem fn_bimodHom_actDom {M N : MonadBimod (asHom P) (asHom Q)} (f : M ⟶ N) (p : P)
    (x : M.X) : fn f.hom (fn M.actDom (p, x)) = fn N.actDom (p, fn f.hom x) :=
  congrArg (fun g : asHom P ≫ M.X ⟶ N.X => fn g (p, x)) f.commDom

/-- A bimodule map is equivariant for the action on the codomain side. -/
theorem fn_bimodHom_actCod {M N : MonadBimod (asHom P) (asHom Q)} (f : M ⟶ N) (x : M.X)
    (q : Q) : fn f.hom (fn M.actCod (x, q)) = fn N.actCod (fn f.hom x, q) :=
  congrArg (fun g : M.X ≫ asHom Q ⟶ N.X => fn g (x, q)) f.commCod

end Sets

section Examples

variable (P Q : Type) [Monoid P] [Monoid Q] (X : Type)

/-- Instance of the source's kind: a set on which the monoid `P` acts is a module over the monad
of `P`, with the monad on the domain side. -/
def rmodOfAction [MulAction P X] : MonadRMod (asHom P) pt where
  X := asHom X
  actDom := ofFn fun a : P × X => a.1 • a.2
  one_actDom := fn_injective (funext fun x : X => one_smul P x)
  mul_actDom := fn_injective (funext fun a : (P × P) × X => mul_smul a.1.1 a.1.2 a.2)

/-- Instance of the source's kind: a set on which the monoid `P` acts from the other side is a
module over the monad of `P`, with the monad on the codomain side. -/
def lmodOfAction [MulAction Pᵐᵒᵖ X] : MonadLMod pt (asHom P) where
  X := asHom X
  actCod := ofFn fun a : X × P => MulOpposite.op a.2 • a.1
  actCod_one := fn_injective (funext fun x : X => one_smul Pᵐᵒᵖ x)
  actCod_assoc := fn_injective (funext fun a : X × P × P =>
    mul_smul (MulOpposite.op a.2.2) (MulOpposite.op a.2.1) a.1)

/-- Instance of the source's kind: a set with commuting actions of `P` and of `Q` from the two
sides is a bimodule over the monads of `P` and `Q`. -/
def bimodOfActions [MulAction P X] [MulAction Qᵐᵒᵖ X] [SMulCommClass P Qᵐᵒᵖ X] :
    MonadBimod (asHom P) (asHom Q) :=
  { rmodOfAction P X, lmodOfAction Q X with
    middle_assoc := fn_injective (funext fun a : (P × X) × Q =>
      (smul_comm a.1.1 (MulOpposite.op a.2) a.1.2).symm) }

/-- Value: the action of the module of a set with an action is that action. -/
theorem fn_rmodOfAction_actDom [MulAction P X] (p : P) (x : X) :
    fn (rmodOfAction P X).actDom (p, x) = p • x := rfl

/-- Value: the action of the module of a set with an action from the other side is that
action. -/
theorem fn_lmodOfAction_actCod [MulAction Pᵐᵒᵖ X] (x : X) (p : P) :
    fn (lmodOfAction P X).actCod (x, p) = MulOpposite.op p • x := rfl

/-- Value: the single action of the bimodule of a set with two commuting actions lets both
monoids act. -/
theorem fn_action_bimodOfActions [MulAction P X] [MulAction Qᵐᵒᵖ X] [SMulCommClass P Qᵐᵒᵖ X]
    (p : P) (x : X) (q : Q) :
    fn (action (bimodOfActions P Q X)) ((p, x), q) = MulOpposite.op q • p • x := rfl

/-- The module with the monad on the domain side that underlies the bimodule of a set with two
commuting actions is the module of the first action. -/
theorem toMonadRMod_bimodOfActions [MulAction P X] [MulAction Qᵐᵒᵖ X] [SMulCommClass P Qᵐᵒᵖ X] :
    (bimodOfActions P Q X).toMonadRMod = rmodOfAction P X := rfl

/-- The module with the monad on the codomain side that underlies it is the module of the
second action: the codomain action of a bimodule and its two laws are those of such a module. -/
theorem toMonadLMod_bimodOfActions [MulAction P X] [MulAction Qᵐᵒᵖ X] [SMulCommClass P Qᵐᵒᵖ X] :
    (bimodOfActions P Q X).toMonadLMod = lmodOfAction Q X := rfl

/-- Example: the monoid `ℤ/2` under multiplication acts on itself, and in this module `0` does
not act as the identity: `0 · 1 = 0`. -/
theorem exists_rmod_zero_act_ne :
    ∃ (M : MonadRMod (asHom (ZMod 2)) pt) (x : M.X), fn M.actDom (0, x) ≠ x :=
  ⟨rmodOfAction (ZMod 2) (ZMod 2), (1 : ZMod 2), (by decide : (0 : ZMod 2) * 1 ≠ 1)⟩

/-- Example: the same with the monad on the codomain side: `1 · 0 = 0`. -/
theorem exists_lmod_zero_act_ne :
    ∃ (M : MonadLMod pt (asHom (ZMod 2))) (x : M.X), fn M.actCod (x, 0) ≠ x :=
  ⟨lmodOfAction (ZMod 2) (ZMod 2), (1 : ZMod 2), (by decide : (1 : ZMod 2) * 0 ≠ 1)⟩

end Examples

section HomExamples

variable {P Q : Type} [Monoid P] [Monoid Q] {X Y : Type}

/-- Instance: an equivariant function is a map of modules with the monad on the domain side. -/
def rmodHomOfEquivariant [MulAction P X] [MulAction P Y] (f : X → Y)
    (hf : ∀ (p : P) (x : X), f (p • x) = p • f x) : rmodOfAction P X ⟶ rmodOfAction P Y where
  hom := ofFn f
  comm := fn_injective (funext fun a : P × X => hf a.1 a.2)

/-- Instance: an equivariant function is a map of modules with the monad on the codomain
side. -/
def lmodHomOfEquivariant [MulAction Pᵐᵒᵖ X] [MulAction Pᵐᵒᵖ Y] (f : X → Y)
    (hf : ∀ (p : Pᵐᵒᵖ) (x : X), f (p • x) = p • f x) :
    lmodOfAction P X ⟶ lmodOfAction P Y where
  hom := ofFn f
  comm := fn_injective (funext fun a : X × P => hf (MulOpposite.op a.2) a.1)

/-- Instance: a function equivariant for both actions is a bimodule map. -/
def bimodHomOfEquivariant [MulAction P X] [MulAction Qᵐᵒᵖ X] [SMulCommClass P Qᵐᵒᵖ X]
    [MulAction P Y] [MulAction Qᵐᵒᵖ Y] [SMulCommClass P Qᵐᵒᵖ Y] (f : X → Y)
    (hP : ∀ (p : P) (x : X), f (p • x) = p • f x)
    (hQ : ∀ (q : Qᵐᵒᵖ) (x : X), f (q • x) = q • f x) :
    bimodOfActions P Q X ⟶ bimodOfActions P Q Y where
  hom := ofFn f
  commDom := fn_injective (funext fun a : P × X => hP a.1 a.2)
  commCod := fn_injective (funext fun a : X × Q => hQ (MulOpposite.op a.2) a.1)

/-- The constant function `1` on the monoid `ℤ/2` under multiplication, acting on itself, is not
a map of modules: it sends `0 · 1` to `1` and not to `0 · 1`. -/
theorem not_exists_rmodHom_const_one :
    ¬ ∃ f : rmodOfAction (ZMod 2) (ZMod 2) ⟶ rmodOfAction (ZMod 2) (ZMod 2),
      ∀ x : ZMod 2, fn f.hom x = (1 : ZMod 2) := by
  rintro ⟨f, hf⟩
  have h : (fn f.hom : ZMod 2 → ZMod 2) (0 * 1) = 0 * (fn f.hom : ZMod 2 → ZMod 2) 1 :=
    fn_rmodHom f 0 (1 : ZMod 2)
  exact absurd ((hf _).symm.trans (h.trans (congrArg (fun y : ZMod 2 => 0 * y) (hf 1))))
    (by decide : ¬ (1 : ZMod 2) = 0 * 1)

/-- The same function is not a map of modules with the monad on the codomain side. -/
theorem not_exists_lmodHom_const_one :
    ¬ ∃ f : lmodOfAction (ZMod 2) (ZMod 2) ⟶ lmodOfAction (ZMod 2) (ZMod 2),
      ∀ x : ZMod 2, fn f.hom x = (1 : ZMod 2) := by
  rintro ⟨f, hf⟩
  have h : (fn f.hom : ZMod 2 → ZMod 2) (1 * 0) = (fn f.hom : ZMod 2 → ZMod 2) 1 * 0 :=
    fn_lmodHom f (1 : ZMod 2) 0
  exact absurd ((hf _).symm.trans (h.trans (congrArg (fun y : ZMod 2 => y * 0) (hf 1))))
    (by decide : ¬ (1 : ZMod 2) = 1 * 0)

/-- Nor is it a bimodule map of `ℤ/2` acting on itself from both sides. -/
theorem not_exists_bimodHom_const_one :
    ¬ ∃ f : bimodOfActions (ZMod 2) (ZMod 2) (ZMod 2) ⟶
        bimodOfActions (ZMod 2) (ZMod 2) (ZMod 2), ∀ x : ZMod 2, fn f.hom x = (1 : ZMod 2) := by
  rintro ⟨f, hf⟩
  have h : (fn f.hom : ZMod 2 → ZMod 2) (0 * 1) = 0 * (fn f.hom : ZMod 2 → ZMod 2) 1 :=
    fn_bimodHom_actDom f 0 (1 : ZMod 2)
  exact absurd ((hf _).symm.trans (h.trans (congrArg (fun y : ZMod 2 => 0 * y) (hf 1))))
    (by decide : ¬ (1 : ZMod 2) = 0 * 1)

end HomExamples

/-! ### A Kleisli morphism -/

/-- Example: in the bicategory of categories, for the closure monad `n ↦ max n 1` on the poset
of natural numbers, the functor `n ↦ n - 1` with its action is a Kleisli morphism, so the poset
of natural numbers is a Kleisli object of this monad. -/
theorem isKleisli_predRMod : ClosureKleisliExample.predRMod.IsKleisli :=
  ClosureKleisliExample.predRMod_isKleisli

/-- Non-example: the closure monad acted on by its multiplication is a module with the monad on
the domain side, but not a Kleisli morphism: composing with it does not tell the identity functor
from the monad. -/
theorem not_isKleisli_closureRMod : ¬ ClosureKleisliExample.closureRMod.IsKleisli :=
  ClosureKleisliExample.closureRMod_not_isKleisli

section KleisliProperties

variable {k k' : B}

/-- Universal property, existence: every module with the monad on the domain side is induced from
a Kleisli morphism by composition with some 1-morphism, up to isomorphism of modules. -/
theorem exists_iso_compFunctor_obj {L : MonadRMod p k} (h : L.IsKleisli) {x : B}
    (M : MonadRMod p x) : ∃ f : k ⟶ x, Nonempty ((L.compFunctor x).obj f ≅ M) :=
  haveI := h x
  ⟨(L.compFunctor x).objPreimage M, ⟨(L.compFunctor x).objObjPreimageIso M⟩⟩

/-- Universal property, uniqueness: the inducing 1-morphism is unique up to isomorphism. -/
theorem nonempty_iso_of_compFunctor_obj_iso {L : MonadRMod p k} (h : L.IsKleisli) {x : B}
    {f g : k ⟶ x} (e : (L.compFunctor x).obj f ≅ (L.compFunctor x).obj g) : Nonempty (f ≅ g) :=
  haveI := h x
  ⟨(L.compFunctor x).preimageIso e⟩

/-- Universal property on 2-morphisms: the maps between the modules induced by `f` and `g` are
exactly the 2-morphisms `f ⇒ g`, whiskered. -/
theorem bijective_compFunctor_map {L : MonadRMod p k} (h : L.IsKleisli) {x : B} (f g : k ⟶ x) :
    Function.Bijective fun θ : f ⟶ g => (L.compFunctor x).map θ :=
  haveI := h x
  ⟨(L.compFunctor x).map_injective, (L.compFunctor x).map_surjective⟩

/-- Inducing in two steps is inducing along the composite. -/
def compFunctorCompIso (L : MonadRMod p k) {x y : B} (f : k ⟶ x) (g : x ⟶ y) :
    (((L.compFunctor x).obj f).compFunctor y).obj g ≅ (L.compFunctor y).obj (f ≫ g) where
  hom :=
    { hom := (α_ L.X f g).hom
      comm := by
        change ((α_ p (L.X ≫ f) g).inv ≫ ((α_ p L.X f).inv ≫ L.actDom ▷ f) ▷ g) ≫
            (α_ L.X f g).hom =
          p ◁ (α_ L.X f g).hom ≫ (α_ p L.X (f ≫ g)).inv ≫ L.actDom ▷ (f ≫ g)
        bicategory }
  inv :=
    { hom := (α_ L.X f g).inv
      comm := by
        change ((α_ p L.X (f ≫ g)).inv ≫ L.actDom ▷ (f ≫ g)) ≫ (α_ L.X f g).inv =
          p ◁ (α_ L.X f g).inv ≫ (α_ p (L.X ≫ f) g).inv ≫
            ((α_ p L.X f).inv ≫ L.actDom ▷ f) ▷ g
        bicategory }
  hom_inv_id := MonadRMod.Hom.ext (Iso.hom_inv_id _)
  inv_hom_id := MonadRMod.Hom.ext (Iso.inv_hom_id _)

/-- A map of modules induces a map of the induced modules. -/
def compFunctorObjHom {x y : B} {N N' : MonadRMod p x} (φ : N ⟶ N') (g : x ⟶ y) :
    (N.compFunctor y).obj g ⟶ (N'.compFunctor y).obj g where
  hom := φ.hom ▷ g
  comm := by
    change ((α_ p N.X g).inv ≫ N.actDom ▷ g) ≫ φ.hom ▷ g =
      p ◁ φ.hom ▷ g ≫ (α_ p N'.X g).inv ≫ N'.actDom ▷ g
    rw [Category.assoc, ← comp_whiskerRight, φ.comm]
    bicategory

/-- Isomorphic modules induce isomorphic modules. -/
def compFunctorObjIso {x y : B} {N N' : MonadRMod p x} (φ : N ≅ N') (g : x ⟶ y) :
    (N.compFunctor y).obj g ≅ (N'.compFunctor y).obj g where
  hom := compFunctorObjHom φ.hom g
  inv := compFunctorObjHom φ.inv g
  hom_inv_id := MonadRMod.Hom.ext (by
    change φ.hom.hom ▷ g ≫ φ.inv.hom ▷ g = 𝟙 _
    rw [← comp_whiskerRight]
    have h : φ.hom.hom ≫ φ.inv.hom = 𝟙 _ := congrArg MonadRMod.Hom.hom φ.hom_inv_id
    rw [h, id_whiskerRight])
  inv_hom_id := MonadRMod.Hom.ext (by
    change φ.inv.hom ▷ g ≫ φ.hom.hom ▷ g = 𝟙 _
    rw [← comp_whiskerRight]
    have h : φ.inv.hom ≫ φ.hom.hom = 𝟙 _ := congrArg MonadRMod.Hom.hom φ.inv_hom_id
    rw [h, id_whiskerRight])

/-- Inducing along the identity gives the module back. -/
def compFunctorIdIso (L : MonadRMod p k) : (L.compFunctor k).obj (𝟙 k) ≅ L where
  hom :=
    { hom := (ρ_ L.X).hom
      comm := by
        change ((α_ p L.X (𝟙 k)).inv ≫ L.actDom ▷ 𝟙 k) ≫ (ρ_ L.X).hom =
          p ◁ (ρ_ L.X).hom ≫ L.actDom
        bicategory }
  inv :=
    { hom := (ρ_ L.X).inv
      comm := by
        change L.actDom ≫ (ρ_ L.X).inv =
          p ◁ (ρ_ L.X).inv ≫ (α_ p L.X (𝟙 k)).inv ≫ L.actDom ▷ 𝟙 k
        bicategory }
  hom_inv_id := MonadRMod.Hom.ext (Iso.hom_inv_id _)
  inv_hom_id := MonadRMod.Hom.ext (Iso.inv_hom_id _)

/-- Uniqueness of the Kleisli object: two Kleisli morphisms of one monad have equivalent
codomains, by 1-morphisms `f` and `g` that are inverse to each other up to isomorphism, and `f`
carries the first Kleisli morphism to the second. -/
theorem exists_equivalence_of_isKleisli {L : MonadRMod p k} {L' : MonadRMod p k'}
    (h : L.IsKleisli) (h' : L'.IsKleisli) :
    ∃ (f : k ⟶ k') (g : k' ⟶ k), Nonempty (f ≫ g ≅ 𝟙 k) ∧ Nonempty (g ≫ f ≅ 𝟙 k') ∧
      Nonempty ((L.compFunctor k').obj f ≅ L') := by
  obtain ⟨f, ⟨e⟩⟩ := exists_iso_compFunctor_obj h L'
  obtain ⟨g, ⟨e'⟩⟩ := exists_iso_compFunctor_obj h' L
  refine ⟨f, g, ?_, ?_, ⟨e⟩⟩
  · exact nonempty_iso_of_compFunctor_obj_iso h
      ((compFunctorCompIso L f g).symm ≪≫ compFunctorObjIso e g ≪≫ e' ≪≫
        (compFunctorIdIso L).symm)
  · exact nonempty_iso_of_compFunctor_obj_iso h'
      ((compFunctorCompIso L' g f).symm ≪≫ compFunctorObjIso e' f ≪≫ e ≪≫
        (compFunctorIdIso L').symm)

end KleisliProperties

/-! ### Separability sections, the idempotent of a pair of modules, relative composition -/

section Separable

variable {x y b : B} {p : b ⟶ b} [MonObj p]

/-- Link: a monad has a separability section iff it is a separable monad. -/
theorem nonempty_separabilitySection_iff_isSeparableMonad :
    Nonempty (SeparabilitySection p) ↔ IsSeparableMonad p :=
  ⟨fun ⟨s⟩ => ⟨s.sec, s.mul_sec_dom, s.mul_sec_cod, s.sec_mul⟩,
    fun ⟨c, h1, h2, h3⟩ => ⟨⟨c, h3, h1, h2⟩⟩⟩

/-- The multiplication of a monad with a separability section is a split epimorphism. -/
theorem isSplitEpi_monadMul (Δ : SeparabilitySection p) : IsSplitEpi (monadMul p) :=
  ⟨⟨⟨Δ.sec, Δ.sec_mul⟩⟩⟩

/-- Instance: the identity monad is separable, the section being the inverse of the unitor. -/
def idSeparabilitySection (a : B) : SeparabilitySection (𝟙 a) where
  sec := (λ_ (𝟙 a)).inv
  sec_mul := by rw [monadMul_id, Iso.inv_hom_id]
  mul_sec_dom := by
    rw [monadMul_id]
    bicategory
  mul_sec_cod := by
    rw [monadMul_id]
    bicategory

/-- The identity monad has no other separability section. -/
theorem sec_eq_leftUnitor_inv {a : B} (Δ : SeparabilitySection (𝟙 a)) :
    Δ.sec = (λ_ (𝟙 a)).inv := by
  have h := Δ.sec_mul
  rw [monadMul_id] at h
  rw [← Category.comp_id Δ.sec, ← Iso.hom_inv_id (λ_ (𝟙 a)), ← Category.assoc, h,
    Category.id_comp]

end Separable

section RelIdem

variable {x y b : B} {p : b ⟶ b} [MonObj p]

/-- The section of a separable monad is determined by the 2-morphism `Δ · u : 1 ⇒ P ∘ P`: it
is that 2-morphism followed by the multiplication on the domain side. -/
theorem whiskerLeft_monadUnit_sec (Δ : SeparabilitySection p) :
    p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p = (ρ_ p).hom ≫ Δ.sec := by
  have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  rw [← Δ.mul_sec_dom, reassoc_of% h]

/-- The same with the multiplication on the codomain side. -/
theorem monadUnit_whiskerRight_sec (Δ : SeparabilitySection p) :
    monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p = (λ_ p).hom ≫ Δ.sec := by
  have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  rw [← Δ.mul_sec_cod, reassoc_of% h]

/-- The idempotent `e` of a pair of modules does not see on which of the two modules the monad
acts: it coequalises the two actions `M ∘ P ∘ N ⇒ M ∘ N`. -/
theorem actCod_whiskerRight_relIdem (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) :
    (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ relIdem Δ N M = N.X ◁ M.actDom ≫ relIdem Δ N M := by
  have hL : (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ relIdem Δ N M =
      N.X ◁ (Δ.sec ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
        N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
    calc _ = (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫
          N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ (α_ (N.X ≫ p) p (p ≫ M.X)).inv ≫
          ((α_ N.X p p).hom ≫ (α_ N.X p p).inv ≫ N.actCod ▷ p ≫ N.actCod) ▷ (p ≫ M.X) ≫
          N.X ◁ M.actDom := by bicategory
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ (α_ (N.X ≫ p) p (p ≫ M.X)).inv ≫
          ((α_ N.X p p).hom ≫ N.X ◁ monadMul p ≫ N.actCod) ▷ (p ≫ M.X) ≫
          N.X ◁ M.actDom := by rw [← N.actCod_assoc]
      _ = N.X ◁ (((ρ_ p).inv ≫ p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫
          monadMul p ▷ p) ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by bicategory
      _ = _ := by rw [whiskerLeft_monadUnit_sec]; bicategory
  have hR : N.X ◁ M.actDom ≫ relIdem Δ N M =
      N.X ◁ (Δ.sec ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
        N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
    calc _ = N.X ◁ (M.actDom ≫ (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
          (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom ≫ p ◁ p ◁ M.actDom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            whisker_exchange_assoc, associator_naturality_right]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          (N.X ≫ p) ◁ (p ◁ M.actDom) ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫ N.X ◁ (p ◁ M.actDom) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom) := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X ≫ M.actDom) := by
          rw [← M.mul_actDom]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X) ≫ N.X ◁ M.actDom := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          (N.X ≫ p) ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X) ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = N.X ◁ (((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫
          p ◁ monadMul p) ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by bicategory
      _ = _ := by rw [monadUnit_whiskerRight_sec]; bicategory
  rw [hL, hR]

/-- The idempotent `e` fixes every 2-morphism out of `M ∘ N` that coequalises the two actions
of the monad. -/
theorem relIdem_comp_of_coequalizes (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) {Z : x ⟶ y} (g : N.X ≫ M.X ⟶ Z)
    (hg : (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ g = N.X ◁ M.actDom ≫ g) :
    relIdem Δ N M ≫ g = g := by
  have inner : (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫
      p ◁ M.actDom ≫ M.actDom = 𝟙 M.X := by
    rw [← M.mul_actDom, ← comp_whiskerRight_assoc Δ.sec (monadMul p), Δ.sec_mul,
      id_whiskerRight, Category.id_comp, M.one_actDom]
  unfold relIdem
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, hg]
  simp only [← whiskerLeft_comp_assoc]
  rw [inner, whiskerLeft_id, Category.id_comp]

/-- The 2-morphism `e` of the source is an idempotent. -/
theorem relIdem_comp_relIdem (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) : relIdem Δ N M ≫ relIdem Δ N M = relIdem Δ N M :=
  relIdem_comp_of_coequalizes Δ N M _ (actCod_whiskerRight_relIdem Δ N M)

/-- The idempotents of two sections absorb one another: they have the same kernel, so their
splittings are isomorphic. -/
theorem relIdem_comp_relIdem_of_sections (Δ Δ' : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) : relIdem Δ' N M ≫ relIdem Δ N M = relIdem Δ N M :=
  relIdem_comp_of_coequalizes Δ' N M _ (actCod_whiskerRight_relIdem Δ N M)

/-- Under the standing assumption of the source, that idempotent 2-morphisms split, every pair
of modules over a separable monad has a relative composition. -/
theorem nonempty_relativeTensor [IsIdempotentComplete (x ⟶ y)] (Δ : SeparabilitySection p)
    (N : MonadLMod x p) (M : MonadRMod p y) : Nonempty (RelativeTensor Δ N M) := by
  obtain ⟨X, ι, π, h1, h2⟩ :=
    IsIdempotentComplete.idempotents_split (N.X ≫ M.X) (relIdem Δ N M)
      (relIdem_comp_relIdem Δ N M)
  exact ⟨⟨X, π, ι, h1, h2⟩⟩

end RelIdem

section Tensor

variable {x y b : B} {p : b ⟶ b} [MonObj p] {Δ : SeparabilitySection p} {N : MonadLMod x p}
  {M : MonadRMod p y}

/-- The projection `r` onto a relative composition coequalises the two actions
`M ∘ P ∘ N ⇒ M ∘ N` of the monad. -/
theorem actCod_whiskerRight_π (T : RelativeTensor Δ N M) :
    (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ T.π = N.X ◁ M.actDom ≫ T.π := by
  rw [← T.relIdem_π, reassoc_of% actCod_whiskerRight_relIdem Δ N M]

/-- Every 2-morphism out of `M ∘ N` that coequalises the two actions factors through the
projection onto a relative composition, ... -/
theorem π_ι_comp_of_coequalizes (T : RelativeTensor Δ N M) {Z : x ⟶ y} (g : N.X ≫ M.X ⟶ Z)
    (hg : (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ g = N.X ◁ M.actDom ≫ g) :
    T.π ≫ T.ι ≫ g = g := by
  rw [← Category.assoc, T.π_ι]
  exact relIdem_comp_of_coequalizes Δ N M g hg

/-- ... and in one way only: the projection is an epimorphism.  So a relative composition is a
coequaliser of the two actions. -/
theorem eq_of_π_comp_eq (T : RelativeTensor Δ N M) {Z : x ⟶ y} {f g : T.X ⟶ Z}
    (h : T.π ≫ f = T.π ≫ g) : f = g := by
  rw [← Category.id_comp f, ← T.ι_π, Category.assoc, h, ← Category.assoc, T.ι_π,
    Category.id_comp]

/-- The relative composition does not depend on the section: the relative compositions for two
sections are isomorphic. -/
def isoOfSections {Δ' : SeparabilitySection p} (T : RelativeTensor Δ N M)
    (T' : RelativeTensor Δ' N M) : T.X ≅ T'.X where
  hom := T.ι ≫ T'.π
  inv := T'.ι ≫ T.π
  hom_inv_id := by
    rw [Category.assoc, π_ι_comp_of_coequalizes T' T.π (actCod_whiskerRight_π T), T.ι_π]
  inv_hom_id := by
    rw [Category.assoc, π_ι_comp_of_coequalizes T T'.π (actCod_whiskerRight_π T'), T'.ι_π]

/-- The isomorphism between the relative compositions for two sections carries one projection
to the other. -/
theorem π_isoOfSections_hom {Δ' : SeparabilitySection p} (T : RelativeTensor Δ N M)
    (T' : RelativeTensor Δ' N M) : T.π ≫ (isoOfSections T T').hom = T'.π :=
  π_ι_comp_of_coequalizes T T'.π (actCod_whiskerRight_π T')

end Tensor

section TensorExamples

variable {x y b : B} {p : b ⟶ b} [MonObj p]

/-- Value: for the monad acting on itself from both sides, the idempotent is the multiplication
followed by the section. -/
theorem relIdem_trivialBimod (Δ : SeparabilitySection p) :
    relIdem Δ (trivialBimod p).toMonadLMod (trivialBimod p).toMonadRMod =
      monadMul p ≫ Δ.sec := by
  calc _ = p ◁ ((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom) ≫
        (α_ p p (p ≫ p)).inv ≫ monadMul p ▷ (p ≫ p) ≫ p ◁ monadMul p := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]; rfl
    _ = p ◁ ((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom) ≫
        (α_ p p (p ≫ p)).inv ≫ (p ≫ p) ◁ monadMul p ≫ monadMul p ▷ p := by
        rw [whisker_exchange]
    _ = p ◁ ((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p) ≫
        (α_ p p p).inv ≫ monadMul p ▷ p := by bicategory
    _ = p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p := by
        rw [monadUnit_whiskerRight_sec, Iso.inv_hom_id_assoc]
    _ = _ := Δ.mul_sec_dom.symm

/-- Instance of the source's kind: the relative composition `P ∘_P P` of a separable monad
with itself is `P`, with the multiplication as projection and the section as inclusion. -/
def regularTensor (Δ : SeparabilitySection p) :
    RelativeTensor Δ (trivialBimod p).toMonadLMod (trivialBimod p).toMonadRMod where
  X := p
  π := monadMul p
  ι := Δ.sec
  ι_π := Δ.sec_mul
  π_ι := (relIdem_trivialBimod Δ).symm

/-- Over the identity monad the action of a module with the monad on the codomain side is the
unitor. -/
theorem actCod_eq_rightUnitor (N : MonadLMod x (𝟙 b)) : N.actCod = (ρ_ N.X).hom := by
  have h := N.actCod_one
  rw [monadUnit_id, whiskerLeft_id, Category.id_comp] at h
  rw [← Category.comp_id (ρ_ N.X).hom, ← h, Iso.hom_inv_id_assoc]

/-- Over the identity monad the action of a module with the monad on the domain side is the
unitor. -/
theorem actDom_eq_leftUnitor (M : MonadRMod (𝟙 b) y) : M.actDom = (λ_ M.X).hom := by
  have h := M.one_actDom
  rw [monadUnit_id, id_whiskerRight, Category.id_comp] at h
  rw [← Category.comp_id (λ_ M.X).hom, ← h, Iso.hom_inv_id_assoc]

/-- Value: over the identity monad the idempotent is the identity. -/
theorem relIdem_id (Δ : SeparabilitySection (𝟙 b)) (N : MonadLMod x (𝟙 b))
    (M : MonadRMod (𝟙 b) y) : relIdem Δ N M = 𝟙 (N.X ≫ M.X) := by
  rw [← Category.comp_id (relIdem Δ N M)]
  refine relIdem_comp_of_coequalizes Δ N M _ ?_
  rw [actCod_eq_rightUnitor, actDom_eq_leftUnitor]
  bicategory

/-- Over the identity monad relative composition is composition: the projection onto a relative
composition is invertible. -/
theorem isIso_π_of_id {Δ : SeparabilitySection (𝟙 b)} {N : MonadLMod x (𝟙 b)}
    {M : MonadRMod (𝟙 b) y} (T : RelativeTensor Δ N M) : IsIso T.π :=
  ⟨⟨T.ι, by rw [T.π_ι, relIdem_id], T.ι_π⟩⟩

/-- Instance of the source's kind: over the identity monad the composite `M ∘ N` itself is a
relative composition, with identity projection and inclusion. -/
def compTensor (Δ : SeparabilitySection (𝟙 b)) (N : MonadLMod x (𝟙 b)) (M : MonadRMod (𝟙 b) y) :
    RelativeTensor Δ N M where
  X := N.X ≫ M.X
  π := 𝟙 _
  ι := 𝟙 _
  ι_π := Category.id_comp _
  π_ι := by rw [relIdem_id, Category.id_comp]

/-- Every relative composition of a separable monad with itself is isomorphic to the monad,
whatever the section. -/
theorem nonempty_iso_of_trivialBimod {Δ Δ' : SeparabilitySection p}
    (T : RelativeTensor Δ' (trivialBimod p).toMonadLMod (trivialBimod p).toMonadRMod) :
    Nonempty (T.X ≅ p) :=
  ⟨isoOfSections T (regularTensor Δ)⟩

/-- The bimodule structure transported to `P ∘_P P = P` along the splitting is the one of the
trivial bimodule: the monad acts on the domain side by its multiplication, ... -/
theorem bimod_regularTensor_actDom (Δ : SeparabilitySection p) :
    (regularTensor Δ).bimod.actDom = monadMul p := by
  change p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p ≫ monadMul p = monadMul p
  rw [← Category.assoc, ← Category.assoc, Category.assoc (p ◁ Δ.sec), ← Δ.mul_sec_dom,
    Category.assoc, Δ.sec_mul, Category.comp_id]

/-- ... and on the codomain side as well. -/
theorem bimod_regularTensor_actCod (Δ : SeparabilitySection p) :
    (regularTensor Δ).bimod.actCod = monadMul p := by
  change Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p ≫ monadMul p = monadMul p
  rw [← Category.assoc, ← Category.assoc, Category.assoc (Δ.sec ▷ p), ← Δ.mul_sec_cod,
    Category.assoc, Δ.sec_mul, Category.comp_id]

end TensorExamples

section SetsSeparable

variable {P : Type} [Monoid P]

/-- In sets, a section `Δ` of a monoid sends `p` to a pair with product `p`. -/
theorem fn_sec_mul (Δ : SeparabilitySection (asHom P)) (p : P) :
    (fn Δ.sec p : P × P).1 * (fn Δ.sec p : P × P).2 = p :=
  congrArg (fun f : asHom P ⟶ asHom P => fn f p) Δ.sec_mul

/-- In sets, a section is equivariant for multiplication on the first factor. -/
theorem fn_sec_mul_fst (Δ : SeparabilitySection (asHom P)) (p q : P) :
    (fn Δ.sec (p * q) : P × P) = (p * (fn Δ.sec q : P × P).1, (fn Δ.sec q : P × P).2) :=
  congrArg (fun f : asHom P ≫ asHom P ⟶ asHom P ≫ asHom P => fn f (p, q)) Δ.mul_sec_dom

/-- In sets, a section is equivariant for multiplication on the second factor. -/
theorem fn_sec_mul_snd (Δ : SeparabilitySection (asHom P)) (p q : P) :
    (fn Δ.sec (p * q) : P × P) = ((fn Δ.sec p : P × P).1, (fn Δ.sec p : P × P).2 * q) :=
  congrArg (fun f : asHom P ≫ asHom P ⟶ asHom P ≫ asHom P => fn f (p, q)) Δ.mul_sec_cod

/-- Among monoids in sets only the trivial one is separable: with `Δ 1 = (a, b)` one has
`a b = 1` and `Δ p = (p a, b) = (a, b p)`, so `p = p a b = a b = 1`. -/
theorem subsingleton_of_separabilitySection (Δ : SeparabilitySection (asHom P)) :
    Subsingleton P := by
  have h1 := fn_sec_mul Δ 1
  have key : ∀ p : P, p = 1 := fun p => by
    have h2 := fn_sec_mul_fst Δ p 1
    have h3 := fn_sec_mul_snd Δ 1 p
    rw [mul_one] at h2
    rw [one_mul] at h3
    have h4 : p * (fn Δ.sec 1 : P × P).1 = (fn Δ.sec 1 : P × P).1 :=
      (Prod.ext_iff.1 (h2.symm.trans h3)).1
    calc p = p * ((fn Δ.sec 1 : P × P).1 * (fn Δ.sec 1 : P × P).2) := by rw [h1, mul_one]
      _ = 1 := by rw [← mul_assoc, h4, h1]
  exact ⟨fun p q => (key p).trans (key q).symm⟩

/-- Something that is not separable: the monoid `ℤ/2` under multiplication has no separability
section. -/
theorem isEmpty_separabilitySection_zmod : IsEmpty (SeparabilitySection (asHom (ZMod 2))) :=
  ⟨fun Δ => absurd ((subsingleton_of_separabilitySection Δ).elim 0 1) (by decide)⟩

/-- In sets, relative composition over a separable monoid is the cartesian product: the
projection onto a relative composition is a bijection. -/
theorem bijective_fn_π (Δ : SeparabilitySection (asHom P)) (N : MonadLMod pt (asHom P))
    (M : MonadRMod (asHom P) pt) (T : RelativeTensor Δ N M) : Function.Bijective (fn T.π) := by
  have hP := subsingleton_of_separabilitySection Δ
  have he : relIdem Δ N M = 𝟙 (N.X ≫ M.X) := by
    rw [← Category.comp_id (relIdem Δ N M)]
    refine relIdem_comp_of_coequalizes Δ N M _
      (fn_injective (funext fun a : N.X × P × M.X => ?_))
    have h1 : fn N.actCod (a.1, a.2.1) = a.1 := by
      rw [Subsingleton.elim a.2.1 1]; exact fn_actCod_one N a.1
    have h2 : fn M.actDom (a.2.1, a.2.2) = a.2.2 := by
      rw [Subsingleton.elim a.2.1 1]; exact fn_actDom_one M a.2.2
    exact Prod.ext h1 h2.symm
  refine Function.bijective_iff_has_inverse.2 ⟨fn T.ι, fun a => ?_, fun a => ?_⟩
  · exact congrArg (fun f : N.X ≫ M.X ⟶ N.X ≫ M.X => fn f a) (T.π_ι.trans he)
  · exact congrArg (fun f : T.X ⟶ T.X => fn f a) T.ι_π

end SetsSeparable

/-! ### A separable algebra

In the bicategory with one object whose 1-morphisms are rational vector spaces, composed by the
tensor product, and whose 2-morphisms are linear maps, a monad is an algebra.  The algebra
`ℚ × ℚ` is separable and not trivial. -/

section Vect

open TensorProduct

/-- The one object of the bicategory of rational vector spaces. -/
abbrev vec : MonoidalSingleObj (ModuleCat.{0} ℚ) := MonoidalSingleObj.star (ModuleCat.{0} ℚ)

/-- A vector space as a 1-morphism of the bicategory of vector spaces. -/
abbrev asVec (V : ModuleCat.{0} ℚ) : vec ⟶ vec := V

/-- The linear map underlying a 2-morphism of the bicategory of vector spaces. -/
def lin {V W : ModuleCat.{0} ℚ} (f : asVec V ⟶ asVec W) : V →ₗ[ℚ] W := ModuleCat.Hom.hom f

/-- The algebra `ℚ × ℚ` as a 1-morphism. -/
abbrev prodAlg : vec ⟶ vec := asVec (ModuleCat.of ℚ (ℚ × ℚ))

/-- The algebra `ℚ × ℚ` is a monad in the bicategory of vector spaces. -/
noncomputable abbrev prodAlgMonad : MonObj prodAlg :=
  letI : MonObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))
  { one := MonObj.one (X := ModuleCat.of ℚ (ℚ × ℚ))
    mul := MonObj.mul (X := ModuleCat.of ℚ (ℚ × ℚ))
    one_mul := MonObj.one_mul (ModuleCat.of ℚ (ℚ × ℚ))
    mul_one := MonObj.mul_one (ModuleCat.of ℚ (ℚ × ℚ))
    mul_assoc := MonObj.mul_assoc (ModuleCat.of ℚ (ℚ × ℚ)) }

attribute [local instance] prodAlgMonad

/-- Value: the multiplication of the monad `ℚ × ℚ` is the multiplication. -/
theorem lin_monadMul_prodAlg (a b : ℚ × ℚ) : lin (monadMul prodAlg) (a ⊗ₜ[ℚ] b) = a * b := rfl

/-- The linear map `a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂` of `ℚ × ℚ`, for the idempotents `e₁ = (1, 0)`
and `e₂ = (0, 1)`. -/
noncomputable def prodAlgSection : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  (TensorProduct.mk ℚ (ℚ × ℚ) (ℚ × ℚ)).flip (1, 0) ∘ₗ (LinearMap.mul ℚ (ℚ × ℚ)).flip (1, 0) +
    (TensorProduct.mk ℚ (ℚ × ℚ) (ℚ × ℚ)).flip (0, 1) ∘ₗ (LinearMap.mul ℚ (ℚ × ℚ)).flip (0, 1)

theorem prodAlgSection_apply (a : ℚ × ℚ) :
    prodAlgSection a = (a * (1, 0)) ⊗ₜ[ℚ] (1, 0) + (a * (0, 1)) ⊗ₜ[ℚ] (0, 1) := rfl

/-- Instance of the source's kind: the algebra `ℚ × ℚ` is a separable monad, with section
`a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂`. -/
noncomputable def prodAlgSep : SeparabilitySection prodAlg where
  sec := ModuleCat.ofHom prodAlgSection
  sec_mul := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change (LinearMap.mul' ℚ (ℚ × ℚ)) (prodAlgSection a) = a
    rw [prodAlgSection_apply, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply]
    ext <;> simp
  mul_sec_dom := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change prodAlgSection (a * b) = TensorProduct.map (LinearMap.mul' ℚ (ℚ × ℚ)) LinearMap.id
      ((TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)).symm (a ⊗ₜ[ℚ] prodAlgSection b))
    rw [prodAlgSection_apply, prodAlgSection_apply, TensorProduct.tmul_add, map_add, map_add]
    simp [mul_assoc]
  mul_sec_cod := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change prodAlgSection (a * b) = TensorProduct.map LinearMap.id (LinearMap.mul' ℚ (ℚ × ℚ))
      ((TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)) (prodAlgSection a ⊗ₜ[ℚ] b))
    rw [prodAlgSection_apply, prodAlgSection_apply, TensorProduct.add_tmul, map_add, map_add]
    have h1 : a * b * (1, 0) = b.1 • (a * (1, 0)) := by ext <;> simp [mul_comm]
    have h2 : a * b * (0, 1) = b.2 • (a * (0, 1)) := by ext <;> simp [mul_comm]
    have h3 : ((1, 0) : ℚ × ℚ) * b = b.1 • (1, 0) := by ext <;> simp
    have h4 : ((0, 1) : ℚ × ℚ) * b = b.2 • (0, 1) := by ext <;> simp
    simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      LinearMap.mul'_apply]
    rw [h1, h2, h3, h4, TensorProduct.smul_tmul, TensorProduct.smul_tmul]

/-- Value: the section of `ℚ × ℚ` is `a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂`. -/
theorem lin_sec_prodAlgSep (a : ℚ × ℚ) :
    lin prodAlgSep.sec a = (a * (1, 0)) ⊗ₜ[ℚ] (1, 0) + (a * (0, 1)) ⊗ₜ[ℚ] (0, 1) := rfl

/-- In `(ℚ × ℚ) ⊗ (ℚ × ℚ)` the tensor `e₁ ⊗ e₂` is not zero. -/
theorem prodAlg_tmul_ne_zero : ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.snd ℚ ℚ ℚ))) h
  simp at this

/-- Value: for `ℚ × ℚ` acting on itself the idempotent `e` sends `a ⊗ b` to
`a b e₁ ⊗ e₁ + a b e₂ ⊗ e₂`. -/
theorem lin_relIdem_prodAlg (a b : ℚ × ℚ) :
    lin (relIdem prodAlgSep (trivialBimod prodAlg).toMonadLMod (trivialBimod prodAlg).toMonadRMod)
        (a ⊗ₜ[ℚ] b) =
      (a * b * (1, 0)) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) + (a * b * (0, 1)) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) := by
  rw [relIdem_trivialBimod]
  rfl

/-- Value: that idempotent kills `e₁ ⊗ e₂`, so it is not the identity of `(ℚ × ℚ) ⊗ (ℚ × ℚ)`:
relative composition over `ℚ × ℚ` is smaller than composition. -/
theorem relIdem_prodAlg_ne_id :
    relIdem prodAlgSep (trivialBimod prodAlg).toMonadLMod (trivialBimod prodAlg).toMonadRMod ≠
      𝟙 _ := by
  intro h
  have h0 := lin_relIdem_prodAlg (1, 0) (0, 1)
  rw [h] at h0
  have h1 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
  have h2 : ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) =
      (((1, 0) : ℚ × ℚ) * (0, 1) * (1, 0)) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) +
        (((1, 0) : ℚ × ℚ) * (0, 1) * (0, 1)) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) := h0
  rw [h1, zero_mul, zero_mul, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero] at h2
  exact prodAlg_tmul_ne_zero h2

/-- There are a separable monad and modules over it whose idempotent `e` is not the identity. -/
theorem exists_relIdem_ne_id :
    ∃ (Δ : SeparabilitySection prodAlg) (N : MonadLMod vec prodAlg) (M : MonadRMod prodAlg vec),
      relIdem Δ N M ≠ 𝟙 _ :=
  ⟨prodAlgSep, _, _, relIdem_prodAlg_ne_id⟩

/-- Something that is not a relative composition: for `ℚ × ℚ` acting on itself the composite
`(ℚ × ℚ) ⊗ (ℚ × ℚ)` itself, with the identity as projection, is not one; the projection onto a
relative composition is never invertible. -/
theorem not_isIso_π_prodAlg
    (T : RelativeTensor prodAlgSep (trivialBimod prodAlg).toMonadLMod
      (trivialBimod prodAlg).toMonadRMod) : ¬ IsIso T.π := fun h =>
  relIdem_prodAlg_ne_id (by
    rw [← T.π_ι, ← cancel_mono T.π, Category.assoc, T.ι_π, Category.comp_id, Category.id_comp])

end Vect

/-! ### Splittings of a monad

A monad is split by an adjunction `ι ⊣ ρ` when it is isomorphic, as a monad, to the monad
`ι ∘ ρ` of the adjunction, whose unit is the unit of the adjunction and whose multiplication
applies the counit in the middle. -/

section Splitting

variable {l : a ⟶ b} {r : b ⟶ a}

/-- The monad `ι ∘ ρ` of an adjunction `ι ⊣ ρ`: its unit is the unit of the adjunction, its
multiplication applies the counit to the two middle factors of `ι ∘ ρ ∘ ι ∘ ρ`, the unit laws
are the triangle identities and associativity is the interchange of two counits. -/
abbrev adjunctionMonad (adj : Bicategory.Adjunction l r) : MonObj (l ≫ r) where
  one := adj.unit
  mul := adj.monadMulHom
  one_mul := adj.unit_whiskerRight_monadMulHom
  mul_one := adj.whiskerLeft_unit_monadMulHom
  mul_assoc := adj.monadMulHom_assoc

/-- Value: the unit of the monad `ι ∘ ρ` of an adjunction is the unit of the adjunction. -/
theorem monadUnit_adjunction (adj : Bicategory.Adjunction l r) :
    @monadUnit B _ a (l ≫ r) (adjunctionMonad adj) = adj.unit :=
  rfl

/-- Value: the multiplication of the monad `ι ∘ ρ` of an adjunction is the counit, applied to
the two middle factors of `ι ∘ ρ ∘ ι ∘ ρ`. -/
theorem monadMul_adjunction (adj : Bicategory.Adjunction l r) :
    @monadMul B _ a (l ≫ r) (adjunctionMonad adj) =
      (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (adj.counit ▷ r) ≫ l ◁ (λ_ r).hom :=
  rfl

/-- Instance of the source's kind: the monad `ι ∘ ρ` of an adjunction `ι ⊣ ρ` is split by that
adjunction, with the identity as isomorphism of monads. -/
def splittingOfAdjunction (adj : Bicategory.Adjunction l r) :
    @MonadSplitting B _ a b (l ≫ r) (adjunctionMonad adj) l r :=
  letI := adjunctionMonad adj
  { adj := adj
    ψ := Iso.refl _
    unit_ψ := Category.comp_id _
    mul_ψ := by
      rw [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
        Category.comp_id]
      rfl }

/-- Instance: the identity monad is split by the identity adjunction, through the unitor
`1 ∘ 1 ≅ 1`. -/
def idSplitting (a : B) : MonadSplitting (𝟙 a) (𝟙 a) (𝟙 a) where
  adj := Adjunction.id a
  ψ := λ_ (𝟙 a)
  unit_ψ := by
    rw [monadUnit_id]
    change (ρ_ (𝟙 a)).inv ≫ (λ_ (𝟙 a)).hom = 𝟙 (𝟙 a)
    rw [unitors_equal, Iso.inv_hom_id]
  mul_ψ := by
    rw [monadMul_id]
    change (α_ (𝟙 a) (𝟙 a) (𝟙 a ≫ 𝟙 a)).hom ≫ 𝟙 a ◁ (α_ (𝟙 a) (𝟙 a) (𝟙 a)).inv ≫
      𝟙 a ◁ ((ρ_ (𝟙 a)).hom ▷ 𝟙 a) ≫ 𝟙 a ◁ (λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).hom = _
    bicategory

/-- The multiplication of a split monad is the multiplication of the monad of the adjunction,
carried along the isomorphism. -/
theorem monadMul_eq_of_splitting {p : a ⟶ a} [MonObj p] (S : MonadSplitting p l r) :
    monadMul p = S.ψ.inv ▷ p ≫ (l ≫ r) ◁ S.ψ.inv ≫ S.adj.monadMulHom ≫ S.ψ.hom := by
  have h := S.mul_ψ
  rw [Adjunction.monadMulHom]
  simp only [Category.assoc]
  rw [h, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]

/-- The adjunction and the isomorphism of a splitting determine the monad: two monad structures
on one 1-morphism that are split by the same adjunction through the same isomorphism are
equal. -/
theorem monObj_eq_of_splitting {p : a ⟶ a} (m₁ m₂ : MonObj p)
    (S₁ : @MonadSplitting B _ a b p m₁ l r) (S₂ : @MonadSplitting B _ a b p m₂ l r)
    (hadj : @MonadSplitting.adj B _ a b p m₁ l r S₁ = @MonadSplitting.adj B _ a b p m₂ l r S₂)
    (hψ : @MonadSplitting.ψ B _ a b p m₁ l r S₁ = @MonadSplitting.ψ B _ a b p m₂ l r S₂) :
    m₁ = m₂ := by
  refine MonObj.ext m₁ m₂ ?_
  have h₁ := @monadMul_eq_of_splitting B _ a b l r p m₁ S₁
  have h₂ := @monadMul_eq_of_splitting B _ a b l r p m₂ S₂
  rw [hadj, hψ] at h₁
  exact h₁.trans h₂.symm

/-- A split monad is the monad of the adjunction, carried along the isomorphism: the
isomorphism of a splitting is an isomorphism of monads. -/
theorem monObj_eq_ofIso_of_splitting {p : a ⟶ a} [m : MonObj p] (S : MonadSplitting p l r) :
    m = @MonObj.ofIso (a ⟶ a) _ _ (l ≫ r) p (adjunctionMonad S.adj) S.ψ := by
  let _ := adjunctionMonad S.adj
  refine MonObj.ext _ _ ?_
  rw [MonObj.ofIso_mul, MonoidalCategory.tensorHom_def, Category.assoc]
  exact monadMul_eq_of_splitting S

/-- The condition on the units follows from the condition on the multiplications: an
adjunction and an isomorphism `ι ∘ ρ ≅ P` that respects the multiplications split `P`. -/
def splittingOfMul {p : a ⟶ a} [MonObj p] (adj : Bicategory.Adjunction l r) (ψ : l ≫ r ≅ p)
    (h : adj.monadMulHom ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ monadMul p) :
    MonadSplitting p l r where
  adj := adj
  ψ := ψ
  unit_ψ := adj.unit_comp_hom_of_monadMulHom_comp_hom ψ h
  mul_ψ := by
    rw [← h, Adjunction.monadMulHom]
    simp only [Category.assoc]

/-- A monad that is split by an adjunction whose counit is an isomorphism has an invertible
multiplication: the monad of a reflective adjunction is idempotent. -/
theorem isIso_monadMul_of_isIso_counit {p : a ⟶ a} [MonObj p] (S : MonadSplitting p l r)
    [IsIso S.adj.counit] : IsIso (monadMul p) := by
  rw [monadMul_eq_of_splitting S, Adjunction.monadMulHom]
  infer_instance

end Splitting

section SetsSplitting

variable {P : Type} [Monoid P] {L R : Type}

/-- In the bicategory of sets a left adjoint is a one-element set: by the first triangle
identity every element is the first component of the unit. -/
theorem eq_fst_unit_of_adjunction (adj : Bicategory.Adjunction (asHom L) (asHom R)) (x : L) :
    x = (fn adj.unit PUnit.unit).1 :=
  (congrArg (fun f : 𝟙 pt ≫ asHom L ⟶ asHom L ≫ 𝟙 pt => (fn f (PUnit.unit, x)).1)
    adj.left_triangle).symm

/-- In the bicategory of sets a right adjoint is a one-element set: by the second triangle
identity every element is the second component of the unit. -/
theorem eq_snd_unit_of_adjunction (adj : Bicategory.Adjunction (asHom L) (asHom R)) (y : R) :
    y = (fn adj.unit PUnit.unit).2 :=
  (congrArg (fun f : asHom R ≫ 𝟙 pt ⟶ 𝟙 pt ≫ asHom R => (fn f (y, PUnit.unit)).2)
    adj.right_triangle).symm

/-- Something that is not split: in the bicategory of sets the monad of a monoid with a
splitting is trivial, since the two sets of the adjunction have one element each and the
monoid is in bijection with their product. -/
theorem subsingleton_of_splitting (S : MonadSplitting (asHom P) (asHom L) (asHom R)) :
    Subsingleton P :=
  ⟨fun x y => by
    have hx : fn S.ψ.hom (fn S.ψ.inv x) = x :=
      congrArg (fun f : asHom P ⟶ asHom P => fn f x) S.ψ.inv_hom_id
    have hy : fn S.ψ.hom (fn S.ψ.inv y) = y :=
      congrArg (fun f : asHom P ⟶ asHom P => fn f y) S.ψ.inv_hom_id
    have hxy : fn S.ψ.inv x = fn S.ψ.inv y :=
      Prod.ext
        ((eq_fst_unit_of_adjunction S.adj _).trans (eq_fst_unit_of_adjunction S.adj _).symm)
        ((eq_snd_unit_of_adjunction S.adj _).trans (eq_snd_unit_of_adjunction S.adj _).symm)
    rw [← hx, ← hy, hxy]⟩

/-- The monad of the monoid `ℤ/2` under multiplication is not split in the bicategory of
sets. -/
theorem isEmpty_splitting_zmod_two :
    IsEmpty (MonadSplitting (asHom (ZMod 2)) (asHom L) (asHom R)) :=
  ⟨fun S => absurd ((subsingleton_of_splitting S).elim (0 : ZMod 2) 1) (by decide)⟩

end SetsSplitting

section PosetSplitting

open ClosureKleisliExample

/-- Instance of the source's kind, in the bicategory of categories: the closure monad
`n ↦ max n 1` of the poset `ℕ` is split by the adjunction between `n ↦ n - 1` and `n ↦ n + 1`. -/
def closureSplitting : MonadSplitting clo lo ro where
  adj :=
    { unit := le2 fun n => show n ≤ n - 1 + 1 by omega
      counit := le2 fun n => show n + 1 - 1 ≤ n by omega
      left_triangle := thin _ _
      right_triangle := thin _ _ }
  ψ := Iso.refl _
  unit_ψ := thin _ _
  mul_ψ := thin _ _

/-- The closure monad is not the identity, nor isomorphic to it: it moves `0` to `1`. -/
theorem isEmpty_clo_iso_id : IsEmpty (clo ≅ 𝟙 nat) :=
  ⟨fun e => absurd (e.hom.toNatTrans.app (ClosureKleisliExample.pt 0)).down.down
    (show ¬ (1 : ℕ) ≤ 0 by decide)⟩

end PosetSplitting

/-! ### Mathlib's bimodule and module objects

The endomorphisms of an object form a monoidal category, in which the monads on the object are
the monoid objects.  It acts on the 1-morphisms out of the object by composition. -/

section OneObject

variable {a : B} (p q : a ⟶ a) [MonObj p] [MonObj q]

/-- A bimodule object of Mathlib as a bimodule over two monads on one object, with the same
1-morphism and actions. -/
def ofBimod : Bimod (Mon.mk p) (Mon.mk q) ⥤ MonadBimod p q where
  obj M :=
    { X := M.X
      actDom := M.actLeft
      one_actDom := (Iso.inv_comp_eq _).2 (M.one_actLeft.trans (Category.comp_id _).symm)
      mul_actDom := M.left_assoc
      actCod := M.actRight
      actCod_one := (Iso.inv_comp_eq _).2 (M.actRight_one.trans (Category.comp_id _).symm)
      actCod_assoc := M.right_assoc
      middle_assoc := M.middle_assoc }
  map f := { hom := f.hom, commDom := f.left_act_hom, commCod := f.right_act_hom }

end OneObject

/-- The endomorphisms of `a` act on the 1-morphisms from `a` to `x` by composition. -/
@[reducible]
def compAction (a x : B) : MonoidalCategory.MonoidalLeftAction (a ⟶ a) (a ⟶ x) where
  actionObj f g := f ≫ g
  actionHomLeft η g := η ▷ g
  actionHomRight f _ _ η := f ◁ η
  actionAssocIso f g h := α_ f g h
  actionUnitIso g := λ_ g
  actionHom_comp f₁ f₂ g₁ g₂ := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]
  actionAssocIso_hom_naturality f g h := by
    change ((f ▷ _ ≫ _ ◁ g) ▷ _ ≫ _ ◁ h) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ f ▷ _ ≫ _ ◁ (g ▷ _ ≫ _ ◁ h)
    bicategory
  actionUnitIso_hom_naturality f := (leftUnitor_naturality f).symm
  whiskerLeft_actionHomLeft f _ _ η g := whisker_assoc f η g
  whiskerRight_actionHomLeft h η g := by
    change (η ▷ h) ▷ g = _
    bicategory
  associator_actionHom f g h k := pentagon f g h k
  leftUnitor_actionHom f g := by
    change (λ_ f).hom ▷ g = (α_ _ _ _).hom ≫ (λ_ _).hom
    bicategory
  rightUnitor_actionHom f g := by
    change (ρ_ f).hom ▷ g = (α_ _ _ _).hom ≫ f ◁ (λ_ _).hom
    bicategory

section ModuleObjects

attribute [local instance] compAction

variable {a x : B} (p : a ⟶ a) [MonObj p]

/-- A module with the monad on the domain side as a module object of Mathlib, with the same
1-morphism and action; maps keep their 2-morphisms. -/
def toMod : MonadRMod p x ⥤ Mod (a ⟶ x) p where
  obj M :=
    { X := M.X
      mod :=
        { smul := M.actDom
          one_smul := (Category.comp_id (λ_ M.X).hom) ▸ (Iso.inv_comp_eq _).1 M.one_actDom
          mul_smul := M.mul_actDom } }
  map f := Mod.Hom.mk' f.hom f.comm

/-- A module object of Mathlib as a module with the monad on the domain side, with the same
1-morphism and action. -/
def ofMod : Mod (a ⟶ x) p ⥤ MonadRMod p x where
  obj M :=
    { X := M.X
      actDom := M.mod.smul
      one_actDom := (Iso.inv_comp_eq _).2 (M.mod.one_smul.trans (Category.comp_id _).symm)
      mul_actDom := M.mod.mul_smul }
  map f := { hom := f.hom, comm := f.isModHom.smul_hom }

/-- Link: modules with the monad on the domain side and their maps are Mathlib's module objects
in the 1-morphisms from `a` to `x`, on which the endomorphisms of `a` act by composition, and
their maps. -/
theorem isEquivalence_toMod : (toMod (x := x) p).IsEquivalence :=
  Equivalence.isEquivalence_functor
    { functor := toMod p
      inverse := ofMod p
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun _ => Mod.hom_ext _ _ (Category.comp_id _) }

end ModuleObjects

end CategoryTheory.Bicategory.MonadBimodSanity
