/-
Separable monads are the condensation monads with a unit.
-/
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.CategoryTheory.Idempotents.Condensation
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Separable monads and condensation monads

A monad in a bicategory is separable exactly when its multiplication is that of a condensation
monad; so the separable monads are the condensation monads whose multiplication has a unit.  Not
all have one: among the endomorphisms of the object of the one-object bicategory of sets, the
first projection of pairs of truth values is the multiplication of a condensation monad, and of
no monad.

## Main results

* `Checks.SeparableCondensation.isSeparableMonad_iff`
* `Checks.SeparableCondensation.exists_condensationMonad_forall_ne`
-/

universe w v u

open CategoryTheory Bicategory

namespace Checks.SeparableCondensation

/-- A monad is separable exactly when its multiplication is that of a condensation monad. -/
theorem isSeparableMonad_iff {B : Type u} [Bicategory.{w, v} B] {a : B} (p : a ⟶ a) [MonObj p] :
    IsSeparableMonad p ↔ ∃ P : CondensationMonad p, P.mul = MonObj.mul (X := p) := by
  refine ⟨fun ⟨s, h₁, h₂, h₃⟩ => ⟨⟨MonObj.mul (X := p), s, ?_, h₂.symm, h₁.symm, h₃⟩, rfl⟩,
    fun ⟨P, hP⟩ => ⟨P.comul, ?_, ?_, ?_⟩⟩
  · exact (Iso.inv_comp_eq _).2 (MonObj.mul_assoc p)
  · rw [← hP]; exact P.frobenius_left.symm
  · rw [← hP]; exact P.frobenius_right.symm
  · rw [← hP]; exact P.comul_mul

/-- The set of truth values, as an endomorphism of the object of the bicategory of sets. -/
abbrev truth : MonoidalSingleObj.star Type ⟶ MonoidalSingleObj.star Type := Bool

/-- Some condensation monad has a multiplication without a unit: it is not that of a monad. -/
theorem exists_condensationMonad_forall_ne :
    ∃ P : CondensationMonad truth, ∀ _ : MonObj truth, P.mul ≠ MonObj.mul (X := truth) := by
  refine ⟨⟨↾fun x : Bool × Bool => x.1, ↾fun b : Bool => (b, true), rfl, rfl, rfl, rfl⟩,
    fun h e => ?_⟩
  let m : (Bool × Bool : Type) ⟶ Bool := h.mul
  let u : (PUnit : Type) ⟶ Bool := h.one
  have h₁ : ∀ b : Bool, m (u PUnit.unit, b) = b := fun b =>
    congrArg (fun φ : (PUnit × Bool : Type) ⟶ Bool => φ (PUnit.unit, b)) h.one_mul
  have hm : m = ↾fun x : Bool × Bool => x.1 := e.symm
  rw [hm] at h₁
  exact absurd ((h₁ true).symm.trans (h₁ false)) (by decide)

end Checks.SeparableCondensation
