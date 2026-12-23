import Canon.CategoryTheory.Bicategory.Monad.Separable
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Opposite

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonadSeparable.WideningIdempotentMonad

open _root_.CategoryTheory.SemilatticeInf

abbrev JoinBool := MonoidalSingleObj (Boolᵒᵈ)ᵒᵖ

def val {a b : JoinBool} (f : a ⟶ b) : Bool := OrderDual.ofDual (Opposite.unop (f : (Boolᵒᵈ)ᵒᵖ))

theorem val_le {a b : JoinBool} {f g : a ⟶ b} (x : f ⟶ g) : val f ≤ val g :=
  leOfHom (Quiver.Hom.unop (x : (f : (Boolᵒᵈ)ᵒᵖ) ⟶ g))

abbrev trueMonad : (MonoidalSingleObj.star (Boolᵒᵈ)ᵒᵖ : JoinBool) ⟶ MonoidalSingleObj.star _ :=
  Opposite.op (OrderDual.toDual true)

instance trueMonadMonObj : MonObj trueMonad where
  one := (homOfLE (show OrderDual.toDual true ≤ ⊤ from le_top)).op
  mul := (homOfLE (show OrderDual.toDual true ≤ OrderDual.toDual true ⊓ OrderDual.toDual true
    from le_inf le_rfl le_rfl)).op
  one_mul := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  mul_one := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  mul_assoc := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem trueMonad_isIdempotentMonad_not_isReflectivelySplit :
    IsIdempotentMonad trueMonad ∧ ¬ IsReflectivelySplit trueMonad := by
  refine ⟨⟨⟨(homOfLE (show OrderDual.toDual true ⊓ OrderDual.toDual true ≤
    OrderDual.toDual true from inf_le_left)).op, Quiver.Hom.unop_inj (Subsingleton.elim _ _),
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩⟩, ?_⟩
  rintro ⟨b, l, r, S, -⟩
  have h₁ := val_le S.adj.counit
  have h₂ := val_le S.ψ.inv
  change (val r || val l) ≤ false at h₁
  change true ≤ (val l || val r) at h₂
  revert h₁ h₂
  cases val l <;> cases val r <;> decide

theorem isIdempotentMonad_of_isReflectivelySplit {B : Type u} [Bicategory.{w, v} B] {a : B}
    (p : a ⟶ a) [MonObj p] (h : IsReflectivelySplit p) : IsIdempotentMonad p := by
  obtain ⟨b, l, r, S, hS⟩ := h
  have : IsIso S.adj.counit := hS
  have : IsIso (S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p) := by
    rw [← S.mul_ψ]; infer_instance
  have : IsIso (p ◁ S.ψ.hom ≫ monadMul p) := IsIso.of_isIso_comp_left (S.ψ.hom ▷ (l ≫ r)) _
  exact IsIso.of_isIso_comp_left (p ◁ S.ψ.hom) (monadMul p)

end CategoryTheory.Bicategory.MonadSeparable.WideningIdempotentMonad
