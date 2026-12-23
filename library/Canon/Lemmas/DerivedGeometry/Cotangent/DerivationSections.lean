import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Derivations are sections of trivial square-zero extensions

For an `A`-algebra `B` and a `B`-module `N`, the `A`-derivations of `B` in `N` are the maps of
`A`-algebras `B → B ⊕ N` that split the projection.

## Main definitions

* `Derivation.sectionsEquiv`: the bijection.
-/

open TrivSqZeroExt (inl inr fst snd fstHom)

namespace Derivation

variable {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup N] [Module A N]
  [Module B N] [IsScalarTower A B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N]

/-- The section `b ↦ (b, D b)` of a derivation `D`. -/
def toSection (D : Derivation A B N) : B →ₐ[A] TrivSqZeroExt B N where
  toFun b := inl b + inr (D b)
  map_one' := by simp
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [op_smul_eq_smul])
  map_zero' := by simp
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' a := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
    (by simp [TrivSqZeroExt.algebraMap_eq_inl'])

/-- Derivations are the sections of the projection of the trivial square-zero extension. -/
def sectionsEquiv :
    Derivation A B N ≃
      {h : B →ₐ[A] TrivSqZeroExt B N // (fstHom A B N).comp h = AlgHom.id A B} where
  toFun D := ⟨toSection D, AlgHom.ext fun b => by simp [toSection]⟩
  invFun h :=
    { toFun := fun b => (h.1 b).snd
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        have e : ∀ b : B, (h.1 b).fst = b := DFunLike.congr_fun h.2
        simp [TrivSqZeroExt.snd_mul, e, op_smul_eq_smul] }
  left_inv D := Derivation.ext fun b => by simp [toSection]
  right_inv h := Subtype.ext (AlgHom.ext fun b => TrivSqZeroExt.ext
    (by simp only [toSection]; exact (by simpa using (DFunLike.congr_fun h.2 b).symm))
    (by simp [toSection]))

end Derivation
