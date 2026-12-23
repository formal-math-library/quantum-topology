/-
Radford's formula for the fourth power of the antipode.
-/
import Canon.Hopf.Modulus
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Radford's formula

A finite-dimensional Hopf algebra over a field has distinguished group-like elements, one of the
dual and one of the algebra, and the fourth power of its antipode is the conjugation by the second
of the two hit actions of the first and of its inverse.
-/

universe u v

open Coalgebra WithConv

namespace Hopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Radford's formula for the fourth power of the antipode**. A finite-dimensional Hopf algebra
`H` over a field has a distinguished character `α`, with convolution inverse `α ∘ S`, and
distinguished group-like elements `g` (from right integrals on `H`) and `g'` (from left integrals
on `H`), each of the three being unique. The two hit actions of `α` and `α ∘ S` commute, and
`S⁴ h = g (α ⇀ h ↼ α⁻¹) g⁻¹ = g'⁻¹ (α ⇀ h ↼ α⁻¹) g'` for every `h`.

Catalogue: qt-thm-w-radford-s-formula-for-the-fourth-power-of-the-an

First proved or stated (we believe): Larson (1971), Characters of Hopf algebras (unimodular case); Radford (1976), The order of the antipode of a finite dimensional Hopf algebra is finite (general case).
See more: egno-tensor-categories p.232 -/
theorem exists_radford_antipode_iterate_four :
    ∃ (α : H →ₐ[k] k) (g g' : Hˣ),
      IsDistinguishedCharacter k α ∧
      (∀ α' : H →ₐ[k] k, IsDistinguishedCharacter k α' → α' = α) ∧
      IsRightDistinguishedGroupLike k (g : H) ∧
      (∀ a : H, IsRightDistinguishedGroupLike k a → a = g) ∧
      IsLeftDistinguishedGroupLike k (g' : H) ∧
      (∀ a : H, IsLeftDistinguishedGroupLike k a → a = g') ∧
      toConv α.toLinearMap * toConv (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) = 1 ∧
      toConv (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv α.toLinearMap = 1 ∧
      ∀ h : H,
        hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) (hitLeft k α.toLinearMap h) =
            hitLeft k α.toLinearMap
              (hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) h) ∧
          (HopfAlgebra.antipode k)^[4] h =
            g * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k α.toLinearMap h) * (↑g⁻¹ : H) ∧
          (HopfAlgebra.antipode k)^[4] h =
            (↑g'⁻¹ : H) * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k α.toLinearMap h) * g' := sorry

end Hopf
