/-
The hit actions of linear forms on a bialgebra and the distinguished group-like elements that
integrals determine.
-/
import Canon.Hopf.Integral
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Hit actions and distinguished group-like elements

Let `A` be a bialgebra over `R` with coproduct `Δ h = ∑ h₁ ⊗ h₂`.

* `Hopf.hitLeft R p` is `h ↦ p ⇀ h = ∑ h₁ p(h₂)` and `Hopf.hitRight R p` is
  `h ↦ h ↼ p = ∑ p(h₁) h₂`, for a linear form `p`.
* `Hopf.IsDistinguishedCharacter R α`: the algebra map `α : A → R` describes the right
  multiplication on the left integrals in `A`, `Λ h = α h • Λ`.
* `Hopf.IsRightDistinguishedGroupLike R g`, `Hopf.IsLeftDistinguishedGroupLike R g`: the
  group-like element `g` describes the slices of the right, respectively the left, integrals on
  `A`, `∑ h₁ φ(h₂) = φ h • g`, respectively `∑ φ(h₁) h₂ = φ h • g`.

These are Radford's distinguished group-like elements of the dual and of `A`. The element read
off the Drinfeld double is `Hopf.IsDistinguishedGroupLikePair`.
-/

open Coalgebra

namespace Hopf

section Coalgebra

variable (R : Type*) {A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

/-- The *left hit action* of a linear form `p` on a coalgebra: `p ⇀ h = ∑ h₁ p(h₂)`.

See more: standard textbooks -/
noncomputable def hitLeft (p : A →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ p.lTensor A ∘ₗ comul

/-- The *right hit action* of a linear form `p` on a coalgebra: `h ↼ p = ∑ p(h₁) h₂`.

See more: standard textbooks -/
noncomputable def hitRight (p : A →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ p.rTensor A ∘ₗ comul

end Coalgebra

section Bialgebra

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Bialgebra k A]

/-- The *distinguished character* of a bialgebra `A` over a field, which for a finite-dimensional
Hopf algebra is the distinguished group-like element of the dual: an algebra map `α : A → k` with
`Λ * h = α h • Λ` for all `h`, for some non-zero left integral `Λ` in `A`.

See more: egno-tensor-categories p.145
Convention: the character `α` itself, read off a left integral in `A`; its inverse is `α ∘ S`. In a finite-dimensional Hopf algebra the non-zero left integrals are proportional, so the choice of `Λ` does not matter. -/
def IsDistinguishedCharacter (α : A →ₐ[k] k) : Prop :=
  ∃ Λ : A, Λ ≠ 0 ∧ IsLeftIntegral k Λ ∧ ∀ h : A, Λ * h = α h • Λ

/-- The *distinguished group-like element* of `A` in Radford's convention, read off a right
integral on `A`: a group-like element `g` such that some non-zero right integral `φ` on `A` has
`φ ⇀ h = ∑ h₁ φ(h₂) = φ h • g` for all `h`.

See more: standard textbooks
Convention: Radford's element, from a right integral on `A`; the element from left integrals is `Hopf.IsLeftDistinguishedGroupLike`, and the one read off the Drinfeld double is `Hopf.IsDistinguishedGroupLikePair`. -/
def IsRightDistinguishedGroupLike (g : A) : Prop :=
  IsGroupLikeElem k g ∧
    ∃ φ : A →ₗ[k] k, φ ≠ 0 ∧ IsRightIntegralOn k φ ∧ ∀ h : A, hitLeft k φ h = φ h • g

/-- The distinguished group-like element of `A` read off a left integral on `A`: a group-like
element `g` such that some non-zero left integral `φ` on `A` has
`h ↼ φ = ∑ φ(h₁) h₂ = φ h • g` for all `h`.

See more: standard textbooks
Convention: from a left integral on `A`; for a finite-dimensional Hopf algebra it is the inverse of the element from right integrals. -/
def IsLeftDistinguishedGroupLike (g : A) : Prop :=
  IsGroupLikeElem k g ∧
    ∃ φ : A →ₗ[k] k, φ ≠ 0 ∧ IsLeftIntegralOn k φ ∧ ∀ h : A, hitRight k φ h = φ h • g

end Bialgebra

end Hopf
