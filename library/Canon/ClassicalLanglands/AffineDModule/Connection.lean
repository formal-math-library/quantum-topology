import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

/-!
# Integrable connections on affine spaces

The data that turns a module over the functions `k[X_i : i ∈ σ]` of `𝔸^σ` into a left D-module:
commuting operators `∂_i` obeying the Leibniz rule.
-/

noncomputable section

open CategoryTheory

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u} [CommRing k] {σ : Type}

/-- An integrable connection on a module over `k[X_i]`, given by its derivatives along the
coordinate vector fields: additive operators `∂_i` that commute and satisfy the Leibniz rule.
See more: standard textbooks -/
structure Connection (N : ModuleCat.{u} (MvPolynomial σ k)) where
  /-- The covariant derivative along `∂/∂X_i`. -/
  del : σ → N →+ N
  leibniz : ∀ i (p : MvPolynomial σ k) (m : N), del i (p • m) = pderiv i p • m + p • del i m
  comm : ∀ i j m, del i (del j m) = del j (del i m)

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_comm (i j : σ) (p : MvPolynomial σ k) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :=
    MvPolynomial.derivation_ext fun n => by
      classical
      rw [Derivation.commutator_apply]
      simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (pderiv i), apply_ite (pderiv j)]
  have := DFunLike.congr_fun h p
  rwa [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this

end AffineDModule

end
