/-
Gaussian functionals on a polynomial ring.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# Gaussian functionals on a polynomial ring

Let `Q` be a symmetric matrix, indexed by the variables of a polynomial ring. There is a linear
functional `s` with `s 1 = 1` and `s (x_n f) = s (∑ Q n m ∂f/∂x_m)` for every variable `x_n`: the
moments of the centred Gaussian distribution with covariance `Q`. Translated by `L` it has the law
`s (x_n f) = s (∑ Q n m ∂f/∂x_m) + L n s f`. The number of variables need not be finite.

## Main definitions

* `ComplementaryLemmas.Gaussian.constDer`: a derivation with constant coefficients.
* `ComplementaryLemmas.Gaussian.moment`: the centred functional.
* `ComplementaryLemmas.Gaussian.momentAt`: the functional with mean `L`.

## Main results

* `ComplementaryLemmas.Gaussian.momentAt_X_mul`: its law.
* `ComplementaryLemmas.Gaussian.hasDerivAt_momentAt`: its derivative in the direction of the mean.
-/

open MvPolynomial
open scoped IsMulCommutative

noncomputable section

namespace ComplementaryLemmas.Gaussian

variable {σ R : Type*} [CommRing R]

/-- The derivation `∑ e m ∂/∂x_m` with constant coefficients. -/
def constDer (e : σ → R) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R fun m => C (e m)

/-- The values at the variables. -/
@[simp]
theorem constDer_X (e : σ → R) (m : σ) : constDer e (X m) = C (e m) :=
  mkDerivation_X R _ m

/-- The derivation is linear in its coefficients. -/
theorem constDer_smul (c : R) (e : σ → R) (f : MvPolynomial σ R) :
    constDer (c • e) f = c • constDer e f := by
  have h : constDer (c • e) = c • constDer e := MvPolynomial.derivation_ext fun m => by
    rw [Derivation.smul_apply, constDer_X, constDer_X, Pi.smul_apply, smul_eq_mul, C_mul,
      smul_eq_C_mul]
  rw [h, Derivation.smul_apply]

/-- Two derivations with constant coefficients commute. -/
theorem constDer_comm (e e' : σ → R) (f : MvPolynomial σ R) :
    constDer e (constDer e' f) = constDer e' (constDer e f) := by
  have h : ⁅constDer e, constDer e'⁆ = 0 :=
    MvPolynomial.derivation_ext fun m => by simp [Derivation.commutator_apply]
  have h1 := congrArg (fun D => D f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using h1

/-- The operator `f ↦ x_n f + ∑ Q n m ∂f/∂x_m`. -/
def shift (Q : σ → σ → R) (n : σ) : Module.End R (MvPolynomial σ R) :=
  LinearMap.mulLeft R (X n) + (constDer (Q n)).toLinearMap

/-- The values of this operator. -/
theorem shift_apply (Q : σ → σ → R) (n : σ) (f : MvPolynomial σ R) :
    shift Q n f = X n * f + constDer (Q n) f := rfl

/-- These operators commute if `Q` is symmetric. -/
theorem shift_comm {Q : σ → σ → R} (hQ : ∀ m n, Q m n = Q n m) (m n : σ) :
    shift Q m * shift Q n = shift Q n * shift Q m := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, shift_apply, map_add, Derivation.leibniz, constDer_X,
    smul_eq_mul, constDer_comm (Q n) (Q m) f, hQ n m]
  ring

/-- The algebra that these operators generate is commutative. -/
theorem isMulCommutative_adjoin {Q : σ → σ → R} (hQ : ∀ m n, Q m n = Q n m) :
    IsMulCommutative (Algebra.adjoin R (Set.range (shift Q))) :=
  Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact shift_comm hQ m n)

/-- The operator that takes a polynomial in the variables to the same polynomial in the operators
`shift Q n`, applied to `1`. -/
def wick {Q : σ → σ → R} (hQ : ∀ m n, Q m n = Q n m) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  have := isMulCommutative_adjoin hQ
  LinearMap.applyₗ (1 : MvPolynomial σ R) ∘ₗ
    (Algebra.adjoin R (Set.range (shift Q))).val.toLinearMap ∘ₗ
    (aeval fun n => (⟨shift Q n, Algebra.subset_adjoin ⟨n, rfl⟩⟩ :
      Algebra.adjoin R (Set.range (shift Q)))).toLinearMap

variable {Q : σ → σ → R} (hQ : ∀ m n, Q m n = Q n m)

/-- The operator fixes `1`. -/
theorem wick_one : wick hQ 1 = 1 := by
  simp [wick]

/-- The operator takes the multiplication by a variable to `shift`. -/
theorem wick_X_mul (n : σ) (f : MvPolynomial σ R) :
    wick hQ (X n * f) = X n * wick hQ f + constDer (Q n) (wick hQ f) := by
  have := isMulCommutative_adjoin hQ
  have h : wick hQ (X n * f) = shift Q n (wick hQ f) := by
    simp [wick]
  rw [h, shift_apply]

/-- The operator fixes the constants. -/
theorem wick_C (c : R) : wick hQ (C c) = C c := by
  rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, wick_one]

/-- Derivations with constant coefficients commute with this operator. -/
theorem wick_constDer (e : σ → R) (f : MvPolynomial σ R) :
    wick hQ (constDer e f) = constDer e (wick hQ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [wick_C, derivation_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f n hf =>
    rw [mul_comm f, wick_X_mul, Derivation.leibniz, constDer_X, smul_eq_mul, smul_eq_mul, map_add,
      wick_X_mul, hf, map_add, Derivation.leibniz, constDer_X, smul_eq_mul, smul_eq_mul,
      constDer_comm (Q n) e, mul_comm f (C _), mul_comm (wick hQ f) (C _), ← smul_eq_C_mul,
      map_smul, ← smul_eq_C_mul]
    abel

/-- The moments of the centred Gaussian distribution with covariance `Q`. -/
def moment : MvPolynomial σ R →ₗ[R] R :=
  (aeval fun _ : σ => (0 : R)).toLinearMap ∘ₗ wick hQ

/-- The functional is normalised. -/
theorem moment_one : moment hQ 1 = 1 := by
  simp [moment, wick_one]

/-- **The law of the moments**: integration by parts. -/
theorem moment_X_mul (n : σ) (f : MvPolynomial σ R) :
    moment hQ (X n * f) = moment hQ (constDer (Q n) f) := by
  simp [moment, wick_X_mul, wick_constDer]

/-- The translation `x_n ↦ x_n + L n`. -/
def translate (L : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun n => X n + C (L n)

/-- The values at the variables. -/
@[simp]
theorem translate_X (L : σ → R) (n : σ) : translate L (X n) = X n + C (L n) :=
  aeval_X _ n

/-- The translation fixes the constants. -/
@[simp]
theorem translate_C (L : σ → R) (c : R) : translate L (C c) = C c :=
  aeval_C _ c

/-- Translations commute with derivations with constant coefficients. -/
theorem translate_constDer (L e : σ → R) (f : MvPolynomial σ R) :
    translate L (constDer e f) = constDer e (translate L f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n hf => simp [Derivation.leibniz, hf]

/-- The moments of the Gaussian distribution with covariance `Q` and mean `L`. -/
def momentAt (L : σ → R) : MvPolynomial σ R →ₗ[R] R :=
  moment hQ ∘ₗ (translate L).toLinearMap

/-- The functional with mean `L` is the centred one after a translation. -/
theorem momentAt_apply (L : σ → R) (f : MvPolynomial σ R) :
    momentAt hQ L f = moment hQ (translate L f) := rfl

/-- It is normalised. -/
theorem momentAt_one (L : σ → R) : momentAt hQ L 1 = 1 := by
  simp [momentAt_apply, moment_one]

/-- **The law of the moments**: integration by parts. -/
theorem momentAt_X_mul (L : σ → R) (n : σ) (f : MvPolynomial σ R) :
    momentAt hQ L (X n * f) = momentAt hQ L (constDer (Q n) f) + L n * momentAt hQ L f := by
  rw [momentAt_apply, momentAt_apply, momentAt_apply, map_mul, translate_X, add_mul, map_add,
    moment_X_mul, translate_constDer, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- **The derivative of the moments** in the direction of the mean. -/
theorem hasDerivAt_momentAt {Q : σ → σ → ℂ} (hQ : ∀ m n, Q m n = Q n m) (L : σ → ℂ)
    (f : MvPolynomial σ ℂ) (p : ℂ) :
    HasDerivAt (fun p => momentAt hQ (p • L) f) (momentAt hQ (p • L) (constDer L f)) p := by
  suffices h : ∀ u, HasDerivAt (fun p => moment hQ (u * translate (p • L) f))
      (moment hQ (u * translate (p • L) (constDer L f))) p by
    simpa only [one_mul, momentAt_apply] using h 1
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro u
    simpa using hasDerivAt_const p (moment hQ (u * C c))
  | add f g hf hg =>
    intro u
    simpa only [map_add, mul_add] using (hf u).fun_add (hg u)
  | mul_X f n hf =>
    intro u
    have h1 : HasDerivAt (fun p : ℂ => p * L n) (L n) p := by
      simpa using (hasDerivAt_id p).mul_const (L n)
    have e : ∀ (p : ℂ) (v : MvPolynomial σ ℂ), moment hQ (u * (v * (X n + C (p * L n)))) =
        moment hQ (u * X n * v) + p * L n * moment hQ (u * v) := fun p v => by
      rw [show u * (v * (X n + C (p * L n))) = u * X n * v + C (p * L n) * (u * v) by ring,
        map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    have h2 := (hf (u * X n)).fun_add (h1.fun_mul (hf u))
    have e2 : moment hQ (u * translate (p • L) (constDer L (f * X n))) =
        moment hQ (u * X n * translate (p • L) (constDer L f)) +
          (L n * moment hQ (u * translate (p • L) f) +
            p * L n * moment hQ (u * translate (p • L) (constDer L f))) := by
      have e3 : u * translate (p • L) (constDer L (f * X n)) =
          u * (translate (p • L) (constDer L f) * (X n + C (p * L n))) +
            C (L n) * (u * translate (p • L) f) := by
        simp only [Derivation.leibniz, constDer_X, smul_eq_mul, map_add, map_mul, translate_X,
          translate_C, Pi.smul_apply]
        ring
      rw [e3, map_add, e, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      ring
    rw [e2]
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [← e, map_mul (translate (p • L)) f, translate_X, Pi.smul_apply, smul_eq_mul]

end ComplementaryLemmas.Gaussian

end
