/-
Signed sums over lists of terms.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Signed sums

The values of maps on cells will be signed sums `Σ (-1)^n g(y)` over finite lists of terms
`(n, y)`; these are their elementary rules.

* `ChainFactorization.signedSum`: the sum.
* `ChainFactorization.signedSum_flatMap`: substitution of terms into terms.
-/

namespace ChainFactorization

variable {K : Type*} [CommRing K] {X Y : Type*} {M : Type*} [AddCommGroup M] [Module K M]

section SignedSum

variable (K)

/-- The sum `Σ (-1)^n g(y)` over a list of terms `(n, y)`. -/
def signedSum (g : Y → M) (ts : List (ℤ × Y)) : M :=
  (ts.map fun t => ((t.1.negOnePow : ℤ) : K) • g t.2).sum

variable {K}

@[simp]
theorem signedSum_nil (g : Y → M) : signedSum K g [] = 0 := by simp [signedSum]

@[simp]
theorem signedSum_cons (g : Y → M) (t : ℤ × Y) (ts : List (ℤ × Y)) :
    signedSum K g (t :: ts) = ((t.1.negOnePow : ℤ) : K) • g t.2 + signedSum K g ts := by
  simp [signedSum]

@[simp]
theorem signedSum_append (g : Y → M) (ts us : List (ℤ × Y)) :
    signedSum K g (ts ++ us) = signedSum K g ts + signedSum K g us := by
  simp [signedSum]

/-- The order of the terms does not matter. -/
theorem signedSum_perm (g : Y → M) {ts us : List (ℤ × Y)} (h : ts.Perm us) :
    signedSum K g ts = signedSum K g us :=
  (h.map _).sum_eq

/-- Adding `n` to every exponent multiplies by `(-1)^n`. -/
theorem signedSum_map_add {Z : Type*} (g : Y → M) (n : ℤ) (φ : Z → Y) (ts : List (ℤ × Z)) :
    signedSum K g (ts.map fun t => (n + t.1, φ t.2)) =
      ((n.negOnePow : ℤ) : K) • signedSum K (g ∘ φ) ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih, Int.negOnePow_add, mul_smul]

/-- Substituting terms into terms composes the sums. -/
theorem signedSum_flatMap {Z : Type*} (g : Y → M) (us : Z → List (ℤ × Y)) (ts : List (ℤ × Z)) :
    signedSum K g (ts.flatMap fun t => (us t.2).map fun u => (t.1 + u.1, u.2)) =
      signedSum K (fun z => signedSum K g (us z)) ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, signedSum_append, ih, signedSum_cons]
    exact congrArg (· + _) (signedSum_map_add g t.1 id (us t.2))

/-- A linear map acts term by term. -/
theorem map_signedSum {M' : Type*} [AddCommGroup M'] [Module K M'] (φ : M →ₗ[K] M') (g : Y → M)
    (ts : List (ℤ × Y)) : φ (signedSum K g ts) = signedSum K (φ ∘ g) ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

end SignedSum

end ChainFactorization
