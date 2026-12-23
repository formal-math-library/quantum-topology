/-
The U(N) partition function of a Seifert homology sphere and the term of the trivial connection.
-/
import Canon.ChernSimons.SeifertEigenvalue.Proofs

/-!
# The partition function of a Seifert homology sphere

The value of `U(N)` on a star of surgery chains with `H = ± 1` is the contribution of the trivial
connection less the residue terms on the walls. The contribution is, up to a constant factor, the
integral of the eigenvalue integrand.

## Main results

* `ChernSimons.unitaryPlumbingValue_seifertStar_eq_trivialContribution_sub`
* `ChernSimons.exists_seifertTrivialContribution_eq_eigenvalueIntegral`
-/

noncomputable section

open Finset Canon FurtherTheory FurtherTheory.SeifertSplitting
open ChernSimons.SurgerySplitting (dualLine)
open scoped Real

namespace ChernSimons

variable {n N K : ℕ}

/-- For `H = ± 1` the line of the contribution of the trivial connection is the dual contour. -/
theorem seifertTrivialContribution_dualLine (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) :
    seifertTrivialContribution N k p q (dualLine (seifertH p q)) =
      seifertTrivialContribution N k p q := by
  have h : (seifertH p q).sign = seifertH p q := by rcases hH with h | h <;> rw [h] <;> rfl
  rw [dualLine, ← h, Int.sign_sign]

/-- **The partition function of a Seifert homology sphere**, the value of `U(N)` on a star of
surgery chains, is the contribution of the trivial connection less the residue terms on the
walls. -/
theorem unitaryPlumbingValue_seifertStar_eq_trivialContribution_sub (hn : n = K + 2) (hN : 1 ≤ N)
    (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ j, 2 ≤ p j)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) (hq : ∀ j, IsCoprime (q j) (p j : ℤ))
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) {a : Fin n → List ℤ}
    (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j))
    (hdet : (seifertStar 0 ha).linkingMatrix.det ≠ 0) (c : Fin (1 + ∑ j, (a j).length) → ℤ)
    (hc : ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
      (seifertStar 0 ha).weight v [ZMOD 2]) {δ C : ℂ}
    (hδ : δ = (weightShift N k (∏ m, p m : ℕ) : ℂ) / 2)
    (hC : C = seifertSurgeryPrefactor N k p q * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ))) :
    (unitaryVacuumEntry N k : ℂ) *
        unitaryPlumbingValue N k (seifertStar 0 ha) (seifertStar_isAcyclic 0 ha) hdet c hc =
      seifertTrivialContribution N k p q - C * ∑ j : Fin N,
        ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) j,
          rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin (N - (j + 1)) → ℂ =>
            seifertResidueTerms
              (fun z : Fin 1 → ℂ =>
                fibreSum k p q δ (Function.update (puncturedPoint j r y) j (z 0)))
              (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r (puncturedPoint j r y)) := by
  have hp0 : ∀ m, p m ≠ 0 := fun m => by have := hp m; omega
  rw [← seifertTrivialContribution_dualLine k p q hH,
    ← sum_seifertSurgerySum_eq_trivialContribution_sub hn hN k p q hp0 hcop hq hH hδ hC,
    unitaryPlumbingValue_seifertStar a hn p q hp hcop hq hH k (by omega) ha hdet c hc, mul_assoc,
    regularWeightSum_eq_sum_seifertSurgerySum k (by omega) p q hp0, ← hδ, ← mul_assoc, ← hC]

/-- **The eigenvalue integral.** Up to a root of unity, which depends on `N` and the sign of `H`
alone, the contribution of the trivial connection is a constant times the integral of the eigenvalue
integrand, over the line of direction `exp (iπ H / 4)`. -/
theorem exists_seifertTrivialContribution_eq_eigenvalueIntegral : ∃ ε : ℕ → ℤ → ℂ,
    (∀ N : ℕ, 1 ≤ N → ∀ s : ℤ, (s = 1 ∨ s = -1) → IsOfFinOrder (ε N s)) ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℕ) (q : Fin n → ℤ), (∀ j, 2 ≤ p j) →
      (Pairwise fun i j => Nat.Coprime (p i) (p j)) → (∀ j, IsCoprime (q j) (p j : ℤ)) →
      (seifertH p q = 1 ∨ seifertH p q = -1) → ∀ N k : ℕ, 1 ≤ N →
      seifertTrivialContribution N k p q =
        ε N (seifertH p q) * (1 / ((N.factorial : ℂ) * (√(∏ m, p m : ℕ) : ℂ) ^ N)) *
          Complex.exp (2 * π * Complex.I / ((k + N : ℕ) : ℂ) *
            (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) *
          rotatedContourIntegral (Complex.exp (π * Complex.I * (seifertH p q : ℂ) / 4))
            fun β : Fin N → ℂ => (1 / (2 * π : ℂ)) ^ N * seifertEigenvalueIntegrand p
              ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ))
              (k + N) 0 β := by
  obtain ⟨ε, hε, h⟩ := seifertTrivialContribution_eq_eigenvalueIntegral_proved
  refine ⟨ε, hε, fun n hn p q hp hcop hq hH N k hN => ?_⟩
  have hs : (seifertH p q).sign = seifertH p q := by rcases hH with h | h <;> rw [h] <;> rfl
  have := (h n hn p q hp hcop hq hH N k hN).2.2.2.2.2.2.2
  rw [hs, ← Complex.exp_neg, ← neg_div] at this
  rw [← seifertTrivialContribution_dualLine k p q hH, dualLine]
  exact this

end ChernSimons

end
