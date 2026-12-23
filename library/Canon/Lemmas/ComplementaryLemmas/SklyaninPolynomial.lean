/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SklyaninBracket
import Canon.Skein.Stated.PoissonLie

/-!
# The Sklyanin bracket of the matrix entries as a biderivation

The biderivation `MvPolynomial.bivectorBracket` with the values `{U₁, U₂} = U₁ U₂ r - r U₁ U₂` on
the entries of a generic matrix is alternating and satisfies the Jacobi identity, when `r` solves
the classical Yang–Baxter equation and its symmetric part is a combination of the identity and the
flip.

## Main results

* `ComplementaryLemmas.Sklyanin.bivectorBracket_isPoisson`: the two properties.
-/

open MvPolynomial
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.Sklyanin

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The Poisson bracket with given values on the variables is the biderivation of these values. -/
theorem bracket_eq_bivectorBracket {σ : Type*} [Fintype σ]
    (P : PoissonAlgebra R (MvPolynomial σ R)) {π : σ → σ → MvPolynomial σ R}
    (h : ∀ v w, P.bracket (X v) (X w) = π v w) : P.bracket = bivectorBracket π := by
  classical
  have hC : ∀ f a, P.bracket f (C a) = 0 := fun f a => by
    have h₁ := P.leibniz f 1 1
    simp only [mul_one, one_mul] at h₁
    rw [show (C a : MvPolynomial σ R) = a • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      add_eq_left.1 h₁.symm, smul_zero]
  have hswap : ∀ f g, P.bracket f g = -P.bracket g f := fun f g => by
    have h₁ := P.bracket_self (f + g)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h₁
    exact eq_neg_of_add_eq_zero_right h₁
  have hX : ∀ v g, P.bracket (X v) g = bivectorBracket π (X v) g := fun v g => by
    induction g using MvPolynomial.induction_on with
    | C a => rw [hC, bivectorBracket_C_right]
    | add g g' hg hg' => rw [map_add, map_add, hg, hg']
    | mul_X g w hg =>
      rw [P.leibniz, bivectorBracket_mul_right, hg, h, bivectorBracket_X_X]
      ring
  refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
  induction f using MvPolynomial.induction_on with
  | C a => rw [hswap, hC, neg_zero, bivectorBracket_C_left]
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | mul_X f v hf =>
    rw [hswap, P.leibniz, bivectorBracket_mul_left, ← hf, ← hX, hswap g f, hswap g (X v)]
    ring

/-- A symmetric part `a + b P`, with `P` the flip, commutes with `U₁ U₂`. -/
theorem invariant_of_add_flip {r : Matrix (n × n) (n × n) R} {a b : R}
    (h : r + r.submatrix Prod.swap Prod.swap =
      a • 1 + b • .of fun x y => if y = x.swap then 1 else 0) :
    const (r + flip r) * double = double * const (r + flip r) := by
  have hP : const (.of fun x y => if y = x.swap then (1 : R) else 0) * double =
      double * const (.of fun x y : n × n => if y = x.swap then (1 : R) else 0) := by
    ext1 ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (b, a),
      Finset.sum_eq_single (d, c)]
    · simp only [const, RingHom.mapMatrix_apply, Matrix.map_apply, double, Matrix.of_apply,
        Prod.swap_prod_mk, if_true]
      ring
    · intro x _ hx
      have : ¬(c, d) = x.swap := fun h => hx (by rw [← Prod.swap_swap x, ← h]; rfl)
      simp [const, this]
    · simp
    · intro x _ hx
      simp [const, hx]
    · simp
  have hc : ∀ (c : R) (M : Matrix (n × n) (n × n) R),
      const (c • M) = (C c : MvPolynomial (n × n) R) • const M := fun c M => by
    ext1 x y
    simp only [const, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul]
  have h₁ : const (r + flip r) = (C a : MvPolynomial (n × n) R) • (1 : Matrix (n × n) (n × n) _) +
      (C b : MvPolynomial (n × n) R) •
        const (.of fun x y => if y = x.swap then (1 : R) else 0) := by
    rw [← hc, ← map_one ((C : R →+* MvPolynomial (n × n) R).mapMatrix), ← hc, ← map_add]
    exact congrArg const h
  rw [h₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hP,
    one_mul, mul_one]

/-- **The Sklyanin bracket of the matrix entries.** -/
theorem bivectorBracket_isPoisson [Invertible (2 : R)] {r : Matrix (n × n) (n × n) R} {a b : R}
    (h : r + r.submatrix Prod.swap Prod.swap =
      a • 1 + b • .of fun x y => if y = x.swap then 1 else 0)
    (hr : yangBaxter r = 0) :
    let U : Matrix n n (MvPolynomial (n × n) R) := .of fun a b => X (a, b)
    let P : Matrix (n × n) (n × n) (MvPolynomial (n × n) R) :=
      (U ⊗ₖ 1) * (1 ⊗ₖ U) * r.map C - r.map C * (U ⊗ₖ 1) * (1 ⊗ₖ U)
    let B := bivectorBracket fun v w => P (v.1, w.1) (v.2, w.2)
    (∀ f, B f f = 0) ∧ ∀ f g k, B f (B g k) = B (B f g) k + B g (B f k) := by
  intro U P B
  have hs : const (-r + flip (-r)) * double = double * const (-r + flip (-r)) := by
    have h₁ := invariant_of_add_flip h
    rw [show -r + flip (-r) = -(r + flip r) from (neg_add r (flip r)).symm, const, map_neg,
      neg_mul, mul_neg]
    exact congrArg Neg.neg h₁
  have hr' : yangBaxter (-r) = 0 := (yangBaxter_neg r).trans hr
  obtain ⟨Q, hQ⟩ := exists_poissonAlgebra (isUnit_of_invertible (2 : R)) hs hr' hr'
  have hU : (U ⊗ₖ 1) * (1 ⊗ₖ U) = double := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, double_eq]
  have hP : P = const (-r) * double - double * const (-r) := by
    simp only [P, mul_assoc, hU, const, map_neg, neg_mul, mul_neg, RingHom.mapMatrix_apply]
    abel
  have hB : Q.bracket = B := bracket_eq_bivectorBracket Q fun v w => by rw [hQ, table, hP]
  rw [← hB]
  exact ⟨Q.bracket_self, Q.jacobi⟩

end ComplementaryLemmas.Sklyanin
