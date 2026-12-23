/-
The image of a Macdonald polynomial of a torus word acting on Macdonald polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.Stable.PairingRecursion
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Canon.Lemmas.DAHA.TypeA.TorusWord

/-!
# Expansions along torus words

For a word `g` with first column `(m, k)` the operator of `ĝ(P_λ(X))` carries `P_ν` to a
combination of Macdonald polynomials whose coefficients, up to a power of `v^n`, do not depend on
the rank.  One further `τ₋` multiplies them by ratios of the twist scalars.

## Main definitions

* `DAHA.TypeA.MacdonaldData`: stable Macdonald polynomials with their values and eigenvalues.
* `DAHA.TypeA.MacdonaldData.IsTorusExpansion`: the coefficients of a torus word.
* `DAHA.TypeA.MacdonaldData.torusPairing`: the pairing of these coefficients as a polynomial in
  `a = t^N`.

## Main results

* `DAHA.TypeA.MacdonaldData.evaluation_eq_torusPairing`: it is the evaluation.
* `DAHA.TypeA.MacdonaldData.IsTorusExpansion.twist`: the step `(m, k) → (m, m + k)`.
* `DAHA.TypeA.MacdonaldData.dvd_torusPairing_twist`: the step keeps a common factor.
-/

noncomputable section

open Polynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The part of the twist scalar without the rank. -/
def twistRatio (c v : Kˣ) (μ : YoungDiagram) : Kˣ :=
  ∏ b ∈ μ.cells, c ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ))

/-- The twist scalar is its part without the rank times `v^(-n |μ|)`. -/
theorem twistScalar_eq (c v : Kˣ) (n : ℕ) (μ : YoungDiagram) :
    twistScalar c v n μ = twistRatio c v μ * v ^ (-((n : ℤ) * μ.card)) := by
  simp only [twistScalar, twistRatio, sub_eq_add_neg, zpow_add, ← mul_assoc,
    Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  show -(n : ℤ) * (μ.card : ℤ) = _
  ring

/-- The first column is not longer than the partition. -/
theorem colLen_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The empty partition has no rows. -/
theorem rowLen_bot : (⊥ : YoungDiagram).rowLen = fun _ => 0 := by
  funext j
  simp [YoungDiagram.rowLen_eq_card, YoungDiagram.row]

/-- The value at `t^(-ρ)` is the spectral value of the empty partition. -/
theorem spectralEval_bot (q v : Kˣ) (n : ℕ) :
    spectralEval (n := n) q v (⊥ : YoungDiagram).rowLen = evalRho v := by
  rw [rowLen_bot]
  exact spectralEval_zero q v

/-- Stable Macdonald polynomials with `q = c²`, with their values at `q^(-μ_j) t^j` as
polynomials in `a = t^N`, their eigenvalues, their twists and their spanning property. -/
structure MacdonaldData (c v : Kˣ) where
  /-- The family of `P_μ`. -/
  poly : YoungDiagram → Family K
  /-- The value of `P_ν` at `q^(-μ_j) t^j`. -/
  value : YoungDiagram → YoungDiagram → K[X]
  /-- The members are the Macdonald polynomials. -/
  isMacdonald : ∀ μ n, μ.colLen 0 ≤ n + 1 →
    IsMacdonaldPolynomial (n := n) (c ^ 2) v μ (poly μ n)
  /-- They are stable. -/
  stable : ∀ μ, IsStable ⊤ v (μ.colLen 0) 0 (poly μ)
  /-- They are homogeneous. -/
  degree : ∀ μ n, μ.colLen 0 ≤ n + 1 → poly μ n ∈ degreePart K n μ.card
  /-- The values are polynomials in `a`. -/
  value_eq : ∀ μ ν n, μ.colLen 0 ≤ n + 1 → ν.colLen 0 ≤ n + 1 →
    rowEval (c ^ 2) v μ.rowLen (poly ν n) = (value μ ν).eval (((v : K) ^ 2) ^ (n + 1))
  /-- The symmetric functions of the `Y` act by their spectral values. -/
  eigen : ∀ μ n, μ.colLen 0 ≤ n + 1 → ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
    scaledRep n (c ^ 2) 1 v (yLaurent b) (poly μ n) =
      spectralEval (c ^ 2) v μ.rowLen b • poly μ n
  /-- `τ₋` acts by the twist scalars. -/
  twist : ∀ μ n, μ.colLen 0 ≤ n + 1 →
    minusTwist (q := c ^ 2) (e := 1) (v := v) c (poly μ n) =
      (twistScalar c v n μ : K) • poly μ n
  /-- Symmetric stable homogeneous families are combinations with coefficients free of the
  rank. -/
  expand : ∀ (F : Family K) (ℓ d : ℕ), IsStable ⊤ v ℓ 0 F →
    (∀ n, ℓ ≤ n + 1 → F n ∈ degreePart K n d) →
    ∃ θ : YoungDiagram →₀ K, (∀ κ ∈ θ.support, κ.card = d) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → F n = θ.sum fun κ x => x • poly κ n

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v)

/-- The coefficients of `v^(n k |λ|) ĝ(P_λ(X)) P_ν` in the Macdonald polynomials, for all words
`g` with first column `(m, k)` and all large ranks. -/
def IsTorusExpansion (lam : YoungDiagram) (m k : ℕ) (ν : YoungDiagram)
    (θ : YoungDiagram →₀ K) : Prop :=
  (∀ κ ∈ θ.support, κ.card = m * lam.card + ν.card) ∧
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
        ((v ^ (n * (k * lam.card)) : Kˣ) : K) •
            scaledRep n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (D.poly lam n)))
              (D.poly ν n) =
          θ.sum fun κ x => x • D.poly κ n

/-- The pairing of coefficients with `P_μ`. -/
def torusPairing (θ : YoungDiagram →₀ K) (μ : YoungDiagram) : K[X] :=
  θ.sum fun κ x => Polynomial.C x * (D.value κ μ * D.value ⊥ κ)

/-- The value at `t^(-ρ)`. -/
theorem evalRho_poly {μ : YoungDiagram} {n : ℕ} (h : μ.colLen 0 ≤ n + 1) :
    evalRho v (D.poly μ n) = ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) *
      (D.value ⊥ μ).eval (((v : K) ^ 2) ^ (n + 1)) := by
  rw [← spectralEval_bot (c ^ 2) v n, spectralEval_eq_mul_rowEval _ _ _ (D.degree μ n h),
    D.value_eq _ _ n (by simp [YoungDiagram.colLen_eq_card, YoungDiagram.col]) h]

/-- The pairing is the evaluation. -/
theorem evaluation_eq_torusPairing {lam ν : YoungDiagram} {m k : ℕ} {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ν θ) (μ : YoungDiagram) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
        scaledEvaluation n (c ^ 2) 1 v (yLaurent (D.poly μ n) *
            tauWord n c v g (scaledOfLaurent (D.poly lam n)) * scaledOfLaurent (D.poly ν n)) =
          ((v ^ (-((n : ℤ) * ((m + k) * lam.card + μ.card + ν.card))) : Kˣ) : K) *
            (D.torusPairing θ μ).eval (((v : K) ^ 2) ^ (n + 1)) := by
  obtain ⟨hd, n₀, hn₀⟩ := hθ
  refine ⟨max n₀ (m * lam.card + μ.card + ν.card), fun n hn g h0 h1 => ?_⟩
  have hcol : ∀ κ ∈ θ.support, κ.colLen 0 ≤ n + 1 := fun κ hκ => by
    have := hd κ hκ
    have := colLen_le_card κ
    omega
  have hμ : μ.colLen 0 ≤ n + 1 := by
    have := colLen_le_card μ
    omega
  have hE := hn₀ n (le_of_max_le_left hn) g h0 h1
  rw [evaluation_mul_ofLaurent, map_mul, Module.End.mul_apply]
  have hinv : scaledRep n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (D.poly lam n)))
      (D.poly ν n) = ((↑(v ^ (n * (k * lam.card)))⁻¹ : Kˣ) : K) •
        θ.sum fun κ x => x • D.poly κ n := by
    rw [← hE, smul_smul, Units.inv_mul, one_smul]
  rw [hinv, map_smul, map_smul, smul_eq_mul, torusPairing, Finsupp.sum, Finsupp.sum,
    Polynomial.eval_finsetSum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [map_smul, map_smul, smul_eq_mul, D.eigen κ n (hcol κ hκ) _ (D.isMacdonald μ n hμ).symmetric,
    map_smul, smul_eq_mul, spectralEval_eq_mul_rowEval _ _ _ (D.degree μ n hμ),
    D.value_eq κ μ n (hcol κ hκ) hμ, D.evalRho_poly (hcol κ hκ), hd κ hκ, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_mul]
  rw [show v ^ (-((n : ℤ) * ((m + k) * lam.card + μ.card + ν.card))) =
      (v ^ (n * (k * lam.card)))⁻¹ * v ^ (-((n : ℤ) * μ.card)) *
        v ^ (-((n : ℤ) * ((m * lam.card + ν.card : ℕ) : ℤ))) by
    rw [← zpow_natCast v (n * _), ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    ring]
  simp only [Units.val_mul]
  ring

/-- One further `τ₋` multiplies the coefficients by ratios of the twist scalars. -/
theorem IsTorusExpansion.twist {lam ν : YoungDiagram} {m k : ℕ} {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ν θ) :
    D.IsTorusExpansion lam m (m + k) ν
      (θ.sum fun κ x => Finsupp.single κ ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) * x)) := by
  classical
  obtain ⟨hd, n₀, hn₀⟩ := hθ
  set δ : YoungDiagram → K := fun κ => ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) : K)
  have hsum : ∀ κ, (θ.sum fun κ x => Finsupp.single κ (δ κ * x)) κ = δ κ * θ κ := fun κ => by
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single κ (fun b _ hb => by simp [hb])
      (fun h => by simp [Finsupp.notMem_support_iff.1 h])]
    simp
  refine ⟨fun κ hκ => hd κ ?_, max n₀ (m * lam.card + ν.card), fun n hn g h0 h1 => ?_⟩
  · rw [Finsupp.mem_support_iff, hsum] at hκ
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hκ)
  have hcol : ∀ κ ∈ θ.support, κ.colLen 0 ≤ n + 1 := fun κ hκ => by
    have := hd κ hκ
    have := colLen_le_card κ
    omega
  have hν : ν.colLen 0 ≤ n + 1 := by
    have := colLen_le_card ν
    omega
  set g' := (FreeGroup.of 1)⁻¹ * g with hg'
  obtain ⟨-, e0, e1⟩ := modularImage_of_mul g'
  rw [hg', mul_inv_cancel_left, h0] at e0
  rw [hg', mul_inv_cancel_left, h1] at e1
  rw [← e0] at e1
  have hE := hn₀ n (le_of_max_le_left hn) g' e0.symm
    (by rw [← hg'] at e1; push_cast at e1; linarith)
  set E := tauWord n c v g' (scaledOfLaurent (D.poly lam n)) with hEdef
  have hg : tauWord n c v g (scaledOfLaurent (D.poly lam n)) = minusEquiv c E := by
    rw [hEdef, hg', map_mul, map_inv]
    exact ((tauWord n c v (FreeGroup.of 1)).apply_symm_apply _).symm
  have key := minusTwist_apply (q := c ^ 2) (e := 1) (v := v) c E (D.poly ν n)
  rw [D.twist ν n hν, map_smul] at key
  have hrep : scaledRep n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (D.poly lam n)))
      (D.poly ν n) = ((↑(twistScalar c v n ν)⁻¹ : Kˣ) : K) •
        minusTwist (q := c ^ 2) (e := 1) (v := v) c
          (scaledRep n (c ^ 2) 1 v E (D.poly ν n)) := by
    rw [key, hg, smul_smul, Units.inv_mul, one_smul]
  have hinv : scaledRep n (c ^ 2) 1 v E (D.poly ν n) =
      ((↑(v ^ (n * (k * lam.card)))⁻¹ : Kˣ) : K) • θ.sum fun κ x => x • D.poly κ n := by
    rw [← hE, smul_smul, Units.inv_mul, one_smul]
  rw [Finsupp.sum_sum_index (h := fun κ x => x • D.poly κ n) (fun _ => zero_smul K _)
    (fun _ _ _ => add_smul _ _ _)]
  rw [hrep, hinv, map_smul, smul_smul, smul_smul, Finsupp.sum, Finsupp.sum, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [Finsupp.sum_single_index (h := fun κ x => x • D.poly κ n) (zero_smul K _), map_smul,
    D.twist κ n (hcol κ hκ), smul_smul, smul_smul]
  congr 1
  simp only [twistScalar_eq, hd κ hκ]
  rw [show ((v ^ (n * ((m + k) * lam.card)) : Kˣ) : K) = ((v ^ ((n : ℤ) * ((m * lam.card +
      ν.card : ℕ) : ℤ) - n * ν.card) * v ^ (n * (k * lam.card)) : Kˣ) : K) by
    congr 1
    rw [← zpow_natCast v (n * _), ← zpow_natCast v (n * _), ← zpow_add]
    congr 1
    push_cast
    ring]
  simp only [← mul_assoc, ← Units.val_mul]
  rw [mul_right_comm _ (θ κ), ← Units.val_mul]
  congr 2
  simp only [zpow_sub, zpow_neg, mul_inv_rev, inv_inv]
  refine Units.ext ?_
  push_cast
  field_simp

end MacdonaldData

end DAHA.TypeA
