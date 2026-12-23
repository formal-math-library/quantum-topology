/-
The stable Macdonald polynomials from the integral forms.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExpansion
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldExpansion

/-!
# Stable Macdonald polynomials

Dividing stable integral forms by their leading coefficients gives stable Macdonald polynomials,
with values that are polynomials in `a = t^N`, with their eigenvalues and twists.

## Main results

* `DAHA.TypeA.boxNorm_ne_zero`, `DAHA.TypeA.boxValue_eval_ne_zero`: the box products are not zero.
* `DAHA.TypeA.exists_macdonaldData`: the data of `MacdonaldData`.
-/

noncomputable section

open Polynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-! ### The products over boxes -/

/-- A power of `q` times one of `v` is `1` only trivially. -/
theorem IndependentParameters.sub_ne_zero (h : IndependentParameters q v) {a b c d : ℤ}
    (hne : a ≠ c ∨ b ≠ d) :
    ((q ^ a * v ^ b : Kˣ) : K) - ((q ^ c * v ^ d : Kˣ) : K) ≠ 0 := by
  intro he
  have h' := h.injective (a₁ := (a, b)) (a₂ := (c, d)) (sub_eq_zero.1 he)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  exact hne.elim (fun ha => ha h1) fun hb => hb h2

/-- The product of `q^(-arm) - t^(leg + 1)` is not zero. -/
theorem boxNorm_ne_zero (h : IndependentParameters q v) (μ : YoungDiagram) :
    boxNorm q v μ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun b hb => ?_
  have hb' : b.1 < μ.colLen b.2 :=
    YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_cells _ |>.1 hb)
  have := h.sub_ne_zero (a := -((μ.rowLen b.1 : ℤ) - b.2 - 1)) (b := 0) (c := 0)
    (d := ((2 * (μ.colLen b.2 - b.1) : ℕ) : ℤ)) (Or.inr (by omega))
  rw [zpow_zero, mul_one, zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val,
    pow_mul] at this
  exact this

/-- The polynomial of the boxes does not vanish at `a = t^N` when there are at most `N` rows. -/
theorem boxValue_eval_ne_zero (h : IndependentParameters q v) (μ : YoungDiagram)
    (hn : μ.colLen 0 ≤ n + 1) :
    (boxValue q v μ).eval (((v : K) ^ 2) ^ (n + 1)) ≠ 0 := by
  rw [boxValue, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun b hb => ?_
  have hb' : b.1 < μ.colLen b.2 :=
    YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_cells _ |>.1 hb)
  have hb0 : μ.colLen b.2 ≤ μ.colLen 0 := μ.colLen_anti 0 b.2 (Nat.zero_le _)
  have := h.sub_ne_zero (a := -(b.2 : ℤ)) (b := ((2 * b.1 : ℕ) : ℤ)) (c := 0)
    (d := ((2 * (n + 1) : ℕ) : ℤ)) (Or.inr (by omega))
  rw [zpow_zero, one_mul, Units.val_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, pow_mul, pow_mul] at this
  simpa only [eval_sub, eval_C, eval_X] using this

/-! ### The Macdonald operator on joint eigenvectors -/

/-- `f(Y)` of the inverse of a variable. -/
theorem yLaurent_mon_neg_eps {e : Kˣ} (j : Fin (n + 1)) :
    (yLaurent (mon (-eps j)) : ScaledAlgebra n q e v) =
      (((y j)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  refine left_inv_eq_right_inv
    (a := ((y j : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) ?_ (Units.mul_inv _)
  rw [← yLaurent_mon_eps, ← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one]

/-- An eigenvector of the symmetric functions of the `Y` is one of the Macdonald operator. -/
theorem macdonaldOperator_of_eigen {μ : YoungDiagram} {f : Laurent K n}
    (hf : ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
      scaledRep n q 1 v (yLaurent b) f = spectralEval q v μ.rowLen b • f) :
    macdonaldOperator n q v f = macdonaldEigenvalue n q v μ • f := by
  have hsym : ∀ i : Fin n, simpleSwap i (∑ j : Fin (n + 1), (mon (-eps j) : Laurent K n)) =
      ∑ j : Fin (n + 1), (mon (-eps j) : Laurent K n) := fun i => by
    rw [map_sum]
    simp only [simpleSwap_mon, map_neg, swapExponent_eps]
    exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun j => (mon (-eps j) : Laurent K n)
  have h := hf _ hsym
  rw [map_sum, map_sum, map_sum] at h
  simp only [yLaurent_mon_neg_eps, LinearMap.sum_apply] at h
  rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_range, h,
    smul_smul]
  congr 1
  rw [Finset.mul_sum, macdonaldEigenvalue]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spectralEval_mon, ← Units.val_mul]
  congr 1
  simp only [spectralScalar, rhoScalar, eps, Pi.neg_apply, Pi.single_apply]
  simp only [← zpow_natCast]
  rw [show (∑ i : Fin (n + 1), (μ.rowLen i : ℤ) * -(if i = j then 1 else 0)) =
      -(μ.rowLen j : ℤ) by simp,
    show (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * -(if i = j then 1 else 0)) = -(2 * (j : ℤ) - n) by
      simp, neg_neg, mul_left_comm, ← zpow_add]
  congr 2
  have := j.2
  omega

/-! ### The data -/

/-- A multiple of a stable family is stable. -/
theorem IsStable.smul {ℓ m : ℕ} {φ : Family K} (hφ : IsStable ⊤ v ℓ m φ) (x : K) :
    IsStable ⊤ v ℓ m fun n => x • φ n := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  refine ⟨familyConst x * ψ, mul_mem (familyConst_mem v m (Subring.mem_top x)) hψ,
    fun n hn => ?_⟩
  show x • φ n = familyConst x n * ψ n
  rw [hφ n hn, _root_.Algebra.smul_def]
  rfl

variable {c : Kˣ}

/-- Stable integral forms give stable Macdonald polynomials with their values, eigenvalues and
twists. -/
theorem exists_macdonaldData (hgen : IndependentParameters (c ^ 2) v)
    (J : YoungDiagram → Family K)
    (hstable : ∀ μ, IsStable ⊤ v (μ.colLen 0) 0 (J μ))
    (hsymm : ∀ μ n, μ.colLen 0 ≤ n + 1 → ∀ i : Fin n, simpleSwap i (J μ n) = J μ n)
    (hdeg : ∀ μ n, μ.colLen 0 ≤ n + 1 → J μ n ∈ degreePart K n μ.card)
    (hlead : ∀ μ n, μ.colLen 0 ≤ n + 1 →
      (J μ n).coeff (partitionExponent n μ) = boxNorm (c ^ 2) v μ)
    (hval : ∀ μ n, μ.colLen 0 ≤ n + 1 →
      rowEval (c ^ 2) v 0 (J μ n) = (boxValue (c ^ 2) v μ).eval (((v : K) ^ 2) ^ (n + 1)))
    (heig : ∀ μ n, μ.colLen 0 ≤ n + 1 → ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
      scaledRep n (c ^ 2) 1 v (yLaurent b) (J μ n) =
        spectralEval (c ^ 2) v μ.rowLen b • J μ n)
    (htwist : ∀ μ n, μ.colLen 0 ≤ n + 1 →
      minusTwist (q := c ^ 2) (e := 1) (v := v) c (J μ n) =
        (twistScalar c v n μ : K) • J μ n) :
    ∃ D : MacdonaldData c v,
      (∀ ν n, ν.colLen 0 ≤ n + 1 → boxNorm (c ^ 2) v ν • D.poly ν n = J ν n) ∧
      ∀ ν, D.value ⊥ ν = C (boxNorm (c ^ 2) v ν)⁻¹ * boxValue (c ^ 2) v ν := by
  set P : YoungDiagram → Family K := fun μ n => (boxNorm (c ^ 2) v μ)⁻¹ • J μ n with hPdef
  have hb := fun μ => boxNorm_ne_zero hgen μ
  have hst : ∀ μ, IsStable ⊤ v (μ.colLen 0) 0 (P μ) := fun μ => (hstable μ).smul _
  have heigP : ∀ μ n, μ.colLen 0 ≤ n + 1 → ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
      scaledRep n (c ^ 2) 1 v (yLaurent b) (P μ n) =
        spectralEval (c ^ 2) v μ.rowLen b • P μ n := fun μ n hn b hbs => by
    simp only [hPdef]
    rw [map_smul, heig μ n hn b hbs, smul_comm]
  have hmac : ∀ μ n, μ.colLen 0 ≤ n + 1 →
      IsMacdonaldPolynomial (n := n) (c ^ 2) v μ (P μ n) := fun μ n hn =>
    isMacdonaldPolynomial_of_eigen hgen hn
      (fun i => by simp only [hPdef]; rw [map_smul, hsymm μ n hn])
      (by simp [hPdef, hlead μ n hn, hb μ]) (macdonaldOperator_of_eigen (heigP μ n hn))
  have hdegP : ∀ μ n, μ.colLen 0 ≤ n + 1 → P μ n ∈ degreePart K n μ.card := fun μ n hn =>
    Submodule.smul_mem _ _ (hdeg μ n hn)
  have hvals : ∀ μ ν : YoungDiagram, ∃ Q : K[X], ∀ n, max (μ.colLen 0) (ν.colLen 0) ≤ n + 1 →
      rowEval (c ^ 2) v μ.rowLen (P ν n) = Q.eval (((v : K) ^ 2) ^ (n + 1)) := fun μ ν => by
    obtain ⟨Q, -, hQ⟩ := ((hst ν).mono (le_max_right (μ.colLen 0) _) le_rfl
      ).isRankPolynomial_rowEval (q := c ^ 2) (Nat.zero_le _)
        (fun j hj => YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (le_trans (le_max_left _ _) hj))
        (Subring.mem_top _) (Subring.mem_top _)
    exact ⟨Q, hQ⟩
  choose Q hQ using hvals
  refine ⟨{ poly := P
            value := Q
            isMacdonald := hmac
            stable := hst
            degree := hdegP
            value_eq := fun μ ν n hμ hν => hQ μ ν n (max_le hμ hν)
            eigen := heigP
            twist := fun μ n hn => ?_
            expand := exists_macdonald_expansion hgen P hmac hst }, fun ν n _ => ?_, fun ν => ?_⟩
  · simp only [hPdef]
    rw [map_smul, htwist μ n hn, smul_comm]
  · show boxNorm (c ^ 2) v ν • ((boxNorm (c ^ 2) v ν)⁻¹ • J ν n) = J ν n
    rw [smul_smul, mul_inv_cancel₀ (hb ν), one_smul]
  · refine rankPolynomial_ext hgen (ℓ := max ((⊥ : YoungDiagram).colLen 0) (ν.colLen 0))
      fun n hn => ?_
    show (Q ⊥ ν).eval _ = _
    rw [← hQ ⊥ ν n hn, eval_mul, eval_C, ← hval ν n (le_trans (le_max_right _ _) hn)]
    simp only [hPdef]
    rw [map_smul, smul_eq_mul, show (⊥ : YoungDiagram).rowLen = 0 from rowLen_bot]

end DAHA.TypeA
