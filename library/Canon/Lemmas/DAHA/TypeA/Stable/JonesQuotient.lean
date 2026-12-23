/-
The DAHA-Jones values as values of one quotient polynomial in `a = t^N`.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusInduction

/-!
# The quotient polynomial

## Main results

* `DAHA.TypeA.hasOrderGE_coeff_of_mul`: a factor with nonzero lowest part passes bounds on.
* `DAHA.TypeA.MacdonaldData.jonesValue_eq`: the values are those of the quotient of the pairing
  by the value of `P_λ`.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F] {φ : K →+* LaurentSeries F}

/-- If `P` has nonzero part of degree `d` and none below, a bound `d + e` of the coefficients of
`P Q` gives the bound `e` of those of `Q`. -/
theorem hasOrderGE_coeff_of_mul {d e : ℤ} {P Q : Polynomial K}
    (hP : ∀ i, HasOrderGE φ d (P.coeff i)) (hlead : seriesPart φ d P ≠ 0)
    (hPQ : ∀ i, HasOrderGE φ (d + e) ((P * Q).coeff i)) (i : ℕ) :
    HasOrderGE φ e (Q.coeff i) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ, ∀ j, HasOrderGE φ f (Q.coeff j) := by
    refine ⟨-∑ j ∈ Q.support, |(φ (Q.coeff j)).order|, fun j => ?_⟩
    by_cases hj : j ∈ Q.support
    · refine fun l hl => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hl ?_)
      have h1 := Finset.single_le_sum (f := fun j => |(φ (Q.coeff j)).order|)
        (fun k _ => abs_nonneg _) hj
      have h2 := neg_abs_le (φ (Q.coeff j)).order
      omega
    · rw [Polynomial.notMem_support_iff.1 hj]
      exact hasOrderGE_zero _ _
  suffices h : ∀ k : ℕ, ∀ j, HasOrderGE φ (min e (f + k)) (Q.coeff j) from
    (h (e - f).toNat i).mono (by omega)
  intro k
  induction k with
  | zero => exact fun j => (hf j).mono (by omega)
  | succ k ih =>
    intro j l hl
    by_cases hk : e ≤ f + k
    · exact ih j l (by omega)
    by_cases hlk : l < f + k
    · exact ih j l (by omega)
    obtain rfl : l = f + k := by omega
    have hmin : ∀ j, HasOrderGE φ (f + k) (Q.coeff j) := fun j => (ih j).mono (by omega)
    have hzero : seriesPart φ (d + (f + k)) (P * Q) = 0 := Polynomial.ext fun j => by
      rw [coeff_seriesPart, Polynomial.coeff_zero]
      exact hPQ j _ (by omega)
    rw [seriesPart_mul hP hmin] at hzero
    have := congrArg (fun p => Polynomial.coeff p j)
      ((mul_eq_zero.1 hzero).resolve_left hlead)
    simpa [coeff_seriesPart] using this

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v)

/-- The Macdonald polynomial of the empty partition is `1`. -/
theorem poly_bot (n : ℕ) : D.poly ⊥ n = 1 := by
  have h := D.isMacdonald ⊥ n (by rw [colLen_bot]; omega)
  have hsum : ∀ j, partialSum ⊥ j = 0 := fun j => by simp [partialSum, rowLen_bot]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  by_cases ha : a = 0
  · subst ha
    have h1 : partitionExponent n ⊥ = 0 := funext fun j => by simp [partitionExponent, rowLen_bot]
    rw [← h1, h.monic, h1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ha]
    by_contra hne
    obtain ⟨hnn, -, htot⟩ := h.triangular a hne
    rw [hsum] at htot
    exact ha (funext fun j => le_antisymm
      (le_of_le_of_eq (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)) htot) (hnn j))

/-- The DAHA-Jones values are those of the quotient of the pairing by the value of `P_λ`. -/
theorem jonesValue_eq (hgen : IndependentParameters (c ^ 2) v) {lam : YoungDiagram} {m k : ℕ}
    (hm : 0 < m) (hcop : m.Coprime k) {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ⊥ θ) {Q : Polynomial K}
    (hQ : D.torusPairing θ ⊥ = D.value ⊥ lam * Q) {R : Polynomial K}
    (hR : ∀ n, lam.colLen 0 ≤ n + 1 → ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
        scaledEvaluation n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (D.poly lam n))) =
          ((v ^ (-((n : ℤ) * ((m + k) * lam.card))) : Kˣ) : K) *
            R.eval (((v : K) ^ 2) ^ (n + 1))) :
    D.torusPairing θ ⊥ = R ∧
      ∀ n, lam.colLen 0 ≤ n + 1 → evalRho v (D.poly lam n) ≠ 0 → ∀ g : FreeGroup (Fin 2),
        (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
          (evaluation n (c ^ 2) v (tauWord n c v g (ofLaurent (D.poly lam n))) /
        evalRho v (D.poly lam n)) =
            ((v ^ (-((n : ℤ) * ((m + k - 1) * lam.card))) : Kˣ) : K) *
              Q.eval (((v : K) ^ 2) ^ (n + 1)) := by
  obtain ⟨n₀, h₀⟩ := D.evaluation_eq_torusPairing hθ ⊥
  obtain ⟨g, -, g0, g1, -⟩ := exists_word_letterProd.{0} m k hm hcop
  have hPR : D.torusPairing θ ⊥ = R := by
    refine eq_of_eval_rank_eq hgen (max n₀ lam.card) fun n hn => ?_
    have h := h₀ n (le_of_max_le_left hn) g g0 g1
    have hcard : ((⊥ : YoungDiagram).card : ℤ) = 0 := by simp [YoungDiagram.card]
    rw [D.poly_bot, map_one, map_one, one_mul, mul_one,
      hR n ((colLen_le_card lam).trans (by omega)) g g0 g1, hcard, add_zero, add_zero] at h
    exact (mul_left_cancel₀ (Units.ne_zero _) h).symm
  refine ⟨hPR, fun n hn hne g g0 g1 => ?_⟩
  rw [hR n hn g g0 g1, ← hPR, hQ, div_eq_iff hne, D.evalRho_poly hn,
    Polynomial.eval_mul,
    show v ^ (-((n : ℤ) * ((m + k) * lam.card))) =
      v ^ (-((n : ℤ) * ((m + k - 1) * lam.card))) * v ^ (-((n : ℤ) * lam.card)) by
      rw [← zpow_add]; congr 1; ring]
  rw [Units.val_mul]
  ring

end MacdonaldData

end DAHA.TypeA
