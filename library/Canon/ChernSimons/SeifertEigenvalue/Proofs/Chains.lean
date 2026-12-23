/-
Surgery chains of a rational coefficient.
-/
import Canon.ChernSimons.SeifertEigenvalue.Proofs.StarGraph

/-!
# Surgery chains

The continued fraction of a coefficient exists, by the division algorithm, and the continuants of
any chain of `p / q` are `± (p, q)`.

## Main results

* `ChernSimons.exists_isSurgeryChain`
* `ChernSimons.IsSurgeryChain.continuants`
-/

noncomputable section

open Matrix
open Canon (chainMatrix)
open WRT (chainMatrix_cons det_chainMatrix_eq_one)

namespace ChernSimons

/-- Division with remainder gives a chain with the pair `± (p, q)`. -/
theorem exists_list_chainPair : ∀ (m : ℕ) (p q : ℤ), q.natAbs ≤ m → IsCoprime p q → p ≠ 0 →
    ∃ (a : List ℤ) (e : ℤ), IsUnit e ∧
      (∀ t, t <:+ a → t ≠ [] → (Plumbing.chainPair t).1 ≠ 0) ∧
      Plumbing.chainPair a = (e * p, e * q) := by
  intro m
  induction m with
  | zero =>
    intro p q hq hco _
    obtain rfl : q = 0 := by omega
    have hp : IsUnit p := isCoprime_zero_right.1 hco
    exact ⟨[], p, hp, fun t ht h => absurd (List.suffix_nil.1 ht) h,
      by simp [Plumbing.chainPair, Int.isUnit_mul_self hp]⟩
  | succ m ih =>
    intro p q hq hco hp
    by_cases hq0 : q = 0
    · subst hq0
      exact ih p 0 (by simp) hco hp
    have hr : (p / q * q - p).natAbs ≤ m := by
      have h1 := Int.emod_nonneg p hq0
      have h2 := Int.emod_lt_abs p hq0
      have h3 : p / q * q - p = -(p % q) := by rw [Int.emod_def]; ring
      rw [Int.abs_eq_natAbs] at h2
      omega
    have hco' : IsCoprime q (p / q * q - p) := by
      have := (hco.symm.neg_right).add_mul_left_right (p / q)
      rwa [show -p + q * (p / q) = p / q * q - p by ring] at this
    obtain ⟨a, e, he, hsuf, hpair⟩ := ih q _ hr hco' hq0
    refine ⟨p / q :: a, e, he, fun t ht hne => ?_, ?_⟩
    · rcases List.suffix_cons_iff.1 ht with rfl | ht
      · rw [Plumbing.chainPair, hpair]
        simpa [show p / q * (e * q) - e * (p / q * q - p) = e * p by ring] using
          mul_ne_zero he.ne_zero hp
      · exact hsuf t ht hne
    · rw [Plumbing.chainPair, hpair]
      exact Prod.ext (by dsimp only; ring) rfl

/-- Every coefficient `p / q`, `p` prime to `q`, has a surgery chain. -/
theorem exists_isSurgeryChain {p q : ℤ} (hco : IsCoprime p q) : ∃ a, IsSurgeryChain p q a := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨[0], fun h => ?_, fun t ht h1 h2 => ?_, by simp [Plumbing.chainPair]⟩
    · rw [Prod.mk_eq_zero] at h
      exact not_isCoprime_zero_zero (h.2 ▸ hco)
    · rcases List.suffix_cons_iff.1 ht with rfl | ht
      · exact absurd rfl h1
      · exact absurd (List.suffix_nil.1 ht) h2
  obtain ⟨a, e, he, hsuf, hpair⟩ := exists_list_chainPair _ p q le_rfl hco hp
  refine ⟨a, fun h => hp (congrArg Prod.fst h), fun t ht _ => hsuf t ht, ?_⟩
  rw [hpair]
  ring

/-- **The continuants of a surgery chain of `p / q`.** -/
theorem IsSurgeryChain.continuants {p : ℕ} {q : ℤ} {a : List ℤ} (h : IsSurgeryChain p q a)
    (hp : 2 ≤ p) (hco : IsCoprime q (p : ℤ)) :
    a ≠ [] ∧ (∀ t, t <:+ a → chainMatrix t 0 0 ≠ 0) ∧ (chainMatrix a 0 0).natAbs = p ∧
      (chainMatrix a 0 0).sign * chainMatrix a 1 0 = q := by
  have heq' := h.2.2
  rw [chainPair_eq_chainMatrix] at heq'
  have hdet := det_chainMatrix_eq_one a
  rw [det_fin_two] at hdet
  have hP : chainMatrix a 0 0 ≠ 0 := fun h0 => by
    rw [h0] at heq' hdet
    have : chainMatrix a 1 0 = 0 := by
      simpa [show p ≠ 0 by omega] using heq'
    simp [this] at hdet
  have ht : ∀ t, t <:+ a → chainMatrix t 0 0 ≠ 0 := fun t ht => by
    rcases eq_or_ne t a with rfl | hta
    · exact hP
    rcases eq_or_ne t [] with rfl | hne
    · simp [chainMatrix]
    · have := h.2.1 t ht hta hne
      rwa [chainPair_eq_chainMatrix] at this
  set P := chainMatrix a 0 0
  set Q := chainMatrix a 1 0
  have heq : P * q = (p : ℤ) * Q := by linear_combination -heq'
  have hPQ : IsCoprime P Q :=
    ⟨chainMatrix a 1 1, -chainMatrix a 0 1, by linear_combination hdet⟩
  have h1 : (p : ℤ) ∣ P := hco.symm.dvd_of_dvd_mul_right ⟨Q, heq⟩
  have h2 : P ∣ (p : ℤ) := hPQ.dvd_of_dvd_mul_right ⟨q, heq.symm⟩
  have hnat : P.natAbs = p := Nat.dvd_antisymm (by simpa using Int.natAbs_dvd_natAbs.2 h2)
    (by simpa using Int.natAbs_dvd_natAbs.2 h1)
  refine ⟨?_, ht, hnat, mul_left_cancel₀ (a := (p : ℤ)) (by omega) ?_⟩
  · rintro rfl
    simp [P, chainMatrix] at hnat
    omega
  rcases lt_or_gt_of_ne hP with hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs]
    rw [show P = -(p : ℤ) by omega] at heq
    linear_combination heq
  · rw [Int.sign_eq_one_of_pos hs]
    rw [show P = (p : ℤ) by omega] at heq
    linear_combination -heq

end ChernSimons

end
