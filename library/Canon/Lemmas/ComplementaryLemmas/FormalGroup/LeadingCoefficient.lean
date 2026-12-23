import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LawDifference
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UnitCriterion

/-!
# Leading coefficients of differences of logarithms of formal `A`-modules

Let `A` be a local ring with finite residue field of `q` elements, and let `f ≡ g ≡ X` modulo degree
`2` be tuples over an `A`-algebra `R` which agree in degrees below `N` and whose laws and
`A`-endomorphisms differ by series with coefficients in an `A`-submodule `P`. Then the coefficients
of degree `N` of `f - g` lie in `P`, except that for the powers `X_jᴺ` with `N` a power of `q` only
their multiples by the elements of the maximal ideal do.
-/

noncomputable section

open Finset MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {m N : ℕ}
  {f g : Fin m → MvPowerSeries (Fin m) R} {P : Submodule A R}

/-- The binomial multiples of the leading coefficients lie in `P`. -/
theorem choose_smul_coeff_mem (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j))
    (hlaw : ∀ i e, coeff e (lawOfLog f i - lawOfLog g i) ∈ P) (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) {s : Fin m → ℕ} (hs : ∀ l, s l ≤ n l) {l l' : Fin m} (hl : s l ≠ 0)
    (hl' : s l' ≠ n l') : ((∏ l, (n l).choose (s l) : ℕ) : A) • coeff n (f i - g i) ∈ P := by
  have h := coeff_lawOfLog_sub hf hg hfg i hn
    (e := Finsupp.equivFunOnFinite.symm fun c ↦ ![s c.2, n c.2 - s c.2] c.1)
    (fun k ↦ (Nat.add_sub_of_le (hs k)).symm) (l := l) (l' := l') hl
    (Nat.sub_ne_zero_of_lt ((hs l').lt_of_ne hl'))
  have h1 := neg_mem (hlaw i (Finsupp.equivFunOnFinite.symm fun c ↦ ![s c.2, n c.2 - s c.2] c.1))
  rw [h, neg_neg] at h1
  rw [Algebra.smul_def, map_natCast]
  exact h1

/-- The multiples by `a - aᴺ` of the leading coefficients lie in `P`. -/
theorem sub_pow_smul_coeff_mem (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j)) (a : A)
    (hsmul : ∀ i n, coeff n (smulOfLog f (algebraMap A R a) i -
      smulOfLog g (algebraMap A R a) i) ∈ P) (i : Fin m) {n : Fin m →₀ ℕ} (hn : n.degree = N) :
    (a - a ^ N) • coeff n (f i - g i) ∈ P := by
  have h1 := hsmul i n
  rw [coeff_smulOfLog_sub hf hg hfg _ i hn] at h1
  rwa [Algebra.smul_def, map_sub, map_pow]

/-- Mixed leading coefficients lie in `P`. -/
theorem coeff_mem_of_mixed (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j))
    (hlaw : ∀ i e, coeff e (lawOfLog f i - lawOfLog g i) ∈ P) (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) {l l' : Fin m} (hll' : l ≠ l') (hl : n l ≠ 0) (hl' : n l' ≠ 0) :
    coeff n (f i - g i) ∈ P := by
  classical
  have h := choose_smul_coeff_mem hf hg hfg hlaw i hn (s := fun k ↦ if k = l then n l else 0)
    (fun k ↦ by split_ifs with hk; exacts [hk ▸ le_rfl, Nat.zero_le _]) (l := l)
    (l' := l') (by rwa [if_pos rfl]) (by rw [if_neg hll'.symm]; exact hl'.symm)
  rwa [prod_eq_one, Nat.cast_one, one_smul] at h
  intro k _
  split_ifs with hk
  · rw [hk, Nat.choose_self]
  · rw [Nat.choose_zero_right]

variable [IsLocalRing A]

/-- Leading coefficients of degree not a power of `q` lie in `P`. -/
theorem coeff_mem_of_ne_pow [Finite (ResidueField A)] (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j))
    (hlaw : ∀ i e, coeff e (lawOfLog f i - lawOfLog g i) ∈ P)
    (hsmul : ∀ a : A, ∀ i n, coeff n (smulOfLog f (algebraMap A R a) i -
      smulOfLog g (algebraMap A R a) i) ∈ P) (hN : 1 < N)
    (hq : ∀ k, N ≠ Nat.card (ResidueField A) ^ k) (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) : coeff n (f i - g i) ∈ P := by
  classical
  by_cases hmix : ∃ l l', l ≠ l' ∧ n l ≠ 0 ∧ n l' ≠ 0
  · obtain ⟨l, l', hll', hl, hl'⟩ := hmix
    exact coeff_mem_of_mixed hf hg hfg hlaw i hn hll' hl hl'
  push Not at hmix
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra! h
    rw [show n = 0 from Finsupp.ext h, map_zero] at hn
    omega
  have hnj : n j = N := by
    rw [← hn, Finsupp.degree_eq_sum, sum_eq_single j (fun l _ hl ↦ hmix j l hl.symm hj)
      fun h ↦ absurd (mem_univ j) h]
  rcases exists_isUnit_of_forall_ne_pow hN hq with ⟨k, h0, hk, hu⟩ | ⟨a, hu⟩
  · have h := choose_smul_coeff_mem hf hg hfg hlaw i hn (s := fun l ↦ if l = j then k else 0)
      (fun l ↦ by split_ifs with hl; exacts [by rw [hl]; omega, Nat.zero_le _]) (l := j) (l' := j)
      (by rw [if_pos rfl]; omega) (by rw [if_pos rfl]; omega)
    rwa [prod_eq_single j (fun l _ hl ↦ by rw [if_neg hl, Nat.choose_zero_right])
      fun h ↦ absurd (mem_univ j) h, if_pos rfl, hnj, P.smul_mem_iff_of_isUnit hu] at h
  · exact (P.smul_mem_iff_of_isUnit hu).1 (sub_pow_smul_coeff_mem hf hg hfg a (hsmul a) i hn)

/-- For leading coefficients of degree `N > 1`, the multiples by the maximal ideal lie in `P`. -/
theorem smul_coeff_mem (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j)) {π : A}
    (hπ : π ∈ maximalIdeal A)
    (hsmul : ∀ i n, coeff n (smulOfLog f (algebraMap A R π) i -
      smulOfLog g (algebraMap A R π) i) ∈ P) (hN : 1 < N) (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) : π • coeff n (f i - g i) ∈ P := by
  have h := sub_pow_smul_coeff_mem hf hg hfg π hsmul i hn
  have hu : IsUnit (1 - π ^ (N - 1)) := isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).1 (Ideal.pow_mem_of_mem _ hπ _ (by omega)))
  rwa [show π - π ^ N = (1 - π ^ (N - 1)) * π by
    rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hN.le], mul_smul,
    P.smul_mem_iff_of_isUnit hu] at h

end ComplementaryLemmas.FunctionalEquation
