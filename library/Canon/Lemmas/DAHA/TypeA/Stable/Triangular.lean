/-
Triangularity of the symmetric eigenfunctions of the Macdonald operator.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal

/-!
# Triangularity

A symmetric eigenfunction of the Macdonald operator with the eigenvalue of a partition has a
coefficient at the partition and only exponents dominated by it, so there is at most one Macdonald
polynomial.

## Main results

* `DAHA.TypeA.potential_le_of_eigen`: the exponents of a symmetric eigenfunction.
* `DAHA.TypeA.eq_of_eigen`: eigenfunctions with one leading coefficient are equal.
* `DAHA.TypeA.triangular_of_eigen`, `DAHA.TypeA.IsMacdonaldPolynomial.unique`: the two
  statements for partitions.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- Independent parameters tell increasing exponents apart by the eigenvalue. -/
theorem exponentEigenvalue_injective (h : IndependentParameters q v) :
    Function.Injective (exponentEigenvalue (K := K) (n := n) q v) := by
  classical
  intro a b hab
  have hlin : ∀ c : Exponent n, exponentEigenvalue q v c =
      Finsupp.linearCombination ℤ (fun p : ℤ × ℤ => ((q ^ p.1 * v ^ p.2 : Kˣ) : K))
        (∑ k : Fin (n + 1), Finsupp.single (c k, 2 * (k : ℤ)) 1) := fun c => by
    simp [exponentEigenvalue, map_sum]
  rw [hlin, hlin] at hab
  have heq := h hab
  funext k
  have hk := DFunLike.congr_fun heq (a k, 2 * (k : ℤ))
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq] at hk
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hk
  · by_contra hne
    simp [Ne.symm hne] at hk
  · intro l _ hl
    exact if_neg fun e => hl (Fin.ext (by omega))
  · simp
  · intro l _ hl
    exact if_neg fun e => hl (Fin.ext (by omega))
  · simp

/-- At the extreme exponents the eigenvalue of a symmetric eigenfunction is read off. -/
theorem eigenvalue_of_extreme {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {e : K}
    (he : macdonaldOperator n q v f = e • f) {w a : Exponent n}
    (ha : f.coeff a ≠ 0) (hM : PotentialLE w (potential w a) f) :
    e = exponentEigenvalue q v (a ∘ Tuple.sort a) := by
  have h := congrArg (fun g : Laurent K n => g.coeff (a ∘ Tuple.sort a)) he
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h
  rw [coeff_macdonaldOperator (w := w) hf (by rwa [potential_comp_perm]) (Tuple.monotone_sort a),
    coeff_comp_perm hf] at h
  exact (mul_right_cancel₀ ha h).symm

/-- A symmetric eigenfunction with the eigenvalue of the increasing exponent `b` is extreme at `b`
for every weight. -/
theorem potential_le_of_eigen (h : IndependentParameters q v) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (hne : f ≠ 0) {b : Exponent n}
    (he : macdonaldOperator n q v f = exponentEigenvalue q v b • f) (w : Exponent n) :
    f.coeff b ≠ 0 ∧ PotentialLE w (potential w b) f := by
  have hs : f.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun h0 => hne ?_
    exact AddMonoidAlgebra.ext h0
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image f.coeff.support (potential w) hs
  have hM : PotentialLE w (potential w a) f := fun c hc =>
    hmax c (Finsupp.mem_support_iff.2 hc)
  have hb : a ∘ Tuple.sort a = b := (exponentEigenvalue_injective h
    (eigenvalue_of_extreme hf he (Finsupp.mem_support_iff.1 ha) hM)).symm
  subst hb
  rw [potential_comp_perm, coeff_comp_perm hf]
  exact ⟨Finsupp.mem_support_iff.1 ha, hM⟩

/-- Two symmetric eigenfunctions with one leading coefficient are equal. -/
theorem eq_of_eigen (h : IndependentParameters q v) {f g : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (hg : ∀ i, simpleSwap i g = g) {b : Exponent n}
    (hef : macdonaldOperator n q v f = exponentEigenvalue q v b • f)
    (heg : macdonaldOperator n q v g = exponentEigenvalue q v b • g)
    (hb : f.coeff b = g.coeff b) : f = g := by
  by_contra hne
  refine (potential_le_of_eigen h (f := f - g) (fun i => by rw [map_sub, hf, hg])
    (sub_ne_zero.2 hne) (b := b) (by rw [map_sub, hef, heg, smul_sub]) 0).1 ?_
  simp [hb]

/-- The values of an antitone function on a finite set sum to at most the first values. -/
theorem sum_le_sum_range {f : ℕ → ℕ} (hf : Antitone f) (s : Finset ℕ) :
    ∑ j ∈ s, f j ≤ ∑ j ∈ Finset.range s.card, f j := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hc : s.card ≤ a :=
      (Finset.card_le_card fun x hx => Finset.mem_range.2 (ha x hx)).trans_eq (Finset.card_range a)
    rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Finset.sum_range_succ, add_comm]
    exact Nat.add_le_add ih (hf hc)

/-- The eigenvalue of a partition is that of its increasing exponent. -/
theorem macdonaldEigenvalue_eq (n : ℕ) (q v : Kˣ) (μ : YoungDiagram) :
    macdonaldEigenvalue n q v μ =
      exponentEigenvalue q v (partitionExponent n μ ∘ Fin.revPerm) := by
  rw [macdonaldEigenvalue, exponentEigenvalue, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [partitionExponent, Function.comp_apply, Fin.revPerm_apply, zpow_natCast]
  congr 2
  rw [← zpow_natCast]
  congr 1
  have := j.2
  simp only [Fin.val_rev]
  omega

/-- A symmetric eigenfunction with the eigenvalue of a partition has a coefficient at the
partition and only dominated exponents, none negative. -/
theorem triangular_of_eigen (h : IndependentParameters q v) {μ : YoungDiagram} {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (hne : f ≠ 0)
    (he : macdonaldOperator n q v f = macdonaldEigenvalue n q v μ • f) :
    f.coeff (partitionExponent n μ) ≠ 0 ∧
      ∀ a, f.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ := by
  classical
  rw [macdonaldEigenvalue_eq] at he
  have hpot := potential_le_of_eigen h hf hne he
  refine ⟨coeff_comp_perm hf (partitionExponent n μ) Fin.revPerm ▸ (hpot 0).1, fun a ha => ?_⟩
  have hmax : ∀ w : Exponent n, weightMax w a ≤ weightMax w (partitionExponent n μ) := fun w => by
    have := (hpot w).2 a ha
    rw [potential_comp_perm] at this
    exact (Prod.Lex.toLex_le_toLex'.1 this).1
  have hdom : IsDominated a μ := by
    have hsum : ∀ (w : Exponent n), ∃ σ : Equiv.Perm (Fin (n + 1)),
        ∑ j, w j * a j ≤ ∑ j, w j * partitionExponent n μ (σ j) := fun w => by
      obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun σ : Equiv.Perm (Fin (n + 1)) => ∑ j, w j * partitionExponent n μ (σ j)
      exact ⟨σ, ((sum_le_weightMax w a 1).trans (hmax w)).trans_eq hσ⟩
    have hone : ∑ j : Fin (n + 1), partitionExponent n μ j = partialSum μ (n + 1) :=
      Fin.sum_univ_eq_sum_range (fun j => (μ.rowLen j : ℤ)) (n + 1)
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := hsum fun j => if j ∈ s then 1 else 0
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at hσ
      refine hσ.trans ?_
      have hle := sum_le_sum_range (f := μ.rowLen) μ.rowLen_anti
        (s.image fun j => (σ j : ℕ))
      have hinj : Function.Injective fun j => (σ j : ℕ) := Fin.val_injective.comp σ.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.sum_image hinj.injOn] at hle
      simp only [partitionExponent, partialSum]
      exact_mod_cast hle
    · obtain ⟨σ, hσ⟩ := hsum fun _ => 1
      obtain ⟨τ, hτ⟩ := hsum fun _ => -1
      simp only [one_mul, neg_mul, Finset.sum_neg_distrib, Equiv.sum_comp, hone] at hσ hτ
      omega
  refine ⟨fun j => ?_, hdom⟩
  have h1 := hdom.1 (Finset.univ.erase j)
  have h2 := hdom.2
  rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)] at h2
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at h1
  rw [partialSum, Finset.sum_range_succ, ← partialSum] at h2
  omega

/-- A monic symmetric eigenfunction is a Macdonald polynomial. -/
theorem isMacdonaldPolynomial_of_eigen (h : IndependentParameters q v) {μ : YoungDiagram}
    (hl : μ.colLen 0 ≤ n + 1) {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (hmon : f.coeff (partitionExponent n μ) = 1)
    (he : macdonaldOperator n q v f = macdonaldEigenvalue n q v μ • f) :
    IsMacdonaldPolynomial q v μ f :=
  ⟨hl, fun ν _ _ hev => funext fun k => by
      rw [macdonaldEigenvalue_eq, macdonaldEigenvalue_eq] at hev
      simpa using congrFun (exponentEigenvalue_injective h hev) (Fin.revPerm k),
    hf, hmon, (triangular_of_eigen h hf (fun h0 => by simp [h0] at hmon) he).2, he⟩

/-- There is at most one Macdonald polynomial of a partition. -/
theorem IsMacdonaldPolynomial.unique (h : IndependentParameters q v) {μ : YoungDiagram}
    {P P' : Laurent K n} (hP : IsMacdonaldPolynomial q v μ P)
    (hP' : IsMacdonaldPolynomial q v μ P') : P = P' := by
  refine eq_of_eigen h hP.symmetric hP'.symmetric (b := partitionExponent n μ ∘ Fin.revPerm)
    (by rw [← macdonaldEigenvalue_eq]; exact hP.eigen)
    (by rw [← macdonaldEigenvalue_eq]; exact hP'.eigen) ?_
  rw [coeff_comp_perm hP.symmetric, coeff_comp_perm hP'.symmetric, hP.monic, hP'.monic]

end DAHA.TypeA
