import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Eval
import Mathlib.Data.Nat.Choose.Sum

/-!
# A change of coordinates by one binomial

When every monomial in coordinates `y` is a monomial in coordinates `x` times a power of one
binomial `1 + x ^ d`, two Laurent polynomials with the same value correspond line by line in the
direction `d`: the monomials that are extreme on their lines have the same coefficients. So the
largest weights are transported as well.

## Main definitions

* `IsUniqueTop`: a monomial is the only one of largest weight.
* `BinomialChange`: the hypotheses on the change of coordinates.

## Main statements

* `BinomialChange.coeff_eq`: the coefficient at an extreme monomial.
* `BinomialChange.pairing_le`: upper bounds for the weights are transported.
-/

namespace ConjectureProofs.FGDuality

variable {E : Type*} [Fintype E]

/-- The exponent `m` is the only one in `P` of largest weight at `v`. -/
def IsUniqueTop (v : E → ℤ) (P : LPoly E) (m : E → ℤ) : Prop :=
  P.coeff m ≠ 0 ∧ ∀ n ∈ P.coeff.support, n ≠ m → pairing v n < pairing v m

section Weight

variable {v v' : E → ℤ} {P Q : LPoly E} {t t' : ℤ} {m : E → ℤ}

/-- The weight of the only top monomial is the top weight. -/
theorem IsUniqueTop.isTopWeight (h : IsUniqueTop v P m) : IsTopWeight v P (pairing v m) :=
  ⟨fun n hn => if hnm : n = m then hnm ▸ le_rfl else (h.2 n hn hnm).le,
    m, Finsupp.mem_support_iff.2 h.1, rfl⟩

/-- The top weight is unique. -/
theorem IsTopWeight.unique (h : IsTopWeight v P t) (h' : IsTopWeight v P t') : t = t' := by
  obtain ⟨hb, m, hm, rfl⟩ := h
  obtain ⟨hb', n, hn, rfl⟩ := h'
  exact le_antisymm (hb' m hm) (hb n hn)

/-- Two polynomials with the same upper bounds for the weights have the same top weight. -/
theorem isTopWeight_iff_of_forall_iff
    (h : ∀ s, (∀ m ∈ P.coeff.support, pairing v m ≤ s) ↔
      ∀ n ∈ Q.coeff.support, pairing v' n ≤ s) :
    IsTopWeight v P t ↔ IsTopWeight v' Q t := by
  have key : ∀ (v : E → ℤ) (R : LPoly E), IsTopWeight v R t ↔
      (∀ m ∈ R.coeff.support, pairing v m ≤ t) ∧
        ¬ ∀ m ∈ R.coeff.support, pairing v m ≤ t - 1 := by
    intro v R
    refine and_congr_right fun hb => ⟨fun ⟨m, hm, hmt⟩ h => by have := h m hm; omega,
      fun hne => ?_⟩
    push Not at hne
    obtain ⟨m, hm, hlt⟩ := hne
    exact ⟨m, hm, le_antisymm (hb m hm) (by omega)⟩
  rw [key, key, h, h]

omit [Fintype E] in
/-- A line that is not trivial meets every exponent once. -/
theorem injective_nsmul (n : E → ℤ) {e : E → ℤ} (he : e ≠ 0) :
    Function.Injective fun i : ℕ => n + i • e := by
  intro i j hij
  obtain ⟨a, ha⟩ := Function.ne_iff.1 he
  have := congrFun hij a
  simp only [Pi.add_apply, Pi.smul_apply, add_right_inj] at this
  rw [nsmul_eq_mul, nsmul_eq_mul] at this
  exact_mod_cast mul_right_cancel₀ ha this

end Weight

variable {K : Type*} [Field K]

/-- Every monomial of exponent `n` in the coordinates `y` is the monomial of exponent `φ n` in
the algebraically independent coordinates `x` times the power `ν n` of the binomial `1 + x ^ d`,
and a step `e` of `n` is a step `-d` of `φ n`. -/
structure BinomialChange (x y : E → K) (φ : (E → ℤ) → E → ℤ) (ν : (E → ℤ) → ℤ) (d e : E → ℤ) :
    Prop where
  /-- The coordinates of the source are algebraically independent. -/
  independent : AlgebraicIndependent ℤ x
  /-- The formula for the monomials. -/
  monomial : ∀ n : E → ℤ,
    ∏ i, y i ^ n i = (∏ i, x i ^ φ n i) * (1 + ∏ i, x i ^ d i) ^ ν n
  /-- Different exponents go to different exponents. -/
  injective : Function.Injective φ
  /-- The direction of the lines. -/
  shift : ∀ n, φ (n + e) = φ n - d

namespace BinomialChange

variable {x y : E → K} {φ : (E → ℤ) → E → ℤ} {ν : (E → ℤ) → ℤ} {d e : E → ℤ} {P Q : LPoly E}

/-- Several steps along a line. -/
theorem shift_nsmul (H : BinomialChange x y φ ν d e) (n : E → ℤ) (i : ℕ) :
    φ (n + i • e) = φ n - i • d := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, ← add_assoc, H.shift, ih, succ_nsmul, sub_sub]

/-- The lines are trivial in both coordinate systems or in neither. -/
theorem step_eq_zero_iff (H : BinomialChange x y φ ν d e) : e = 0 ↔ d = 0 := by
  constructor
  · rintro rfl
    simpa using (H.shift 0).symm
  · rintro rfl
    simpa using H.injective ((H.shift 0).trans (sub_zero _))

/-- The binomial does not vanish. -/
theorem one_add_ne_zero (H : BinomialChange x y φ ν d e) : 1 + ∏ i, x i ^ d i ≠ 0 := by
  classical
  intro h
  have h' : (1 + AddMonoidAlgebra.single d 1 : LPoly E) = 0 := evalLP_injective H.independent (by
    rw [evalLP_add, evalLP_one, evalLP_single, evalLP_zero, Int.cast_one, one_mul, h])
  have := congrArg (fun R : LPoly E => R.coeff 0) h'
  simp [AddMonoidAlgebra.one_def, Finsupp.single_apply] at this
  split_ifs at this <;> norm_num at this

/-- The coefficients on a line, compared: for a large power `N` of the binomial the same
combination, with binomial coefficients, of the coefficients of the two polynomials. -/
theorem sum_choose_eq (H : BinomialChange x y φ ν d e) (h : evalLP y Q = evalLP x P) :
    ∃ N T : ℕ, 0 < T ∧ (∀ n ∈ Q.coeff.support, 0 ≤ ν n + N) ∧ ∀ n : E → ℤ,
      (∑ i ∈ Finset.range T, (N.choose i : ℤ) * P.coeff (φ (n + i • e))) =
        ∑ i ∈ Finset.range T,
          (((ν (n + i • e) + N).toNat.choose i : ℤ) * Q.coeff (n + i • e)) := by
  classical
  have hx : ∀ i, x i ≠ 0 := H.independent.ne_zero
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ Q.coeff.support, 0 ≤ ν n + N :=
    ⟨Q.coeff.support.sup fun n => (ν n).natAbs, fun n hn => by
      have := Finset.le_sup (f := fun n => (ν n).natAbs) hn
      omega⟩
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℕ, N < T ∧ ∀ n ∈ Q.coeff.support, (ν n + N).toNat < T :=
    ⟨N + 1 + Q.coeff.support.sup fun n => (ν n + N).toNat, by omega, fun n hn => by
      have := Finset.le_sup (f := fun n => (ν n + N).toNat) hn
      omega⟩
  refine ⟨N, T, by omega, hN, fun n => ?_⟩
  have hpow : ∀ M : ℕ, M < T → ((1 : LPoly E) + AddMonoidAlgebra.single d 1) ^ M =
      ∑ i ∈ Finset.range T, AddMonoidAlgebra.single (i • d) ((M.choose i : ℤ)) := by
    intro M hM
    rw [add_comm, add_pow, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hM))
      fun i _ hi => by simp [Nat.choose_eq_zero_of_lt (by simpa using hi : M < i)]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hR : P * ((1 : LPoly E) + AddMonoidAlgebra.single d 1) ^ N =
      ∑ m ∈ Q.coeff.support, AddMonoidAlgebra.single (φ m) (Q.coeff m) *
        ((1 : LPoly E) + AddMonoidAlgebra.single d 1) ^ (ν m + N).toNat := by
    apply evalLP_injective H.independent
    simp only [evalLP_mul hx, evalLP_pow hx, evalLP_sum, evalLP_add, evalLP_one, evalLP_single,
      Int.cast_one, one_mul]
    rw [← h, evalLP, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [H.monomial, ← zpow_natCast _ (ν m + N).toNat, Int.toNat_of_nonneg (hN m hm),
      zpow_add₀ H.one_add_ne_zero, zpow_natCast]
    ring
  have hc := congrArg (fun R : LPoly E => R.coeff (φ n)) hR
  simp only [hpow N hT0, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at hc
  have hL : ∀ i : ℕ, (P * AddMonoidAlgebra.single (i • d) (N.choose i : ℤ)).coeff (φ n) =
      (N.choose i : ℤ) * P.coeff (φ (n + i • e)) := fun i => by
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (φ n - i • d)
      (fun m _ => eq_sub_iff_add_eq.symm), H.shift_nsmul, mul_comm]
  simp only [hL] at hc
  refine hc.trans ?_
  calc _ = ∑ m ∈ Q.coeff.support, ∑ i ∈ Finset.range T,
        if n + i • e = m then ((ν m + N).toNat.choose i : ℤ) * Q.coeff m else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hpow _ (hT m hm), Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, mul_comm (Q.coeff m)]
        refine if_congr ?_ rfl rfl
        rw [← eq_sub_iff_add_eq, ← H.shift_nsmul, H.injective.eq_iff, eq_comm]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · rw [Finsupp.notMem_support_iff.1 hi, mul_zero]

/-- The coefficient at an exponent is transported when, further along its line, every exponent
is absent or occurs without a power of the binomial. -/
theorem coeff_eq (H : BinomialChange x y φ ν d e) (h : evalLP y Q = evalLP x P) (n : E → ℤ)
    (hline : ∀ i : ℕ, 0 < i → Q.coeff (n + i • e) = 0 ∨ ν (n + i • e) = 0)
    (hd : d ≠ 0 ∨ ν n = 0 ∨ Q.coeff n = 0) : P.coeff (φ n) = Q.coeff n := by
  classical
  obtain ⟨N, T, hT, -, hsum⟩ := H.sum_choose_eq h
  by_cases he : e = 0
  · have hd' : ν n = 0 ∨ Q.coeff n = 0 := hd.resolve_left (not_not.2 (H.step_eq_zero_iff.1 he))
    have hpos : 0 < ∑ i ∈ Finset.range T, (N.choose i : ℤ) :=
      lt_of_lt_of_le (by simp : (0 : ℤ) < (N.choose 0 : ℤ))
        (Finset.single_le_sum (f := fun i => (N.choose i : ℤ)) (fun i _ => by positivity)
          (Finset.mem_range.2 hT))
    have := hsum n
    simp only [he, nsmul_zero, add_zero, ← Finset.sum_mul] at this
    rcases hd' with hν | hQ
    · simpa [hν, hpos.ne'] using this
    · simpa [hQ, hpos.ne'] using this
  have hinj := injective_nsmul n he
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ i, b ≤ i →
      P.coeff (φ (n + i • e)) = Q.coeff (n + i • e) := by
    obtain ⟨b, hb⟩ := ((Set.Finite.preimage (H.injective.comp hinj).injOn
      P.coeff.support.finite_toSet).union
        (Set.Finite.preimage hinj.injOn Q.coeff.support.finite_toSet)).bddAbove
    refine ⟨b + 1, fun i hi => ?_⟩
    have hP : φ (n + i • e) ∉ P.coeff.support := fun hm => by
      have := hb (Or.inl hm); omega
    have hQ : n + i • e ∉ Q.coeff.support := fun hm => by
      have := hb (Or.inr hm); omega
    rw [Finsupp.notMem_support_iff.1 hP, Finsupp.notMem_support_iff.1 hQ]
  suffices key : ∀ k i : ℕ, b ≤ i + k → P.coeff (φ (n + i • e)) = Q.coeff (n + i • e) by
    simpa using key b 0 (by omega)
  intro k
  induction k with
  | zero => exact fun i hi => hb i (by omega)
  | succ k ih =>
    intro i hi
    have := hsum (n + i • e)
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have hrest : ∀ j ∈ Finset.range T,
        ((N.choose (j + 1) : ℤ) * P.coeff (φ (n + i • e + (j + 1) • e))) =
          ((ν (n + i • e + (j + 1) • e) + N).toNat.choose (j + 1) : ℤ) *
            Q.coeff (n + i • e + (j + 1) • e) := by
      intro j _
      rw [add_assoc, ← add_nsmul, ih (i + (j + 1)) (by omega)]
      rcases hline (i + (j + 1)) (by omega) with hz | hz
      · rw [hz, mul_zero, mul_zero]
      · rw [hz, zero_add, Int.toNat_natCast]
    rw [Finset.sum_congr rfl hrest] at this
    simpa using this

/-- With trivial lines the polynomials have corresponding supports. -/
theorem coeff_ne_zero_iff (H : BinomialChange x y φ ν d e) (h : evalLP y Q = evalLP x P)
    (hd : d = 0) (n : E → ℤ) : P.coeff (φ n) ≠ 0 ↔ Q.coeff n ≠ 0 := by
  obtain ⟨N, T, hT, -, hsum⟩ := H.sum_choose_eq h
  have hpos : ∀ M : ℕ, ∑ i ∈ Finset.range T, (M.choose i : ℤ) ≠ 0 := fun M =>
    (lt_of_lt_of_le (by simp : (0 : ℤ) < (M.choose 0 : ℤ))
      (Finset.single_le_sum (f := fun i => (M.choose i : ℤ)) (fun i _ => by positivity)
        (Finset.mem_range.2 hT))).ne'
  have := hsum n
  simp only [H.step_eq_zero_iff.2 hd, nsmul_zero, add_zero, ← Finset.sum_mul] at this
  constructor
  · intro hP hQ
    rw [hQ, mul_zero] at this
    exact hP ((mul_eq_zero.1 this).resolve_left (hpos N))
  · intro hQ hP
    rw [hP, mul_zero] at this
    exact hQ ((mul_eq_zero.1 this.symm).resolve_left (hpos _))

/-- From every monomial of one polynomial one reaches a monomial of the other along the line;
its coefficient is the extreme one. -/
theorem exists_mem_support (H : BinomialChange x y φ ν d e) (h : evalLP y Q = evalLP x P)
    {n : E → ℤ} (hn : n ∈ Q.coeff.support) : ∃ i : ℕ, φ n - i • d ∈ P.coeff.support ∧
      (d ≠ 0 → P.coeff (φ n - i • d) = Q.coeff (n + i • e)) := by
  classical
  by_cases hd : d = 0
  · refine ⟨0, ?_, fun h => absurd hd h⟩
    simpa using (H.coeff_ne_zero_iff h hd n).2 (Finsupp.mem_support_iff.1 hn)
  have he : e ≠ 0 := fun he => hd (H.step_eq_zero_iff.1 he)
  have hinj := injective_nsmul n he
  have hfin := Set.Finite.preimage hinj.injOn Q.coeff.support.finite_toSet
  obtain ⟨i, hi, hmax⟩ := hfin.exists_maximal ⟨0, by simpa using hn⟩
  have heq : P.coeff (φ (n + i • e)) = Q.coeff (n + i • e) :=
    H.coeff_eq h _ (fun j hj => Or.inl (by
      rw [add_assoc, ← add_nsmul]
      by_contra hne
      have := hmax (Finsupp.mem_support_iff.2 hne) (by omega)
      omega)) (Or.inl hd)
  rw [H.shift_nsmul] at heq
  exact ⟨i, Finsupp.mem_support_iff.2 (heq ▸ Finsupp.mem_support_iff.1 hi), fun _ => heq⟩

/-- Upper bounds for the weights are transported to the corresponding tropical point, when the
weight does not increase along `d`. -/
theorem pairing_le (H : BinomialChange x y φ ν d e) (h : evalLP y Q = evalLP x P) {v v' : E → ℤ}
    (hv : ∀ n, pairing v' n = pairing v (φ n)) (hd : pairing v d ≤ 0) {t : ℤ}
    (ht : ∀ m ∈ P.coeff.support, pairing v m ≤ t) : ∀ n ∈ Q.coeff.support, pairing v' n ≤ t := by
  intro n hn
  obtain ⟨i, hi, -⟩ := H.exists_mem_support h hn
  have := ht _ hi
  rw [← natCast_zsmul, pairing_sub_right, pairing_smul_right, ← hv] at this
  nlinarith

end BinomialChange

end ConjectureProofs.FGDuality
