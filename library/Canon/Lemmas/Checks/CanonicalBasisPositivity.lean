/-
The structure constants of Lusztig's canonical basis of the idempotented form of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# Positivity of Lusztig's canonical basis

What makes Lusztig's basis of `U̇(sl₂)` important, says Lauda, is that its structure constants are
Laurent polynomials in `q` with natural coefficients.  The proof turns neighbouring divided powers
`E^(a)` and `F^(b)` round, always in the direction in which the coefficients are positive.

## Main results

* `Checks.CanonicalBasisPositivity.mul_mem_span`: the product of two elements of the canonical
  basis is a combination of elements of the basis with coefficients in `ℕ[q, q⁻¹]`.
-/

namespace Checks.CanonicalBasisPositivity

open QuantumGroup QuantumGroup.Sl2Dot QuantumGroup.IdemSl2

/-- The Laurent polynomials in `q` with natural coefficients, as a set of rational functions. -/
noncomputable abbrev positive : Subsemiring (RatFunc ℚ) :=
  Subsemiring.closure {q, q⁻¹}

/-- The powers of `q`, with positive or negative exponent, have natural coefficients. -/
theorem zpow_mem (k : ℤ) : ((qUnit ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ positive := by
  have h₁ : q ∈ positive := Subsemiring.subset_closure (Or.inl rfl)
  have h₂ : q⁻¹ ∈ positive := Subsemiring.subset_closure (Or.inr rfl)
  rw [Units.val_zpow_eq_zpow_val, val_qUnit]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_mem h₁ n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem h₂ n

/-- The quantum binomial coefficients have natural coefficients as Laurent polynomials in `q`. -/
theorem qBinomial_mem (n k : ℕ) : qBinomial qUnit n k ∈ positive := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [qBinomial_zero_right]; exact one_mem _
    | succ k => rw [qBinomial_eq_zero_of_lt qUnit (Nat.succ_pos k)]; exact zero_mem _
  | succ n ih =>
    cases k with
    | zero => rw [qBinomial_zero_right]; exact one_mem _
    | succ k =>
      rw [qBinomial_succ_succ]
      exact add_mem (mul_mem (zpow_mem _) (ih _)) (mul_mem (zpow_mem _) (ih _))

/-- The binomial coefficients with a natural number on top are positive. -/
theorem qBinom_mem {m : ℤ} (hm : 0 ≤ m) (j : ℕ) : qBinom q m j ∈ positive := by
  lift m to ℕ using hm
  have : qBinom q (m : ℤ) j = qBinomial qUnit m j := by
    induction j with
    | zero => rw [qBinom_zero, qBinomial_zero_right]
    | succ j ih =>
      have hq : ∀ i : ℕ, qNum q ((i : ℤ) + 1) ≠ 0 := fun i => qNum_q_ne_zero (by omega)
      have h := qBinom_succ_mul q hq (m : ℤ) j
      rw [ih, ← qInt_qUnit, ← qInt_qUnit] at h
      apply mul_right_cancel₀ (hq j)
      rw [← qInt_qUnit, h, mul_comm, ← qInt_mul_qBinomial_succ qUnit m j, mul_comm]
  exact this ▸ qBinomial_mem m j

/-- The divided power `E^(a)`. -/
noncomputable abbrev e (a : ℕ) : Uext := dividedPowerB qUnit E a

/-- The divided power `F^(b)`. -/
noncomputable abbrev f (b : ℕ) : Uext := dividedPowerB qUnit F b

/-- The product of two divided powers of `E` is a divided power times a quantum binomial
coefficient. -/
theorem e_mul_e (a b : ℕ) : e a * e b = qBinomial qUnit (a + b) a • e (a + b) :=
  dividedPower_mul_dividedPower qUnit E (by rw [qFactorial_qUnit]; exact qFact_q_ne_zero _)

/-- The product of two divided powers of `F` is a divided power times a quantum binomial
coefficient. -/
theorem f_mul_f (a b : ℕ) : f a * f b = qBinomial qUnit (a + b) a • f (a + b) :=
  dividedPower_mul_dividedPower qUnit F (by rw [qFactorial_qUnit]; exact qFact_q_ne_zero _)

/-- On the idempotent `1_n`, a divided power of `E` times one of `F` is a combination of products in
the other order. -/
theorem e_mul_f_mul_idem (a b : ℕ) (n : ℤ) : e a * f b * idem n =
    ∑ j ∈ Finset.range (min a b + 1),
      qBinom q (a - b + n) j • (f (b - j) * e (a - j) * idem n) := by
  simp only [divPow_eq]
  exact rels.divPow_e_mul_divPow_f_mul_p q_ne_zero q_sub_inv_ne_zero
    (fun i => qNum_q_ne_zero (by omega)) a b n

/-- On the idempotent `1_n`, a divided power of `F` times one of `E` is a combination of products in
the other order. -/
theorem f_mul_e_mul_idem (b a : ℕ) (n : ℤ) : f b * e a * idem n =
    ∑ j ∈ Finset.range (min b a + 1),
      qBinom q (b - a - n) j • (e (a - j) * f (b - j) * idem n) := by
  simp only [divPow_eq]
  exact rels.divPow_f_mul_divPow_e_mul_p q_ne_zero q_sub_inv_ne_zero
    (fun i => qNum_q_ne_zero (by omega)) b a n

/-- The elements of the canonical basis in the unital algebra around `U̇`. -/
def basis : Set Uext :=
  {x | ∃ (a b : ℕ) (n : ℤ), n ≤ b - a ∧ x = e a * f b * idem n} ∪
    {x | ∃ (a b : ℕ) (n : ℤ), b - a ≤ n ∧ x = f b * e a * idem n}

/-- The combinations of elements of the basis with coefficients in `ℕ[q, q⁻¹]`. -/
noncomputable abbrev cone : Submodule positive Uext := Submodule.span positive basis

/-- The cone of positive combinations is closed under multiplication by elements of `ℕ[q, q⁻¹]`. -/
theorem smul_mem {c : RatFunc ℚ} (hc : c ∈ positive) {x : Uext} (hx : x ∈ cone) : c • x ∈ cone :=
  cone.smul_mem ⟨c, hc⟩ hx

/-- Every `E^(a) F^(b) 1_n` is a positive combination of elements of the basis. -/
theorem e_f_mem (a b : ℕ) (n : ℤ) : e a * f b * idem n ∈ cone := by
  rcases le_total n (b - a) with h | h
  · exact Submodule.subset_span (Or.inl ⟨a, b, n, h, rfl⟩)
  · rw [e_mul_f_mul_idem]
    refine sum_mem fun j hj => smul_mem (qBinom_mem (by omega) j)
      (Submodule.subset_span (Or.inr ⟨a - j, b - j, n, ?_, rfl⟩))
    have := Finset.mem_range.1 hj
    omega

/-- Every `F^(b) E^(a) 1_n` is a positive combination of elements of the basis. -/
theorem f_e_mem (a b : ℕ) (n : ℤ) : f b * e a * idem n ∈ cone := by
  rcases le_total ((b : ℤ) - a) n with h | h
  · exact Submodule.subset_span (Or.inr ⟨a, b, n, h, rfl⟩)
  · rw [f_mul_e_mul_idem]
    refine sum_mem fun j hj => smul_mem (qBinom_mem (by omega) j)
      (Submodule.subset_span (Or.inl ⟨a - j, b - j, n, ?_, rfl⟩))
    have := Finset.mem_range.1 hj
    omega

/-- The words `E^(a) F^(b) E^(c) F^(d) 1_m` in which `F^(b)` and `E^(c)` can be turned round with
positive coefficients. -/
theorem e_f_e_f_mem (a b c d : ℕ) (m : ℤ) (h : 0 ≤ (b : ℤ) - c - (m - 2 * d)) :
    e a * (f b * e c * (f d * idem m)) ∈ cone := by
  rw [divPow_F_mul_idem, ← mul_assoc (f b * e c), f_mul_e_mul_idem, Finset.sum_mul,
    Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_mul_assoc, mul_assoc _ (idem _), ← divPow_F_mul_idem, ← mul_assoc,
    mul_assoc (e (c - j)), mul_smul_comm, ← mul_assoc, ← mul_assoc, e_mul_e, f_mul_f]
  simp only [smul_mul_assoc, mul_smul_comm]
  exact smul_mem (qBinom_mem h j) (smul_mem (qBinomial_mem _ _) (smul_mem (qBinomial_mem _ _)
    (e_f_mem _ _ _)))

/-- The words `F^(b) E^(a) F^(d) E^(c) 1_m` in which `E^(a)` and `F^(d)` can be turned round with
positive coefficients. -/
theorem f_e_f_e_mem (b a d c : ℕ) (m : ℤ) (h : 0 ≤ (a : ℤ) - d + (m + 2 * c)) :
    f b * (e a * f d * (e c * idem m)) ∈ cone := by
  rw [divPow_E_mul_idem, ← mul_assoc (e a * f d), e_mul_f_mul_idem, Finset.sum_mul,
    Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_mul_assoc, mul_assoc _ (idem _), ← divPow_E_mul_idem, ← mul_assoc,
    mul_assoc (f (d - j)), mul_smul_comm, ← mul_assoc, ← mul_assoc, f_mul_f, e_mul_e]
  simp only [smul_mul_assoc, mul_smul_comm]
  exact smul_mem (qBinom_mem h j) (smul_mem (qBinomial_mem _ _) (smul_mem (qBinomial_mem _ _)
    (f_e_mem _ _ _)))

/-- The words `E^(a) F^(b) E^(c) 1_m` in which two neighbours can be turned round with positive
coefficients. -/
theorem e_f_e_mem (a b c : ℕ) (m : ℤ)
    (h : 0 ≤ (b : ℤ) - c - m ∨ 0 ≤ (a : ℤ) - b + (m + 2 * c)) :
    e a * (f b * (e c * idem m)) ∈ cone := by
  rcases h with h | h
  · simpa only [f, divPow_zero, one_mul, mul_assoc] using e_f_e_f_mem a b c 0 m (by simpa using h)
  · simpa only [f, divPow_zero, one_mul, mul_assoc] using f_e_f_e_mem 0 a b c m h

/-- The words `F^(b) E^(a) F^(d) 1_m` in which two neighbours can be turned round with positive
coefficients. -/
theorem f_e_f_mem (b a d : ℕ) (m : ℤ)
    (h : 0 ≤ (b : ℤ) - a - (m - 2 * d) ∨ 0 ≤ (a : ℤ) - d + m) :
    f b * (e a * (f d * idem m)) ∈ cone := by
  rcases h with h | h
  · simpa only [e, divPow_zero, one_mul, mul_assoc] using e_f_e_f_mem 0 b a d m h
  · simpa only [e, divPow_zero, one_mul, mul_assoc] using f_e_f_e_mem b a d 0 m (by simpa using h)

/-- The idempotent `1_n` on the left of `E^(c) F^(d) 1_m` changes nothing if `n` is the weight that
the word leads to, and gives zero otherwise. -/
theorem idem_mul_e_f (n : ℤ) (c d : ℕ) (m : ℤ) : idem n * (e c * f d * idem m) =
    if n = m - 2 * d + 2 * c then e c * f d * idem m else 0 := by
  rw [mul_assoc, divPow_F_mul_idem, ← mul_assoc (e c), divPow_E_mul_idem, mul_assoc,
    ← mul_assoc (idem n)]
  split_ifs with h
  · rw [h, rels.p_mul_self]
  · rw [rels.p_mul_p_of_ne h, zero_mul]

/-- The idempotent `1_n` on the left of `F^(d) E^(c) 1_m` changes nothing if `n` is the weight that
the word leads to, and gives zero otherwise. -/
theorem idem_mul_f_e (n : ℤ) (d c : ℕ) (m : ℤ) : idem n * (f d * e c * idem m) =
    if n = m + 2 * c - 2 * d then f d * e c * idem m else 0 := by
  rw [mul_assoc, divPow_E_mul_idem, ← mul_assoc (f d), divPow_F_mul_idem, mul_assoc,
    ← mul_assoc (idem n)]
  split_ifs with h
  · rw [h, rels.p_mul_self]
  · rw [rels.p_mul_p_of_ne h, zero_mul]

/-- The product of two elements of the canonical basis is a positive combination of elements of the
basis. -/
theorem mul_mem_cone {x y : Uext} (hx : x ∈ basis) (hy : y ∈ basis) : x * y ∈ cone := by
  rcases hx with ⟨a, b, n, hn, rfl⟩ | ⟨a, b, n, hn, rfl⟩ <;>
    rcases hy with ⟨c, d, m, hm, rfl⟩ | ⟨c, d, m, hm, rfl⟩
  · rw [mul_assoc, idem_mul_e_f, mul_ite, mul_zero]
    split_ifs with h
    · simpa only [mul_assoc] using e_f_e_f_mem a b c d m (by omega)
    · exact zero_mem _
  · rw [mul_assoc, idem_mul_f_e, mul_ite, mul_zero]
    split_ifs with h
    · rw [mul_assoc (f d), mul_assoc (e a), ← mul_assoc (f b), f_mul_f, smul_mul_assoc,
        mul_smul_comm]
      exact smul_mem (qBinomial_mem _ _) (e_f_e_mem a (b + d) c m (by omega))
    · exact zero_mem _
  · rw [mul_assoc, idem_mul_e_f, mul_ite, mul_zero]
    split_ifs with h
    · rw [mul_assoc (e c), mul_assoc (f b), ← mul_assoc (e a), e_mul_e, smul_mul_assoc,
        mul_smul_comm]
      exact smul_mem (qBinomial_mem _ _) (f_e_f_mem b (a + c) d m (by omega))
    · exact zero_mem _
  · rw [mul_assoc, idem_mul_f_e, mul_ite, mul_zero]
    split_ifs with h
    · simpa only [mul_assoc] using f_e_f_e_mem b a d c m (by omega)
    · exact zero_mem _

/-- **Positivity of Lusztig's canonical basis**: the product of two elements of the basis is a
combination of elements of the basis with coefficients in `ℕ[q, q⁻¹]`. -/
theorem mul_mem_span {x y : integralForm} (hx : x ∈ canonicalBasis) (hy : y ∈ canonicalBasis) :
    ((x * y : integralForm) : Udot) ∈
      Submodule.span positive ((↑) '' canonicalBasis : Set Udot) := by
  let L : Udot →ₗ[positive] Uext := (Udot.incl : Udot →ₗ[RatFunc ℚ] Uext).restrictScalars positive
  have hc : cone ≤ (Submodule.span positive ((↑) '' canonicalBasis : Set Udot)).map L := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ (⟨a, b, n, h, rfl⟩ | ⟨a, b, n, h, rfl⟩)
    · exact ⟨_, ⟨divEF a b n, Or.inl ⟨a, b, n, h, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨divFE a b n, Or.inr ⟨a, b, n, h, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨z, hz, h⟩ := hc (mul_mem_cone hx hy)
  obtain rfl := Udot.incl_injective (h.trans (map_mul Udot.incl (x : Udot) (y : Udot)).symm)
  exact hz

end Checks.CanonicalBasisPositivity
