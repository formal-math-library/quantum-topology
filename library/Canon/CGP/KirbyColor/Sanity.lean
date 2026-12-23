/-
Tests for the Kirby colours of the unrolled quantum group of `sl(2)` and the constants `Δ₊`, `Δ₋`.
-/
import Canon.CGP.KirbyColor
import Canon.CGP.ModifiedDim.Sanity
import Canon.QuantumGroup.UnrolledSimple.Sanity
import Canon.QuantumGroup.UnrolledTwist
import Canon.Lemmas.CGP.KirbyColor

/-!
# Tests for `CGP.weightSet`, `CGP.kirbyColor`, `CGP.deltaPlus` and `CGP.deltaMinus`

* `H_r`: it has `r` elements, the integers between `1 - r` and `r - 1` of the parity of `r - 1`;
  it is symmetric; `H_2 = {-1, 1}`, `H_3 = {-2, 0, 2}`; `0` is not in `H_2` and `r` is not in
  `H_r`.
* `Ω_α`: the coefficient of `V_{α + k}` is `d(α + k)` and the other modules do not occur; for
  `α` not an integer exactly `r` modules occur; every module that occurs has the degree of `α`;
  a sum over `Ω_α` is the sum over `H_r` with the coefficients `d(α + k)`; `Ω_{α + 2}` and `Ω_α`
  differ in one module; the case `r = 2`; for the integer `α = 0` and `r = 2` the combination is
  zero.
* `Δ₊`, `Δ₋`: the three cases of formula (9) of Costantino, Geer and Patureau-Mirand; they are
  complex conjugate; they vanish exactly when `4` divides `r`; `Δ₊ Δ₋ = r⁴ / r'`; formula (6) of
  Blanchet, Costantino, Geer and Patureau-Mirand; they are quadratic Gauss sums; the values for
  `r = 1, 2, 3, 4, 6`; `Δ₊ ≠ Δ₋` for `r = 2`.
* The defining property: a circle with framing `-1` coloured by a Kirby colour around a strand
  coloured by a module `V_β` of the same degree is `Δ₋` times the twist of `V_β`; its mirror
  image, the circle with framing `+1` clasped with the inverse braidings, is `Δ₊` times the
  inverse of the twist; so is the circle with framing `+1` and the double braiding coloured by
  the Kirby colour of the opposite degree.
-/

namespace CGP

open Complex Finset QuantumGroup UnrolledSl2 CategoryTheory MonoidalCategory

/-! ### The set `H_r` -/

/-- `H_r` has `r` elements. -/
theorem card_weightSet (r : ℕ) : (weightSet r).card = r := by
  unfold weightSet
  rw [card_image_of_injective, card_range]
  intro a b h
  have h1 : (a : ℤ) = b := by
    simp only at h
    linarith
  exact_mod_cast h1

/-- `H_r` consists of the integers between `1 - r` and `r - 1` of the parity of `r - 1`. -/
theorem mem_weightSet_iff {r : ℕ} {k : ℤ} :
    k ∈ weightSet r ↔ 1 - (r : ℤ) ≤ k ∧ k ≤ r - 1 ∧ (2 : ℤ) ∣ k - (1 - r) := by
  unfold weightSet
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    refine ⟨by omega, by omega, ⟨j, by ring⟩⟩
  · rintro ⟨h1, h2, c, hc⟩
    refine ⟨c.toNat, ?_, ?_⟩
    · rw [mem_range]
      omega
    · have h3 : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
      rw [h3]
      omega

/-- `H_r` is symmetric. -/
theorem neg_mem_weightSet {r : ℕ} {k : ℤ} (hk : k ∈ weightSet r) : -k ∈ weightSet r := by
  rw [mem_weightSet_iff] at hk ⊢
  obtain ⟨h1, h2, c, hc⟩ := hk
  exact ⟨by omega, by omega, ⟨(r : ℤ) - 1 - c, by omega⟩⟩

/-- `H_2 = {-1, 1}`. -/
theorem weightSet_two : weightSet 2 = {-1, 1} := by decide

/-- `H_3 = {-2, 0, 2}`. -/
theorem weightSet_three : weightSet 3 = {-2, 0, 2} := by decide

/-- Non-example.  `0` is not in `H_2`: the elements of `H_r` have the parity of `r - 1`. -/
theorem zero_notMem_weightSet_two : (0 : ℤ) ∉ weightSet 2 := by decide

/-- Non-example.  `r` is not in `H_r`. -/
theorem cast_notMem_weightSet (r : ℕ) : (r : ℤ) ∉ weightSet r := by
  rw [mem_weightSet_iff]
  omega

/-! ### The Kirby colour `Ω_α` -/

/-- The coefficient of `V_{α + k}` in `Ω_α` is the modified dimension `d(α + k)`, for `k` in
`H_r`. -/
theorem kirbyColor_apply_typicalModule {r : ℕ} (hr : r ≠ 0) (α : ℂ) {k : ℤ}
    (hk : k ∈ weightSet r) :
    kirbyColor r α (typicalModule r (α + k)) = modifiedDim r (α + k) := by
  unfold kirbyColor
  rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem k hk, Finsupp.single_eq_same]
  intro l _ hl
  refine Finsupp.single_eq_of_ne fun h => hl ?_
  have h1 := typicalModule_injective hr h
  have h2 : ((l : ℤ) : ℂ) = k := by linear_combination (-1 : ℂ) * h1
  exact_mod_cast h2

/-- Every other module has coefficient `0` in `Ω_α`. -/
theorem kirbyColor_apply_eq_zero {r : ℕ} (α : ℂ) (U : WeightModuleB r)
    (hU : ∀ k ∈ weightSet r, U ≠ typicalModule r (α + k)) : kirbyColor r α U = 0 := by
  unfold kirbyColor
  rw [Finsupp.finsetSum_apply]
  exact sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (hU k hk)

/-- For `α` not an integer exactly `r` modules occur in `Ω_α`. -/
theorem card_support_kirbyColor {r : ℕ} (hr : r ≠ 0) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    (kirbyColor r α).support.card = r := by
  classical
  have hinj : Function.Injective fun k : ℤ => typicalModule r (α + k) := by
    intro k l h
    have h1 := typicalModule_injective hr h
    have h2 : ((k : ℤ) : ℂ) = l := by linear_combination h1
    exact_mod_cast h2
  have hsupp : (kirbyColor r α).support = (weightSet r).image fun k : ℤ => typicalModule r (α + k) := by
    ext U
    rw [Finsupp.mem_support_iff, mem_image]
    constructor
    · intro h
      by_contra hne
      exact h (kirbyColor_apply_eq_zero α U fun k hk hU => hne ⟨k, hk, hU.symm⟩)
    · rintro ⟨k, hk, rfl⟩
      rw [kirbyColor_apply_typicalModule hr α hk]
      refine modifiedDim_ne_zero hr (Or.inl fun n hn => hα (n - k) ?_)
      rw [Int.cast_sub, ← hn]
      ring
  rw [hsupp, card_image_of_injective _ hinj, card_weightSet]

/-- Every module that occurs in `Ω_α` has the degree of `α` in `ℂ / 2ℤ`. -/
theorem hasDegree_of_mem_support_kirbyColor {r : ℕ} (α : ℂ) {U : WeightModuleB r}
    (hU : U ∈ (kirbyColor r α).support) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk α) U := by
  rw [Finsupp.mem_support_iff] at hU
  by_contra hdeg
  refine hU (kirbyColor_apply_eq_zero α U fun k hk h => hdeg ?_)
  obtain ⟨j, -, rfl⟩ := mem_image.mp hk
  rw [h]
  have h1 := SimpleSanity.typicalModule_hasDegree r (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ))
  have h2 : (QuotientAddGroup.mk (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ) + r - 1) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk α := by
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-(j : ℤ), ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring
  rwa [h2] at h1

/-- The multilinear expansion: a sum over `Ω_α` of a function that is additive in the
coefficient is the sum over `k` in `H_r` of its values at the modules `V_{α + k}` with the
coefficients `d(α + k)`. -/
theorem kirbyColor_sum_eq_sum_weightSet {r : ℕ} (α : ℂ) {M : Type*} [AddCommMonoid M]
    (h : WeightModuleB r → ℂ → M) (h0 : ∀ U, h U 0 = 0)
    (hadd : ∀ U c₁ c₂, h U (c₁ + c₂) = h U c₁ + h U c₂) :
    (kirbyColor r α).sum h =
      ∑ k ∈ weightSet r, h (typicalModule r (α + k)) (modifiedDim r (α + k)) :=
  kirbyColor_sum α h h0 hadd

/-- The Kirby colours `Ω_{α + 2}` and `Ω_α` of one degree differ in one module:
`Ω_{α + 2} - Ω_α = d(α + 1 - r) (V_{α + r + 1} - V_{α + 1 - r})`. -/
theorem kirbyColor_add_two_sub {r : ℕ} (hr : r ≠ 0) (α : ℂ) :
    kirbyColor r (α + 2) - kirbyColor r α =
      Finsupp.single (typicalModule r (α + r + 1)) (modifiedDim r (α + 1 - r)) -
        Finsupp.single (typicalModule r (α + 1 - r)) (modifiedDim r (α + 1 - r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hd : modifiedDim (n + 1) (α + (n + 1 : ℕ) + 1) = modifiedDim (n + 1) (α + 1 - (n + 1 : ℕ)) := by
    have h1 := modifiedDim_add_cast_self hr (α + 1 - (n + 1 : ℕ))
    have h2 := modifiedDim_add_cast_self hr (α + 1 - (n + 1 : ℕ) + (n + 1 : ℕ))
    rw [h1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h2
    rw [← h2]
    congr 1
    ring
  set f : ℂ → (WeightModuleB (n + 1) →₀ ℂ) := fun x =>
    Finsupp.single (typicalModule (n + 1) x) (modifiedDim (n + 1) x) with hf
  have h1 : kirbyColor (n + 1) α = ∑ j ∈ range (n + 1), f (α + 1 - (n + 1 : ℕ) + 2 * j) := by
    unfold kirbyColor
    rw [sum_weightSet]
    refine sum_congr rfl fun j _ => ?_
    have e : α + ((1 - ((n + 1 : ℕ) : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ) = α + 1 - (n + 1 : ℕ) + 2 * j := by
      push_cast
      ring
    rw [e]
  have h2 : kirbyColor (n + 1) (α + 2) = ∑ j ∈ range (n + 1), f (α + 1 - (n + 1 : ℕ) + 2 * (j + 1 : ℕ)) := by
    unfold kirbyColor
    rw [sum_weightSet]
    refine sum_congr rfl fun j _ => ?_
    have e : α + 2 + ((1 - ((n + 1 : ℕ) : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ) =
        α + 1 - (n + 1 : ℕ) + 2 * (j + 1 : ℕ) := by
      push_cast
      ring
    rw [e]
  have h3 : Finsupp.single (typicalModule (n + 1) (α + (n + 1 : ℕ) + 1)) (modifiedDim (n + 1) (α + 1 - (n + 1 : ℕ))) =
      f (α + 1 - (n + 1 : ℕ) + 2 * (n + 1 : ℕ)) := by
    rw [← hd]
    have e : α + 1 - (n + 1 : ℕ) + 2 * (n + 1 : ℕ) = α + (n + 1 : ℕ) + 1 := by ring
    rw [e]
  have h4 : Finsupp.single (typicalModule (n + 1) (α + 1 - (n + 1 : ℕ))) (modifiedDim (n + 1) (α + 1 - (n + 1 : ℕ))) =
      f (α + 1 - (n + 1 : ℕ) + 2 * (0 : ℕ)) := by
    have e : α + 1 - (n + 1 : ℕ) + 2 * (0 : ℕ) = α + 1 - (n + 1 : ℕ) := by
      push_cast
      ring
    rw [e]
  rw [h1, h2, h3, h4, sum_range_succ (fun j : ℕ => f (α + 1 - (n + 1 : ℕ) + 2 * (j + 1 : ℕ))),
    sum_range_succ' (fun j : ℕ => f (α + 1 - (n + 1 : ℕ) + 2 * j))]
  abel

/-- For `r = 2`: `Ω_α = d(α - 1) V_{α - 1} + d(α + 1) V_{α + 1}`. -/
theorem kirbyColor_two (α : ℂ) :
    kirbyColor 2 α = Finsupp.single (typicalModule 2 (α - 1)) (modifiedDim 2 (α - 1)) +
      Finsupp.single (typicalModule 2 (α + 1)) (modifiedDim 2 (α + 1)) := by
  have h : weightSet 2 = {-1, 1} := by decide
  unfold kirbyColor
  rw [h, sum_pair (by decide)]
  have e : α + ((-1 : ℤ) : ℂ) = α - 1 := by
    push_cast
    ring
  have e' : α + ((1 : ℤ) : ℂ) = α + 1 := by push_cast; ring
  rw [e, e']

/-- For `r = 2` and `α` not an integer: `d(α + 1) = 1 / sin (π α / 2)` and
`d(α - 1) = -1 / sin (π α / 2)`. -/
theorem modifiedDim_two_add_one_sub_one {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim 2 (α + 1) = 1 / Complex.sin (Real.pi * α / 2) ∧
      modifiedDim 2 (α - 1) = -(1 / Complex.sin (Real.pi * α / 2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : ∀ n : ℤ, α + 1 ≠ n := by
    intro n hn
    refine hα (n - 1) ?_
    push_cast
    linear_combination hn
  have h2 : ∀ n : ℤ, α - 1 ≠ n := by
    intro n hn
    refine hα (n + 1) ?_
    push_cast
    linear_combination hn
  have hs : Complex.sin (Real.pi * α) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
    exact hα k (mul_left_cancel₀ hpi (by rw [hk]; ring))
  have hdouble : Complex.sin (Real.pi * α) =
      2 * Complex.sin (Real.pi * α / 2) * Complex.cos (Real.pi * α / 2) := by
    rw [← Complex.sin_two_mul]
    congr 1
    ring
  have hs2 : Complex.sin (Real.pi * α / 2) ≠ 0 := by
    intro h
    rw [hdouble, h] at hs
    simp at hs
  have hc2 : Complex.cos (Real.pi * α / 2) ≠ 0 := by
    intro h
    rw [hdouble, h] at hs
    simp at hs
  constructor
  · rw [modifiedDim_eq_sin_div_sin two_ne_zero h1]
    have e1 : (Real.pi : ℂ) * (α + 1) / (2 : ℕ) = Real.pi * α / 2 + Real.pi / 2 := by
      push_cast
      ring
    have e2 : (Real.pi : ℂ) * (α + 1) = Real.pi * α + Real.pi := by ring
    rw [e1, e2, Complex.sin_add_pi_div_two, Complex.sin_add_pi, hdouble]
    push_cast
    field_simp
  · rw [modifiedDim_eq_sin_div_sin two_ne_zero h2]
    have e1 : (Real.pi : ℂ) * (α - 1) / (2 : ℕ) = Real.pi * α / 2 - Real.pi / 2 := by
      push_cast
      ring
    have e2 : (Real.pi : ℂ) * (α - 1) = Real.pi * α - Real.pi := by ring
    rw [e1, e2, Complex.sin_sub_pi_div_two, Complex.sin_sub_pi, hdouble]
    push_cast
    field_simp

/-- For `r = 2` and `α` not an integer:
`Ω_α = (V_{α + 1} - V_{α - 1}) / sin (π α / 2)`. -/
theorem kirbyColor_two_of_not_int {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    kirbyColor 2 α =
      Finsupp.single (typicalModule 2 (α + 1)) (1 / Complex.sin (Real.pi * α / 2)) -
        Finsupp.single (typicalModule 2 (α - 1)) (1 / Complex.sin (Real.pi * α / 2)) := by
  obtain ⟨h1, h2⟩ := modifiedDim_two_add_one_sub_one hα
  rw [kirbyColor_two, h1, h2, Finsupp.single_neg]
  abel

/-- Non-example.  For the integer `α = 0` and `r = 2` the modules `V_{-1}` and `V_1` are not in
the domain of the modified dimension, both coefficients are `0`, and `Ω_0` is the zero
combination: it is not a Kirby colour. -/
theorem kirbyColor_two_zero : kirbyColor 2 0 = 0 := by
  have h1 : modifiedDim 2 (0 + ((-1 : ℤ) : ℂ)) = 0 := by
    rw [zero_add]
    exact modifiedDim_intCast_of_not_dvd two_ne_zero (-1) (by decide)
  have h2 : modifiedDim 2 (0 + ((1 : ℤ) : ℂ)) = 0 := by
    rw [zero_add]
    exact modifiedDim_intCast_of_not_dvd two_ne_zero 1 (by decide)
  have h : weightSet 2 = {-1, 1} := by decide
  unfold kirbyColor
  rw [h, sum_pair (by decide), h1, h2, Finsupp.single_zero, Finsupp.single_zero, add_zero]

/-! ### The constants `Δ₊` and `Δ₋` -/

/-- Formula (9) of Costantino, Geer and Patureau-Mirand: `Δ₋ = i (r q)^{3/2}` for `r ≡ 1`
modulo `4`, where `(r q)^{3/2} = r √r q^{3/2}`. -/
theorem deltaMinus_of_mod_four_eq_one {r : ℕ} (h : r % 4 = 1) :
    deltaMinus r = I * ((r : ℂ) * (Real.sqrt r : ℂ) * qPow r (3 / 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 4 * t + 1 := ⟨r / 4, by omega⟩
  exact deltaMinus_four_mul_add_one t

/-- Formula (9) of Costantino, Geer and Patureau-Mirand: `Δ₋ = (i - 1) (r q)^{3/2}` for `r ≡ 2`
modulo `4`. -/
theorem deltaMinus_of_mod_four_eq_two {r : ℕ} (h : r % 4 = 2) :
    deltaMinus r = (I - 1) * ((r : ℂ) * (Real.sqrt r : ℂ) * qPow r (3 / 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 4 * t + 2 := ⟨r / 4, by omega⟩
  exact deltaMinus_four_mul_add_two t

/-- Formula (9) of Costantino, Geer and Patureau-Mirand: `Δ₋ = -(r q)^{3/2}` for `r ≡ 3`
modulo `4`. -/
theorem deltaMinus_of_mod_four_eq_three {r : ℕ} (h : r % 4 = 3) :
    deltaMinus r = -((r : ℂ) * (Real.sqrt r : ℂ) * qPow r (3 / 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 4 * t + 3 := ⟨r / 4, by omega⟩
  exact deltaMinus_four_mul_add_three t

/-- `Δ₊` is the complex conjugate of `Δ₋`. -/
theorem conj_deltaMinus (r : ℕ) : (starRingEnd ℂ) (deltaMinus r) = deltaPlus r :=
  (deltaPlus_eq_conj_deltaMinus r).symm

/-- `Δ₋` vanishes exactly when `4` divides `r`. -/
theorem deltaMinus_eq_zero_iff (r : ℕ) : deltaMinus r = 0 ↔ 4 ∣ r := by
  refine ⟨fun h => ?_, deltaMinus_of_four_dvd⟩
  by_contra h4
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hs : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · positivity
    · exact hr'
  unfold deltaMinus at h
  rw [if_neg h4] at h
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr))
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'))
    (mul_ne_zero (QPow.ne_zero _ _) (Complex.exp_ne_zero _)) h

/-- `Δ₊` vanishes exactly when `4` divides `r`. -/
theorem deltaPlus_eq_zero_iff (r : ℕ) : deltaPlus r = 0 ↔ 4 ∣ r := by
  rw [← conj_deltaMinus, map_eq_zero, deltaMinus_eq_zero_iff]

/-- `Δ₊ Δ₋ = r⁴ / r'`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`. -/
theorem deltaPlus_mul_deltaMinus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    deltaPlus r * deltaMinus r = (r : ℂ) ^ 4 / (if Even r then (r : ℂ) / 2 else r) := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hs : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · positivity
    · exact hr'
  have hcast : (((if Even r then (r : ℝ) / 2 else r : ℝ)) : ℂ) = if Even r then (r : ℂ) / 2 else r := by
    split_ifs <;> push_cast <;> rfl
  have hsq : (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) *
      (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) = if Even r then (r : ℂ) / 2 else r := by
    rw [← ofReal_mul, Real.mul_self_sqrt hs.le, hcast]
  have hne : (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have hq : qPow r (-3 / 2) * qPow r (3 / 2) = 1 := by
    rw [← QPow.add]
    norm_num [QPow.zero]
  have he : cexp (-(I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) *
      cexp (I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  unfold deltaPlus deltaMinus
  rw [if_neg h4, if_neg h4, ← hsq]
  have e : ∀ P A B A' B' : ℂ, P * (A' * B') * (P * (A * B)) = P * P * ((A' * A) * (B' * B)) := by
    intros
    ring
  rw [e, hq, he]
  field_simp

/-- Formula (6) of Blanchet, Costantino, Geer and Patureau-Mirand: with `λ = √r' / r²`,
`λ Δ₊ = (λ Δ₋)⁻¹`. -/
theorem sqrt_div_sq_mul_deltaPlus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) / (r : ℂ) ^ 2 * deltaPlus r =
      ((Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) / (r : ℂ) ^ 2 * deltaMinus r)⁻¹ := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hs : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · positivity
    · exact hr'
  have hne : (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hq : qPow r (-3 / 2) = (qPow r (3 / 2))⁻¹ := by
    rw [← QPow.neg]
    apply QPow.congr
    ring
  unfold deltaPlus deltaMinus
  rw [if_neg h4, if_neg h4, hq, Complex.exp_neg]
  have hq0 := QPow.ne_zero r (3 / 2)
  have he0 := Complex.exp_ne_zero (I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)
  field_simp

/-- `Δ₋` is the quadratic Gauss sum `-r q ∑_{n < r} q ^ (-2 n (n + 1))`, for every `r ≥ 1`. -/
theorem deltaMinus_eq_gaussSum {r : ℕ} (hr : r ≠ 0) :
    deltaMinus r = -((r : ℂ) * qPow r 1 * ∑ n ∈ range r, qPow r (-(2 * (n : ℂ) * (n + 1)))) :=
  deltaMinus_eq_neg_mul_kirbyGauss hr

/-- `Δ₊` is the quadratic Gauss sum `-r q⁻¹ ∑_{n < r} q ^ (2 n (n + 1))`, for every `r ≥ 1`. -/
theorem deltaPlus_eq_gaussSum {r : ℕ} (hr : r ≠ 0) :
    deltaPlus r = -((r : ℂ) * qPow r (-1) * ∑ n ∈ range r, qPow r (2 * (n : ℂ) * (n + 1))) := by
  rw [deltaPlus_eq_conj_deltaMinus, deltaMinus_eq_gaussSum hr, map_neg, map_mul, map_mul,
    map_natCast, QPow.conj, map_one, map_sum (starRingEnd ℂ)]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [QPow.conj]
  apply QPow.congr
  rw [map_neg, map_mul, map_mul, map_add, map_natCast, map_ofNat, map_one, neg_neg]

/-- Value.  For `r = 1`, outside the range of the sources: `Δ₋ = 1`. -/
theorem deltaMinus_one : deltaMinus 1 = 1 := by
  have h := deltaMinus_four_mul_add_one 0
  have hq : qPow 1 (3 / 2) = -I := by
    have e : (Real.pi : ℂ) * I * (3 / 2) / ((1 : ℕ) : ℂ) = Real.pi * I + (Real.pi / 2 : ℝ) * I := by
      push_cast
      ring
    unfold qPow
    rw [e, Complex.exp_add, exp_pi_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  norm_num at h
  rw [h, hq]
  linear_combination -I_sq

/-- Value.  For `r = 2`: `Δ₋ = -4 i`. -/
theorem deltaMinus_two : deltaMinus 2 = -(4 * I) := by
  have h := deltaMinus_four_mul_add_two 0
  have hq : (Real.sqrt 2 : ℂ) * qPow 2 (3 / 2) = I - 1 := by
    rw [← sqrt_two_mul_exp_I_mul_three_mul_pi_div_four]
    unfold qPow
    congr 2
    push_cast
    ring
  norm_num at h
  rw [h]
  linear_combination (2 * (I - 1)) * hq + 2 * I_sq

/-- Value.  For `r = 2`: `Δ₊ = 4 i`. -/
theorem deltaPlus_two : deltaPlus 2 = 4 * I := by
  rw [deltaPlus_eq_conj_deltaMinus, deltaMinus_two, map_neg, map_mul, conj_I, map_ofNat]
  ring

/-- Value.  For `r = 3`: `Δ₋ = -3 √3 i`. -/
theorem deltaMinus_three : deltaMinus 3 = -(3 * (Real.sqrt 3 : ℂ) * I) := by
  have h := deltaMinus_four_mul_add_three 0
  have hq : qPow 3 (3 / 2) = I := by
    rw [← exp_I_mul_two_mul_pi_div_four]
    unfold qPow
    congr 1
    push_cast
    ring
  norm_num at h
  rw [h, hq]

/-- Value.  For `r = 3`: `Δ₊ = 3 √3 i`. -/
theorem deltaPlus_three : deltaPlus 3 = 3 * (Real.sqrt 3 : ℂ) * I := by
  rw [deltaPlus_eq_conj_deltaMinus, deltaMinus_three, map_neg, map_mul, map_mul, conj_I,
    conj_ofReal, map_ofNat]
  ring

/-- Value.  For `r = 4`, where the sources do not define the constants: `Δ₋ = 0`. -/
theorem deltaMinus_four : deltaMinus 4 = 0 := deltaMinus_of_four_dvd (dvd_refl 4)

/-- Value.  For `r = 6`: `Δ₋ = -12 √3`. -/
theorem deltaMinus_six : deltaMinus 6 = -(12 * (Real.sqrt 3 : ℂ)) := by
  have h := deltaMinus_four_mul_add_two 1
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hq : qPow 6 (3 / 2) = (Real.sqrt 2 : ℂ) / 2 * (1 + I) := by
    have e : (Real.pi : ℂ) * I * (3 / 2) / ((6 : ℕ) : ℂ) = (Real.pi / 4 : ℝ) * I := by
      push_cast
      ring
    unfold qPow
    rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have h6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  norm_num at h
  rw [h, hq, h6]
  linear_combination (-6 * (Real.sqrt 3 : ℂ)) * h2 + (3 * (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ)) * I_sq

/-- Non-example.  `Δ₊` and `Δ₋` are different numbers for `r = 2`. -/
theorem deltaPlus_two_ne_deltaMinus_two : deltaPlus 2 ≠ deltaMinus 2 := by
  rw [deltaPlus_two, deltaMinus_two]
  intro h
  have h1 : (8 : ℂ) * I = 0 := by linear_combination h
  exact mul_ne_zero (by norm_num) I_ne_zero h1

/-! ### The constants as scalars of framed circles -/

/-- The module `V_β` has the degree of `α` exactly when `β = α + 1 - r + 2 m` for an integer
`m`, that is, when `β - α` is in `H_r + 2 ℤ`. -/
theorem hasDegree_typicalModule_iff {r : ℕ} [NeZero r] (α β : ℂ) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β) ↔
      ∃ m : ℤ, β = α + (1 - r + 2 * m) := by
  constructor
  · intro h
    have h1 := h (β + r - 1)
      ((hasEigenvalue_highestWeightRep_H_iff _ _).2 ⟨⟨0, NeZero.pos r⟩, by simp⟩)
    rw [QuotientAddGroup.eq] at h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    refine ⟨-n, ?_⟩
    rw [zsmul_eq_mul] at hn
    push_cast
    linear_combination hn
  · rintro ⟨m, rfl⟩
    have h1 := SimpleSanity.typicalModule_hasDegree r (α + (1 - r + 2 * m))
    have h2 : (QuotientAddGroup.mk (α + (1 - r + 2 * m) + r - 1) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk α := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
    rwa [h2] at h1

/-- **The defining property of `Δ₋`.**  Let `α` be a complex number that is not an integer and
let `V_β` have the degree of the Kirby colour `Ω_α`.  A circle coloured by `Ω_α` with framing
`-1` (the double braiding with the strand, and the inverse of the twist on the circle) around a
strand coloured `V_β` acts on the strand as `Δ₋` times the twist of `V_β`.  For `r` divisible by
`4` both sides vanish. -/
theorem kirbyColor_sum_smul_rightPartialTrace_twist_inv {r : ℕ} [NeZero r] {α β : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (hβ : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β)) :
    ((kirbyColor r α).sum fun U c =>
      c • ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ (WeightModuleB.twist r).inv.app U)) =
      deltaMinus r • (WeightModuleB.twist r).hom.app (typicalModule r β) := by
  obtain ⟨m, hm⟩ := (hasDegree_typicalModule_iff α β).1 hβ
  exact WeightModuleB.kirbyColor_sum_smul_rightPartialTrace_eq_deltaMinus_smul
    (WeightModuleB.twist r) (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v)
    hα m hm

/-- **The defining property of `Δ₊`, with the inverse braidings.**  Let `α` be a complex number
that is not an integer and let `V_β` have the degree of the Kirby colour `Ω_α`.  A circle
coloured by `Ω_α` with framing `+1` (the inverse of the double braiding with the strand, and the
twist on the circle), the mirror image of the circle of `Δ₋`, around a strand coloured `V_β`
acts on the strand as `Δ₊` times the inverse of the twist of `V_β`. -/
theorem kirbyColor_sum_smul_rightPartialTrace_inv_twist {r : ℕ} [NeZero r] {α β : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (hβ : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β)) :
    ((kirbyColor r α).sum fun U c =>
      c • ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
        ((β_ U (typicalModule r β)).inv ≫ (β_ (typicalModule r β) U).inv ≫
          typicalModule r β ◁ (WeightModuleB.twist r).hom.app U)) =
      deltaPlus r • (WeightModuleB.twist r).inv.app (typicalModule r β) := by
  obtain ⟨m, hm⟩ := (hasDegree_typicalModule_iff α β).1 hβ
  exact WeightModuleB.kirbyColor_sum_smul_rightPartialTrace_inv_eq_deltaPlus_smul
    (WeightModuleB.twist r) (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v)
    hα m hm

/-- **The defining property of `Δ₊`, with the circle turned round.**  Let `α` be a complex
number that is not an integer and let `V_β` have the degree of `α`, opposite to the degree of
the Kirby colour `Ω_{-α}`.  A circle coloured by `Ω_{-α}` with framing `+1` (the double braiding
with the strand, and the twist on the circle) around a strand coloured `V_β` acts on the strand
as `Δ₊` times the inverse of the twist of `V_β`. -/
theorem kirbyColor_neg_sum_smul_rightPartialTrace_twist {r : ℕ} [NeZero r] {α β : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (hβ : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β)) :
    ((kirbyColor r (-α)).sum fun U c =>
      c • ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ (WeightModuleB.twist r).hom.app U)) =
      deltaPlus r • (WeightModuleB.twist r).inv.app (typicalModule r β) := by
  obtain ⟨m, hm⟩ := (hasDegree_typicalModule_iff α β).1 hβ
  exact WeightModuleB.kirbyColor_neg_sum_smul_rightPartialTrace_eq_deltaPlus_smul
    (WeightModuleB.twist r) (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v)
    hα m hm

end CGP
