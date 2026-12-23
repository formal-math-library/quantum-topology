import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwinForm

/-!
# The q-series of the tree of two stars

The q-series of the tree, for the label with all entries `1`, is computed below a bound that grows
with the weight `r` of the last leaf.  There it is, up to a sign and a shift of the exponent, the
product of `q^{-1/2} - q^{1/2}` with the series `¼ ∑ q^{(Y² + 5) / 12}` over the integers `Y` prime
to `6`; it begins with the coefficient `½`.

## Main results

* `Disproofs.GukovManolescu.zhatCoeff_twinGraph_eq`

Lemma-level file: no notion of the library is defined here.
-/

open Matrix Plumbing

noncomputable section

namespace Disproofs.GukovManolescu

open scoped LaurentPolynomial in
open LaurentPolynomial in
/-- The coefficients of a vertex with three edges at even labels. -/
theorem vertexCoeff_three_of_even {l : ℤ} (hl : Even l) : vertexCoeff 3 l = 0 := by
  obtain ⟨j, rfl⟩ := hl
  have hn : ∀ Y : LaurentSeries ℚ, (-Y)⁻¹ = -Y⁻¹ := fun Y => inv_neg
  rw [vertexCoeff, show 2 - 3 = 0 from rfl, pow_zero, show 3 - 2 = 1 from rfl, pow_one,
    balancedExpansion, map_one, map_one, map_one, invert_T_sub_T, map_neg,
    one_div, one_div, hn, HahnSeries.coeff_neg, coeff_inv_expansionAtOrigin_T_sub_T,
    coeff_inv_expansionAtOrigin_T_sub_T]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The product of the vertex coefficients of the tree of two stars. -/
def twinProduct (l : Fin 8 → ℤ) : ℚ :=
  ∏ v, vertexCoeff (![3, 3, 1, 1, 3, 1, 1, 1] v) (l v)

/-- A vector with a product other than `0` has odd entries, `±1` at the leaves. -/
theorem odd_of_twinProduct_ne_zero {l : Fin 8 → ℤ} (h : twinProduct l ≠ 0) :
    (Odd (l 0) ∧ Odd (l 1) ∧ Odd (l 4)) ∧ (l 2 = 1 ∨ l 2 = -1) ∧ (l 3 = 1 ∨ l 3 = -1) ∧
      (l 5 = 1 ∨ l 5 = -1) ∧ (l 6 = 1 ∨ l 6 = -1) ∧ (l 7 = 1 ∨ l 7 = -1) := by
  have hne : ∀ v, vertexCoeff (![3, 3, 1, 1, 3, 1, 1, 1] v) (l v) ≠ 0 := fun v hv =>
    h (Finset.prod_eq_zero (Finset.mem_univ v) hv)
  have h3 : ∀ z : ℤ, vertexCoeff 3 z ≠ 0 → Odd z := fun z hz =>
    (Int.even_or_odd z).resolve_left fun he => hz (vertexCoeff_three_of_even he)
  have h1 : ∀ z : ℤ, vertexCoeff 1 z ≠ 0 → z = 1 ∨ z = -1 := fun z hz => by
    rw [vertexCoeff_one] at hz
    by_contra hcon
    rw [not_or] at hcon
    exact hz (by rw [if_neg hcon.1, if_neg hcon.2, sub_zero])
  exact ⟨⟨h3 _ (hne 0), h3 _ (hne 1), h3 _ (hne 4)⟩, h1 _ (hne 2), h1 _ (hne 3), h1 _ (hne 5),
    h1 _ (hne 6), h1 _ (hne 7)⟩

/-- The q-series of the tree of two stars as a sum over all integer vectors. -/
theorem zhatCoeff_twinGraph (r : ℕ) (e : ℚ) : (twinGraph r).zhatCoeff 1 e =
    (-1) ^ ((twinGraph r).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
      ∑ᶠ l : Fin 8 → ℤ, if (twinGraph r).zhatExponent l = e then twinProduct l else 0 := by
  have hdet := linkingMatrix_mul_twinInverse r
  have hdet' : twinInverse r * (twinGraph r).linkingMatrix = 1 := mul_eq_one_comm.1 hdet
  set M := (twinGraph r).linkingMatrix with hM
  set F : (Fin 8 → ℤ) → ℚ := fun l =>
    if (twinGraph r).zhatExponent l = e then twinProduct l else 0 with hF
  set g : (Fin 8 → ℤ) → Fin 8 → ℤ := fun n => 1 + 2 • M.mulVec n with hg
  have hinj : Function.Injective g := fun n n' h => by
    have h1 : M.mulVec n = M.mulVec n' := by
      have := add_left_cancel h
      exact funext fun i => by simpa using congrFun this i
    have h2 := congrArg (twinInverse r).mulVec h1
    rwa [mulVec_mulVec, mulVec_mulVec, hdet', one_mulVec, one_mulVec] at h2
  have hsupp : Function.support F ⊆ Set.range g := fun l hl => by
    have hw : twinProduct l ≠ 0 := fun h => hl (by simp [hF, h])
    obtain ⟨⟨h0, h1, h4⟩, h2, h3, h5, h6, h7⟩ := odd_of_twinProduct_ne_zero hw
    have hodd : ∀ v, ∃ k, l v = 1 + 2 * k := fun v => by
      have : Odd (l v) := by
        fin_cases v
        · exact h0
        · exact h1
        · rcases h2 with h | h <;> simp [h]
        · rcases h3 with h | h <;> simp [h]
        · exact h4
        · rcases h5 with h | h <;> simp [h]
        · rcases h6 with h | h <;> simp [h]
        · rcases h7 with h | h <;> simp [h]
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    choose k hk using hodd
    refine ⟨(twinInverse r).mulVec k, ?_⟩
    rw [hg]
    simp only
    rw [mulVec_mulVec, hdet, one_mulVec]
    exact funext fun v => by simp [hk v]
  have h : ∑ᶠ l, F l = ∑ᶠ n, F (g n) := by
    rw [← finsum_mem_range hinj, finsum_mem_def, Set.indicator_eq_self.2 hsupp]
  rw [h, Graph.zhatCoeff]
  congr 1
  refine finsum_congr fun n => ?_
  simp only [hF, hg, twinProduct, degree_twinGraph]
  rfl

/-- The coefficient of `q ^ z` in the series `¼ ∑ q^{(Y² + 5) / 12}` over the integers `Y` prime
to `6`. -/
def thetaCoeff (z : ℚ) : ℚ :=
  ∑ᶠ Y : ℤ, if Y % 2 = 1 ∧ Y % 3 ≠ 0 ∧ (Y : ℚ) ^ 2 + 5 = 12 * z then 1 / 4 else 0

/-- Below a bound that grows with `r` the terms of the q-series have `X = ±1`. -/
theorem eq_one_or_neg_one_of_zhatExponent {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1)
    {l : Fin 8 → ℤ} (hl : twinProduct l ≠ 0)
    (he : (twinGraph r).zhatExponent l = (twinGraph r).zhatExponent 0 + r / 4 + y) {X Y Z : ℤ}
    (hY : Y = 6 * l 1 + 3 * l 2 + 2 * l 3) (hZ : Z = 6 * l 4 + 3 * l 5 + 2 * l 6)
    (hX : X = l 0 + Y + Z) :
    (X = 1 ∨ X = -1) ∧ (Y : ℚ) ^ 2 + (Z : ℚ) ^ 2 + 10 = 24 * y + 12 * (l 7 * X) := by
  obtain ⟨⟨h0, h1, h4⟩, h2, h3, h5, h6, h7⟩ := odd_of_twinProduct_ne_zero hl
  rw [zhatExponent_twinGraph r l hY hZ hX] at he
  have hsq : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → z ^ 2 = 1 := fun h => by
    rcases h with h | h <;> rw [h] <;> norm_num
  rw [hsq h2, hsq h3, hsq h5, hsq h6] at he
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hYo : Y ≠ 0 := by omega
  have hZo : Z ≠ 0 := by omega
  have hXo : ∃ k, X = 2 * k + 1 := by
    obtain ⟨a, ha⟩ := h0
    rcases h2 with h2 | h2 <;> rcases h5 with h5 | h5
    · exact ⟨a + 3 * l 1 + l 3 + 3 * l 4 + l 6 + 3, by rw [hX, hY, hZ, ha, h2, h5]; ring⟩
    · exact ⟨a + 3 * l 1 + l 3 + 3 * l 4 + l 6, by rw [hX, hY, hZ, ha, h2, h5]; ring⟩
    · exact ⟨a + 3 * l 1 + l 3 + 3 * l 4 + l 6, by rw [hX, hY, hZ, ha, h2, h5]; ring⟩
    · exact ⟨a + 3 * l 1 + l 3 + 3 * l 4 + l 6 - 3, by rw [hX, hY, hZ, ha, h2, h5]; ring⟩
  have hX1 : X = 1 ∨ X = -1 := by
    by_contra hcon
    have hX3 : 3 ≤ |X| := by
      obtain ⟨k, hk⟩ := hXo
      rcases le_total 0 X with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hlX : l 7 * X ≤ |X| := by
      rcases h7 with h | h <;> rw [h]
      · rw [one_mul]; exact le_abs_self X
      · rw [neg_one_mul]; exact neg_le_abs X
    have hsqX : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
    have hY1 : 0 < Y ^ 2 := by positivity
    have hZ1 : 0 < Z ^ 2 := by positivity
    have key : 9 * (r : ℤ) - 6 ≤ r * X ^ 2 - 2 * l 7 * X := by
      rw [hsqX]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') (sub_nonneg.2 (show 9 ≤ |X| ^ 2 by nlinarith))]
    have key' : ((9 * (r : ℤ) - 6 : ℤ) : ℚ) ≤ ((r * X ^ 2 - 2 * l 7 * X : ℤ) : ℚ) :=
      Int.cast_le.2 key
    have hYZ : ((12 : ℤ) : ℚ) ≤ ((Y ^ 2 + Z ^ 2 + 3 * (1 + 1) + 2 * (1 + 1) : ℤ) : ℚ) :=
      Int.cast_le.2 (by linarith)
    push_cast at key' hYZ he
    linarith
  refine ⟨hX1, ?_⟩
  have : (X : ℚ) ^ 2 = 1 := by exact_mod_cast hsq hX1
  push_cast at he
  rw [this] at he
  linarith

/-- The product of the vertex coefficients, written out. -/
theorem twinProduct_eq (l : Fin 8 → ℤ) : twinProduct l =
    vertexCoeff 3 (l 0) * vertexCoeff 3 (l 1) * vertexCoeff 1 (l 2) * vertexCoeff 1 (l 3) *
      vertexCoeff 3 (l 4) * vertexCoeff 1 (l 5) * vertexCoeff 1 (l 6) * vertexCoeff 1 (l 7) :=
  Fin.prod_univ_eight _

/-- The product of the vertex coefficients at a vector with opposite entries on the two stars. -/
theorem twinProduct_of_neg {l : Fin 8 → ℤ} (h0 : l 0 = 1 ∨ l 0 = -1) (h1 : Odd (l 1))
    (h2 : l 2 = 1 ∨ l 2 = -1) (h3 : l 3 = 1 ∨ l 3 = -1) (h7 : l 7 = 1 ∨ l 7 = -1)
    (h4 : l 4 = -l 1) (h5 : l 5 = -l 2) (h6 : l 6 = -l 3) :
    twinProduct l = l 0 * l 7 / 8 := by
  have hv : ∀ z : ℤ, (z = 1 ∨ z = -1) → vertexCoeff 1 z = z := fun z hz => by
    rcases hz with h | h <;> rw [h, vertexCoeff_one] <;> norm_num
  have hv3 : vertexCoeff 3 (l 0) = -(l 0 : ℚ) / 2 := by
    rcases h0 with h | h <;> rw [h, vertexCoeff_three (by decide)] <;> norm_num
  have hsq : vertexCoeff 3 (l 1) * vertexCoeff 3 (l 1) = 1 / 4 := by
    rw [vertexCoeff_three h1]
    split_ifs <;> norm_num
  have h2' : (l 2 : ℚ) * l 2 = 1 := by rcases h2 with h | h <;> rw [h] <;> norm_num
  have h3' : (l 3 : ℚ) * l 3 = 1 := by rcases h3 with h | h <;> rw [h] <;> norm_num
  rw [twinProduct_eq, h4, h5, h6, vertexCoeff_neg, vertexCoeff_neg, vertexCoeff_neg, hv3, hv _ h2,
    hv _ h3, hv _ h7]
  linear_combination (l 0 * l 7 / 2 * (l 2 * l 2) * (l 3 * l 3) : ℚ) * hsq +
    (l 0 * l 7 / 8 * (l 3 * l 3) : ℚ) * h2' + (l 0 * l 7 / 8 : ℚ) * h3'

/-- The series `¼ ∑ q^{(Y² + 5) / 12}` as a finite sum. -/
theorem thetaCoeff_eq_sum {z : ℚ} {N : ℕ} (hN : 12 * z ≤ N) : thetaCoeff z =
    ∑ Y ∈ Finset.Icc (-N : ℤ) N,
      if Y % 2 = 1 ∧ Y % 3 ≠ 0 ∧ (Y : ℚ) ^ 2 + 5 = 12 * z then (1 / 4 : ℚ) else 0 := by
  refine finsum_eq_sum_of_support_subset _ fun Y hY => ?_
  have h : Y % 2 = 1 ∧ Y % 3 ≠ 0 ∧ (Y : ℚ) ^ 2 + 5 = 12 * z := by
    by_contra h
    exact hY (if_neg h)
  have h2 : ((Y ^ 2 : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by push_cast; linarith [h.2.2]
  have h3 : Y ^ 2 ≤ N := Int.cast_le.1 h2
  rw [Finset.coe_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The summand of the q-series of the tree of two stars, at the exponent `r / 4 + y` above the
constant. -/
def twinTerm (r : ℕ) (y : ℚ) (l : Fin 8 → ℤ) : ℚ :=
  if (twinGraph r).zhatExponent l = (twinGraph r).zhatExponent 0 + r / 4 + y then twinProduct l
  else 0

/-- A summand other than `0` has its exponent and a product other than `0`. -/
theorem of_twinTerm_ne_zero {r : ℕ} {y : ℚ} {l : Fin 8 → ℤ} (hl : twinTerm r y l ≠ 0) :
    twinProduct l ≠ 0 ∧
      (twinGraph r).zhatExponent l = (twinGraph r).zhatExponent 0 + r / 4 + y := by
  have he : (twinGraph r).zhatExponent l = (twinGraph r).zhatExponent 0 + r / 4 + y := by
    by_contra h
    exact hl (if_neg h)
  exact ⟨fun h => hl (by rw [twinTerm, if_pos he, h]), he⟩

/-- The variables of the stars are bounded in terms of the exponent. -/
theorem bounds_of_twinTerm_ne_zero {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) {N : ℕ}
    (hN : 24 * y + 12 ≤ N) {l : Fin 8 → ℤ} (hl : twinTerm r y l ≠ 0) {X Y Z : ℤ}
    (hY : Y = 6 * l 1 + 3 * l 2 + 2 * l 3) (hZ : Z = 6 * l 4 + 3 * l 5 + 2 * l 6)
    (hX : X = l 0 + Y + Z) :
    (X = 1 ∨ X = -1) ∧ (-N ≤ Y ∧ Y ≤ N) ∧ (-N ≤ Z ∧ Z ≤ N) := by
  obtain ⟨hw, he⟩ := of_twinTerm_ne_zero hl
  obtain ⟨hX1, hYZ⟩ := eq_one_or_neg_one_of_zhatExponent hr hy hw he hY hZ hX
  have h7 := (odd_of_twinProduct_ne_zero hw).2.2.2.2.2
  have h1 : (l 7 * X : ℚ) ≤ 1 := by
    rcases hX1 with h | h <;> rcases h7 with h' | h' <;> rw [h, h'] <;> norm_num
  have h2 : ((Y ^ 2 + Z ^ 2 : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : Y ^ 2 + Z ^ 2 ≤ N := Int.cast_le.1 h2
  exact ⟨hX1, ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- Only finitely many summands are not `0`. -/
theorem finite_support_twinTerm {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) :
    (Function.support (twinTerm r y)).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (24 * y + 12)
  refine (Set.finite_Icc (fun _ => -(2 * N + 6) : Fin 8 → ℤ) fun _ => 2 * N + 6).subset
    fun l hl => ?_
  obtain ⟨hX1, ⟨hY1, hY2⟩, hZ1, hZ2⟩ := bounds_of_twinTerm_ne_zero hr hy hN hl rfl rfl rfl
  obtain ⟨-, h2, h3, h5, h6, h7⟩ := odd_of_twinProduct_ne_zero (of_twinTerm_ne_zero hl).1
  constructor <;> intro v <;> fin_cases v <;> simp <;> omega

/-- The change of sign of `X` and of the entry at the last leaf. -/
def twinFlip (l : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![-l 0 - 2 * (6 * l 1 + 3 * l 2 + 2 * l 3) - 2 * (6 * l 4 + 3 * l 5 + 2 * l 6), l 1, l 2, l 3,
    l 4, l 5, l 6, -l 7]

/-- The change of signs is an involution. -/
theorem twinFlip_twinFlip (l : Fin 8 → ℤ) : twinFlip (twinFlip l) = l := by
  refine funext fun v => ?_
  fin_cases v <;> simp [twinFlip]
  ring

/-- The change of signs changes the sign of a summand where the stars do not cancel. -/
theorem twinTerm_twinFlip {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) {l : Fin 8 → ℤ}
    (hl : twinTerm r y l ≠ 0)
    (hS : 6 * l 1 + 3 * l 2 + 2 * l 3 + (6 * l 4 + 3 * l 5 + 2 * l 6) ≠ 0) :
    twinTerm r y (twinFlip l) = -twinTerm r y l := by
  obtain ⟨hw, he⟩ := of_twinTerm_ne_zero hl
  obtain ⟨⟨h0, h1, h4⟩, h2, h3, h5, h6, h7⟩ := odd_of_twinProduct_ne_zero hw
  have hX1 := (eq_one_or_neg_one_of_zhatExponent hr hy hw he rfl rfl rfl).1
  have he' : (twinGraph r).zhatExponent (twinFlip l) = (twinGraph r).zhatExponent l := by
    rw [zhatExponent_twinGraph r (twinFlip l) rfl rfl rfl, zhatExponent_twinGraph r l rfl rfl rfl,
      show twinFlip l 7 = -l 7 from rfl, show twinFlip l 1 = l 1 from rfl,
      show twinFlip l 2 = l 2 from rfl, show twinFlip l 3 = l 3 from rfl,
      show twinFlip l 4 = l 4 from rfl, show twinFlip l 5 = l 5 from rfl,
      show twinFlip l 6 = l 6 from rfl, show twinFlip l 0 = -l 0 -
        2 * (6 * l 1 + 3 * l 2 + 2 * l 3) - 2 * (6 * l 4 + 3 * l 5 + 2 * l 6) from rfl]
    push_cast
    ring
  have hw' : twinProduct (twinFlip l) = -twinProduct l := by
    have h03 : vertexCoeff 3 (twinFlip l 0) = vertexCoeff 3 (l 0) := by
      have h0' : twinFlip l 0 = -l 0 - 2 * (6 * l 1 + 3 * l 2 + 2 * l 3) -
        2 * (6 * l 4 + 3 * l 5 + 2 * l 6) := rfl
      have hodd : Odd (twinFlip l 0) := by
        rw [h0']
        exact (h0.neg.sub_even (even_two_mul _)).sub_even (even_two_mul _)
      rw [vertexCoeff_three h0, vertexCoeff_three hodd]
      refine if_congr ?_ rfl rfl
      rw [h0']
      omega
    rw [twinProduct_eq, twinProduct_eq, h03, show twinFlip l 7 = -l 7 from rfl, vertexCoeff_neg,
      pow_one, neg_one_mul, mul_neg]
    rfl
  rw [twinTerm, twinTerm, he', if_pos he, if_pos he, hw']

/-- The summands where the stars do not cancel have the sum `0`. -/
theorem sum_twinTerm_of_ne {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) :
    ∑ l ∈ (finite_support_twinTerm hr hy).toFinset with
      ¬ (6 * l 1 + 3 * l 2 + 2 * l 3 + (6 * l 4 + 3 * l 5 + 2 * l 6) = 0), twinTerm r y l = 0 := by
  refine Finset.sum_involution (fun l _ => twinFlip l) (fun l hl => ?_) (fun l hl hl0 h => ?_)
    (fun l hl => ?_) fun l _ => twinFlip_twinFlip l
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hl
    rw [twinTerm_twinFlip hr hy hl.1 hl.2, add_neg_cancel]
  · have h7 : -l 7 = l 7 := congrFun h 7
    have := (odd_of_twinProduct_ne_zero (of_twinTerm_ne_zero hl0).1).2.2.2.2.2
    omega
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hl ⊢
    refine ⟨?_, hl.2⟩
    rw [Function.mem_support, twinTerm_twinFlip hr hy hl.1 hl.2]
    exact neg_ne_zero.2 hl.1

/-- The entries `(n, a, b)` of a star with `6 n + 3 a + 2 b = W`, `a` and `b` signs. -/
def starEntry (W : ℤ) : Fin 3 → ℤ :=
  ![(W - 3 * (if W % 4 = 1 then -1 else 1) - 2 * (if W % 3 = 1 then -1 else 1)) / 6,
    if W % 4 = 1 then -1 else 1, if W % 3 = 1 then -1 else 1]

/-- Every integer prime to `6` is the value of one star. -/
theorem starEntry_spec {W : ℤ} (h2 : W % 2 = 1) (h3 : W % 3 ≠ 0) :
    Odd (starEntry W 0) ∧ (starEntry W 1 = 1 ∨ starEntry W 1 = -1) ∧
      (starEntry W 2 = 1 ∨ starEntry W 2 = -1) ∧
        6 * starEntry W 0 + 3 * starEntry W 1 + 2 * starEntry W 2 = W := by
  rw [Int.odd_iff, show starEntry W 0 = (W - 3 * (if W % 4 = 1 then -1 else 1) -
    2 * (if W % 3 = 1 then -1 else 1)) / 6 from rfl, show starEntry W 1 =
    (if W % 4 = 1 then -1 else 1) from rfl, show starEntry W 2 =
    (if W % 3 = 1 then -1 else 1) from rfl]
  split_ifs <;> omega

/-- The entries of a star are determined by its value. -/
theorem starEntry_eq {n a b : ℤ} (hn : Odd n) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (6 * n + 3 * a + 2 * b) % 2 = 1 ∧ (6 * n + 3 * a + 2 * b) % 3 ≠ 0 ∧
      starEntry (6 * n + 3 * a + 2 * b) = ![n, a, b] := by
  rw [Int.odd_iff] at hn
  refine ⟨by omega, by omega, ?_⟩
  have h1 : (if (6 * n + 3 * a + 2 * b) % 4 = 1 then -1 else 1 : ℤ) = a := by
    split_ifs <;> omega
  have h2 : (if (6 * n + 3 * a + 2 * b) % 3 = 1 then -1 else 1 : ℤ) = b := by
    split_ifs <;> omega
  rw [starEntry, h1, h2]
  congr 1
  omega

/-- The vector with opposite entries on the two stars. -/
def starVector (p : ℤ × ℤ × ℤ) : Fin 8 → ℤ :=
  ![p.1, starEntry p.2.2 0, starEntry p.2.2 1, starEntry p.2.2 2, -starEntry p.2.2 0,
    -starEntry p.2.2 1, -starEntry p.2.2 2, p.2.1]

/-- The summand at a vector with opposite entries on the two stars. -/
theorem twinTerm_starVector {r : ℕ} {y : ℚ} {p : ℤ × ℤ × ℤ} (h0 : p.1 = 1 ∨ p.1 = -1)
    (h7 : p.2.1 = 1 ∨ p.2.1 = -1) (h2 : p.2.2 % 2 = 1) (h3 : p.2.2 % 3 ≠ 0)
    (hW : (p.2.2 : ℚ) ^ 2 + 5 = 12 * y + 6 * (p.1 * p.2.1)) :
    twinTerm r y (starVector p) = p.1 * p.2.1 / 8 := by
  obtain ⟨hn, ha, hb, hs⟩ := starEntry_spec h2 h3
  have hsq : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → z ^ 2 = 1 := fun h => by
    rcases h with h | h <;> rw [h] <;> norm_num
  have e0 : starVector p 0 = p.1 := rfl
  have e2 : starVector p 2 = starEntry p.2.2 1 := rfl
  have e3 : starVector p 3 = starEntry p.2.2 2 := rfl
  have e5 : starVector p 5 = -starEntry p.2.2 1 := rfl
  have e6 : starVector p 6 = -starEntry p.2.2 2 := rfl
  have e7 : starVector p 7 = p.2.1 := rfl
  have he : (twinGraph r).zhatExponent (starVector p) =
      (twinGraph r).zhatExponent 0 + r / 4 + y := by
    rw [zhatExponent_twinGraph r (starVector p) (X := p.1) (Y := p.2.2) (Z := -p.2.2) hs.symm
      (by rw [← hs]; simp only [starVector]; simp; ring) (by rw [e0]; ring), e2, e3, e5, e6, e7,
      neg_sq, neg_sq, neg_sq, hsq ha, hsq hb, hsq h0]
    push_cast
    linear_combination hW / 12
  rw [twinTerm, if_pos he, twinProduct_of_neg h0 hn ha hb h7 rfl rfl rfl, e0, e7]

/-- The summands where the stars cancel, in terms of the value of one star. -/
theorem sum_twinTerm_of_eq {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) {N : ℕ}
    (hN : 24 * y + 12 ≤ N) :
    ∑ l ∈ (finite_support_twinTerm hr hy).toFinset with
      6 * l 1 + 3 * l 2 + 2 * l 3 + (6 * l 4 + 3 * l 5 + 2 * l 6) = 0, twinTerm r y l =
    ∑ p ∈ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ) ×ˢ Finset.Icc (-N : ℤ) N with
      p.2.2 % 2 = 1 ∧ p.2.2 % 3 ≠ 0 ∧ (p.2.2 : ℚ) ^ 2 + 5 = 12 * y + 6 * (p.1 * p.2.1),
        (p.1 * p.2.1 / 8 : ℚ) := by
  set T : Finset (ℤ × ℤ × ℤ) :=
    {p ∈ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ) ×ˢ Finset.Icc (-N : ℤ) N |
      p.2.2 % 2 = 1 ∧ p.2.2 % 3 ≠ 0 ∧ (p.2.2 : ℚ) ^ 2 + 5 = 12 * y + 6 * (p.1 * p.2.1)} with hT
  have hmem : ∀ p, p ∈ T ↔ ((p.1 = 1 ∨ p.1 = -1) ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧ -N ≤ p.2.2 ∧
      p.2.2 ≤ N) ∧ p.2.2 % 2 = 1 ∧ p.2.2 % 3 ≠ 0 ∧
        (p.2.2 : ℚ) ^ 2 + 5 = 12 * y + 6 * (p.1 * p.2.1) := fun p => by
    simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
  have hl' : ∀ l, l ∈ {l ∈ (finite_support_twinTerm hr hy).toFinset |
      6 * l 1 + 3 * l 2 + 2 * l 3 + (6 * l 4 + 3 * l 5 + 2 * l 6) = 0} →
      (l 0, l 7, 6 * l 1 + 3 * l 2 + 2 * l 3) ∈ T ∧
        starVector (l 0, l 7, 6 * l 1 + 3 * l 2 + 2 * l 3) = l := fun l hl => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hl
    obtain ⟨hl, hS⟩ := hl
    obtain ⟨hX, hY, -⟩ := bounds_of_twinTerm_ne_zero hr hy hN hl rfl rfl rfl
    obtain ⟨hw, he⟩ := of_twinTerm_ne_zero hl
    obtain ⟨⟨h0, h1, h4⟩, h2, h3, h5, h6, h7⟩ := odd_of_twinProduct_ne_zero hw
    obtain ⟨m2, m3, hs⟩ := starEntry_eq h1 h2 h3
    have hX0 : l 0 + (6 * l 1 + 3 * l 2 + 2 * l 3) + (6 * l 4 + 3 * l 5 + 2 * l 6) = l 0 := by
      rw [add_assoc, hS, add_zero]
    have hZ : 6 * l 4 + 3 * l 5 + 2 * l 6 = -(6 * l 1 + 3 * l 2 + 2 * l 3) := by linarith
    have hYZ := (eq_one_or_neg_one_of_zhatExponent hr hy hw he rfl rfl rfl).2
    rw [hX0] at hX hYZ
    rw [hZ] at hYZ
    refine ⟨(hmem _).2 ⟨⟨hX, h7, hY⟩, m2, m3, ?_⟩, ?_⟩
    · push_cast at hYZ ⊢
      linarith
    · obtain ⟨i, h1⟩ := h1
      obtain ⟨j, h4⟩ := h4
      have e4 : l 4 = -l 1 := by omega
      have e5 : l 5 = -l 2 := by omega
      have e6 : l 6 = -l 3 := by omega
      rw [starVector, hs]
      refine funext fun v => ?_
      fin_cases v <;> simp [e4, e5, e6]
  have hp' : ∀ p ∈ T, twinTerm r y (starVector p) = p.1 * p.2.1 / 8 := fun p hp => by
    obtain ⟨⟨h0, h7, -⟩, h2, h3, hW⟩ := (hmem p).1 hp
    exact twinTerm_starVector h0 h7 h2 h3 hW
  refine Finset.sum_nbij' (fun l => (l 0, l 7, 6 * l 1 + 3 * l 2 + 2 * l 3)) starVector
    (fun l hl => (hl' l hl).1) (fun p hp => ?_) (fun l hl => (hl' l hl).2) (fun p hp => ?_)
    fun l hl => ?_
  · obtain ⟨⟨h0, h7, -⟩, -⟩ := (hmem p).1 hp
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rw [Function.mem_support, hp' p hp]
      rcases h0 with h | h <;> rcases h7 with h' | h' <;> rw [h, h'] <;> norm_num
    · simp [starVector]
      ring
  · obtain ⟨-, h2, h3, -⟩ := (hmem p).1 hp
    exact Prod.ext rfl (Prod.ext rfl (starEntry_spec h2 h3).2.2.2)
  · rw [← hp' _ (hl' l hl).1, (hl' l hl).2]

/-- The value of one of the four sums over the signs. -/
theorem sum_Icc_eq_thetaCoeff {y : ℚ} {N : ℕ} (hN : 24 * y + 12 ≤ N) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∑ W ∈ Finset.Icc (-N : ℤ) N, (if W % 2 = 1 ∧ W % 3 ≠ 0 ∧
      (W : ℚ) ^ 2 + 5 = 12 * y + 6 * (a * b) then (a * b / 8 : ℚ) else 0) =
      a * b / 2 * thetaCoeff (y + a * b / 2) := by
  have hN' : 12 * (y + a * b / 2) ≤ (N : ℚ) := by
    have h1 : (a * b : ℚ) ≤ 1 := by
      rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h'] <;> norm_num
    rcases le_total 0 (12 * (y + a * b / 2 : ℚ)) with h | h
    · linarith
    · exact h.trans (Nat.cast_nonneg N)
  rw [thetaCoeff_eq_sum hN', Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [show 12 * (y + a * b / 2) = 12 * y + 6 * (a * b : ℚ) by ring, mul_ite, mul_zero]
  congr 1
  ring

/-- **The q-series of the tree of two stars** below a bound that grows with `r`: up to a sign and
a shift of the exponent it is `(q^{-1/2} - q^{1/2}) / 4` times the sum of `q^{(Y² + 5) / 12}` over
the integers `Y` prime to `6`. -/
theorem zhatCoeff_twinGraph_eq {r : ℕ} (hr : 0 < r) {y : ℚ} (hy : y < 2 * r - 1) :
    (twinGraph r).zhatCoeff 1 ((twinGraph r).zhatExponent 0 + r / 4 + y) =
      (-1) ^ ((twinGraph r).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
        (thetaCoeff (y + 1 / 2) - thetaCoeff (y - 1 / 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (24 * y + 12)
  rw [zhatCoeff_twinGraph]
  congr 1
  have h := finsum_eq_sum (twinTerm r y) (finite_support_twinTerm hr hy)
  rw [← Finset.sum_filter_add_sum_filter_not _ fun l : Fin 8 → ℤ =>
    6 * l 1 + 3 * l 2 + 2 * l 3 + (6 * l 4 + 3 * l 5 + 2 * l 6) = 0, sum_twinTerm_of_ne hr hy,
    add_zero, sum_twinTerm_of_eq hr hy hN, Finset.sum_filter, Finset.sum_product] at h
  simp only [Finset.sum_product, Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide),
    sum_Icc_eq_thetaCoeff hN (a := 1) (b := 1) (by decide) (by decide),
    sum_Icc_eq_thetaCoeff hN (a := 1) (b := -1) (by decide) (by decide),
    sum_Icc_eq_thetaCoeff hN (a := -1) (b := 1) (by decide) (by decide),
    sum_Icc_eq_thetaCoeff hN (a := -1) (b := -1) (by decide) (by decide)] at h
  refine h.trans ?_
  norm_num
  ring_nf

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
