import Canon.Probability.RandomMatrix.TwoMatrixModel

/-!
# Divided differences with multiplicities

The divided difference of a function at the points `z i`, where `z i` is taken `κ i` times. Points
with `κ i = 0` do not matter.

* `multDifference_extendMult`: for the points with `κ i > 0` this is `dividedDifference`.
* `multDifference_mul_id`: the rule for the product with the variable.
* `multDifference_one`, `multDifference_resolvent`: the values for `1` and `1/(x - u)`.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of the divided difference of a function that belongs to the point `z a`, if `z j` is
taken `κ j` times. The function is given by its Taylor series `f` at `z a`. -/
def pointPart (z : ι → ℂ) (a : ι) (f : PowerSeries ℂ) (κ : ι → ℕ) : ℂ :=
  if κ a = 0 then 0 else PowerSeries.coeff (κ a - 1)
    (f * ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j)

/-- The divided difference of a function at the points `z i`, where `z i` is taken `κ i` times. The
function is given by its Taylor series `f i` at `z i`. -/
def multDifference (z : ι → ℂ) (f : ι → PowerSeries ℂ) (κ : ι → ℕ) : ℂ :=
  ∑ a, pointPart z a (f a) κ

/-- The product over the other points does not see the multiplicity of `z a`. -/
theorem prod_update (z : ι → ℂ) (a : ι) (κ : ι → ℕ) (k : ℕ) :
    ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ Function.update κ a k j =
      ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j :=
  prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The value for a given multiplicity of `z a`. -/
theorem pointPart_update (z : ι → ℂ) (a : ι) (f : PowerSeries ℂ) (κ : ι → ℕ) (k : ℕ) :
    pointPart z a f (Function.update κ a k) = if k = 0 then 0 else PowerSeries.coeff (k - 1)
      (f * ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j) := by
  rw [pointPart, Function.update_self, prod_update]

/-- A larger multiplicity of `z a`. -/
theorem pointPart_update_add_self (z : ι → ℂ) (a : ι) (f : PowerSeries ℂ) (κ : ι → ℕ) (k i : ℕ) :
    pointPart z a f (Function.update κ a k + Pi.single a (i + 1)) = PowerSeries.coeff (k + i)
      (f * ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j) := by
  have h : Function.update κ a k + Pi.single a (i + 1) = Function.update κ a (k + i + 1) := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp
      omega
    · simp [hj]
  rw [h, pointPart_update, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]

/-- A larger multiplicity of another point. -/
theorem pointPart_update_add_of_ne (z : ι → ℂ) {a b : ι} (hb : b ≠ a) (f : PowerSeries ℂ)
    (κ : ι → ℕ) (k i : ℕ) :
    pointPart z a f (Function.update κ a k + Pi.single b (i + 1)) =
      if k = 0 then 0 else PowerSeries.coeff (k - 1)
        ((PowerSeries.C (z a - z b) + PowerSeries.X)⁻¹ ^ (i + 1) *
          (f * ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j)) := by
  have h : Function.update κ a k + Pi.single b (i + 1) =
      Function.update (κ + Pi.single b (i + 1)) a k := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp [hb.symm]
    · simp [hj]
  have h1 : ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^
      (κ + Pi.single b (i + 1) : ι → ℕ) j =
        (PowerSeries.C (z a - z b) + PowerSeries.X)⁻¹ ^ (i + 1) *
          ∏ j ∈ univ.erase a, (PowerSeries.C (z a - z j) + PowerSeries.X)⁻¹ ^ κ j := by
    simp only [Pi.add_apply]
    rw [Finset.prod_congr rfl fun j _ => pow_add _ (κ j) _, prod_mul_distrib, mul_comm,
      Finset.prod_eq_single b, Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, pow_zero]
    · exact fun h => absurd (mem_erase.2 ⟨hb, mem_univ b⟩) h
  rw [h, pointPart_update, h1, mul_left_comm]

/-- The part of one point, for a given multiplicity of another. -/
theorem pointPart_update_of_ne (z : ι → ℂ) {a i : ι} (hi : i ≠ a) (f : PowerSeries ℂ) (κ : ι → ℕ)
    (k : ℕ) : pointPart z i f (Function.update κ a k) = if κ i = 0 then 0 else
      PowerSeries.coeff (κ i - 1) (f * ((PowerSeries.C (z i - z a) + PowerSeries.X)⁻¹ ^ k *
        ∏ j ∈ (univ.erase i).erase a, (PowerSeries.C (z i - z j) + PowerSeries.X)⁻¹ ^ κ j)) := by
  rw [pointPart, Function.update_of_ne hi, ← mul_prod_erase _ _ (mem_erase.2 ⟨hi.symm, mem_univ a⟩),
    Function.update_self]
  refine if_congr Iff.rfl rfl (congrArg _ (congrArg _ (congrArg _ (prod_congr rfl fun j hj => ?_))))
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The product with the variable, for one point. -/
theorem pointPart_mul_id {z : ι → ℂ} (hz : Function.Injective z) (a i : ι) (f : PowerSeries ℂ)
    (κ : ι → ℕ) (k : ℕ) :
    pointPart z i ((PowerSeries.C (z i) + PowerSeries.X) * f) (Function.update κ a (k + 1)) =
      z a * pointPart z i f (Function.update κ a (k + 1)) +
        pointPart z i f (Function.update κ a k) := by
  by_cases hi : i = a
  · subst hi
    rw [pointPart_update, pointPart_update, pointPart_update, if_neg k.succ_ne_zero,
      if_neg k.succ_ne_zero, Nat.add_sub_cancel, mul_assoc, add_mul, map_add,
      PowerSeries.coeff_C_mul]
    refine congrArg _ ?_
    cases k with
    | zero => rw [PowerSeries.coeff_zero_X_mul, if_pos rfl]
    | succ k => rw [PowerSeries.coeff_succ_X_mul, if_neg k.succ_ne_zero, Nat.add_sub_cancel]
  · have hu : (PowerSeries.C (z i - z a) + PowerSeries.X) *
        (PowerSeries.C (z i - z a) + PowerSeries.X)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simpa [sub_eq_zero] using fun h => hi (hz h))
    rw [pointPart_update_of_ne z hi, pointPart_update_of_ne z hi, pointPart_update_of_ne z hi]
    split_ifs
    · simp
    · rw [← PowerSeries.coeff_C_mul, ← map_add]
      refine congrArg _ ?_
      rw [show PowerSeries.C (z i) = PowerSeries.C (z a) + PowerSeries.C (z i - z a) by
        rw [← map_add, add_sub_cancel]]
      linear_combination f * (PowerSeries.C (z i - z a) + PowerSeries.X)⁻¹ ^ k *
        (∏ j ∈ (univ.erase i).erase a, (PowerSeries.C (z i - z j) + PowerSeries.X)⁻¹ ^ κ j) * hu

/-- **The product with the variable.** -/
theorem multDifference_mul_id {z : ι → ℂ} (hz : Function.Injective z) (a : ι)
    (f : ι → PowerSeries ℂ) (κ : ι → ℕ) (k : ℕ) :
    multDifference z (fun i => (PowerSeries.C (z i) + PowerSeries.X) * f i)
      (Function.update κ a (k + 1)) = z a * multDifference z f (Function.update κ a (k + 1)) +
        multDifference z f (Function.update κ a k) := by
  simp only [multDifference, pointPart_mul_id hz a, sum_add_distrib, mul_sum]

/-- The total multiplicity after one step. -/
theorem sum_update {κ : ι → ℕ} {a : ι} (ha : κ a ≠ 0) :
    ∑ i, Function.update κ a (κ a - 1) i + 1 = ∑ i, κ i := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ κ (mem_univ a), Function.update_self,
    sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _]
  omega

/-- The product with the variable, at a point of positive multiplicity. -/
theorem multDifference_mul_id' {z : ι → ℂ} (hz : Function.Injective z) (f : ι → PowerSeries ℂ)
    {κ : ι → ℕ} {a : ι} (ha : κ a ≠ 0) :
    multDifference z (fun i => (PowerSeries.C (z i) + PowerSeries.X) * f i) κ =
      z a * multDifference z f κ + multDifference z f (Function.update κ a (κ a - 1)) := by
  have h := multDifference_mul_id hz a f κ (κ a - 1)
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha), Function.update_eq_self] at h

/-- The divided difference without points vanishes. -/
theorem multDifference_zero (z : ι → ℂ) (f : ι → PowerSeries ℂ) : multDifference z f 0 = 0 := by
  simp [multDifference, pointPart]

/-- The divided difference is linear. -/
theorem multDifference_C_mul_sub (z : ι → ℂ) (x : ℂ) (f g : ι → PowerSeries ℂ) (κ : ι → ℕ) :
    multDifference z (fun i => PowerSeries.C x * f i - g i) κ =
      x * multDifference z f κ - multDifference z g κ := by
  rw [multDifference, multDifference, multDifference, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pointPart, pointPart, pointPart]
  split_ifs
  · simp
  · rw [sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]

/-- **The divided differences of the constant function.** -/
theorem multDifference_one {z : ι → ℂ} (hz : Function.Injective z) (κ : ι → ℕ) :
    multDifference z (fun _ => 1) κ = if ∑ i, κ i = 1 then 1 else 0 := by
  induction h : ∑ i, κ i using Nat.strong_induction_on generalizing κ with
  | _ n ih =>
    by_cases h1 : ∃ a b, a ≠ b ∧ κ a ≠ 0 ∧ κ b ≠ 0
    · obtain ⟨a, b, hab, ha, hb⟩ := h1
      have h2 := multDifference_mul_id' hz (fun _ => 1) ha
      have h3 := multDifference_mul_id' hz (fun _ => 1) hb
      have ha' := sum_update ha
      have hb' := sum_update hb
      have h4 : κ a + κ b ≤ ∑ i, κ i := by
        rw [← sum_pair hab]
        exact sum_le_sum_of_subset (subset_univ _)
      have h5 : ∑ i, Function.update κ a (κ a - 1) i = ∑ i, Function.update κ b (κ b - 1) i := by
        omega
      rw [ih _ (by omega) (Function.update κ a (κ a - 1)) rfl] at h2
      rw [ih _ (by omega) (Function.update κ b (κ b - 1)) rfl, h2, h5, add_left_inj] at h3
      rw [if_neg (by omega)]
      exact (mul_eq_mul_right_iff.1 h3).resolve_left fun h => hab (hz h)
    · push Not at h1
      rcases eq_or_ne κ 0 with rfl | hκ
      · rw [multDifference_zero, ← h]
        simp
      · obtain ⟨a, ha : κ a ≠ 0⟩ := Function.ne_iff.1 hκ
        have h2 (j : ι) (hj : j ≠ a) : κ j = 0 := h1 a j hj.symm ha
        have h3 : ∑ i, κ i = κ a := sum_eq_single a (fun j _ => h2 j) (by simp)
        rw [multDifference, sum_eq_single a, pointPart, if_neg ha, one_mul, prod_eq_one,
          PowerSeries.coeff_one, ← h, h3]
        · have := Nat.pos_of_ne_zero ha
          exact if_congr (by omega) rfl rfl
        · intro j hj
          rw [h2 j (ne_of_mem_erase hj), pow_zero]
        · intro j _ hj
          rw [pointPart, if_pos (h2 j hj)]
        · simp

/-- **The divided differences of `1/(x - u)`.** -/
theorem multDifference_resolvent {z : ι → ℂ} (hz : Function.Injective z) {x : ℂ}
    (hx : ∀ i, x ≠ z i) (κ : ι → ℕ) :
    multDifference z (fun i => PowerSeries.mk fun k => ((x - z i) ^ (k + 1))⁻¹) κ =
      (∏ i, (x - z i)⁻¹ ^ κ i) - if ∑ i, κ i = 0 then 1 else 0 := by
  have h1 (i : ι) : (PowerSeries.C (z i) + PowerSeries.X) *
      (PowerSeries.mk fun k => ((x - z i) ^ (k + 1))⁻¹) =
        PowerSeries.C x * (PowerSeries.mk fun k => ((x - z i) ^ (k + 1))⁻¹) - 1 := by
    have hi : x - z i ≠ 0 := sub_ne_zero.2 (hx i)
    ext n
    rw [add_mul, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, if_pos rfl, zero_add, pow_one]
      field_simp
      ring
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, if_neg n.succ_ne_zero, PowerSeries.coeff_mk]
      field_simp
      ring
  induction h : ∑ i, κ i using Nat.strong_induction_on generalizing κ with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · have h2 : κ = 0 := funext fun i => (sum_eq_zero_iff.1 h) i (mem_univ i)
      rw [h2, multDifference_zero]
      simp
    · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne hn)
      have ha' := sum_update ha
      have h2 := multDifference_mul_id' hz
        (fun i => PowerSeries.mk fun k => ((x - z i) ^ (k + 1))⁻¹) ha
      simp only [h1] at h2
      rw [multDifference_C_mul_sub, multDifference_one hz,
        ih _ (by omega) (Function.update κ a (κ a - 1)) rfl] at h2
      have h3 : ∏ i, (x - z i)⁻¹ ^ κ i =
          (x - z a)⁻¹ * ∏ i, (x - z i)⁻¹ ^ Function.update κ a (κ a - 1) i := by
        rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _
          (fun i => (x - z i)⁻¹ ^ Function.update κ a (κ a - 1) i) (mem_univ a),
          Function.update_self, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
        exact congrArg _ (prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_erase hi)])
      have h4 : (if ∑ i, κ i = 1 then 1 else 0 : ℂ) =
        if ∑ i, Function.update κ a (κ a - 1) i = 0 then 1 else 0 := if_congr (by omega) rfl rfl
      have h5 : x - z a ≠ 0 := sub_ne_zero.2 (hx a)
      rw [h3, if_neg hn, sub_zero, eq_inv_mul_iff_mul_eq₀ h5]
      linear_combination h2 + h4

/-- Multiplicities `k i + 1` on a set of points, and `0` elsewhere. -/
def extendMult (S : Finset ι) (k : S → ℕ) (i : ι) : ℕ := if h : i ∈ S then k ⟨i, h⟩ + 1 else 0

/-- **The points of positive multiplicity** give the divided difference of the two-matrix model. -/
theorem multDifference_extendMult (z : ι → ℂ) (f : ι → ℕ → ℂ) (S : Finset ι) (k : S → ℕ) :
    multDifference z (fun i => PowerSeries.mk (f i)) (extendMult S k) =
      TwoMatrixModel.dividedDifference (fun i : S => z i) (fun i => f i) k := by
  have h1 (i : S) : extendMult S k i = k i + 1 := dif_pos i.2
  have h2 (i : ι) (hi : i ∉ S) : extendMult S k i = 0 := dif_neg hi
  rw [multDifference, TwoMatrixModel.dividedDifference, ← sum_subset (subset_univ S),
    ← sum_coe_sort S]
  · refine sum_congr rfl fun i _ => ?_
    rw [pointPart, h1, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    refine congrArg _ (congrArg _ ?_)
    have h3 : S.erase i = (univ.erase i).map (Function.Embedding.subtype (· ∈ S)) := by
      ext j
      simp only [mem_erase, mem_map, mem_univ, and_true, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h => ⟨h.2, fun hj => h.1 (congrArg Subtype.val hj)⟩,
        fun ⟨hj, h⟩ => ⟨fun hi => h (Subtype.ext hi), hj⟩⟩
    rw [← prod_subset (erase_subset_erase _ (subset_univ S)), h3, prod_map]
    · exact prod_congr rfl fun j _ => by rw [Function.Embedding.coe_subtype, h1]
    · intro j hj hjS
      rw [h2 j fun h => hjS (mem_erase.2 ⟨ne_of_mem_erase hj, h⟩), pow_zero]
  · intro i _ hi
    rw [pointPart, if_pos (h2 i hi)]

end ComplementaryLemmas.TwoMatrix
