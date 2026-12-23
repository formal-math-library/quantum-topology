/-
The levels of sl₂ at which the Kirby colour is non-degenerate.
-/
import Canon.Lemmas.QuantumInvariant.KinkValue

/-!
# The non-degenerate levels of `sl₂`

Habiro and Lê express the invariants of the unknots with the framings `±1`, coloured by `Ω(ζ)`,
through Gauss sums, formula (227), and read off where they do not vanish.  For `sl₂` and a root of
unity `ζ` with `ξ = ζ ^ 4 ≠ 1` this is carried out here for `WRT.Lie.IsStrongKirbyLevel.kirbyValue`,
the invariant in the definition of the strong Kirby levels:

* `Checks.KirbyColours.kirbyValue_kink_mul_eq`: the invariant is `2 / (1 - ξ)` times the Gauss sum
  of the `ζ ^ (k (k + 2))` over the box, and the same with `ζ⁻¹` for the framing `-1`; the
  factor `2` is the order of the Weyl group;
* `Checks.KirbyColours.kirbyValue_kink_ne_zero_iff`: it is not zero exactly when the order of `ζ`
  is not `2` modulo `4`.
-/

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT WRT.Lie CartanDatum
open Finset

namespace Checks.KirbyColours

/-- The sum of a periodic function over a period does not change when the argument is shifted. -/
theorem sum_range_add_eq {P : ℕ} {F : ℤ → ℂ} (hF : ∀ k, F (k + P) = F k) (a : ℕ) :
    ∑ k ∈ range P, F (k + a) = ∑ k ∈ range P, F k := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h := Finset.sum_range_sub (fun k : ℕ => F (k + a)) P
    have h0 : F ((P : ℕ) + a) - F ((0 : ℕ) + a) = 0 := by
      rw [Nat.cast_zero, zero_add, add_comm, hF, sub_self]
    rw [← h0, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring_nf

variable {t : ℂ}

/-- The squares as exponents of a root of unity are periodic. -/
theorem zpow_sq_add_eq (ht : IsOfFinOrder t) (k : ℤ) :
    t ^ ((k + (4 * orderOf (t ^ 4) : ℕ)) ^ 2) = t ^ (k ^ 2) := by
  have h0 : t ≠ 0 := ht.isUnit.ne_zero
  have h1 : t ^ (4 * orderOf (t ^ 4)) = 1 := by rw [pow_mul, pow_orderOf_eq_one]
  have h2 : ∀ m : ℤ, t ^ (((4 * orderOf (t ^ 4) : ℕ) : ℤ) * m) = 1 := fun m => by
    rw [zpow_mul, zpow_natCast, h1, one_zpow]
  rw [show (k + (4 * orderOf (t ^ 4) : ℕ)) ^ 2 = k ^ 2 + (4 * orderOf (t ^ 4) : ℕ) *
    (2 * k + (4 * orderOf (t ^ 4) : ℕ)) by ring, zpow_add₀ h0, h2, mul_one]

/-- The quantum integers in `t ^ 2`. -/
theorem sum_zpow_mul_eq (h0 : t ≠ 0) (k : ℕ) :
    (∑ j ∈ range (k + 1), t ^ (2 * (2 * (j : ℤ) - k))) * (t ^ 2 - (t ^ 2)⁻¹) =
      t ^ (2 * ((k : ℤ) + 1)) - t ^ (-(2 * ((k : ℤ) + 1))) := by
  have h := Finset.sum_range_sub (fun j : ℕ => t ^ (2 * (2 * (j : ℤ) - (k + 1)))) (k + 1)
  rw [show 2 * (2 * ((k + 1 : ℕ) : ℤ) - (k + 1)) = 2 * ((k : ℤ) + 1) by push_cast; ring,
    show 2 * (2 * ((0 : ℕ) : ℤ) - (k + 1)) = -(2 * ((k : ℤ) + 1)) by push_cast; ring] at h
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (2 * ((j + 1 : ℕ) : ℤ) - (k + 1)) = 2 * (2 * (j : ℤ) - k) + 2 by push_cast; ring,
    show 2 * (2 * (j : ℤ) - (k + 1)) = 2 * (2 * (j : ℤ) - k) + -2 by ring, zpow_add₀ h0,
    zpow_add₀ h0, zpow_neg, zpow_ofNat]
  ring

/-- The sum over the box of the twists times the squares of the quantum dimensions is a
quadratic Gauss sum. -/
theorem sum_twist_mul_eq (ht : IsOfFinOrder t) (h4 : t ^ 4 ≠ 1) :
    (∑ k ∈ range (4 * orderOf (t ^ 4)), t ^ ((k : ℤ) * (k + 2)) *
        (∑ j ∈ range (k + 1), t ^ (2 * (2 * (j : ℤ) - k))) ^ 2) * (1 - t ^ 4) =
      2 * ∑ k ∈ range (4 * orderOf (t ^ 4)), t ^ ((k : ℤ) * (k + 2)) := by
  have h0 : t ≠ 0 := ht.isUnit.ne_zero
  set P := 4 * orderOf (t ^ 4) with hP
  have hper : ∀ c k : ℤ, t ^ ((k + P + c) ^ 2) = t ^ ((k + c) ^ 2) := fun c k => by
    rw [show k + P + c = k + c + (P : ℤ) by ring, hP, zpow_sq_add_eq ht]
  -- the three Gauss sums
  have h1 : ∑ k ∈ range P, t ^ (((k : ℤ) + 1) ^ 2) = ∑ k ∈ range P, t ^ (((k : ℤ) - 1) ^ 2) := by
    have := sum_range_add_eq (P := P) (F := fun k => t ^ ((k + -1) ^ 2)) (hper (-1)) 2
    rw [Finset.sum_congr rfl fun (k : ℕ) _ => show t ^ (((k : ℤ) + 1) ^ 2) =
      t ^ (((k : ℤ) + (2 : ℕ) + -1) ^ 2) by congr 2; push_cast; ring, this]
    rfl
  have h3 : ∑ k ∈ range P, t ^ (((k : ℤ) + 3) ^ 2) = ∑ k ∈ range P, t ^ (((k : ℤ) + 1) ^ 2) := by
    have := sum_range_add_eq (P := P) (F := fun k => t ^ ((k + 1) ^ 2)) (hper 1) 2
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
  have hterm : ∀ k : ℕ, t ^ ((k : ℤ) * (k + 2)) *
      (∑ j ∈ range (k + 1), t ^ (2 * (2 * (j : ℤ) - k))) ^ 2 * (t ^ 2 - (t ^ 2)⁻¹) ^ 2 =
      t⁻¹ * ((t ^ 4)⁻¹ * t ^ (((k : ℤ) + 3) ^ 2) + (t ^ 4)⁻¹ * t ^ (((k : ℤ) - 1) ^ 2) -
        2 * t ^ (((k : ℤ) + 1) ^ 2)) := fun k => by
    rw [mul_assoc, ← mul_pow, sum_zpow_mul_eq h0]
    have hx : t ^ (2 * ((k : ℤ) + 1)) ≠ 0 := zpow_ne_zero _ h0
    have e1 : t ^ (((k : ℤ) + 3) ^ 2) = t ^ ((k : ℤ) * (k + 2)) *
        (t ^ (2 * ((k : ℤ) + 1)) * t ^ (2 * ((k : ℤ) + 1))) * t ^ 5 := by
      rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_natCast, ← zpow_add₀ h0]
      congr 1
      push_cast
      ring
    have e2 : t ^ (((k : ℤ) - 1) ^ 2) * (t ^ (2 * ((k : ℤ) + 1)) * t ^ (2 * ((k : ℤ) + 1))) =
        t ^ ((k : ℤ) * (k + 2)) * t ^ 5 := by
      rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_natCast, ← zpow_add₀ h0]
      congr 1
      push_cast
      ring
    have e3 : t ^ (((k : ℤ) + 1) ^ 2) = t ^ ((k : ℤ) * (k + 2)) * t := by
      rw [← zpow_add_one₀ h0]
      congr 1
      ring
    rw [zpow_neg, e1, e3]
    have e2' := eq_div_of_mul_eq (mul_ne_zero hx hx) e2
    rw [e2']
    generalize t ^ (2 * ((k : ℤ) + 1)) = x at hx
    generalize t ^ ((k : ℤ) * (k + 2)) = A
    field_simp
    ring
  have hsum : (∑ k ∈ range P, t ^ ((k : ℤ) * (k + 2)) *
      (∑ j ∈ range (k + 1), t ^ (2 * (2 * (j : ℤ) - k))) ^ 2) * (t ^ 2 - (t ^ 2)⁻¹) ^ 2 =
      t⁻¹ * (2 * (t ^ 4)⁻¹ - 2) * ∑ k ∈ range P, t ^ (((k : ℤ) + 1) ^ 2) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h3, ← h1]
    ring
  have hG : ∑ k ∈ range P, t ^ (((k : ℤ) + 1) ^ 2) =
      t * ∑ k ∈ range P, t ^ ((k : ℤ) * (k + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← zpow_one_add₀ h0]
    congr 1
    ring
  rw [hG] at hsum
  generalize ∑ k ∈ range P, t ^ ((k : ℤ) * (k + 2)) = G at hsum ⊢
  generalize (∑ k ∈ range P, t ^ ((k : ℤ) * (k + 2)) *
      (∑ j ∈ range (k + 1), t ^ (2 * (2 * (j : ℤ) - k))) ^ 2) = S at hsum ⊢
  have h5 : t ^ 4 - 1 ≠ 0 := sub_ne_zero.2 h4
  have h6 : (S * (1 - t ^ 4) - 2 * G) * (t ^ 4 - 1) = 0 := by
    field_simp at hsum
    linear_combination (-1 : ℂ) * hsum
  exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h5)

/-- The Gauss sum of `t ^ (k ^ 2)` over the box does not vanish unless the order of `t` is `2`
modulo `4`. -/
theorem sum_zpow_sq_ne_zero (ht : IsOfFinOrder t) (hord : orderOf t % 4 ≠ 2) :
    ∑ k ∈ range (4 * orderOf (t ^ 4)), t ^ ((k : ℤ) ^ 2) ≠ 0 := by
  have h0 : t ≠ 0 := ht.isUnit.ne_zero
  have hP0 : 0 < 4 * orderOf (t ^ 4) := Nat.mul_pos (by norm_num) ht.pow.orderOf_pos
  have hP1 : t ^ (4 * orderOf (t ^ 4)) = 1 := by rw [pow_mul, pow_orderOf_eq_one]
  have hper := zpow_sq_add_eq ht
  set P := 4 * orderOf (t ^ 4) with hP
  intro hS
  -- the product with the sum for the inverse
  have hprod : (∑ k ∈ range P, t ^ ((k : ℤ) ^ 2)) * ∑ b ∈ range P, t ^ (-((b : ℤ) ^ 2)) =
      ∑ a ∈ range P, if t ^ (2 * a) = 1 then (P : ℂ) else 0 := by
    rw [Finset.mul_sum]
    have h1 : ∀ b : ℕ, (∑ k ∈ range P, t ^ ((k : ℤ) ^ 2)) * t ^ (-((b : ℤ) ^ 2)) =
        ∑ a ∈ range P, t ^ ((a : ℤ) ^ 2) * (t ^ (2 * a)) ^ b := fun b => by
      rw [← sum_range_add_eq (F := fun k => t ^ (k ^ 2)) hper b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← zpow_add₀ h0, ← pow_mul, ← zpow_natCast t (2 * a * b), ← zpow_add₀ h0]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    split_ifs with ha
    · have h2 : t ^ ((a : ℤ) ^ 2) = 1 := by
        have hd := orderOf_dvd_of_pow_eq_one ha
        have hd' : orderOf t ∣ a ^ 2 := by
          rcases (show orderOf t % 2 = 1 ∨ orderOf t % 4 = 0 by omega) with h | h
          · exact ((Nat.Coprime.symm (Nat.coprime_two_left.2 (Nat.odd_iff.2 h))).dvd_of_dvd_mul_left
              hd).trans (Dvd.intro_left _ (sq a).symm)
          · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
            obtain ⟨e, he⟩ := hd
            refine ⟨c * e ^ 2, ?_⟩
            have : a = 2 * (c * e) := by
              rw [hc] at he
              linarith
            rw [hc, this]
            ring
        rw [show (a : ℤ) ^ 2 = ((a ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          orderOf_dvd_iff_pow_eq_one.1 hd']
      simp [ha, h2]
    · rw [geom_sum_eq ha, ← pow_mul, mul_comm (2 * a), pow_mul, hP1, one_pow, sub_self, zero_div,
        mul_zero]
  rw [hS, zero_mul] at hprod
  have h3 : (0 : ℝ) < ∑ a ∈ range P, if t ^ (2 * a) = 1 then (P : ℝ) else 0 := by
    refine Finset.sum_pos' (fun a _ => by split_ifs <;> positivity)
      ⟨0, Finset.mem_range.2 hP0, by simpa using hP0⟩
  have h4 : ((∑ a ∈ range P, if t ^ (2 * a) = 1 then (P : ℝ) else 0 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [hprod]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  exact h3.ne' (by exact_mod_cast h4)

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)} {ζ : ℂ}

/-- The sum over the box for the framing `±1` at `ζ` is the sum for the framing `1` at
`ζ ^ (±1)`. -/
theorem kirbyValue_kink_eq_sum (hζ : IsOfFinOrder ζ) (h : IsColourModule (typeA 1) ζ ρ col w₀)
    (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) =
      ∑ k ∈ range (4 * orderOf ((if b then ζ else ζ⁻¹) ^ 4)),
        (if b then ζ else ζ⁻¹) ^ ((k : ℤ) * (k + 2)) *
          (∑ j ∈ range (k + 1), (if b then ζ else ζ⁻¹) ^ (2 * (2 * (j : ℤ) - k))) ^ 2 := by
  rw [kirbyValue_kink_typeA_one hζ.isUnit.ne_zero h]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [show orderOf (ζ⁻¹ ^ 4) = orderOf (ζ ^ 4) from
      orderOf_eq_orderOf_iff.2 fun n => by rw [inv_pow, inv_pow, inv_eq_one]]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inv_zpow', neg_one_mul, ← Finset.sum_range_reflect]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [inv_zpow']
    congr 1
    rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
    ring
  · simp

/-- A root of unity or its inverse, with its order. -/
theorem isOfFinOrder_ite (hζ : IsOfFinOrder ζ) (b : Bool) :
    IsOfFinOrder (if b then ζ else ζ⁻¹) ∧ orderOf (if b then ζ else ζ⁻¹) = orderOf ζ := by
  cases b
  · have h : ∀ n : ℕ, ζ⁻¹ ^ n = 1 ↔ ζ ^ n = 1 := fun n => by rw [inv_pow, inv_eq_one]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simpa only [isOfFinOrder_iff_pow_eq_one, h] using hζ, orderOf_eq_orderOf_iff.2 h⟩
  · exact ⟨hζ, rfl⟩

/-- **Formula (227) of Habiro and Lê for `sl₂`.**  In every colour module the invariant of the
unknot with the framing `1` coloured by `Ω(ζ)`, times `1 - ζ ^ 4`, is twice the sum of the
`ζ ^ (k (k + 2))` over the weights `k` of the box; for the framing `-1` the same holds with `ζ⁻¹`
for `ζ`. -/
theorem kirbyValue_kink_mul_eq (hζ : IsOfFinOrder ζ) (h4 : ζ ^ 4 ≠ 1)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) * (1 - (if b then ζ else ζ⁻¹) ^ 4) =
      2 * ∑ k ∈ range (4 * orderOf ((if b then ζ else ζ⁻¹) ^ 4)),
        (if b then ζ else ζ⁻¹) ^ ((k : ℤ) * (k + 2)) := by
  rw [kirbyValue_kink_eq_sum hζ h]
  refine sum_twist_mul_eq (isOfFinOrder_ite hζ b).1 ?_
  cases b
  · simpa using h4
  · exact h4

/-- **The non-degenerate levels of `sl₂`.**  Let `ζ` be a root of unity with `ζ ^ 4 ≠ 1`.  The
invariant of the unknot with the framing `1`, or `-1`, coloured by `Ω(ζ)` is not zero exactly
when the order of `ζ` is not `2` modulo `4`. -/
theorem kirbyValue_kink_ne_zero_iff (hζ : IsOfFinOrder ζ) (h4 : ζ ^ 4 ≠ 1)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0 ↔ orderOf ζ % 4 ≠ 2 := by
  constructor
  · intro hne hord
    refine hne (kirbyValue_kink_typeA_one_eq_zero h hord (fun h2 => h4 ?_) b)
    rw [show 4 = 2 * 2 from rfl, pow_mul, ← h2, pow_orderOf_eq_one, one_pow]
  · intro hord h0
    obtain ⟨ht, hto⟩ := isOfFinOrder_ite hζ b
    have hG := kirbyValue_kink_mul_eq hζ h4 h b
    rw [h0, zero_mul, eq_comm, mul_eq_zero] at hG
    refine sum_zpow_sq_ne_zero ht (by rwa [hto]) ?_
    rw [← sum_range_add_eq (F := fun k => (if b then ζ else ζ⁻¹) ^ (k ^ 2)) (zpow_sq_add_eq ht) 1]
    have h1 : ∀ k : ℕ, (if b then ζ else ζ⁻¹) ^ (((k : ℤ) + (1 : ℕ)) ^ 2) =
        (if b then ζ else ζ⁻¹) * (if b then ζ else ζ⁻¹) ^ ((k : ℤ) * (k + 2)) := fun k => by
      rw [← zpow_one_add₀ ht.isUnit.ne_zero]
      congr 1
      push_cast
      ring
    simp only [h1]
    rw [← Finset.mul_sum, hG.resolve_left two_ne_zero, mul_zero]

end Checks.KirbyColours
