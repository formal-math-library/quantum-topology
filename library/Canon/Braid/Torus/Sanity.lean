import Canon.Braid.Torus
import Canon.Braid.Closure
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Checks.TorusLinkBraids
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Tests for torus braids

Small cases of `Braid.torusBraid`, with positive and negative numbers of twists, its exponent
sum and its permutation (a power of the cyclic rotation, with `gcd m n` cycles, a single one
when the numbers of strands and of twists are coprime), the full twist as the torus braid with
as many twists as strands, the comparison with the powers of the product of the generators in
decreasing order, closures (the two trefoils, the unknot, the torus links on the Clifford torus, the
number of components), and braids that are not torus braids.
-/

namespace Braid

open BraidGroup

section Values

/-- Value. On two strands the torus braid with `n` twists is `σ 0 ^ n`. -/
theorem torusBraid_two_eq (n : ℤ) : torusBraid 2 n = σ 0 ^ n :=
  torusBraid_two n

/-- Value. On three strands the torus braid with two twists is `σ 0 * σ 1 * σ 0 * σ 1`. -/
theorem torusBraid_three_two_eq : torusBraid 3 2 = σ 0 * σ 1 * σ 0 * σ 1 := by
  rw [torusBraid_three, zpow_two]
  simp only [mul_assoc]

/-- Value. On four strands the torus braid with one twist is `σ 0 * σ 1 * σ 2`. -/
theorem torusBraid_four_one_eq : torusBraid 4 1 = σ 0 * σ 1 * σ 2 := by
  rw [torusBraid_one_right]
  simp [List.finRange_succ, mul_assoc]

/-- Value. The torus braid with no twist is the trivial braid. -/
theorem torusBraid_zero_twists (m : ℕ) : torusBraid m 0 = 1 :=
  torusBraid_zero_right m

/-- Value. On three strands the torus braid with `-1` twist is `(σ 1)⁻¹ * (σ 0)⁻¹`. -/
theorem torusBraid_three_neg_one_eq : torusBraid 3 (-1) = (σ 1)⁻¹ * (σ 0)⁻¹ := by
  rw [torusBraid_three, zpow_neg_one, mul_inv_rev]

/-- Value. The torus braid with `-n` twists is the inverse of the one with `n` twists. -/
theorem torusBraid_neg_eq_inv (m : ℕ) (n : ℤ) : torusBraid m (-n) = (torusBraid m n)⁻¹ :=
  torusBraid_neg m n

/-- Value. For a natural number `n` of twists the torus braid is the `n`-fold product of
`σ 0 * σ 1 * ⋯ * σ (m - 2)` with itself. -/
theorem torusBraid_natCast_eq (m n : ℕ) :
    torusBraid m (n : ℤ) = ((List.finRange (m - 1)).map σ).prod ^ n :=
  torusBraid_natCast m n

/-- Value. The exponent sum of the torus braid on `m` strands with `n` twists is `n * (m - 1)`;
for `n ≥ 0` this is the number of crossings of the standard diagram of the torus link. -/
theorem exponentSum_torusBraid_eq (m : ℕ) (n : ℤ) :
    Multiplicative.toAdd (exponentSum m (torusBraid m n)) = n * ((m - 1 : ℕ) : ℤ) :=
  toAdd_exponentSum_torusBraid m n

/-- Value. The torus braid on three strands with two twists has exponent sum `4`. -/
theorem exponentSum_torusBraid_three_two :
    Multiplicative.toAdd (exponentSum 3 (torusBraid 3 2)) = 4 := by
  rw [toAdd_exponentSum_torusBraid]
  rfl

/-- Value. The torus braid on two strands with three twists has exponent sum `3`. -/
theorem exponentSum_torusBraid_two_three :
    Multiplicative.toAdd (exponentSum 2 (torusBraid 2 3)) = 3 := by
  rw [toAdd_exponentSum_torusBraid]
  rfl

/-- Value. The torus braid on three strands with `-2` twists has exponent sum `-4`. -/
theorem exponentSum_torusBraid_three_neg_two :
    Multiplicative.toAdd (exponentSum 3 (torusBraid 3 (-2))) = -4 := by
  rw [toAdd_exponentSum_torusBraid]
  rfl

/-- Value. The permutation of the torus braid with one twist on three strands is the cyclic
rotation `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem toPerm_torusBraid_three_one_apply :
    toPerm 3 (torusBraid 3 1) 0 = 1 ∧ toPerm 3 (torusBraid 3 1) 1 = 2 ∧
      toPerm 3 (torusBraid 3 1) 2 = 0 := by
  rw [toPerm_torusBraid_one]
  decide

/-- Value. The permutation of the torus braid with `-1` twist on three strands is the inverse
rotation `0 ↦ 2 ↦ 1 ↦ 0`. -/
theorem toPerm_torusBraid_three_neg_one_apply :
    toPerm 3 (torusBraid 3 (-1)) 0 = 2 ∧ toPerm 3 (torusBraid 3 (-1)) 1 = 0 ∧
      toPerm 3 (torusBraid 3 (-1)) 2 = 1 := by
  rw [torusBraid_neg, map_inv, toPerm_torusBraid_one]
  decide

/-- Value. The permutation of a torus braid moves the point `x` to `x + n` modulo the number
of strands. -/
theorem toPerm_torusBraid_apply (m : ℕ) (n : ℤ) (x : Fin m) :
    ((toPerm m (torusBraid m n) x).val : ℤ) = ((x.val : ℤ) + n) % m :=
  toPerm_torusBraid_apply_val m n x

/-- Value. The permutation of a torus braid is a power of the cyclic rotation. -/
theorem toPerm_torusBraid_eq_finRotate_zpow (m : ℕ) (n : ℤ) :
    toPerm m (torusBraid m n) = finRotate m ^ n :=
  toPerm_torusBraid m n

end Values

section Properties

/-- Property. The torus braid with as many twists as strands is the full twist, the square of
the Garside element. -/
theorem torusBraid_self_eq_garside_sq (m : ℕ) : torusBraid m (m : ℤ) = garside m ^ 2 :=
  torusBraid_self m

/-- Property. Taking away as many twists as there are strands divides the torus braid by the
full twist. -/
theorem torusBraid_sub_self_eq (m : ℕ) (n : ℤ) :
    torusBraid m (n - m) = torusBraid m n * (garside m ^ 2)⁻¹ :=
  torusBraid_sub_self m n

/-- Property. A torus braid whose number of twists is a multiple of the number of strands is
central in the braid group. -/
theorem torusBraid_mul_central (m : ℕ) (k : ℤ) (b : BraidGroup m) :
    b * torusBraid m (m * k) = torusBraid m (m * k) * b :=
  Subgroup.mem_center_iff.1 (torusBraid_mul_mem_center m k) b

/-- Property. Adding twists multiplies torus braids. -/
theorem torusBraid_add_eq (m : ℕ) (a b : ℤ) :
    torusBraid m (a + b) = torusBraid m a * torusBraid m b :=
  torusBraid_add m a b

/-- Property. Torus braids with a natural number of twists are positive braids. -/
theorem torusBraid_mem_positiveSubmonoid (m n : ℕ) :
    torusBraid m (n : ℤ) ∈ positiveSubmonoid m := by
  rw [torusBraid_natCast]
  exact Submonoid.pow_mem _ (prod_map_σ_mem_positiveSubmonoid _) n

/-- Property. When the numbers of strands and of twists are coprime, the permutation of the
torus braid is a single cycle through all strands, so that the closure is a knot. -/
theorem toPerm_torusBraid_isCycle {m : ℕ} {n : ℤ} (hm : 2 ≤ m) (h : Int.gcd n m = 1) :
    (toPerm m (torusBraid m n)).IsCycle ∧
      (toPerm m (torusBraid m n)).support = Finset.univ := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hm0)
  have hkm : Nat.Coprime k m := by
    have h1 : Int.gcd (n % m) m = 1 := by rw [Int.gcd_emod, h]
    rw [hk, Int.gcd_natCast_natCast] at h1
    exact h1
  have hc : (finRotate m).IsCycle := isCycle_finRotate_of_le hm
  have ho : orderOf (finRotate m) = m := by
    rw [hc.orderOf, support_finRotate_of_le hm, Finset.card_univ, Fintype.card_fin]
  rw [← toPerm_torusBraid_emod, hk, toPerm_torusBraid, zpow_natCast]
  refine ⟨hc.pow_iff.2 (by rw [ho]; exact hkm), ?_⟩
  rw [Equiv.Perm.support_pow_coprime (by rw [ho]; exact hkm), support_finRotate_of_le hm]

/-- Property. Two strands lie in the same cycle of the permutation of the torus braid on `m`
strands with `n` twists exactly when their numbers are congruent modulo `gcd m n`. -/
theorem toPerm_torusBraid_sameCycle_iff (m : ℕ) (n : ℤ) (x y : Fin m) :
    (toPerm m (torusBraid m n)).SameCycle x y ↔ x.val ≡ y.val [MOD Int.gcd m n] :=
  sameCycle_toPerm_torusBraid_iff m n x y

/-- Property. The permutation of the torus braid on `m ≥ 1` strands with `n` twists has
`gcd m n` cycles, fixed points included. -/
theorem toPerm_torusBraid_card_cycles {m : ℕ} (hm : 0 < m) (n : ℤ) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm m (torusBraid m n)))) =
      Int.gcd m n :=
  card_quotient_sameCycle_toPerm_torusBraid hm n

/-- Value. The permutation of the torus braid on four strands with six twists has two
cycles. -/
theorem toPerm_torusBraid_four_six_card_cycles :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm 4 (torusBraid 4 6)))) = 2 :=
  card_quotient_sameCycle_toPerm_torusBraid (by decide) 6

/-- Property. The Garside element conjugates the torus braid with `n` twists to the `n`-th
power of `δ`, the product of all generators in decreasing order. -/
theorem garside_mul_torusBraid_eq (m : ℕ) (n : ℤ) :
    garside m * torusBraid m n * (garside m)⁻¹ = dualGarside m ^ n := by
  rw [garside_mul_torusBraid, mul_inv_cancel_right]

/-- Degenerate case. With at most one strand every torus braid is trivial. -/
theorem torusBraid_eq_one_of_le_one {m : ℕ} (hm : m ≤ 1) (n : ℤ) : torusBraid m n = 1 :=
  torusBraid_of_le_one hm n

end Properties

section Closures

/-- Example. The right-handed trefoil is a closure of the torus braid on two strands with three
twists. -/
theorem isClosure_torusBraid_two_three : IsClosure (torusBraid 2 3) Knot.rightTrefoil := by
  have h : torusBraid 2 3 = σ 0 ^ 3 := by
    rw [torusBraid_two]
    exact zpow_natCast (σ 0) 3
  rw [h]
  exact ClosedBraid.isClosure_rightTrefoil

/-- Example. The left-handed trefoil is a closure of the torus braid on two strands with `-3`
twists: negative numbers of twists give the mirror images. -/
theorem isClosure_torusBraid_two_neg_three : IsClosure (torusBraid 2 (-3)) Knot.leftTrefoil := by
  have h : torusBraid 2 (-3) = (σ 0)⁻¹ ^ 3 := by
    rw [torusBraid_two, zpow_neg, ← inv_zpow]
    exact zpow_natCast (σ 0)⁻¹ 3
  rw [h]
  exact ClosedBraid.isClosure_leftTrefoil

/-- Example. On one strand the unknot is a closure of every torus braid. -/
theorem isClosure_torusBraid_one (n : ℤ) : IsClosure (torusBraid 1 n) Knot.unknot := by
  rw [torusBraid_of_le_one le_rfl]
  exact ClosedBraid.isClosure_one_unknot

/-- Property. The torus link on the Clifford torus of the 3-sphere that winds `m` times in the angle
of the first complex coordinate and `n` times in that of the second is a closure of the torus braid
on `m` strands with `n` twists. -/
theorem exists_isClosure_toSphere_eq_torusLink {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) (Int.gcd n m),
      IsClosure (torusBraid m n) L ∧ L.toSphere = Knot.torusLink n m :=
  Checks.TorusLinkBraids.exists_isClosure_torusBraid hm hn

/-- Property. A closure of the torus braid on `m ≥ 1` strands with `n` twists has `gcd m n`
components. -/
theorem card_eq_gcd_of_isClosure_torusBraid {m : ℕ} (hm : 0 < m) {n : ℤ} {c : ℕ}
    {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) c}
    (h : IsClosure (torusBraid m n) L) : c = Int.gcd m n := by
  rw [← h.card_eq, card_quotient_sameCycle_toPerm_torusBraid hm n]

end Closures

section NonExamples

/-- Non-example. With at least two strands and a non-zero number of twists the torus braid is
not trivial. -/
theorem torusBraid_ne_one {m : ℕ} {n : ℤ} (hm : 2 ≤ m) (hn : n ≠ 0) : torusBraid m n ≠ 1 := by
  intro h
  have h1 := toAdd_exponentSum_torusBraid m n
  rw [h, map_one] at h1
  have h2 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by norm_cast; omega
  have h3 : Multiplicative.toAdd (1 : Multiplicative ℤ) = 0 := rfl
  rw [h3] at h1
  exact mul_ne_zero hn h2 h1.symm

/-- Non-example. With at least two strands, torus braids with different numbers of twists are
different braids. -/
theorem torusBraid_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (torusBraid m) := by
  intro a b h
  have h1 := toAdd_exponentSum_torusBraid m a
  rw [h, toAdd_exponentSum_torusBraid] at h1
  have h2 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by norm_cast; omega
  exact (mul_right_cancel₀ h2 h1).symm

/-- Non-example. With at least two strands a torus braid with a negative number of twists is
not a positive braid. -/
theorem torusBraid_neg_notMem_positiveSubmonoid {m : ℕ} {n : ℤ} (hm : 2 ≤ m) (hn : n < 0) :
    torusBraid m n ∉ positiveSubmonoid m := by
  intro h
  have h1 := toAdd_exponentSum_nonneg h
  rw [toAdd_exponentSum_torusBraid] at h1
  have h2 : (0 : ℤ) < ((m - 1 : ℕ) : ℤ) := by norm_cast; omega
  exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos hn h2))

/-- Non-example. On three strands the torus braid with one twist, `σ 0 * σ 1`, is not the
product `σ 1 * σ 0` of the generators in decreasing order: the order of the factors matters. -/
theorem torusBraid_three_one_ne_dualGarside : torusBraid 3 1 ≠ dualGarside 3 := by
  intro h
  have h1 := congrArg (fun b => toPerm 3 b 0) h
  simp only [toPerm_torusBraid_one] at h1
  rw [dualGarside_eq_prod] at h1
  revert h1
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
    List.prod_nil, mul_one, map_mul, Equiv.Perm.mul_apply, toPerm_σ_eq_swap]
  decide

/-- Non-example. On three strands the torus braid with one twist is not central: it does not
commute with the first generator. Only multiples of three twists give central braids. -/
theorem torusBraid_three_one_not_central : σ 0 * torusBraid 3 1 ≠ torusBraid 3 1 * σ 0 := by
  intro h
  have h1 := congrArg (fun b => toPerm 3 b 0) h
  simp only [map_mul, Equiv.Perm.mul_apply, toPerm_torusBraid_one, toPerm_σ_eq_swap] at h1
  revert h1
  decide

/-- Non-example. On two strands the torus braid with two twists has trivial permutation: its
two strands lie in different cycles, so its closure is not a knot. -/
theorem toPerm_torusBraid_two_two_not_sameCycle :
    ¬ (toPerm 2 (torusBraid 2 2)).SameCycle 0 1 := by
  rw [sameCycle_toPerm_torusBraid_iff]
  decide

/-- Non-example. A generator of the braid group on three strands is not a torus braid. -/
theorem σ_ne_torusBraid_three (i : Fin 2) (n : ℤ) : σ i ≠ torusBraid 3 n := by
  intro h
  have h1 := toAdd_exponentSum_torusBraid 3 n
  rw [← h, toAdd_exponentSum_σ] at h1
  have h2 : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
  omega

end NonExamples

end Braid
