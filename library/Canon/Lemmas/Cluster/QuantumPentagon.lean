import Canon.Lemmas.Cluster.PathOrdered
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The pentagon identity for the quantum wall-crossing automorphisms

The crossing towards the negative side of a wall with the function `1 + X` maps a monomial of
height `h` to a sum of monomials whose coefficients `Cluster.crossingCoeff v h j` are the
quantum binomial coefficients of `h` and `j`, for `h ≥ 0`, and their continuation to the
negative heights. They satisfy the rule of Pascal
`c (h + 1) j = v ^ j * c h j + v ^ (j - h - 1) * c h (j - 1)` for every integer `h`.

For the three walls of type `A₂` the pentagon identity compares two composites of crossings.
On the coefficients it is the identity
`∑ t, c b (j - t) * c (a + b - j + t) t * c (a - j) (i - t) = c a i * c (b + i) j`
of `Cluster.finsum_pentagonTerm`: both sides satisfy the same two recurrences in `a` and `b`,
which determine them from their values at `a = b = 0`.

## Main results

* `Cluster.crossingCoeff_add_one`: the rule of Pascal.
* `Cluster.finsum_pentagonTerm`: the pentagon identity for the coefficients.
* `Cluster.coeff_crossingComp_crossing_left`: the coefficients of a composite whose last map
  is the crossing of a wall.
-/

namespace Cluster

open Matrix Finset

section Series

variable {k : Type*} [Field k]

/-- The sign `-1` is not the sign of a non-negative integer. -/
theorem neg_one_ne_sign_of_nonneg {s : ℤ} (hs : 0 ≤ s) :
    (-1 : SignType) ≠ SignType.sign s := by
  rcases hs.eq_or_lt with rfl | h
  · simp
  · rw [sign_pos h]
    decide

/-- The product `wallFactor` at a non-negative height. -/
theorem wallFactor_natCast (v : kˣ) (f : PowerSeries k) (n : ℕ) :
    wallFactor v f (n : ℤ) =
      ∏ j ∈ range n, PowerSeries.rescale ((v : k) ^ (-(2 * (j : ℤ) + 1))) f := by
  rcases n with _ | n
  · simp [wallFactor]
  · have h : SignType.sign (((n + 1 : ℕ) : ℤ)) = 1 := sign_pos (by positivity)
    unfold wallFactor
    rw [h, Int.natAbs_natCast]
    refine prod_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val]
    simp

/-- The product `wallFactor` at a non-positive height. -/
theorem wallFactor_neg_natCast (v : kˣ) (f : PowerSeries k) (n : ℕ) :
    wallFactor v f (-(n : ℤ)) =
      ∏ j ∈ range n, PowerSeries.rescale ((v : k) ^ (2 * (j : ℤ) + 1)) f := by
  rcases n with _ | n
  · simp [wallFactor]
  · have h : SignType.sign (-((n + 1 : ℕ) : ℤ)) = -1 :=
      sign_neg (neg_lt_zero.2 (by positivity))
    unfold wallFactor
    rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    refine prod_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val]
    simp

/-- The series of the crossing towards the negative side of a wall with the function `1 + X`,
at the height `-n`, is inverse to the product `wallFactor`. -/
theorem crossingSeries_neg_natCast_mul (v : kˣ) (n : ℕ) :
    crossingSeries v (1 + PowerSeries.X : PowerSeries k) (-(n : ℤ)) (-1) *
      wallFactor v (1 + PowerSeries.X) (-(n : ℤ)) = 1 := by
  rcases n with _ | n
  · simp [crossingSeries, wallFactor]
  · have h : SignType.sign (-((n + 1 : ℕ) : ℤ)) = -1 :=
      sign_neg (neg_lt_zero.2 (by positivity))
    unfold crossingSeries
    rw [if_pos h.symm]
    exact PowerSeries.invOfUnit_mul _ 1
      (by rw [constantCoeff_wallFactor v (by simp), Units.val_one])

/-- The series of the crossings towards the negative side of a wall with the function `1 + X`,
at two consecutive heights: `G (h + 1) = G h * (1 + v ^ (-(2 * h + 1)) * X)`. -/
theorem crossingSeries_add_one (v : kˣ) (h : ℤ) :
    crossingSeries v (1 + PowerSeries.X : PowerSeries k) (h + 1) (-1) =
      crossingSeries v (1 + PowerSeries.X) h (-1) *
        (1 + PowerSeries.C ((v : k) ^ (-(2 * h + 1))) * PowerSeries.X) := by
  have hr : ∀ c : k, PowerSeries.rescale c (1 + PowerSeries.X : PowerSeries k) =
      1 + PowerSeries.C c * PowerSeries.X := fun c => by
    rw [map_add, map_one, PowerSeries.rescale_X]
  rcases le_or_gt 0 h with hh | hh
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hh
    unfold crossingSeries
    rw [if_neg (neg_one_ne_sign_of_nonneg hh), if_neg (neg_one_ne_sign_of_nonneg (by positivity)),
      ← Nat.cast_succ, wallFactor_natCast, wallFactor_natCast, prod_range_succ, hr]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, h = -((n + 1 : ℕ) : ℤ) := ⟨(-h - 1).toNat, by omega⟩
    have h1 := crossingSeries_neg_natCast_mul (k := k) v (n + 1)
    have h2 := crossingSeries_neg_natCast_mul (k := k) v n
    rw [wallFactor_neg_natCast, prod_range_succ, ← wallFactor_neg_natCast, hr] at h1
    have e1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by
      push_cast
      ring
    have e2 : -(2 * -((n + 1 : ℕ) : ℤ) + 1) = 2 * (n : ℤ) + 1 := by
      push_cast
      ring
    rw [e1, e2]
    linear_combination
      (crossingSeries v (1 + PowerSeries.X : PowerSeries k) (-((n + 1 : ℕ) : ℤ)) (-1) *
        (1 + PowerSeries.C ((v : k) ^ (2 * (n : ℤ) + 1)) * PowerSeries.X)) * h2 -
      crossingSeries v (1 + PowerSeries.X : PowerSeries k) (-(n : ℤ)) (-1) * h1

/-- The series of a crossing has the constant term `1`. -/
theorem constantCoeff_crossingSeries (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) (σ : SignType) :
    PowerSeries.constantCoeff (crossingSeries v f s σ) = 1 := by
  unfold crossingSeries
  split_ifs
  · rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  · exact constantCoeff_wallFactor v hf s

end Series

section Coeff

variable {k : Type*} [Field k]

/-- The coefficient of `z ^ (m + j • p*(n₀))` in the image of a monomial `z ^ m` of height `h`
under the crossing towards the negative side of a wall with the function `1 + X`; it is `0`
for `j < 0`. For `h ≥ 0` it is the quantum binomial coefficient of `h` and `j`. -/
noncomputable def crossingCoeff (v : kˣ) (h j : ℤ) : k :=
  if 0 ≤ j then (v : k) ^ (j * h) *
    PowerSeries.coeff j.toNat (crossingSeries v (1 + PowerSeries.X : PowerSeries k) h (-1))
  else 0

/-- The coefficient at a negative index is `0`. -/
theorem crossingCoeff_of_neg (v : kˣ) (h : ℤ) {j : ℤ} (hj : j < 0) : crossingCoeff v h j = 0 :=
  if_neg (not_le.2 hj)

/-- The image of a monomial under a crossing starts with the monomial itself. -/
theorem crossingCoeff_zero_right (v : kˣ) (h : ℤ) : crossingCoeff v h 0 = 1 := by
  rw [crossingCoeff, if_pos le_rfl, zero_mul, zpow_zero, one_mul, Int.toNat_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_crossingSeries v (by simp)]

/-- A monomial of height `0` is fixed by a crossing. -/
theorem crossingCoeff_zero_left (v : kˣ) (j : ℤ) :
    crossingCoeff v 0 j = if j = 0 then 1 else 0 := by
  have h0 : crossingSeries v (1 + PowerSeries.X : PowerSeries k) 0 (-1) = 1 := by
    simp [crossingSeries, wallFactor]
  unfold crossingCoeff
  rw [h0, PowerSeries.coeff_one]
  by_cases hj : 0 ≤ j
  · rw [if_pos hj, mul_zero, zpow_zero, one_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · rw [if_neg hj0, if_neg]
      omega
  · rw [if_neg hj, if_neg]
    omega

/-- The rule of Pascal for the coefficients of the crossings. -/
theorem crossingCoeff_add_one (v : kˣ) (h j : ℤ) :
    crossingCoeff v (h + 1) j =
      (v : k) ^ j * crossingCoeff v h j + (v : k) ^ (j - h - 1) * crossingCoeff v h (j - 1) := by
  have hv : (v : k) ≠ 0 := v.ne_zero
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [crossingCoeff_of_neg v _ hj, crossingCoeff_of_neg v _ hj,
      crossingCoeff_of_neg v _ (by omega : j - 1 < 0)]
    simp
  · rw [crossingCoeff_zero_right, crossingCoeff_zero_right,
      crossingCoeff_of_neg v _ (by norm_num)]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have e0 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have e0' : ((n : ℤ) + 1 - 1).toNat = n := by omega
    have hc : PowerSeries.coeff (n + 1)
        (crossingSeries v (1 + PowerSeries.X : PowerSeries k) (h + 1) (-1)) =
        PowerSeries.coeff (n + 1) (crossingSeries v (1 + PowerSeries.X : PowerSeries k) h (-1)) +
          (v : k) ^ (-(2 * h + 1)) *
            PowerSeries.coeff n (crossingSeries v (1 + PowerSeries.X : PowerSeries k) h (-1)) := by
      rw [crossingSeries_add_one, mul_add, mul_one, map_add, mul_left_comm,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
    unfold crossingCoeff
    rw [if_pos (by positivity), if_pos (by positivity), if_pos (by omega), e0, e0', hc]
    have e1 : (v : k) ^ (((n : ℤ) + 1) * (h + 1)) =
        (v : k) ^ ((n : ℤ) + 1) * (v : k) ^ (((n : ℤ) + 1) * h) := by
      rw [← zpow_add₀ hv]
      congr 1
      ring
    have e2 : (v : k) ^ (((n : ℤ) + 1) * (h + 1)) * (v : k) ^ (-(2 * h + 1)) =
        (v : k) ^ ((n : ℤ) + 1 - h - 1) * (v : k) ^ (((n : ℤ) + 1 - 1) * h) := by
      rw [← zpow_add₀ hv, ← zpow_add₀ hv]
      congr 1
      ring
    linear_combination
      (PowerSeries.coeff (n + 1)
        (crossingSeries v (1 + PowerSeries.X : PowerSeries k) h (-1))) * e1 +
      (PowerSeries.coeff n (crossingSeries v (1 + PowerSeries.X : PowerSeries k) h (-1))) * e2

/-- The rule of Pascal, with the arguments up to equalities. -/
theorem crossingCoeff_add_one' (v : kˣ) {h h' j j' e : ℤ} (hh : h' = h + 1) (hj : j' = j - 1)
    (he : e = j - h - 1) :
    crossingCoeff v h' j =
      (v : k) ^ j * crossingCoeff v h j + (v : k) ^ e * crossingCoeff v h j' := by
  subst hh hj he
  exact crossingCoeff_add_one v h j

/-- A function on the integers that vanishes off an interval has finite support. -/
theorem hasFiniteSupport_of_forall_eq_zero {F : ℤ → k} (lo hi : ℤ)
    (h : ∀ t, t < lo ∨ hi < t → F t = 0) : F.HasFiniteSupport :=
  (Set.finite_Icc lo hi).subset fun t ht => by
    by_contra hc
    rw [Set.mem_Icc] at hc
    exact ht (h t (by omega))

/-- A sum over the integers of terms that are a combination of two other families of terms, up
to a telescoping difference. -/
theorem finsum_eq_of_telescope {F G₁ G₂ U : ℤ → k} (c₁ c₂ : k)
    (hG₁ : G₁.HasFiniteSupport) (hG₂ : G₂.HasFiniteSupport) (hU : U.HasFiniteSupport)
    (h : ∀ t, F t = c₁ * G₁ t + c₂ * G₂ t + (U t - U (t + 1))) :
    ∑ᶠ t, F t = c₁ * ∑ᶠ t, G₁ t + c₂ * ∑ᶠ t, G₂ t := by
  have hU' : (fun t => U (t + 1)).HasFiniteSupport :=
    hU.fun_comp_of_injective (add_left_injective 1)
  have h1 : (fun t => c₁ * G₁ t).HasFiniteSupport := hG₁.fun_mul_right _
  have h2 : (fun t => c₂ * G₂ t).HasFiniteSupport := hG₂.fun_mul_right _
  have hs : ∑ᶠ t, U (t + 1) = ∑ᶠ t, U t :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := U)
  rw [finsum_congr h, finsum_add_distrib (h1.fun_add h2) (hU.fun_sub hU'),
    finsum_add_distrib h1 h2, finsum_sub_distrib hU hU', ← mul_finsum, ← mul_finsum, hs]
  ring

/-- The terms of the sum of the pentagon identity: the coefficient of the crossings of the
second wall, the ray and the first wall of type `A₂`, with `j - t`, `t` and `i - t` steps. -/
noncomputable def pentagonTerm (v : kˣ) (a b i j t : ℤ) : k :=
  crossingCoeff v b (j - t) * crossingCoeff v (a + b - j + t) t * crossingCoeff v (a - j) (i - t)

/-- The terms of the sum of the pentagon identity vanish for `t < 0` and for `j < t`. -/
theorem pentagonTerm_eq_zero (v : kˣ) (a b i j : ℤ) {t : ℤ} (ht : t < 0 ∨ j < t) :
    pentagonTerm v a b i j t = 0 := by
  unfold pentagonTerm
  rcases ht with ht | ht
  · rw [crossingCoeff_of_neg v _ ht, mul_zero, zero_mul]
  · rw [crossingCoeff_of_neg v _ (by omega : j - t < 0), zero_mul, zero_mul]

/-- The sum of the pentagon identity is a finite sum. -/
theorem hasFiniteSupport_pentagonTerm (v : kˣ) (a b i j : ℤ) :
    (pentagonTerm (k := k) v a b i j).HasFiniteSupport :=
  hasFiniteSupport_of_forall_eq_zero 0 j fun _ ht => pentagonTerm_eq_zero v a b i j ht

/-- The first recurrence of the sums of the pentagon identity. -/
theorem finsum_pentagonTerm_add_one_left (v : kˣ) (a b i j : ℤ) :
    ∑ᶠ t, pentagonTerm v (a + 1) b i j t =
      (v : k) ^ i * ∑ᶠ t, pentagonTerm v a b i j t +
        (v : k) ^ (i - a - 1) * ∑ᶠ t, pentagonTerm v a (b + 1) (i - 1) j t := by
  have hv : (v : k) ≠ 0 := v.ne_zero
  refine finsum_eq_of_telescope (U := fun t => (v : k) ^ (j - a - b - 1 + i - t) *
    (crossingCoeff v b (j - t) * crossingCoeff v (a + b - j + t) (t - 1) *
      crossingCoeff v (a - j) (i - t))) _ _ (hasFiniteSupport_pentagonTerm v a b i j)
    (hasFiniteSupport_pentagonTerm v a (b + 1) (i - 1) j) ?_ fun t => ?_
  · refine hasFiniteSupport_of_forall_eq_zero 0 j fun t ht => ?_
    rcases ht with ht | ht
    · rw [crossingCoeff_of_neg v _ (by omega : t - 1 < 0)]
      simp
    · rw [crossingCoeff_of_neg v _ (by omega : j - t < 0)]
      simp
  · have p1 : crossingCoeff v (a + 1 + b - j + t) t =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have p2 : crossingCoeff v (a + 1 - j) (i - t) =
        (v : k) ^ (i - t) * crossingCoeff v (a - j) (i - t) +
          (v : k) ^ (i - t - a + j - 1) * crossingCoeff v (a - j) (i - t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have p3 : crossingCoeff v (b + 1) (j - t) =
        (v : k) ^ (j - t) * crossingCoeff v b (j - t) +
          (v : k) ^ (j - t - b - 1) * crossingCoeff v b (j - t - 1) :=
      crossingCoeff_add_one' v rfl rfl (by ring)
    have p4 : crossingCoeff v (a + (b + 1) - j + t) t =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have e5 : crossingCoeff v (a - j) (i - 1 - t) = crossingCoeff v (a - j) (i - t - 1) := by
      congr 1
      ring
    have e6 : crossingCoeff v b (j - (t + 1)) = crossingCoeff v b (j - t - 1) := by
      congr 1
      ring
    have p7 : crossingCoeff v (a + b - j + (t + 1)) (t + 1 - 1) =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) := by
      rw [add_sub_cancel_right]
      exact crossingCoeff_add_one' v (by ring) rfl (by ring)
    have e8 : crossingCoeff v (a - j) (i - (t + 1)) = crossingCoeff v (a - j) (i - t - 1) := by
      congr 1
      ring
    simp only [pentagonTerm]
    rw [p1, p2, p3, p4, e5, e6, p7, e8]
    simp only [zpow_add₀ hv, zpow_sub₀ hv, zpow_one]
    field_simp
    ring

/-- The second recurrence of the sums of the pentagon identity. -/
theorem finsum_pentagonTerm_add_one_right (v : kˣ) (a b i j : ℤ) :
    ∑ᶠ t, pentagonTerm v a (b + 1) i j t =
      (v : k) ^ j * ∑ᶠ t, pentagonTerm v a b i j t +
        (v : k) ^ (j - b - i - 1) * ∑ᶠ t, pentagonTerm v a b i (j - 1) t := by
  have hv : (v : k) ≠ 0 := v.ne_zero
  refine finsum_eq_of_telescope (U := fun t => (v : k) ^ (j + j - t - a - b - 1) *
    (crossingCoeff v b (j - t) * crossingCoeff v (a + b - j + t) (t - 1) *
      crossingCoeff v (a - j) (i - t))) _ _ (hasFiniteSupport_pentagonTerm v a b i j)
    (hasFiniteSupport_pentagonTerm v a b i (j - 1)) ?_ fun t => ?_
  · refine hasFiniteSupport_of_forall_eq_zero 0 j fun t ht => ?_
    rcases ht with ht | ht
    · rw [crossingCoeff_of_neg v _ (by omega : t - 1 < 0)]
      simp
    · rw [crossingCoeff_of_neg v _ (by omega : j - t < 0)]
      simp
  · have p1 : crossingCoeff v (a + b - (j - 1) + t) t =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have p2 : crossingCoeff v (a - (j - 1)) (i - t) =
        (v : k) ^ (i - t) * crossingCoeff v (a - j) (i - t) +
          (v : k) ^ (i - t - a + j - 1) * crossingCoeff v (a - j) (i - t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have p3 : crossingCoeff v (b + 1) (j - t) =
        (v : k) ^ (j - t) * crossingCoeff v b (j - t) +
          (v : k) ^ (j - t - b - 1) * crossingCoeff v b (j - t - 1) :=
      crossingCoeff_add_one' v rfl rfl (by ring)
    have p4 : crossingCoeff v (a + (b + 1) - j + t) t =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    have e5 : crossingCoeff v b (j - 1 - t) = crossingCoeff v b (j - t - 1) := by
      congr 1
      ring
    have e6 : crossingCoeff v b (j - (t + 1)) = crossingCoeff v b (j - t - 1) := by
      congr 1
      ring
    have p7 : crossingCoeff v (a + b - j + (t + 1)) (t + 1 - 1) =
        (v : k) ^ t * crossingCoeff v (a + b - j + t) t +
          (v : k) ^ (j - a - b - 1) * crossingCoeff v (a + b - j + t) (t - 1) := by
      rw [add_sub_cancel_right]
      exact crossingCoeff_add_one' v (by ring) rfl (by ring)
    have e8 : crossingCoeff v (a - j) (i - (t + 1)) = crossingCoeff v (a - j) (i - t - 1) := by
      congr 1
      ring
    simp only [pentagonTerm]
    rw [p1, p2, p3, p4, e5, e6, p7, e8]
    simp only [zpow_add₀ hv, zpow_sub₀ hv, zpow_one]
    field_simp
    ring

/-- A family of numbers that satisfies the two recurrences of the pentagon identity, vanishes
at the origin and for a negative index, vanishes. -/
theorem eq_zero_of_pentagon_recurrence (v : kˣ) {T : ℤ → ℤ → ℤ → ℤ → k}
    (hA : ∀ a b i j, T (a + 1) b i j =
      (v : k) ^ i * T a b i j + (v : k) ^ (i - a - 1) * T a (b + 1) (i - 1) j)
    (hB : ∀ a b i j, T a (b + 1) i j =
      (v : k) ^ j * T a b i j + (v : k) ^ (j - b - i - 1) * T a b i (j - 1))
    (h0 : ∀ i j, T 0 0 i j = 0) (hneg : ∀ a b i j, i < 0 ∨ j < 0 → T a b i j = 0)
    (a b i j : ℤ) : T a b i j = 0 := by
  have hv : (v : k) ≠ 0 := v.ne_zero
  have h1 : ∀ b i j, T 0 b i j = 0 := by
    intro b
    induction b using Int.induction_on with
    | zero => exact h0
    | succ n ih =>
      intro i j
      rw [hB, ih, ih, mul_zero, mul_zero, add_zero]
    | pred n ih =>
      intro i j
      have key : ∀ j : ℤ, -1 ≤ j → T 0 (-(n : ℤ) - 1) i j = 0 := by
        intro j hj
        induction j, hj using Int.leInduction with
        | base => exact hneg _ _ _ _ (Or.inr (by norm_num))
        | succ j hj ihj =>
          have h := hB 0 (-(n : ℤ) - 1) i (j + 1)
          rw [sub_add_cancel, ih, add_sub_cancel_right, ihj, mul_zero, add_zero] at h
          exact (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hv)
      rcases lt_or_ge j 0 with hj | hj
      · exact hneg _ _ _ _ (Or.inr hj)
      · exact key j (by omega)
  revert b i j
  induction a using Int.induction_on with
  | zero => exact h1
  | succ n ih =>
    intro b i j
    rw [hA, ih, ih, mul_zero, mul_zero, add_zero]
  | pred n ih =>
    have key : ∀ i : ℤ, -1 ≤ i → ∀ b j, T (-(n : ℤ) - 1) b i j = 0 := by
      intro i hi
      induction i, hi using Int.leInduction with
      | base => exact fun b j => hneg _ _ _ _ (Or.inl (by norm_num))
      | succ i hi ihi =>
        intro b j
        have h := hA (-(n : ℤ) - 1) b (i + 1) j
        rw [sub_add_cancel, ih, add_sub_cancel_right, ihi, mul_zero, add_zero] at h
        exact (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hv)
    intro b i j
    rcases lt_or_ge i 0 with hi | hi
    · exact hneg _ _ _ _ (Or.inl hi)
    · exact key i (by omega) b j

/-- The pentagon identity for the coefficients of the crossings of the walls of type `A₂`: the
sum over `t` of the coefficients of the crossings of the second wall, the ray and the first
wall, with `j - t`, `t` and `i - t` steps, is the coefficient of the crossings of the first
wall and the second wall, with `i` and `j` steps. -/
theorem finsum_pentagonTerm (v : kˣ) (a b i j : ℤ) :
    ∑ᶠ t, pentagonTerm v a b i j t = crossingCoeff v a i * crossingCoeff v (b + i) j := by
  refine sub_eq_zero.1 (eq_zero_of_pentagon_recurrence v
    (T := fun a b i j => ∑ᶠ t, pentagonTerm v a b i j t -
      crossingCoeff v a i * crossingCoeff v (b + i) j) ?_ ?_ ?_ ?_ a b i j)
  · intro a b i j
    have e : crossingCoeff v (b + 1 + (i - 1)) j = crossingCoeff v (b + i) j := by
      congr 1
      ring
    rw [finsum_pentagonTerm_add_one_left, crossingCoeff_add_one v a i, e]
    ring
  · intro a b i j
    have p : crossingCoeff v (b + 1 + i) j = (v : k) ^ j * crossingCoeff v (b + i) j +
        (v : k) ^ (j - b - i - 1) * crossingCoeff v (b + i) (j - 1) :=
      crossingCoeff_add_one' v (by ring) rfl (by ring)
    rw [finsum_pentagonTerm_add_one_right, p]
    ring
  · intro i j
    rw [sub_eq_zero, finsum_eq_single _ j fun t ht => by
      unfold pentagonTerm
      rw [crossingCoeff_zero_left, if_neg (by omega), zero_mul, zero_mul]]
    have e : (0 : ℤ) + 0 - j + j = 0 := by ring
    unfold pentagonTerm
    rw [e, sub_self, zero_add, zero_sub, crossingCoeff_zero_right, crossingCoeff_zero_left,
      crossingCoeff_zero_left]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, crossingCoeff_zero_right, neg_zero, sub_zero, crossingCoeff_zero_left]
      ring
    · rw [if_neg hj]
      by_cases hi : i = 0
      · subst hi
        rw [crossingCoeff_zero_left, if_neg hj]
        ring
      · rw [if_neg hi]
        ring
  · intro a b i j hij
    have hsum : ∑ᶠ t, pentagonTerm v a b i j t = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      rcases hij with hi | hj
      · unfold pentagonTerm
        rcases lt_or_ge t 0 with ht | ht
        · rw [crossingCoeff_of_neg v _ ht, mul_zero, zero_mul]
        · rw [crossingCoeff_of_neg v _ (by omega : i - t < 0), mul_zero]
      · exact pentagonTerm_eq_zero v a b i j (by omega)
    rw [hsum, zero_sub, neg_eq_zero]
    rcases hij with hi | hj
    · rw [crossingCoeff_of_neg v _ hi, zero_mul]
    · rw [crossingCoeff_of_neg v _ hj, mul_zero]

end Coeff

section Comp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- The coefficients of a composite whose last map is the crossing of a wall: a sum over the
multiples of the normal of the wall. -/
theorem coeff_crossingComp_crossing_left (W : Wall B k) (v : kˣ) (σ : SignType)
    (Θ : (ι → ℤ) → MvPowerSeries ex k) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (crossingComp B (W.crossing v σ) Θ m) =
      ∑ r ∈ (range (ν.degree + 1)).filter fun r => r • W.normal ≤ ν,
        MvPowerSeries.coeff (ν - r • W.normal) (Θ m) *
          MvPowerSeries.coeff (r • W.normal)
            (W.crossing v σ (m + wallExponent B (ν - r • W.normal))) := by
  rw [coeff_crossingComp]
  symm
  refine Finset.sum_of_injOn (fun r => (ν - r • W.normal, r • W.normal)) ?_ ?_ ?_
    fun r _ => rfl
  · intro r _ r' _ h
    exact W.nsmul_normal_injective (congrArg Prod.snd h)
  · intro r hr
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hr
    rw [Finset.mem_coe, mem_antidiagonal]
    exact tsub_add_cancel_of_le hr.2
  · intro p hp hnot
    by_contra h0
    obtain ⟨-, h2⟩ := ne_zero_and_ne_zero_of_mul h0
    obtain ⟨r, hr⟩ := W.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ _ h2
    rw [mem_antidiagonal] at hp
    refine hnot ⟨r, ?_, Prod.ext ?_ hr.symm⟩
    · rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
      have hle : r • W.normal ≤ ν := by
        rw [← hr, ← hp]
        exact le_add_self
      refine ⟨?_, hle⟩
      have hd := Finsupp.degree_mono hle
      rw [map_nsmul, smul_eq_mul] at hd
      exact (Nat.le_mul_of_pos_right r W.normal_degree_pos).trans hd
    · change ν - r • W.normal = p.1
      rw [← hr, ← hp, add_tsub_cancel_right]

end Comp

section CrossingCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [Field k]

/-- The coefficients of the crossing towards the negative side of a wall with the function
`1 + X`. -/
theorem Wall.coeff_crossing_nsmul_of_series (W : Wall B k) (hW : W.series = 1 + PowerSeries.X)
    (v : kˣ) (m : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (W.crossing v (-1) m) =
      crossingCoeff v (wallHeight W.normal m) j := by
  rw [W.coeff_crossing_nsmul, hW, crossingCoeff, if_pos (Int.natCast_nonneg j), Int.toNat_natCast,
    Units.val_zpow_eq_zpow_val]

end CrossingCoeff

end Cluster
