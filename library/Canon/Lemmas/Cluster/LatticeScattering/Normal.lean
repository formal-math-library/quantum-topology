/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LatticeScattering.Crossing

/-!
# The normals of a wall

The primitive integral vectors that are orthogonal to the hyperplane of a wall are its normal and
the opposite vector. Crossing the wall multiplies `x ^ g` by `f ^ (n · g)` for the one of the two
that is negative on the velocity. The cone of a wall determines the vector `a`, so that a wall is
the pair of its cone and its function.

## Main statements

* `Cluster.LatticeWall.isPrimitive_orthogonal_iff`;
* `Cluster.LatticeWall.crossing_eq_of_neg`;
* `Cluster.LatticeWall.exponent_eq_of_support_eq`.
-/

open Matrix

noncomputable section

namespace Cluster.LatticeWall

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {d : ex → ℕ+} {k : Type*} [CommRing k]
  (W : LatticeWall d k)

/-- The normal of a wall is primitive. -/
theorem gcd_normal : Finset.univ.gcd W.normal = 1 := by
  set G := Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ)
  have hdvd (j : ex) : Finset.univ.gcd W.normal ∣ W.normal j := Finset.gcd_dvd (Finset.mem_univ _)
  have h : (G * (Finset.univ.gcd W.normal).natAbs) ∣ G * 1 := by
    rw [mul_one]
    refine Finset.dvd_gcd fun j _ => ?_
    have hj := congrArg Int.natAbs (W.gcd_mul_normal_coe j)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hj
    rw [show W.exponent j * (d j : ℕ) = G * (W.normal j).natAbs from hj.symm]
    exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 (hdvd j))
  rw [← Finset.normalize_gcd, normalize_eq_one, Int.isUnit_iff_natAbs_eq]
  exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left W.gcd_pos h)

/-- The normal of a wall is orthogonal to the points of its hyperplane and to no others. -/
theorem intPairing_normal_eq_zero_iff (x : ι → ℝ) :
    intPairing W.normal x = 0 ↔ ∑ j : ex, (W.exponent j * (d j : ℕ) : ℝ) * x j = 0 := by
  rw [← W.gcd_mul_intPairing_normal, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 W.gcd_pos.ne')]

/-- **The two normals of a wall**: the primitive integral vectors that are orthogonal to its
hyperplane are the normal and its opposite. -/
theorem isPrimitive_orthogonal_iff (n : ι → ℤ) :
    (Finset.univ.gcd n = 1 ∧ ∀ x : ι → ℝ, ∑ j : ex, (W.exponent j * (d j : ℕ) : ℝ) * x j = 0 →
      intPairing n x = 0) ↔ n = W.normal ∨ n = -W.normal := by
  classical
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨j, hj⟩ : ∃ j, W.normal j ≠ 0 := by
      by_contra! hall
      have h0 := W.gcd_normal
      rw [Finset.gcd_eq_zero_iff.2 fun j _ => hall j] at h0
      exact zero_ne_one h0
    have hprop (i : ι) : W.normal j * n i = n j * W.normal i := by
      have hx (c : ι → ℤ) : intPairing c ((W.normal j : ℝ) • Pi.single i 1 -
          (W.normal i : ℝ) • Pi.single j 1) = W.normal j * c i - W.normal i * c j := by
        simp [intPairing, dotProduct_sub]
      have h1 := h _ ((W.intPairing_normal_eq_zero_iff _).1 ((hx W.normal).trans (by ring)))
      rw [hx, sub_eq_zero] at h1
      rw [mul_comm (n j)]
      exact_mod_cast h1
    have hg : Associated (W.normal j) (n j) := by
      have := congrArg (Finset.univ.gcd ·) (funext hprop)
      rw [← normalize_eq_normalize_iff_associated]
      simpa only [Finset.gcd_mul_left, hn, W.gcd_normal, mul_one] using this
    refine (Int.associated_iff.1 hg).imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_
    · exact mul_left_cancel₀ hj ((hprop i).trans (by rw [h]))
    · exact mul_left_cancel₀ hj ((hprop i).trans (by rw [h, Pi.neg_apply, neg_mul_neg]))
  · rintro (rfl | rfl)
    · exact ⟨W.gcd_normal, fun x => (W.intPairing_normal_eq_zero_iff x).2⟩
    · refine ⟨?_, fun x hx => ?_⟩
      · have := Finset.gcd_mul_left (s := Finset.univ) (f := W.normal) (a := -1)
        simpa [W.gcd_normal, Pi.neg_def, ← Int.abs_eq_normalize] using this
      · have := (W.intPairing_normal_eq_zero_iff x).2 hx
        rw [intPairing_neg_left, this, neg_zero]

/-- The action of a crossing in terms of the normal that is negative on the velocity. -/
theorem crossing_eq_of_neg {n : ι → ℤ} (hn : n = W.normal ∨ n = -W.normal) {v : ι → ℝ}
    (hv : intPairing n v < 0) (g : ι → ℤ) :
    W.crossing v g = PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k))
      (W.unit ^ (n ⬝ᵥ g)).val := by
  rw [crossing]
  rcases hn with rfl | rfl
  · rw [sign_neg hv]
    simp
  · rw [intPairing_neg_left, neg_neg_iff_pos] at hv
    rw [sign_pos hv]
    simp

/-- The entries of the normal are not negative. -/
theorem normal_nonneg (i : ι) : 0 ≤ W.normal i := by
  by_cases hi : i ∈ ex
  · rw [show i = ((⟨i, hi⟩ : ex) : ι) from rfl, normal, Subtype.val_injective.extend_apply]
    exact Int.natCast_nonneg _
  · exact (W.normal_of_notMem hi).ge

/-- The normal is not zero. -/
theorem normal_ne_zero : W.normal ≠ 0 := fun h => by
  have h0 := W.gcd_normal
  rw [Finset.gcd_eq_zero_iff.2 fun j _ => congrFun h j] at h0
  exact zero_ne_one h0

/-- A wall spans its hyperplane. -/
theorem span_support : Submodule.span ℝ W.support =
    LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ W.normal : ι → ℝ)) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 fun y hy =>
    (W.intPairing_normal_eq_zero_iff y).2 (W.support_subset y hy)) ?_
  have h := finrank_ker_dotProduct (c := (Int.cast ∘ W.normal : ι → ℝ)) fun h0 =>
    W.normal_ne_zero (funext fun i => Int.cast_eq_zero.1 (congrFun h0 i))
  have h' := W.support_dim
  omega

/-- **A wall is determined by its cone and its function**: the cone determines the vector `a`. -/
theorem exponent_eq_of_support_eq {W W' : LatticeWall d k} (h : W.support = W'.support) :
    W.exponent = W'.exponent := by
  have hN : W'.normal = W.normal := by
    refine ((W.isPrimitive_orthogonal_iff W'.normal).1
      ⟨W'.gcd_normal, fun x hx => ?_⟩).resolve_right fun h0 => W.normal_ne_zero (funext fun i => ?_)
    · have hx' : x ∈ Submodule.span ℝ W.support := by
        rw [W.span_support]
        exact (W.intPairing_normal_eq_zero_iff x).2 hx
      rw [h, W'.span_support] at hx'
      exact hx'
    · have h1 := W'.normal_nonneg i
      rw [h0, Pi.neg_apply, neg_nonneg] at h1
      exact le_antisymm h1 (W.normal_nonneg i)
  set G := Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ)
  set G' := Finset.univ.gcd fun i : ex => W'.exponent i * (d i : ℕ)
  have key (j : ex) : G' * W.exponent j = G * W'.exponent j := by
    have h1 := W.gcd_mul_normal_coe j
    have h2 := W'.gcd_mul_normal_coe j
    rw [hN] at h2
    have h3 : (G' * W.exponent j : ℤ) = G * W'.exponent j :=
      mul_right_cancel₀ (Int.natCast_ne_zero.2 (d j).ne_zero)
        (by linear_combination G * h2 - G' * h1)
    exact_mod_cast h3
  have hG : G' = G := by
    have := congrArg (Finset.univ.gcd ·) (funext key)
    simpa only [Finset.gcd_mul_left, W.exponent_primitive, W'.exponent_primitive, normalize_eq,
      mul_one] using this
  exact Finsupp.ext fun j => mul_left_cancel₀ W.gcd_pos.ne'
    ((congrArg (· * _) hG.symm).trans (key j))

end Cluster.LatticeWall
