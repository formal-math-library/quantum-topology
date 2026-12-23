/-
The derivation of a polynomial ring in central variables that sends the variables to given
central elements.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Abel

/-!
# A derivation of a polynomial ring in central variables

Let `R` be a ring, not necessarily commutative, and let `u j` be central elements of `R`.  On the
ring `R[C_j]` of polynomials in central variables `C_j` there is one additive map that vanishes on
`R`, sends `C_j` to `u j` and satisfies the Leibniz rule.  If `2 = 0` in `R`, then it squares to
zero and preserves the two-sided ideal of the squares `C_j ^ 2`.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.centralDerivation`: the derivation.

## Main results

* `ComparisonTheorems.SliceAlgebra.centralDerivation_mul`: the Leibniz rule.
* `ComparisonTheorems.SliceAlgebra.centralDerivation_centralDerivation`: it squares to zero.
* `ComparisonTheorems.SliceAlgebra.centralDerivation_mem`: it preserves the ideal of the squares.
-/

namespace ComparisonTheorems.SliceAlgebra

open AddMonoidAlgebra

variable {R σ : Type*} [Ring R] [Fintype σ]

/-- The derivation `∑ j, u j ∂/∂C_j` of the ring of polynomials over `R` in central variables
`C_j`. -/
noncomputable def centralDerivation (u : σ → R) :
    AddMonoidAlgebra R (σ →₀ ℕ) →+ AddMonoidAlgebra R (σ →₀ ℕ) :=
  (Finsupp.liftAddHom fun e : σ →₀ ℕ => ∑ j, (singleAddHom (e - Finsupp.single j 1)).comp
    (AddMonoidHom.mulLeft (e j * u j))).comp coeffAddEquiv.toAddMonoidHom

/-- The derivation on a monomial. -/
theorem centralDerivation_single (u : σ → R) (e : σ →₀ ℕ) (r : R) :
    centralDerivation u (single e r) =
      ∑ j, single (e - Finsupp.single j 1) (e j * u j * r) := by
  simp [centralDerivation]

/-- The Leibniz rule. -/
theorem centralDerivation_mul (u : σ → R) (hu : ∀ j r, u j * r = r * u j)
    (a b : AddMonoidAlgebra R (σ →₀ ℕ)) :
    centralDerivation u (a * b) = centralDerivation u a * b + a * centralDerivation u b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | single e r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | single f s =>
      rw [single_mul_single, centralDerivation_single, centralDerivation_single,
        centralDerivation_single, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (single (e + f - Finsupp.single j 1) ((e j : R) * u j * r * s) :
          AddMonoidAlgebra R (σ →₀ ℕ)) =
            single (e - Finsupp.single j 1 + f) ((e j : R) * u j * r * s) := by
        by_cases h : e j = 0
        · simp [h]
        · congr 1
          ext i
          by_cases hi : i = j
          · subst hi; simp; omega
          · simp [Ne.symm hi]
      have h2 : (single (e + f - Finsupp.single j 1) (r * ((f j : R) * u j * s)) :
          AddMonoidAlgebra R (σ →₀ ℕ)) =
            single (e + (f - Finsupp.single j 1)) (r * ((f j : R) * u j * s)) := by
        by_cases h : f j = 0
        · simp [h]
        · congr 1
          ext i
          by_cases hi : i = j
          · subst hi; simp; omega
          · simp [Ne.symm hi]
      have h3 : r * ((f j : R) * u j * s) = (f j : R) * u j * r * s := by
        rw [← mul_assoc, ← mul_assoc, ← (Nat.cast_commute (f j) r).eq, mul_assoc (f j : R), ← hu,
          ← mul_assoc]
      rw [single_mul_single, single_mul_single, ← h1, ← h2, ← single_add, h3, Finsupp.add_apply,
        Nat.cast_add, add_mul, add_mul, mul_assoc _ r s, mul_assoc _ r s]

/-- If `2 = 0`, then the derivation squares to zero. -/
theorem centralDerivation_centralDerivation (h2 : (2 : R) = 0) (u : σ → R)
    (hu : ∀ j r, u j * r = r * u j) (a : AddMonoidAlgebra R (σ →₀ ℕ)) :
    centralDerivation u (centralDerivation u a) = 0 := by
  classical
  have hadd : ∀ r : R, r + r = 0 := fun r => by rw [← two_mul, h2, zero_mul]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha', add_zero]
  | single e r =>
    simp only [centralDerivation_single, map_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ -
      by_cases hij : i = j
      · subst hij
        rw [← single_add, hadd, single_zero]
      · have h1 : e - Finsupp.single i 1 - Finsupp.single j 1 =
            e - Finsupp.single j 1 - Finsupp.single i 1 := tsub_right_comm
        have h3 : (((e - Finsupp.single i 1 : σ →₀ ℕ) j : ℕ) : R) * u j * ((e i : R) * u i * r) =
            (((e - Finsupp.single j 1 : σ →₀ ℕ) i : ℕ) : R) * u i * ((e j : R) * u j * r) := by
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij),
            Finsupp.single_eq_of_ne hij, tsub_zero, tsub_zero]
          simp only [mul_assoc]
          rw [← mul_assoc (u j), ← (Nat.cast_commute (e i) (u j)).eq, ← mul_assoc (u i),
            ← (Nat.cast_commute (e j) (u i)).eq]
          simp only [← mul_assoc]
          rw [← (Nat.cast_commute (e i) (e j : R)).eq, mul_assoc _ (u j) (u i), hu j (u i)]
          simp only [mul_assoc]
        simp only
        rw [h1, h3, ← single_add, hadd, single_zero]
    · rintro ⟨i, j⟩ - h e'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, -⟩ := e'
      refine h ?_
      have h3 : (((e - Finsupp.single j 1 : σ →₀ ℕ) j : ℕ) : R) * ((e j : ℕ) : R) = 0 := by
        have h4 : 2 ∣ (e - Finsupp.single j 1 : σ →₀ ℕ) j * e j := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          rcases Nat.even_or_odd (e j) with h | h
          · exact h.two_dvd.mul_left _
          · exact (Nat.Odd.sub_odd h odd_one).two_dvd.mul_right _
        obtain ⟨c, hc⟩ := h4
        rw [← Nat.cast_mul, hc, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (u j), ← (Nat.cast_commute (e j) (u j)).eq]
      simp only [← mul_assoc]
      rw [h3]
      simp
    · simp
    · simp

/-- If `2 = 0`, then the derivation preserves the ideal of the squares of the variables. -/
theorem centralDerivation_mem (h2 : (2 : R) = 0) (u : σ → R) (hu : ∀ j r, u j * r = r * u j)
    {a : AddMonoidAlgebra R (σ →₀ ℕ)}
    (ha : a ∈ TwoSidedIdeal.span (Set.range fun j : σ =>
      (single (Finsupp.single j 1) 1 : AddMonoidAlgebra R (σ →₀ ℕ)) ^ 2)) :
    centralDerivation u a ∈ TwoSidedIdeal.span (Set.range fun j : σ =>
      (single (Finsupp.single j 1) 1 : AddMonoidAlgebra R (σ →₀ ℕ)) ^ 2) := by
  induction ha using TwoSidedIdeal.span_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    have : centralDerivation u
        ((single (Finsupp.single j 1) 1 : AddMonoidAlgebra R (σ →₀ ℕ)) ^ 2) = 0 := by
      rw [single_pow, centralDerivation_single]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : j = i
      · subst h; simp [h2]
      · simp [h]
    rw [this]
    exact TwoSidedIdeal.zero_mem _
  | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact TwoSidedIdeal.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ hx
  | left_absorb a x h hx =>
    rw [centralDerivation_mul u hu]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ h)
      (TwoSidedIdeal.mul_mem_left _ _ _ hx)
  | right_absorb b x h hx =>
    rw [centralDerivation_mul u hu]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ hx)
      (TwoSidedIdeal.mul_mem_right _ _ _ h)

end ComparisonTheorems.SliceAlgebra
