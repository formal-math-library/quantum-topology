import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Order

/-!
# Exponents of monomials in generators of given degrees

For generators with degrees `n i`, an exponent is *allowed* when a generator of odd degree occurs
at most once. The sign of the product of two ordered monomials is given by a biadditive function
of the exponents.

* `DerivedGeometry.FreeExtension.weight`: the degree of a monomial.
* `DerivedGeometry.FreeExtension.crossing`: the exponent of the sign of a product.
-/

universe u

namespace DerivedGeometry.FreeExtension

variable {ι : Type u} (n : ι → ℕ)

/-- A generator of odd degree occurs at most once. -/
def IsAllowed (e : ι →₀ ℕ) : Prop :=
  ∀ i, Odd (n i) → e i ≤ 1

/-- The allowed exponents. -/
abbrev Exponent : Type u := {e : ι →₀ ℕ // IsAllowed n e}

/-- The degree of the monomial with a given exponent. -/
def weight (e : ι →₀ ℕ) : ℕ :=
  e.sum fun i r => r * n i

variable {n}

theorem isAllowed_zero : IsAllowed n 0 := fun i _ => by simp

theorem IsAllowed.mono {e f : ι →₀ ℕ} (hf : IsAllowed n f) (h : e ≤ f) : IsAllowed n e :=
  fun i hi => (h i).trans (hf i hi)

theorem IsAllowed.of_add_left {e f : ι →₀ ℕ} (h : IsAllowed n (e + f)) : IsAllowed n e :=
  h.mono le_self_add

theorem IsAllowed.of_add_right {e f : ι →₀ ℕ} (h : IsAllowed n (e + f)) : IsAllowed n f :=
  h.mono le_add_self

@[simp] theorem weight_zero : weight n (0 : ι →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

theorem weight_add (e f : ι →₀ ℕ) : weight n (e + f) = weight n e + weight n f :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

@[simp] theorem weight_single (i : ι) (r : ℕ) : weight n (Finsupp.single i r) = r * n i :=
  Finsupp.sum_single_index (zero_mul _)

/-- A generator occurring in a monomial has at most the degree of the monomial. -/
theorem degree_le_weight {e : ι →₀ ℕ} {i : ι} (hi : i ∈ e.support) : n i ≤ weight n e :=
  (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))).trans
    (Finset.single_le_sum (f := fun j => e j * n j) (fun _ _ => Nat.zero_le _) hi)

variable [LinearOrder ι]

variable (n) in
/-- The number of transpositions of odd factors that order the product of two monomials, up to
parity. -/
def crossing (e f : ι →₀ ℕ) : ℕ :=
  e.sum fun i a => f.sum fun j b => if j < i then a * n i * (b * n j) else 0

@[simp] theorem crossing_zero_left (f : ι →₀ ℕ) : crossing n 0 f = 0 :=
  Finsupp.sum_zero_index

@[simp] theorem crossing_zero_right (e : ι →₀ ℕ) : crossing n e 0 = 0 := by
  simp [crossing, Finsupp.sum]

theorem crossing_add_left (e e' f : ι →₀ ℕ) :
    crossing n (e + e') f = crossing n e f + crossing n e' f := by
  refine Finsupp.sum_add_index' (fun i => ?_) fun i a a' => ?_
  · simp [Finsupp.sum]
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun j _ => ?_
    split_ifs
    · ring
    · rfl

theorem crossing_add_right (e f f' : ι →₀ ℕ) :
    crossing n e (f + f') = crossing n e f + crossing n e f' := by
  rw [crossing, crossing, crossing, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => Finsupp.sum_add_index' (fun j => ?_) fun j b b' => ?_
  · simp
  · split_ifs
    · ring
    · rfl

/-- If all generators of `e` come before those of `f`, the product is already in order. -/
theorem crossing_eq_zero {e f : ι →₀ ℕ} (h : ∀ i ∈ e.support, ∀ j ∈ f.support, i ≤ j) :
    crossing n e f = 0 :=
  Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => if_neg (not_lt.2 (h i hi j hj))

/-- The signs of the two products of monomials with allowed product differ by the sign of the
degrees. -/
theorem even_crossing_add {e f : ι →₀ ℕ} (h : IsAllowed n (e + f)) :
    Even ((weight n e * weight n f : ℕ) + (crossing n e f + crossing n f e : ℕ) : ℤ) := by
  classical
  have hsum : weight n e * weight n f =
      crossing n e f + crossing n f e + ∑ i ∈ e.support, e i * n i * (f i * n i) := by
    have hswap : crossing n f e =
        ∑ i ∈ e.support, ∑ j ∈ f.support, if i < j then e i * n i * (f j * n j) else 0 := by
      simp only [crossing, Finsupp.sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        split_ifs
        · ring
        · rfl
    have hdiag : ∑ i ∈ e.support, e i * n i * (f i * n i) =
        ∑ i ∈ e.support, ∑ j ∈ f.support, if i = j then e i * n i * (f j * n j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      split_ifs with hi
      · rfl
      · simp [Finsupp.notMem_support_iff.1 hi]
    rw [hswap, hdiag, weight, weight, crossing, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji, hji.asymm, hji.ne']
    · simp
    · simp [hij, hij.asymm, hij.ne]
  have heven : Even (∑ i ∈ e.support, e i * n i * (f i * n i)) := by
    refine Finset.even_sum _ fun i _ => ?_
    rcases Nat.even_or_odd (n i) with hi | hi
    · exact ((hi.mul_left _).mul_right _)
    · have := h i hi
      rw [Finsupp.add_apply] at this
      rcases Nat.eq_zero_or_pos (e i) with h0 | h0
      · simp [h0]
      · simp [show f i = 0 by omega]
  rw [← Nat.cast_add, Int.even_coe_nat, hsum]
  obtain ⟨r, hr⟩ := heven
  exact ⟨crossing n e f + crossing n f e + r, by omega⟩

end DerivedGeometry.FreeExtension
