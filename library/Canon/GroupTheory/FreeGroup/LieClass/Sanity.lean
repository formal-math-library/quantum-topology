import Canon.GroupTheory.FreeGroup.LieClass
import Canon.Lemmas.ComplementaryLemmas.FreeGroup.LieClassKernel
import Canon.Lemmas.GroupTheory.LieClass

/-!
# Tests for the class of an element of a free group in the free Lie algebra

On the `k`-th term `F_k` of the lower central series the class `FreeGroup.lieClass K k` is the
unique Lie element of degree `k` whose noncommutative polynomial is the first term, after the
constant term `1`, of the Magnus expansion. It sends the generators to the generators, products
to sums, inverses to opposites, commutators to brackets and `F_{k+1}` to zero: it is the map of
`F_k / F_{k+1}` into the free Lie algebra that the lower central series defines. That map is
one-to-one, and its values span the part of degree `k`. Values: the commutator of two generators
goes to their bracket, which is not zero; a triple commutator goes to the triple bracket.
-/

namespace FreeGroup.lieClass.Sanity

open GradedCompletion FreeLieAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-! ### The defining property on the lower central series -/

/-- The Magnus expansion of an element of `F_{k+1}` (index `k` in Mathlib) has no terms in the
degrees `1, …, k`. -/
theorem component_magnus_eq_zero (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) {d : ℕ} (hd : 0 < d)
    (hdk : d ≤ k) :
    component (FreeAlgebra.gradedPart K X) d
      (magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) = 0 := by
  have h := mem_degreeGE.mp (leadsIn_lieClass (K := K) k hg).1 d (by omega)
  rwa [map_sub, component_one, if_neg hd.ne', sub_zero] at h

/-- On `F_{k+1}` the class is a Lie element of degree `k + 1` whose noncommutative polynomial is
the term of degree `k + 1` of the Magnus expansion. -/
theorem toFreeAlgebra_lieClass (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    toFreeAlgebra K X (lieClass K (k + 1) g) =
      component (FreeAlgebra.gradedPart K X) (k + 1)
        (magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) := by
  have h := (leadsIn_lieClass (K := K) k hg).2.2
  rwa [map_sub, component_one, if_neg (Nat.succ_ne_zero k), sub_zero] at h

/-- The class is a Lie element of degree `k`, for every `g`. -/
theorem mem_gradedPart (k : ℕ) (g : FreeGroup X) :
    lieClass K k g ∈ FreeLieAlgebra.gradedPart K X k :=
  lieClass_mem k g

/-- The class is the only Lie element of its degree with that noncommutative polynomial: the
choice in the definition is unique. -/
theorem eq_lieClass (k : ℕ) {g : FreeGroup X} {ℓ : FreeLieAlgebra K X}
    (hℓ : ℓ ∈ FreeLieAlgebra.gradedPart K X k)
    (h : toFreeAlgebra K X ℓ = component (FreeAlgebra.gradedPart K X) k
      (magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ)) :
    lieClass K k g = ℓ :=
  lieClass_eq_of_toFreeAlgebra_eq hℓ h

/-! ### Generators, products, commutators -/

/-- Value: the class of a generator of the group, in degree one, is the same generator of the
free Lie algebra. -/
theorem of_eq (x : X) : lieClass K 1 (of x) = FreeLieAlgebra.of K x :=
  (leadsIn_of x).lieClass_eq

/-- Value: the unit element has class zero. -/
theorem one_eq (k : ℕ) : lieClass K k (1 : FreeGroup X) = 0 :=
  (leadsIn_one k).lieClass_eq

/-- On `F_{k+1}` the class of a product is the sum of the classes. -/
theorem mul_eq (k : ℕ) {g h : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (hh : h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    lieClass K (k + 1) (g * h) = lieClass K (k + 1) g + lieClass K (k + 1) h :=
  ((leadsIn_lieClass k hg).mul (Nat.succ_pos k) (leadsIn_lieClass k hh)).lieClass_eq

/-- On `F_{k+1}` the class of an inverse is the opposite of the class. -/
theorem inv_eq (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    lieClass K (k + 1) g⁻¹ = -lieClass K (k + 1) g :=
  ((leadsIn_lieClass k hg).inv (Nat.succ_pos k)).lieClass_eq

/-- Commutators go to brackets: for `g` in `F_{p+1}` and `h` in `F_{q+1}` the class of
`g * h * g⁻¹ * h⁻¹`, in degree `p + q + 2`, is the bracket of the classes of `g` and `h`. -/
theorem commutator_eq (p q : ℕ) {g h : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries p)
    (hh : h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries q) :
    lieClass K (p + 1 + (q + 1)) (g * h * g⁻¹ * h⁻¹) =
      ⁅lieClass K (p + 1) g, lieClass K (q + 1) h⁆ :=
  ((leadsIn_lieClass p hg).commutator (leadsIn_lieClass q hh)).lieClass_eq

/-- The class in degree `k + 1` vanishes on `F_{k+2}`: it is defined on the quotient
`F_{k+1} / F_{k+2}`. -/
theorem eq_zero_of_mem (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) :
    lieClass K (k + 1) g = 0 := by
  have h := leadsIn_lieClass (K := K) (k + 1) hg
  have h0 : LeadsIn K X (k + 1) g 0 :=
    ⟨degreeGE_antitone _ (Nat.le_succ _) h.1, Submodule.zero_mem _, by
      rw [map_zero, mem_degreeGE.mp h.1 (k + 1) (Nat.lt_succ_self _)]⟩
  exact h0.lieClass_eq

/-- Value: the class of the commutator `x * y * x⁻¹ * y⁻¹` of two generators, in degree two, is
the bracket `⁅x, y⁆` of the generators of the free Lie algebra. -/
theorem commutator_of_of (x y : X) :
    lieClass K 2 (of x * of y * (of x)⁻¹ * (of y)⁻¹) =
      ⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆ :=
  ((leadsIn_of x).commutator (leadsIn_of y)).lieClass_eq

/-- Value: the class of the other commutator `x⁻¹ * y⁻¹ * x * y` of two generators is the same
bracket `⁅x, y⁆`: the class does not depend on which of the two conventions is used. -/
theorem commutator_of_of' (x y : X) :
    lieClass K 2 ((of x)⁻¹ * (of y)⁻¹ * of x * of y) =
      ⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆ := by
  have h := ((leadsIn_of (R := K) x).inv Nat.one_pos).commutator
    ((leadsIn_of (R := K) y).inv Nat.one_pos)
  rw [inv_inv, inv_inv, neg_lie, lie_neg, neg_neg] at h
  exact h.lieClass_eq

/-- Value: the class of the triple commutator of three generators, in degree three, is the
triple bracket `⁅⁅x, y⁆, z⁆`. -/
theorem commutator_commutator_of (x y z : X) :
    lieClass K 3 ((of x * of y * (of x)⁻¹ * (of y)⁻¹) * of z *
        (of x * of y * (of x)⁻¹ * (of y)⁻¹)⁻¹ * (of z)⁻¹) =
      ⁅⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆, FreeLieAlgebra.of K z⁆ :=
  (((leadsIn_of x).commutator (leadsIn_of y)).commutator (leadsIn_of z)).lieClass_eq

/-- Value: the class of a power `x ^ n` of a generator, in degree one, is `n` times the
generator of the free Lie algebra: the exponent sum. -/
theorem of_zpow (x : X) (n : ℤ) : lieClass K 1 (of x ^ n) = n • FreeLieAlgebra.of K x := by
  have h : ∀ m : ℕ, LeadsIn K X 1 (of x ^ m) (m • FreeLieAlgebra.of K x) := by
    intro m
    induction m with
    | zero => simpa using leadsIn_one (R := K) (X := X) 1
    | succ m ih =>
      rw [pow_succ, succ_nsmul]
      exact ih.mul Nat.one_pos (leadsIn_of x)
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]
    exact (h m).lieClass_eq
  · rw [zpow_negSucc, negSucc_zsmul]
    exact ((h (m + 1)).inv Nat.one_pos).lieClass_eq

/-- Value: the class of a product `x * y` of two generators, in degree one, is the sum of the
two generators of the free Lie algebra. -/
theorem of_mul_of (x y : X) :
    lieClass K 1 (of x * of y) = FreeLieAlgebra.of K x + FreeLieAlgebra.of K y :=
  ((leadsIn_of x).mul Nat.one_pos (leadsIn_of y)).lieClass_eq

/-- Value: the class of the commutator of two distinct generators, in degree two, is not zero. -/
theorem commutator_of_of_ne_zero {x y : X} (hxy : x ≠ y) :
    lieClass K 2 (of x * of y * (of x)⁻¹ * (of y)⁻¹) ≠ 0 := by
  rw [commutator_of_of]
  exact lie_of_of_ne_zero hxy

/-- Fails: the commutator of two distinct generators lies in `F_2` and not in `F_3`, since its
class in degree two, over the rational numbers, is not zero. -/
theorem commutator_of_of_notMem {x y : X} (hxy : x ≠ y) :
    of x * of y * (of x)⁻¹ * (of y)⁻¹ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 1 ∧
      of x * of y * (of x)⁻¹ * (of y)⁻¹ ∉ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 2 :=
  ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), fun h =>
    commutator_of_of_ne_zero (K := ℚ) hxy (eq_zero_of_mem 1 h)⟩

/-- Outside the domain: a generator is not in `F_2`, and its value in degree two is zero, because
the term of degree two of `1 + X_x` vanishes. -/
theorem of_two (x : X) : lieClass K 2 (of x) = 0 := by
  refine lieClass_eq_of_toFreeAlgebra_eq (Submodule.zero_mem _) ?_
  rw [map_zero, component_magnus_of, if_neg (by decide), if_neg (by decide)]

/-! ### The map is onto -/

/-- The classes of the elements of `F_{k+1}` span the part of degree `k + 1` of the free Lie
algebra: the map from `F_{k+1} / F_{k+2}` tensored with the field is onto. -/
theorem span_image (k : ℕ) :
    Submodule.span K (lieClass K (k + 1) ''
        ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k : Set (FreeGroup X))) =
      FreeLieAlgebra.gradedPart K X (k + 1) :=
  span_lieClass_image k

/-! ### The map is one-to-one -/

/-- Two elements of `F_{k+1}` have the same class exactly when they agree modulo `F_{k+2}`: the
map from `F_{k+1} / F_{k+2}` into the free Lie algebra is one-to-one. -/
theorem eq_iff_inv_mul_mem (k : ℕ) {g h : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (hh : h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    lieClass K (k + 1) g = lieClass K (k + 1) h ↔
      g⁻¹ * h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) := by
  rw [← ComplementaryLemmas.LieClassKernel.lieClass_eq_zero_iff (K := K) k (mul_mem (inv_mem hg) hh),
    mul_eq k (inv_mem hg) hh, inv_eq k hg, neg_add_eq_zero]

end FreeGroup.lieClass.Sanity
