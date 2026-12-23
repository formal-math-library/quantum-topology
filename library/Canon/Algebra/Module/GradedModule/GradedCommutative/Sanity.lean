import Canon.Algebra.Module.GradedModule.GradedCommutative
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Algebra.CharP.Two

open scoped DirectSum

namespace DirectSum

open MvPolynomial

/-- Hatcher: the polynomial ring `ℤ₂[α]` with
`|α| = 1`, as the internal grading of `MvPolynomial (Fin 1) (ZMod 2)` by degree, is graded
commutative, since `2 = 0` in `ℤ₂` makes the sign `(-1)^{|a||b|}` trivial. It is
`H^*(ℝP^∞; ℤ₂)`.
See more: Friedl, Algebraic topology I-VI, §84.4, Example (2) (p. 2053); Freed, Bordism: old and new,
Definition 1.33.
Catalogue: ht-def-graded-commutative-ring-sanity-1. -/
theorem IsGradedCommutative.polynomial_zmod_two :
    letI := SetLike.gnonUnitalRing (homogeneousSubmodule (Fin 1) (ZMod 2))
    IsGradedCommutative (fun n : ℕ => homogeneousSubmodule (Fin 1) (ZMod 2) n) := by
  refine (isGradedCommutative_iff_internal _).2 fun i j a b _ _ => ?_
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i * j)) with h | h
  · rw [h, one_smul, mul_comm]
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq, mul_comm]

/-- Hatcher: the polynomial ring `ℤ[α]` with `|α| = 1` is strictly commutative, but it
is not graded commutative: `α · α = (-1)^{1·1} α · α` would force `2α² = 0`. So graded
commutativity is not ordinary commutativity.
See more: Friedl, Algebraic topology I-VI, §84.4, Example (2) (p. 2053); Freed, Bordism: old and new,
Definition 1.33.
Catalogue: ht-def-graded-commutative-ring-sanity-2. -/
theorem IsGradedCommutative.not_polynomial_int :
    (∀ a b : MvPolynomial (Fin 1) ℤ, a * b = b * a) ∧
    letI := SetLike.gnonUnitalRing (homogeneousSubmodule (Fin 1) ℤ)
    ¬ IsGradedCommutative (fun n : ℕ => homogeneousSubmodule (Fin 1) ℤ n) := by
  refine ⟨mul_comm, fun h => ?_⟩
  have hX : (X 0 : MvPolynomial (Fin 1) ℤ) ∈ homogeneousSubmodule (Fin 1) ℤ 1 :=
    (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)
  have h2 := (isGradedCommutative_iff_internal _).1 h hX hX
  rw [mul_one, uzpow_one, Units.neg_smul, one_smul, self_eq_neg] at h2
  exact X_ne_zero 0 (mul_self_eq_zero.1 h2)

/-- Hatcher: the polynomial ring `ℤ[α]` with `|α| = 2` (grading of
`MvPolynomial (Fin 1) ℤ` with the variable of weight `2`) is graded commutative: homogeneous
elements commute up to the sign determined by their degrees. Every nonzero element has even
dimension, so the sign is `1`. It is `H^*(ℂP^∞; ℤ)`.
See more: Friedl, Algebraic topology I-VI, §84.4, Example (3) (p. 2053); Freed, Bordism: old and new,
Definition 1.33.
Catalogue: ht-def-graded-commutative-ring-sanity-6. -/
theorem IsGradedCommutative.polynomial_int_even :
    letI : SetLike.GradedMonoid (weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (2 : ℕ))) :=
      WeightedHomogeneousSubmodule.gradedMonoid
    letI := SetLike.gnonUnitalRing (weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (2 : ℕ)))
    IsGradedCommutative
      (fun n : ℕ => weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (2 : ℕ)) n) := by
  have hodd : ∀ (n : ℕ) (p : MvPolynomial (Fin 1) ℤ),
      p ∈ weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (2 : ℕ)) n → Odd n → p = 0 := by
    intro n p hp hn
    ext d
    by_contra hc
    rw [coeff_zero] at hc
    have hw := (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
    simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul] at hw
    exact Nat.not_even_iff_odd.2 hn (hw ▸ even_two.mul_left _)
  let _ : SetLike.GradedMonoid (weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (2 : ℕ))) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  refine (isGradedCommutative_iff_internal _).2 fun i j a b ha hb => ?_
  rcases Nat.even_or_odd i with hi | hi
  · show a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a)
    rw [(hi.mul_right j).neg_one_pow, one_smul, mul_comm]
  · rw [hodd i a ha hi, zero_mul, mul_zero, smul_zero]

/-- The graded ring `SetLike.gnonUnitalRing` of the degree grading of `ℤ[α]` is not the zero
product: `α · α = α²`, in dimension `2`, is nonzero. So this graded product is not zero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Freed, Bordism: old and new, Definition 1.33; Friedl, Algebraic topology I-VI, §79.6,
Definition (1); Sharifi, Abstract Algebra, Definition 8.6.1.
Catalogue: ht-def-graded-commutative-ring-sanity-3. -/
theorem gnonUnitalRing_polynomial_int_mul_ne_zero :
    letI := SetLike.gnonUnitalRing (homogeneousSubmodule (Fin 1) ℤ)
    GradedMonoid.GMul.mul (A := fun n : ℕ => homogeneousSubmodule (Fin 1) ℤ n) (i := 1) (j := 1)
      ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩
      ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩ ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  change (X 0 * X 0 : MvPolynomial (Fin 1) ℤ) = 0 at h'
  exact X_ne_zero 0 (mul_self_eq_zero.1 h')

/-- Hatcher: the exterior algebra `Λ_R(M)` over a commutative ring `R`,
graded by exterior degree (so the generators have the odd dimension `1`), is graded commutative:
`ab = (-1)^{ij} ba` for `a ∈ Λ^i`, `b ∈ Λ^j`. It is `H^*(T^n; R)` for `M = R^n`.
Original citation: Hatcher, Algebraic Topology, §3.2.
See more: Stacks Project, Tag 00DM.
Catalogue: ht-def-graded-commutative-ring-sanity-4. -/
theorem IsGradedCommutative.exteriorAlgebra (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    letI := SetLike.gnonUnitalRing (fun n : ℕ => ⋀[R]^n M)
    IsGradedCommutative (fun n : ℕ => ⋀[R]^n M) := by
  have key1 : ∀ (m : M) (j : ℕ) (b : ExteriorAlgebra R M), b ∈ ⋀[R]^j M →
      ExteriorAlgebra.ι R m * b = ((-1 : ℤˣ) ^ j) • (b * ExteriorAlgebra.ι R m) := by
    intro m j b hb
    induction hb using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [pow_zero, one_smul]; exact (Algebra.commutes r _).symm
    | add x y i hx hy ihx ihy => rw [mul_add, ihx, ihy, add_mul, smul_add]
    | mem_mul m' hm' i x hx ih =>
      obtain ⟨n, rfl⟩ := LinearMap.mem_range.1 hm'
      have hanti : ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R n =
          -(ExteriorAlgebra.ι R n * ExteriorAlgebra.ι R m) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m n)
      rw [← mul_assoc, hanti, neg_mul, mul_assoc, ih]
      simp only [Nat.succ_eq_add_one, mul_smul_comm, pow_succ, mul_smul, Units.neg_smul,
        one_smul, smul_neg, mul_assoc]
  have key2 : ∀ (i : ℕ) (a : ExteriorAlgebra R M), a ∈ ⋀[R]^i M → ∀ (j : ℕ)
      (b : ExteriorAlgebra R M), b ∈ ⋀[R]^j M → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a) := by
    intro i a ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      intro j b _
      rw [zero_mul, pow_zero, one_smul]
      exact Algebra.commutes r b
    | add x y i hx hy ihx ihy =>
      intro j b hb
      rw [add_mul, ihx j b hb, ihy j b hb, mul_add, smul_add]
    | mem_mul m' hm' i x hx ih =>
      intro j b hb
      obtain ⟨n, rfl⟩ := LinearMap.mem_range.1 hm'
      rw [mul_assoc, ih j b hb, mul_smul_comm, ← mul_assoc, key1 n j b hb, smul_mul_assoc,
        smul_smul, mul_assoc]
      simp only [Nat.succ_eq_add_one, add_mul, one_mul, pow_add]
  refine (isGradedCommutative_iff_internal _).2 fun i j a b ha hb => ?_
  exact key2 i a ha j b hb

/-- The sign is `(-1)^{|a||b|}`, not `(-1)^{|a|+|b|}`: the exterior algebra `Λ_ℤ[α]` on one
generator `α` of dimension `1` is graded commutative, yet `α · 1 ≠ -(1 · α)` for `α` in degree `1`
and `1` in degree `0`. A reading with the sign `(-1)^{|a|+|b|}` would reject this graded
commutative ring.
See more: Friedl, Algebraic Topology I–VI, §79.6, definition (2) (superalgebra); Rognes, Lecture Notes
on Algebraic Topology II, Theorem 4.10.1; Lurie, Higher Algebra, Definition 7.1.4.8.
Catalogue: ht-def-graded-commutative-ring-sanity-5. -/
theorem IsGradedCommutative.exteriorAlgebra_sign_not_sum :
    (letI := SetLike.gnonUnitalRing (fun n : ℕ => ⋀[ℤ]^n ℤ);
      IsGradedCommutative (fun n : ℕ => ⋀[ℤ]^n ℤ)) ∧
    ∃ a b : ExteriorAlgebra ℤ ℤ, a ∈ ⋀[ℤ]^1 ℤ ∧ b ∈ ⋀[ℤ]^0 ℤ ∧ a * b ≠ -(b * a) := by
  refine ⟨IsGradedCommutative.exteriorAlgebra ℤ ℤ, ExteriorAlgebra.ι ℤ 1, 1, ?_, ?_, ?_⟩
  · show ExteriorAlgebra.ι ℤ 1 ∈ LinearMap.range (ExteriorAlgebra.ι ℤ (M := ℤ)) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _
  · exact SetLike.one_mem_graded (fun n : ℕ => ⋀[ℤ]^n ℤ)
  · intro h
    rw [mul_one, one_mul, ← map_neg] at h
    have h1 := ExteriorAlgebra.ι_leftInverse.injective h
    exact absurd h1 (by decide)

end DirectSum
