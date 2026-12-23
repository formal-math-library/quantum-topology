import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

namespace ConnectiveCommDGAlgebra.WideningProbe

/-- With every weight `2`, a weighted-homogeneous polynomial of odd degree is zero: every
monomial has even weight.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem eq_zero_of_mem_odd {k σ : Type*} [CommRing k] {n : ℕ} (p : MvPolynomial σ k)
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule k (fun _ : σ => 2) n) (hn : Odd n) :
    p = 0 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  ext d
  by_contra h
  have hw := hp h
  have he : Even (Finsupp.weight (fun _ : σ => (2 : ℕ)) d) := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.even_sum _ fun i _ => ⟨d i, by rw [smul_eq_mul]; ring⟩
  rw [hw] at he
  exact (Nat.not_even_iff_odd.mpr hn) he

/-- The polynomial algebra `k[x]` with `x` in homological degree `2` and `d = 0`, over any
commutative ring `k`: a connective cdga in the sense of the declaration. Its elements of odd
degree are zero, so the Koszul sign and the odd squares are met at once.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
noncomputable def evenPoly (k : Type) [CommRing k] : ConnectiveCommDGAlgebra.{0, 0} k where
  carrier := MvPolynomial Unit k
  grading := MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => 2)
  gradedAlgebra := MvPolynomial.weightedGradedAlgebra k (fun _ : Unit => 2)
  d := 0
  d_mem := by intros; simp
  d_eq_zero_of_mem_zero := by intros; simp
  d_d := by intros; simp
  d_mul := by intros; simp
  mul_comm_of_mem := by
    intro m n a b ha _
    rcases Nat.even_or_odd m with hm | hm
    · rw [(hm.mul_right n).neg_one_pow, one_smul, mul_comm]
    · simp [eq_zero_of_mem_odd a ha hm]
  mul_self_of_odd := by
    intro n a ha hn
    simp [eq_zero_of_mem_odd a ha hn]

/-- The generator `x` of `evenPoly k` lies in degree `2` and is non-zero, for any non-trivial
commutative ring `k`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem X_mem_two (k : Type) [CommRing k] [Nontrivial k] :
    (MvPolynomial.X () : (evenPoly k).carrier) ∈ (evenPoly k).grading 2 ∧
      (MvPolynomial.X () : (evenPoly k).carrier) ≠ 0 :=
  ⟨(MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X k (fun _ : Unit => 2) ()),
    MvPolynomial.X_ne_zero ()⟩

/-- The probe: over `ZMod 2` the declaration has the instance `evenPoly (ZMod 2)`, with a
non-zero element of degree `2`; and `ZMod 2` is not of characteristic `0`, the ground field's
standing assumption in the source. Over `ZMod 2` the Koszul sign is invisible: `-1 = 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem over_zmod_two :
    ((MvPolynomial.X () : (evenPoly (ZMod 2)).carrier) ∈ (evenPoly (ZMod 2)).grading 2 ∧
      (MvPolynomial.X () : (evenPoly (ZMod 2)).carrier) ≠ 0) ∧
      ¬ CharZero (ZMod 2) ∧ (-1 : ZMod 2) = 1 := by
  refine ⟨X_mem_two (ZMod 2), fun h => ?_, by decide⟩
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_self, Nat.cast_zero]
  exact absurd (Nat.cast_injective h2) (by decide)

/-- The probe over a ring that is not a field: over `ℤ` the declaration has the instance
`evenPoly ℤ`, with a non-zero element of degree `2`, and `ℤ` is not a field.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem over_int :
    ((MvPolynomial.X () : (evenPoly ℤ).carrier) ∈ (evenPoly ℤ).grading 2 ∧
      (MvPolynomial.X () : (evenPoly ℤ).carrier) ≠ 0) ∧ ¬ IsField ℤ :=
  ⟨X_mem_two ℤ, Int.not_isField⟩

/-- The printed case back: over `ℚ`, a field of characteristic `0`, the same construction is a
connective cdga with a non-zero element of degree `2`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem over_rat :
    ((MvPolynomial.X () : (evenPoly ℚ).carrier) ∈ (evenPoly ℚ).grading 2 ∧
      (MvPolynomial.X () : (evenPoly ℚ).carrier) ≠ 0) ∧ IsField ℚ ∧ CharZero ℚ :=
  ⟨X_mem_two ℚ, Field.toIsField ℚ, inferInstance⟩

section Exterior

open ExteriorAlgebra

variable (k : Type) [CommRing k]

/-- The contraction of `Λ_k(e)` with the identity functional: the derivation with `d e = 1`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
noncomputable def contractE : ExteriorAlgebra k k →ₗ[k] ExteriorAlgebra k k :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k k)) (LinearMap.id : Module.Dual k k)

/-- The contraction sends `ι c` to `c`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem contractE_ι (c : k) : contractE k (ι k c) = algebraMap k (ExteriorAlgebra k k) c := by
  unfold contractE
  exact CliffordAlgebra.contractLeft_ι (0 : QuadraticForm k k) LinearMap.id c

/-- The contraction kills the scalars and is `k`-linear for multiplication by them.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem contractE_algebraMap (c : k) (b : ExteriorAlgebra k k) :
    contractE k (algebraMap k _ c) = 0 ∧
      contractE k (algebraMap k _ c * b) = algebraMap k _ c * contractE k b := by
  unfold contractE
  exact ⟨CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm k k) LinearMap.id c,
    CliffordAlgebra.contractLeft_algebraMap_mul (Q := (0 : QuadraticForm k k)) LinearMap.id c b⟩

/-- The Leibniz rule of the contraction on a generator: `d(ι c · b) = c b - ι c · d b`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem contractE_ι_mul (c : k) (b : ExteriorAlgebra k k) :
    contractE k (ι k c * b) = c • b - ι k c * contractE k b := by
  unfold contractE
  exact CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm k k)) LinearMap.id c b

/-- An element of degree `0` of `Λ_k(k)` is a scalar.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem exists_of_mem_zero {a : ExteriorAlgebra k k} (ha : a ∈ ⋀[k]^0 k) :
    ∃ c : k, algebraMap k _ c = a := by
  change a ∈ LinearMap.range (ι k : k →ₗ[k] ExteriorAlgebra k k) ^ 0 at ha
  rwa [pow_zero, Submodule.mem_one] at ha

/-- An element of degree `1` of `Λ_k(k)` is `ι c` for some `c`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem exists_of_mem_one {a : ExteriorAlgebra k k} (ha : a ∈ ⋀[k]^1 k) :
    ∃ c : k, ι k c = a := by
  change a ∈ LinearMap.range (ι k : k →ₗ[k] ExteriorAlgebra k k) ^ 1 at ha
  rwa [pow_one, LinearMap.mem_range] at ha

/-- Every element of degree at least `2` of `Λ_k(k)` is zero.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem eq_zero_of_mem_add_two (n : ℕ) {a : ExteriorAlgebra k k} (ha : a ∈ ⋀[k]^(n + 2) k) :
    a = 0 := by
  have h2 : LinearMap.range (ι k : k →ₗ[k] ExteriorAlgebra k k) ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Submodule.mul_le]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [Submodule.mem_bot]
    have hx : ι k x = x • ι k 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have hy : ι k y = y • ι k 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx, hy, smul_mul_smul_comm, ι_sq_zero, smul_zero]
  change a ∈ LinearMap.range (ι k : k →ₗ[k] ExteriorAlgebra k k) ^ (n + 2) at ha
  rwa [pow_add, h2, Submodule.mul_bot, Submodule.mem_bot] at ha

/-- The exterior algebra `Λ_k(e)` on one generator `e` of homological degree `1`, with the
differential `d e = 1`, over any commutative ring `k`: a connective cdga in the sense of the
declaration, with a non-zero differential when `k` is non-trivial. It is acyclic (`d e = 1` is a
unit).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
noncomputable def koszulUnit : ConnectiveCommDGAlgebra.{0, 0} k where
  carrier := ExteriorAlgebra k k
  grading i := ⋀[k]^i k
  gradedAlgebra := ExteriorAlgebra.gradedAlgebra k k
  d := contractE k
  d_mem := by
    intro n a ha
    rcases n with _ | n
    · obtain ⟨c, rfl⟩ := exists_of_mem_one k ha
      rw [contractE_ι]
      change _ ∈ LinearMap.range (ι k : k →ₗ[k] ExteriorAlgebra k k) ^ 0
      rw [pow_zero]
      exact Submodule.algebraMap_mem c
    · rw [eq_zero_of_mem_add_two k n ha, map_zero]
      exact zero_mem _
  d_eq_zero_of_mem_zero := by
    intro a ha
    obtain ⟨c, rfl⟩ := exists_of_mem_zero k ha
    exact (contractE_algebraMap k c 0).1
  d_d := by
    intro a
    unfold contractE
    exact CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm k k)) LinearMap.id a
  d_mul := by
    intro m a b ha
    rcases m with _ | _ | m
    · obtain ⟨c, rfl⟩ := exists_of_mem_zero k ha
      rw [(contractE_algebraMap k c b).1, (contractE_algebraMap k c b).2, zero_mul, zero_add,
        pow_zero, one_smul]
    · obtain ⟨c, rfl⟩ := exists_of_mem_one k ha
      rw [contractE_ι_mul, contractE_ι, pow_one, neg_one_smul, ← sub_eq_add_neg,
        Algebra.smul_def]
    · rw [eq_zero_of_mem_add_two k m ha]
      simp
  mul_comm_of_mem := by
    intro m n a b ha hb
    rcases m with _ | _ | m
    · obtain ⟨c, rfl⟩ := exists_of_mem_zero k ha
      rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
    rcases n with _ | _ | n
    · obtain ⟨c, rfl⟩ := exists_of_mem_zero k hb
      rw [mul_zero, pow_zero, one_smul, Algebra.commutes]
    · obtain ⟨c, rfl⟩ := exists_of_mem_one k ha
      obtain ⟨c', rfl⟩ := exists_of_mem_one k hb
      simp only [zero_add, mul_one, pow_one, neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap c c')
    · rw [eq_zero_of_mem_add_two k n hb, mul_zero, zero_mul, smul_zero]
    · rw [eq_zero_of_mem_add_two k m ha, zero_mul, mul_zero, smul_zero]
  mul_self_of_odd := by
    intro n a ha hn
    rcases n with _ | _ | n
    · exact absurd hn (by decide)
    · obtain ⟨c, rfl⟩ := exists_of_mem_one k ha
      exact ι_sq_zero c
    · rw [eq_zero_of_mem_add_two k n ha, mul_zero]

/-- The probe with a non-zero differential: over `ZMod 2` the declaration has the instance
`koszulUnit (ZMod 2)`, in which `e = ι 1` has degree `1`, is non-zero, squares to zero, and has
`d e = 1 ≠ 0`; and `ZMod 2` is not of characteristic `0`. Over `ZMod 2` graded commutativity is
plain commutativity, so `e² = 0` is a clause of its own there.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
theorem koszulUnit_over_zmod_two :
    let e : (koszulUnit (ZMod 2)).carrier := ι (ZMod 2) 1
    (e ∈ (koszulUnit (ZMod 2)).grading 1 ∧ e ≠ 0 ∧ e * e = 0 ∧
      (koszulUnit (ZMod 2)).d e = 1 ∧ (1 : (koszulUnit (ZMod 2)).carrier) ≠ 0) ∧
      ¬ CharZero (ZMod 2) := by
  intro e
  refine ⟨⟨?_, ?_, ι_sq_zero 1, ?_, ?_⟩, (over_zmod_two).2.1⟩
  · change ι (ZMod 2) 1 ∈ LinearMap.range (ι (ZMod 2) : ZMod 2 →ₗ[ZMod 2] _) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ 1
  · exact (ι_eq_zero_iff (1 : ZMod 2)).not.2 one_ne_zero
  · change contractE (ZMod 2) (ι (ZMod 2) 1) = 1
    rw [contractE_ι, map_one]
  · intro h
    have h' : algebraMap (ZMod 2) (ExteriorAlgebra (ZMod 2) (ZMod 2)) 0 = 1 := by
      rw [map_zero]
      exact h.symm
    exact absurd ((algebraMap_eq_one_iff (R := ZMod 2) (M := ZMod 2) 0).1 h') (by decide)

end Exterior

end ConnectiveCommDGAlgebra.WideningProbe
