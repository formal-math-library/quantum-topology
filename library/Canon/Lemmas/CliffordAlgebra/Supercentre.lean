/-
Elements of a Clifford algebra that supercommute with every vector are scalars.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The supercentre of a Clifford algebra

For a vector `v` and an element `x` of a Clifford algebra the graded commutator `v x - α(x) v` is
the contraction of `x` with the linear form `B(v, ·)`, where `B` is the polar form of the quadratic
form and `α` the grade involution.  An element of the exterior algebra of `ι → R` on which every
coordinate contraction vanishes is a scalar, because the sum of the operators
`e_j ∧ (e_j^* ⌋ ·)` multiplies the elements of degree `k` by `k`.  Through the linear isomorphism
with the exterior algebra the same holds in the Clifford algebra of any quadratic form on `ι → R`
when `2` is invertible.

## Main statements

* `CliffordAlgebra.ι_mul_sub_involute_mul_ι`: `v x - α(x) v = B(v, ·) ⌋ x`.
* `ExteriorAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero`: an element of the exterior
  algebra of `ι → R` killed by the contractions with all coordinates is a scalar.
* `CliffordAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero`: the same in a Clifford algebra.
-/

open scoped CliffordAlgebra

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)

/-- The graded commutator of a vector `v` with `x` is the contraction of `x` with the polar form
at `v`: `v x - α(x) v = B(v, ·) ⌋ x`. -/
theorem ι_mul_sub_involute_mul_ι (v : M) (x : CliffordAlgebra Q) :
    ι Q v * x - involute x * ι Q v = contractLeft (QuadraticMap.polarBilin Q v) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, contractLeft_algebraMap, Algebra.commutes, sub_self]
  | add x y hx hy => rw [mul_add, map_add, add_mul, map_add, ← hx, ← hy]; abel
  | ι_mul x w hx =>
    rw [contractLeft_ι_mul, ← hx, map_mul, involute_ι, QuadraticMap.polarBilin_apply_apply,
      Algebra.smul_def, ← ι_mul_ι_add_swap, mul_sub, add_mul, neg_mul, neg_mul, sub_neg_eq_add]
    simp only [mul_assoc]
    abel

end CliffordAlgebra

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euler operator `y ↦ ∑ j, e_j ∧ (e_j^* ⌋ y)` of the exterior algebra of `ι → R`. -/
noncomputable def euler : ExteriorAlgebra R (ι → R) →ₗ[R] ExteriorAlgebra R (ι → R) :=
  ∑ j : ι, LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single j (1 : R))) ∘ₗ
    CliffordAlgebra.contractLeft (LinearMap.proj j : Module.Dual R (ι → R))

/-- The Euler operator sends `y` to the sum over `j` of the `j`-th basis vector times the
contraction of `y` by the `j`-th coordinate form. -/
theorem euler_apply (y : ExteriorAlgebra R (ι → R)) :
    euler y = ∑ j : ι, ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
      CliffordAlgebra.contractLeft (LinearMap.proj j : Module.Dual R (ι → R)) y := by
  simp only [euler, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- The Euler operator is a derivation of degree `0` on left multiples of vectors:
`E(v ∧ y) = v ∧ y + v ∧ E(y)`. -/
theorem euler_ι_mul (v : ι → R) (y : ExteriorAlgebra R (ι → R)) :
    euler (ExteriorAlgebra.ι R v * y) =
      ExteriorAlgebra.ι R v * y + ExteriorAlgebra.ι R v * euler y := by
  have hv : ExteriorAlgebra.ι R v =
      ∑ j : ι, v j • ExteriorAlgebra.ι R (Pi.single j (1 : R)) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  rw [euler_apply, euler_apply, Finset.mul_sum]
  have hterm (j : ι) : ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
      CliffordAlgebra.contractLeft (LinearMap.proj j : Module.Dual R (ι → R))
        (ExteriorAlgebra.ι R v * y) =
      (v j • ExteriorAlgebra.ι R (Pi.single j (1 : R))) * y +
        ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
          CliffordAlgebra.contractLeft (LinearMap.proj j : Module.Dual R (ι → R)) y) := by
    have hswap : ExteriorAlgebra.ι R (Pi.single j (1 : R)) * ExteriorAlgebra.ι R v =
        -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R (Pi.single j (1 : R))) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    rw [show ExteriorAlgebra.ι R v = CliffordAlgebra.ι (0 : QuadraticForm R (ι → R)) v from rfl,
      CliffordAlgebra.contractLeft_ι_mul]
    rw [show CliffordAlgebra.ι (0 : QuadraticForm R (ι → R)) v = ExteriorAlgebra.ι R v from rfl,
      mul_sub, LinearMap.proj_apply, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hswap, neg_mul,
      sub_neg_eq_add, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.sum_mul, ← hv]

/-- The Euler operator multiplies the elements of degree `k` by `k`. -/
theorem euler_of_mem_exteriorPower {k : ℕ} {y : ExteriorAlgebra R (ι → R)}
    (hy : y ∈ ⋀[R]^k (ι → R)) : euler y = k • y := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [euler_apply, zero_smul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [CliffordAlgebra.contractLeft_algebraMap, mul_zero]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [euler_ι_mul, ih, mul_smul_comm, succ_nsmul, add_comm]

variable {K : Type*} [Field K] [CharZero K]

/-- An element of the exterior algebra of `ι → K` on which the contraction with every coordinate
vanishes is a scalar: the Euler operator kills it, so all its components of positive degree
vanish. -/
theorem mem_range_algebraMap_of_contractLeft_eq_zero (y : ExteriorAlgebra K (ι → K))
    (h : ∀ j : ι, CliffordAlgebra.contractLeft (LinearMap.proj j : Module.Dual K (ι → K)) y = 0) :
    y ∈ Set.range (algebraMap K (ExteriorAlgebra K (ι → K))) := by
  classical
  have he : euler y = 0 := by
    rw [euler_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
  have hproj (z : ExteriorAlgebra K (ι → K)) (k : ℕ) :
      GradedRing.proj (fun i : ℕ => ⋀[K]^i (ι → K)) k (euler z) =
        k • GradedRing.proj (fun i : ℕ => ⋀[K]^i (ι → K)) k z := by
    induction z using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[K]^i (ι → K)) with
    | zero => rw [map_zero, map_zero, smul_zero]
    | @homogeneous i m =>
      rw [euler_of_mem_exteriorPower m.2, map_nsmul, GradedRing.proj_apply]
      by_cases hik : i = k
      · subst hik; rfl
      · rw [DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[K]^i (ι → K)) m.2 hik, smul_zero,
          smul_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, smul_add]
  have hzero (k : ℕ) (hk : k ≠ 0) :
      GradedRing.proj (fun i : ℕ => ⋀[K]^i (ι → K)) k y = 0 := by
    have h1 := hproj y k
    rw [he, map_zero, ← Nat.cast_smul_eq_nsmul K] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hk)
  have hmem : y ∈ ⋀[K]^0 (ι → K) := by
    rw [← DirectSum.sum_support_decompose (fun i : ℕ => ⋀[K]^i (ι → K)) y]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = 0
    · rw [hi]; exact SetLike.coe_mem _
    · rw [← GradedRing.proj_apply, hzero i hi]; exact zero_mem _
  rw [show ⋀[K]^0 (ι → K) = 1 from pow_zero _, Submodule.mem_one] at hmem
  exact hmem

end ExteriorAlgebra

namespace CliffordAlgebra

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element of the Clifford algebra of a quadratic form on `ι → K` on which the contraction
with every coordinate vanishes is a scalar. -/
theorem mem_range_algebraMap_of_contractLeft_eq_zero [Invertible (2 : K)]
    (Q : QuadraticForm K (ι → K)) (x : CliffordAlgebra Q)
    (h : ∀ j : ι, contractLeft (LinearMap.proj j : Module.Dual K (ι → K)) x = 0) :
    x ∈ Set.range (algebraMap K (CliffordAlgebra Q)) := by
  have hy (j : ι) : contractLeft (LinearMap.proj j : Module.Dual K (ι → K))
      (equivExterior Q x) = 0 := by
    show contractLeft _ (changeForm changeForm.associated_neg_proof x) = 0
    rw [← changeForm_contractLeft changeForm.associated_neg_proof, h, map_zero]
  obtain ⟨r, hr⟩ := ExteriorAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero _ hy
  refine ⟨r, (equivExterior Q).injective ?_⟩
  rw [← hr]
  exact changeForm_algebraMap changeForm.associated_neg_proof r

end CliffordAlgebra
