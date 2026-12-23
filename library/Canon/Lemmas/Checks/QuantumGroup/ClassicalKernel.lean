/-
The specialisation at `q = 1` as the quotient by `q - 1` and the `K_i - 1`.
-/
import Canon.Lemmas.FurtherTheory.QuantumGroup.ClassicalSpecialisationProperties

/-!
# The two descriptions of the specialisation at `q = 1`

In the form `U_A` of the quantum group over the local ring at `q = 1` the element `K_i - 1` is
`q_i - 1` times the generator `(K_i - 1) / (q_i - 1)`.  So the ideal of `q - 1` and the `K_i - 1` is
that of `q - 1` alone, which is the kernel of the map of `U_A` onto `ℂ ⊗_A U_A`.
-/

open Finsupp QuantumGroup QuantumGroup.Uq FurtherTheory.ClassicalLimit
  FurtherTheory.ClassicalLimit.Uq

open QuantumGroup.RootDatum (rootLattice)

namespace Checks.ClassicalKernel

variable {I : Type*} {C : CartanDatum I}

/-- `K_i - 1` is `q_i - 1` times an element of `U_A`, the generator `(K_i - 1) / (q_i - 1)`. -/
theorem exists_K_sub_one_eq (i : I) : ∃ y : classicalForm C,
    K (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) (single i 1) - 1 =
      ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1) •
        (y : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) := by
  refine ⟨⟨_, smul_K_single_sub_one_mem_classicalForm i⟩, (smul_inv_smul₀ ?_ _).symm⟩
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)),
    ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_pow_sub_C_ne_zero (C.d_pos i) (1 : ℂ))

/-- A homomorphism that evaluates the scalars at `1` kills `x` when it kills the difference of `x`
and of a sum of elements `(K_i - 1) z_i`. -/
theorem eq_zero_of_sub_sum {Q : Type*} [Ring Q] [Algebra ℂ Q] (m : classicalForm C →+* Q)
    (hm : ∀ a, m (algebraMap _ (classicalForm C) a) =
      algebraMap ℂ Q (FurtherTheory.classicalEval a)) (s : Finset I)
    (z : I → classicalForm C) {x : classicalForm C}
    (h : m (x - ∑ i ∈ s, (⟨_, K_mem_classicalForm (single i 1)⟩ - 1) * z i) = 0) : m x = 0 := by
  rw [map_sub, map_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero] at h
  · exact h
  · rw [map_mul, map_sub, map_one, map_K_eq_one hm, sub_self, zero_mul]

/-- **The specialisation at `q = 1` is the quotient of `U_A` by `q - 1` and all `K_i - 1`.**  The
class of `x` vanishes exactly when `x` is the sum of a multiple of `q - 1` and of finitely many
elements `(K_i - 1) z_i`, with factors in `U_A`. -/
theorem specialise_eq_zero_iff_exists_sum (x : classicalForm C) :
    specialise C x = 0 ↔ ∃ (y : classicalForm C) (s : Finset I) (z : I → classicalForm C),
      (x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) =
        ((RatFunc.X : RatFunc ℂ) - 1) • (y : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) +
          ∑ i ∈ s, (K (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) (single i 1) - 1) *
            (z i : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := FurtherTheory.QuantumGroup.specialise_eq_zero_iff.1 hx
    exact ⟨y, ∅, 0, by rw [Finset.sum_empty, add_zero, hy]⟩
  · rintro ⟨y, s, z, hx⟩
    refine eq_zero_of_sub_sum (specialise C) specialise_algebraMap s z
      (FurtherTheory.QuantumGroup.specialise_eq_zero_iff.2 ⟨y, ?_⟩)
    rw [AddSubgroupClass.coe_sub, hx, AddSubmonoidClass.coe_finsetSum]
    exact add_sub_cancel_right _ _

end Checks.ClassicalKernel
