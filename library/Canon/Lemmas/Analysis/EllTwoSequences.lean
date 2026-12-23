import Canon.Lemmas.VonNeumann.Separability
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The sequence space `ℓ²(ℕ)`: finitely supported sequences and an unbounded functional

* `EllTwo.not_finiteDimensional`: the space `ℓ²(ℕ)` is not finite-dimensional.
* `EllTwo.not_completeSpace_finSupp`: the subspace of the finitely supported sequences is not
  complete for the norm of `ℓ²(ℕ)`.
* `EllTwo.exists_linearMap_not_bounded`: there is a linear functional on `ℓ²(ℕ)` that is not
  bounded.
-/

open scoped InnerProductSpace

namespace EllTwo

/-- The coordinate vectors of `ℓ²(ℕ)`. -/
noncomputable def unitVec (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n (1 : ℂ)

/-- Each coordinate vector of `ℓ²(ℕ)` has norm `1`. -/
theorem norm_unitVec (n : ℕ) : ‖unitVec n‖ = 1 :=
  (OperatorSeparability.orthonormal_single ℕ).norm_eq_one n

/-- The coordinate vectors of `ℓ²(ℕ)` are linearly independent. -/
theorem linearIndependent_unitVec : LinearIndependent ℂ unitVec :=
  (OperatorSeparability.orthonormal_single ℕ).linearIndependent

/-- The space `ℓ²(ℕ)` is not finite-dimensional. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := fun _ => by
  have : Finite ℕ := linearIndependent_unitVec.finite
  exact not_finite ℕ

/-- The subspace of `ℓ²(ℕ)` of the finitely supported sequences: the span of the coordinate
vectors. -/
noncomputable def finSupp : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range unitVec)

/-- A sequence of `finSupp` vanishes from some index on. -/
theorem exists_forall_apply_eq_zero {x : lp (fun _ : ℕ => ℂ) 2} (hx : x ∈ finSupp) :
    ∃ N : ℕ, ∀ n, N ≤ n → x n = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, fun n hn => ?_⟩
    have hne : n ≠ k := by omega
    exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) hne
  · exact ⟨0, fun n _ => rfl⟩
  · rintro x y - - ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hN n (le_trans (le_max_left _ _) hn),
      hN' n (le_trans (le_max_right _ _) hn), add_zero]
  · rintro c x - ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, hN n hn, smul_zero]

/-- The finitely supported sequences are dense in `ℓ²(ℕ)`. -/
theorem dense_finSupp : Dense (finSupp : Set (lp (fun _ : ℕ => ℂ) 2)) := by
  have hfact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  intro f
  have hsum := lp.hasSum_single (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have hsmul : (lp.single 2 i (f i) : lp (fun _ : ℕ => ℂ) 2) = f i • unitVec i := by
    rw [unitVec, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The sequence `n ↦ 2⁻ⁿ`, an element of `ℓ²(ℕ)` none of whose entries vanishes. -/
noncomputable def geometric : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun n => ((1 / 2 : ℝ) ^ n : ℝ), by
    refine memℓp_gen ?_
    have h : (fun n : ℕ => ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ (2 : ENNReal).toReal) =
        fun n : ℕ => (1 / 4 : ℝ) ^ n := by
      funext n
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

/-- The `n`-th entry of the sequence `geometric` is `(1 / 2) ^ n`. -/
theorem geometric_apply (n : ℕ) : geometric n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := rfl

/-- The sequence `geometric` is not finitely supported. -/
theorem geometric_notMem_finSupp : geometric ∉ finSupp := fun h => by
  obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero h
  have h0 := hN N le_rfl
  rw [geometric_apply, Complex.ofReal_eq_zero] at h0
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N).ne' h0

/-- The finitely supported sequences are not complete for the norm of `ℓ²(ℕ)`: they are dense
and the sequence `n ↦ 2⁻ⁿ` is not among them. -/
theorem not_completeSpace_finSupp : ¬ CompleteSpace finSupp := fun h => by
  have hcl : IsClosed (finSupp : Set (lp (fun _ : ℕ => ℂ) 2)) :=
    (completeSpace_coe_iff_isComplete.mp h).isClosed
  have htop : (finSupp : Set (lp (fun _ : ℕ => ℂ) 2)) = Set.univ := by
    rw [← hcl.closure_eq]
    exact dense_finSupp.closure_eq
  have hmem : geometric ∈ (finSupp : Set (lp (fun _ : ℕ => ℂ) 2)) := by
    rw [htop]
    exact Set.mem_univ geometric
  exact geometric_notMem_finSupp hmem

/-- There is a linear functional on `ℓ²(ℕ)` that is not bounded: it extends the functional on
the finitely supported sequences that takes the value `n` at the `n`-th coordinate vector. -/
theorem exists_linearMap_not_bounded :
    ∃ φ : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] ℂ, ¬ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C * ‖x‖ := by
  let b : Module.Basis ℕ ℂ finSupp := Module.Basis.span linearIndependent_unitVec
  let ψ : finSupp →ₗ[ℂ] ℂ := b.constr ℂ fun n : ℕ => (n : ℂ)
  obtain ⟨φ, hφ⟩ := ψ.exists_extend
  have hb : ∀ n : ℕ, ((b n : finSupp) : lp (fun _ : ℕ => ℂ) 2) = unitVec n := fun n =>
    congrArg Subtype.val (Module.Basis.span_apply linearIndependent_unitVec n)
  refine ⟨φ, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC (unitVec n)
  have hval : φ (unitVec n) = (n : ℂ) := by
    have h1 : φ ((b n : finSupp) : lp (fun _ : ℕ => ℂ) 2) = ψ (b n) :=
      LinearMap.congr_fun hφ (b n)
    rw [hb n] at h1
    rw [h1, Module.Basis.constr_basis]
  rw [norm_unitVec, mul_one, hval, Complex.norm_natCast] at h
  exact absurd h (not_le.mpr hn)

end EllTwo
