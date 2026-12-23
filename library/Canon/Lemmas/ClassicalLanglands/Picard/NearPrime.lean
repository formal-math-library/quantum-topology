import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Support

/-!
# Properties of a linear map at a point holding near it

Let `K` be a field over `R`. A map with finitely generated cokernel which is surjective over `K`
is surjective near the point of `K`, and elements fixed by an endomorphism of a projective module
which vanishes over `K` vanish near it.
-/

open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
  {D E : Type*} [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- A map with finitely generated cokernel that is surjective over a field is, up to an element
invertible in the field, surjective. -/
theorem exists_ne_zero_smul_mem_range (f : D →ₗ[R] E) [Module.Finite R (E ⧸ LinearMap.range f)]
    (h : Function.Surjective (f.baseChange K)) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ x, r • x ∈ LinearMap.range f := by
  let N := E ⧸ LinearMap.range f
  let q := RingHom.ker (algebraMap R K)
  have : q.IsPrime := RingHom.ker_isPrime _
  have hz : ∀ z : K ⊗[R] N, z = 0 := fun z ↦ by
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K
      (Submodule.mkQ_surjective (LinearMap.range f)) z
    obtain ⟨w, rfl⟩ := h y
    rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hn : (⟨q, ‹_›⟩ : PrimeSpectrum R) ∉ Module.support R N := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g : Module.Dual q.ResidueField (q.ResidueField ⊗[R] N), g z ≠ 0 := by
      by_contra! hall
      exact hne ((Module.forall_dual_apply_eq_zero_iff q.ResidueField z).1 hall)
    let e : q.ResidueField →+* K := Ideal.ResidueField.lift q (algebraMap R K) le_rfl
      fun x hx ↦ isUnit_iff_ne_zero.2 fun h ↦ hx (RingHom.mem_ker.2 h)
    let g' : N →ₗ[R] K :=
      { toFun := fun n ↦ e (g (1 ⊗ₜ n))
        map_add' := fun n n' ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun r n ↦ by
          rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, RingHom.id_apply,
            Algebra.smul_def, Algebra.smul_def, map_mul]
          exact congrArg (· * _) (Ideal.ResidueField.lift_algebraMap q (algebraMap R K) _ _ r) }
    have hg0 : ∀ n, g ((1 : q.ResidueField) ⊗ₜ n) = 0 := fun n ↦ e.injective <| by
      have := congrArg (g'.liftBaseChange K) (hz ((1 : K) ⊗ₜ n))
      simpa [g'] using this
    exact hg (DFunLike.congr_fun (show g = 0 from
      TensorProduct.AlgebraTensorModule.ext fun c n ↦ by
        rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, hg0, smul_zero,
          LinearMap.zero_apply]) z)
  rw [Module.mem_support_iff_of_finite] at hn
  obtain ⟨r, hr, hrq⟩ := SetLike.not_le_iff_exists.1 hn
  exact ⟨r, fun h0 ↦ hrq h0, fun x ↦ (Submodule.Quotient.mk_eq_zero _).1 <| by
    rw [Submodule.Quotient.mk_smul, Module.mem_annihilator.1 hr]⟩

/-- A map which becomes surjective after inverting an element stays so after every change of base
where it is invertible. -/
theorem surjective_baseChange_of_smul_mem_range {f : D →ₗ[R] E} {r : R}
    (hr : ∀ x, r • x ∈ LinearMap.range f) {S : Type*} [CommRing S] [Algebra R S]
    (hS : IsUnit (algebraMap R S r)) : Function.Surjective (f.baseChange S) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z z' hz hz' =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hz'
    exact ⟨a + b, map_add _ _ _⟩
  | tmul s x =>
    obtain ⟨d, hd⟩ := hr x
    refine ⟨(↑hS.unit⁻¹ * s) ⊗ₜ d, ?_⟩
    rw [LinearMap.baseChange_tmul, hd, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- An element fixed by an endomorphism of a projective module that vanishes over a field is killed
by an element invertible in the field. -/
theorem exists_ne_zero_smul_eq_zero_of_fixed [Module.Projective R D] (π : D →ₗ[R] D)
    (hπ : π.baseChange K = 0) {x : D} (hx : π x = x) :
    ∃ r, algebraMap R K r ≠ 0 ∧ r • x = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (‹_› : Module.Projective R D)
  set l := Finsupp.linearCombination R (id : D → D)
  have hls : ∀ y, l (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  let T : (D →₀ R) →ₗ[R] D →₀ R := s.comp (π.comp l)
  have hT : T (s x) = s x := by simp [T, hls, hx]
  have hmem : ∀ y i, algebraMap R K (T y i) = 0 := fun y i ↦ by
    have h := congrArg (fun z ↦ ((Finsupp.lapply i).comp s).baseChange K z)
      (LinearMap.congr_fun hπ ((1 : K) ⊗ₜ l y))
    simp only [LinearMap.baseChange_tmul, LinearMap.zero_apply, map_zero] at h
    have h' := congrArg (TensorProduct.AlgebraTensorModule.rid R K K) h
    simpa [T, Algebra.smul_def] using h'
  let S := (s x).support
  let M : Matrix S S R := Matrix.of fun i j ↦ T (Finsupp.single (j : D) 1) i
  let U : Matrix S S R := 1 - M
  have hU : U.map (algebraMap R K) = 1 := by
    ext i j
    have h := hmem (Finsupp.single (j : D) 1) i
    simp [U, M, h, Matrix.one_apply, apply_ite (algebraMap R K)]
  have hdet : algebraMap R K U.det ≠ 0 := fun h ↦ by
    have hd := RingHom.map_det (algebraMap R K) U
    rw [RingHom.mapMatrix_apply, hU, Matrix.det_one, h] at hd
    exact one_ne_zero hd.symm
  have hzero : U.mulVec (fun j : S ↦ s x j) = 0 := by
    funext i
    have h : T (s x) i = ∑ j : S, T (Finsupp.single (j : D) 1) i * s x j := by
      conv_lhs => rw [← (s x).sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [hT] at h
    rw [show U = 1 - M from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [M, Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.of_apply, Pi.zero_apply]
    rw [← h, sub_self]
  refine ⟨U.det, hdet, ?_⟩
  rw [← hls x, ← map_smul, show U.det • s x = 0 from Finsupp.ext fun i ↦ ?_, map_zero]
  by_cases hi : i ∈ S
  · have h := congrFun (congrArg U.adjugate.mulVec hzero) ⟨i, hi⟩
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    simpa using h
  · simp [Finsupp.notMem_support_iff.1 hi]

/-- An element killed by a split surjection that is injective over a field is killed by an element
invertible in the field. -/
theorem exists_ne_zero_smul_eq_zero_of_injective [Module.Projective R D] [Module.Projective R E]
    {f : D →ₗ[R] E} (hf : Function.Surjective f)
    (h : Function.Injective (f.baseChange K)) {x : D} (hx : f x = 0) :
    ∃ r, algebraMap R K r ≠ 0 ∧ r • x = 0 := by
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  refine exists_ne_zero_smul_eq_zero_of_fixed K (LinearMap.id - σ.comp f) ?_ (by simp [hx])
  refine LinearMap.ext fun z ↦ h ?_
  rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show f.comp (LinearMap.id - σ.comp f) = 0 by
      rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, hσ, LinearMap.id_comp, LinearMap.comp_id,
        sub_self],
    LinearMap.baseChange_zero, LinearMap.zero_apply]

end ClassicalLanglands.Picard
