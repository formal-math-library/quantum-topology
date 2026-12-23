/-
States of unital C*-algebras and their GNS vectors.
-/
import Canon.Analysis.CStarAlgebra.State
import Canon.Lemmas.Analysis.CStarAlgebra.NormingRepresentation
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# States of unital C*-algebras

A state is a vector functional of a representation, hence a functional of norm at most one.
Conversely a functional of norm at most one with value one at the unit is a state, and the states
form a weak-* compact set that separates points.

## Main results

* `CStarAlgebra.IsState.exists_gns`: every state is a vector functional.
* `CStarAlgebra.IsState.norm_le`, `CStarAlgebra.IsState.of_norm_le`: the norm criterion.
* `CStarAlgebra.IsState.star_mul_eq_zero`: the Cauchy–Schwarz consequence for null vectors.
* `CStarAlgebra.isCompact_states`: the states are weak-* compact.
* `CStarAlgebra.eq_zero_of_forall_state`: states separate points.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

universe u

namespace CStarAlgebra

variable {A : Type u} [CStarAlgebra A]

namespace IsState

variable {ψ : A →ₗ[ℂ] ℂ}

/-- Every state is the functional of a unit vector in a representation. -/
theorem exists_gns (hψ : IsState ψ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), ‖Ω‖ = 1 ∧ ∀ a, ψ a = ⟪Ω, π a Ω⟫_ℂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ψ fun x hx => by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact hψ.apply_star_mul_self_nonneg y
  have hval : ∀ a, ψ a =
      ⟪((f.toPreGNS 1 : f.PreGNS) : f.GNS), f.gnsStarAlgHom a (f.toPreGNS 1 : f.PreGNS)⟫_ℂ := by
    intro a
    change ψ a = ⟪((f.toPreGNS 1 : f.PreGNS) : f.GNS),
      f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1 : f.PreGNS)⟫_ℂ
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply,
      ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    simp
    rfl
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom,
    ((f.toPreGNS 1 : f.PreGNS) : f.GNS), ?_, hval⟩
  have h1 := hval 1
  rw [hψ.apply_one,
    show f.gnsStarAlgHom 1 = 1 from MonoidHomClass.toOneHomClass.map_one f.gnsStarAlgHom,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖((f.toPreGNS 1 : f.PreGNS) : f.GNS)‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by push_cast; exact h1.symm)
  exact (sq_eq_one_iff.1 h2).resolve_right
    (by linarith [norm_nonneg ((f.toPreGNS 1 : f.PreGNS) : f.GNS)])

/-- A state is bounded by the norm. -/
theorem norm_apply_le (hψ : IsState ψ) (a : A) : ‖ψ a‖ ≤ ‖a‖ := by
  obtain ⟨H, _, _, _, π, Ω, hΩ, h⟩ := hψ.exists_gns
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hΩ, one_mul]
  refine ((π a).le_opNorm Ω).trans ?_
  rw [hΩ, mul_one]
  exact NonUnitalStarAlgHom.norm_apply_le π a

variable {φ : StrongDual ℂ A}

/-- A state has norm at most one. -/
theorem norm_le (hφ : IsState φ.toLinearMap) : ‖φ‖ ≤ 1 :=
  φ.opNorm_le_bound zero_le_one fun a => (one_mul ‖a‖).symm ▸ hφ.norm_apply_le a

/-- A state takes the value one at the unit. -/
theorem map_one (hφ : IsState φ.toLinearMap) : φ 1 = 1 := hφ.apply_one

/-- A state is nonnegative on elements `a* a`. -/
theorem nonneg (hφ : IsState φ.toLinearMap) (a : A) : 0 ≤ φ (star a * a) :=
  hφ.apply_star_mul_self_nonneg a

/-- A functional of norm at most one with value one at the unit is a state. -/
theorem of_norm_le (hn : ‖φ‖ ≤ 1) (h1 : φ 1 = 1) : IsState φ.toLinearMap := by
  refine ⟨fun a => ?_, h1⟩
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have : Nontrivial A :=
    nontrivial_of_ne 1 0 fun h => one_ne_zero (α := ℂ) (by rw [← h1, h, map_zero])
  exact CStarAlgebra.dual_map_nonneg hn h1 (star_mul_self_nonneg a)

/-- A state respects the involution. -/
theorem map_star (hφ : IsState φ.toLinearMap) (a : A) : φ (star a) = star (φ a) := by
  obtain ⟨H, _, _, _, π, Ω, -, h⟩ := hφ.exists_gns
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, h, StarHomClass.map_star π, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

/-- The Cauchy–Schwarz consequence: a null element is orthogonal to every element. -/
theorem star_mul_eq_zero (hφ : IsState φ.toLinearMap) {z : A} (hz : φ (star z * z) = 0) (y : A) :
    φ (star y * z) = 0 := by
  obtain ⟨H, _, _, _, π, Ω, -, h⟩ := hφ.exists_gns
  simp only [ContinuousLinearMap.coe_coe] at h
  have key : ∀ x w, φ (star x * w) = ⟪π x Ω, π w Ω⟫_ℂ := fun x w => by
    rw [h, map_mul, StarHomClass.map_star π, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [key] at hz ⊢
  rw [inner_self_eq_zero.1 hz, inner_zero_right]

/-- A product with a null element on the right is null. -/
theorem mul_eq_zero (hφ : IsState φ.toLinearMap) {z : A} (hz : φ (star z * z) = 0) (y : A) :
    φ (y * z) = 0 := by
  simpa using hφ.star_mul_eq_zero hz (star y)

/-- The pullback of a state along a unital contraction is a state. -/
theorem comp {B : Type u} [CStarAlgebra B] (hφ : IsState φ.toLinearMap) (θ : B →L[ℂ] A)
    (hθ : ∀ b, ‖θ b‖ ≤ ‖b‖) (hθ1 : θ 1 = 1) : IsState (φ.comp θ).toLinearMap :=
  .of_norm_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b =>
    (φ.le_of_opNorm_le hφ.norm_le (θ b)).trans (mul_le_mul_of_nonneg_left (hθ b) zero_le_one))
    ((congrArg φ hθ1).trans hφ.map_one)

/-- A convex combination of finitely many states with equal weights is a state. -/
theorem average {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {ψ : ι → StrongDual ℂ A}
    (hψ : ∀ i ∈ s, IsState (ψ i).toLinearMap) :
    IsState ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i).toLinearMap := by
  have hc : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  refine .of_norm_le ?_ ?_
  · rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hs.card_pos),
      mul_one]
    refine (norm_sum_le s ψ).trans ((Finset.sum_le_sum fun i hi => (hψ i hi).norm_le).trans ?_)
    simp
  · rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun i hi =>
      (hψ i hi).map_one, Finset.sum_const, nsmul_one, smul_eq_mul, inv_mul_cancel₀ hc]

end IsState

/-- Some state exists on a nonzero algebra, and states separate points. -/
theorem exists_state_apply_star_mul_self [Nontrivial A] (a : A) :
    ∃ φ : StrongDual ℂ A, IsState φ.toLinearMap ∧ φ (star a * a) = (‖a‖ ^ 2 : ℝ) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨f, hf, h1, ha⟩ := exists_dual_map_one_map_eq_norm (star_mul_self_nonneg a)
  exact ⟨f, .of_norm_le hf h1, by rw [ha, CStarRing.norm_star_mul_self, sq]⟩

/-- An element on which every state vanishes is zero. -/
theorem eq_zero_of_forall_state {a : A}
    (ha : ∀ φ : StrongDual ℂ A, IsState φ.toLinearMap → φ a = 0) :
    a = 0 := by
  nontriviality A
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have key : ∀ b : A, IsSelfAdjoint b →
      (∀ φ : StrongDual ℂ A, IsState φ.toLinearMap → φ b = 0) → b = 0 := by
    intro b hb h
    -- shift `b` to a nonnegative element with the same values on states
    have h0 : (0 : A) ≤ algebraMap ℝ A ‖b‖ + b := by
      have := hb.neg_algebraMap_norm_le_self
      simpa [add_comm] using sub_nonneg.2 this
    obtain ⟨f, hf, h1, hval⟩ := exists_dual_map_one_map_eq_norm h0
    rw [map_add, h f (.of_norm_le hf h1), add_zero, IsScalarTower.algebraMap_apply ℝ ℂ A,
      Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one] at hval
    have hn1 : ‖algebraMap ℝ A ‖b‖ + b‖ = ‖b‖ := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one]
      exact Complex.ofReal_injective hval.symm
    have h0' : (0 : A) ≤ algebraMap ℝ A ‖b‖ - b := sub_nonneg.2 hb.le_algebraMap_norm_self
    obtain ⟨g, hg, h1', hval'⟩ := exists_dual_map_one_map_eq_norm h0'
    rw [map_sub, h g (.of_norm_le hg h1'), sub_zero, IsScalarTower.algebraMap_apply ℝ ℂ A,
      Algebra.algebraMap_eq_smul_one, map_smul, h1', smul_eq_mul, mul_one] at hval'
    have hn2 : ‖algebraMap ℝ A ‖b‖ - b‖ = ‖b‖ := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one]
      exact Complex.ofReal_injective hval'.symm
    rw [← norm_eq_zero]
    by_contra hne
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := b) hb with hs | hs
    · have : ‖b‖ + ‖b‖ ∈ spectrum ℝ (algebraMap ℝ A ‖b‖ + b) := by
        rw [← spectrum.singleton_add_eq]; exact Set.add_mem_add rfl hs
      have := spectrum.norm_le_norm_of_mem this
      rw [hn1, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact hne (le_antisymm (by linarith) (norm_nonneg b))
    · have : ‖b‖ - -‖b‖ ∈ spectrum ℝ (algebraMap ℝ A ‖b‖ - b) := by
        rw [sub_eq_add_neg _ b, ← spectrum.singleton_add_eq, sub_eq_add_neg, neg_neg]
        refine Set.add_mem_add rfl ?_
        rw [← spectrum.neg_eq]
        simpa using hs
      have := spectrum.norm_le_norm_of_mem this
      rw [hn2, Real.norm_eq_abs, abs_of_nonneg (by linarith [norm_nonneg b])] at this
      exact hne (le_antisymm (by linarith) (norm_nonneg b))
  have hre : (realPart a : A) = 0 := key _ (realPart a).2 fun φ hφ => by
    rw [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, hφ.map_star, ha φ hφ]
    simp
  have him : (imaginaryPart a : A) = 0 := key _ (imaginaryPart a).2 fun φ hφ => by
    rw [imaginaryPart_apply_coe, map_smul, ← Complex.coe_smul, map_smul, map_sub, hφ.map_star,
      ha φ hφ]
    simp
  rw [← realPart_add_I_smul_imaginaryPart a, hre, him, smul_zero, add_zero]

/-- The states form a weak-* compact set. -/
theorem isCompact_states :
    IsCompact {φ : WeakDual ℂ A | IsState (WeakDual.toStrongDual φ).toLinearMap} := by
  have h : {φ : WeakDual ℂ A | IsState (WeakDual.toStrongDual φ).toLinearMap} =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩ {φ | φ (1 : A) = 1} := by
    ext φ
    exact ⟨fun h => ⟨mem_closedBall_zero_iff.2 h.norm_le, h.map_one⟩,
      fun h => .of_norm_le (mem_closedBall_zero_iff.1 h.1) h.2⟩
  rw [h]
  exact (WeakDual.isCompact_closedBall _ _).inter_right
    (isClosed_eq (WeakDual.eval_continuous _) continuous_const)

end CStarAlgebra
