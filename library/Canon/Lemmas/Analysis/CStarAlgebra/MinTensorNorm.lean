import Canon.Analysis.CStarAlgebra.MinTensor
import Canon.Lemmas.Analysis.CStarAlgebra.NormingRepresentation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The norm of the minimal tensor product on elementary tensors

`‖a ⊗ b‖ = ‖a‖ ‖b‖` in the minimal tensor product, and the algebraic tensor product embeds.
-/

noncomputable section

open scoped ComplexOrder TensorProduct InnerProductSpace

universe u

namespace CStarMinTensor

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- For nonzero C*-algebras every pair of elements attains its norms in some pair of
representations. -/
theorem exists_repPair_norm_eq [Nontrivial A] [Nontrivial B] (a : A) (b : B) :
    ∃ P : CStarRepPair A B, ‖P.left a‖ = ‖a‖ ∧ ‖P.right b‖ = ‖b‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨H, _, _, _, π, hπ⟩ := CStarAlgebra.exists_representation_norm_eq a
  obtain ⟨K, _, _, _, ρ, hρ⟩ := CStarAlgebra.exists_representation_norm_eq b
  exact ⟨{ H := H, K := K, left := π, right := ρ }, hπ, hρ⟩

/-- The minimal norm is a cross norm: `‖a ⊗ b‖ = ‖a‖ ‖b‖`. -/
theorem norm_tmul (a : A) (b : B) : ‖tmul a b‖ = ‖a‖ * ‖b‖ := by
  refine le_antisymm (norm_tmul_le a b) ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim a 0, norm_zero, zero_mul]; exact norm_nonneg (tmul 0 b)
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim b 0, norm_zero, mul_zero]; exact norm_nonneg (tmul a 0)
  obtain ⟨P, hP, hQ⟩ := exists_repPair_norm_eq a b
  refine le_trans ?_ (norm_tensorHom_le P (a ⊗ₜ b))
  set T := P.tensorHom (a ⊗ₜ b)
  rw [← hP, ← hQ]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rcases le_or_gt c 0 with h0 | h0
  · exact h0.trans T.opNorm_nonneg
  have hTmul : ∀ (h : P.H) (k : P.K), ‖P.left a h‖ * ‖P.right b k‖ ≤ ‖T‖ * (‖h‖ * ‖k‖) := by
    intro h k
    have := T.le_opNorm (h ⊗ₜ k)
    rwa [show T (h ⊗ₜ[ℂ] k) = P.left a h ⊗ₜ P.right b k from P.tensorHom_tmul_apply a b h k,
      TensorProduct.norm_tmul, TensorProduct.norm_tmul] at this
  have hh : ∀ h : P.H, ‖P.left a h‖ * ‖P.right b‖ ≤ ‖T‖ * ‖h‖ := by
    intro h
    rcases eq_or_lt_of_le (norm_nonneg (P.left a h)) with h1 | h1
    · rw [← h1, zero_mul]; exact mul_nonneg T.opNorm_nonneg (norm_nonneg h)
    rw [mul_comm ‖P.left a h‖, ← le_div_iff₀ h1]
    refine (P.right b).opNorm_le_bound (by positivity) fun k => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h1, mul_comm, mul_assoc]
    exact hTmul h k
  refine le_trans hc.le ?_
  rcases eq_or_lt_of_le (norm_nonneg (P.right b)) with h1 | h1
  · rw [← h1, mul_zero]; exact T.opNorm_nonneg
  rw [← le_div_iff₀ h1]
  refine (P.left a).opNorm_le_bound (div_nonneg T.opNorm_nonneg (norm_nonneg (P.right b))) fun h => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  exact hh h

/-- The algebraic tensor product embeds in the minimal one. -/
theorem ofAlgTensor_injective : Function.Injective (ofAlgTensor A B) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Function.injective_of_subsingleton _
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Function.injective_of_subsingleton _
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hP : ∀ (P : CStarRepPair A B) (v w : P.H ⊗[ℂ] P.K), ⟪w, P.tensorHom x v⟫_ℂ = 0 := by
    intro P v w
    have h := norm_tensorHom_le P x
    rw [hx, norm_zero] at h
    have h0 : P.tensorHom x = 0 :=
      ContinuousLinearMap.opNorm_zero_iff (P.tensorHom x) |>.1 (le_antisymm h
        (P.tensorHom x).opNorm_nonneg)
    rw [h0, ContinuousLinearMap.zero_apply, inner_zero_right]
  obtain ⟨n, e, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  -- vector functionals separate the points of each algebra
  have sepA : ∀ a : A, (∀ P : CStarRepPair A B, ∀ h h' : P.H, ⟪h', P.left a h⟫_ℂ = 0) → a = 0 := by
    intro a ha
    obtain ⟨P, hP, -⟩ := exists_repPair_norm_eq a (0 : B)
    have h0 : P.left a = 0 := ContinuousLinearMap.ext fun h =>
      inner_self_eq_zero.1 (ha P h (P.left a h))
    exact norm_eq_zero.1 (hP ▸ (norm_eq_zero.2 h0))
  have sepB : ∀ b : B, (∀ P : CStarRepPair A B, ∀ k k' : P.K, ⟪k', P.right b k⟫_ℂ = 0) → b = 0 := by
    intro b hb
    obtain ⟨P, -, hP⟩ := exists_repPair_norm_eq (0 : A) b
    have h0 : P.right b = 0 := ContinuousLinearMap.ext fun k =>
      inner_self_eq_zero.1 (hb P k (P.right b k))
    exact norm_eq_zero.1 (hP ▸ (norm_eq_zero.2 h0))
  have key : ∀ (P Q : CStarRepPair A B) (h h' : P.H) (k k' : Q.K),
      ∑ i, ⟪h', P.left (e i) h⟫_ℂ * ⟪k', Q.right (g i) k⟫_ℂ = 0 := by
    intro P Q h h' k k'
    let PQ : CStarRepPair A B := { H := P.H, K := Q.K, left := P.left, right := Q.right }
    have := hP PQ (h ⊗ₜ k) (h' ⊗ₜ k')
    simpa [map_sum, CStarRepPair.tensorHom_tmul_apply, inner_sum, PQ] using! this
  have hA : ∀ ψ : Module.Dual ℂ B, ∑ i, ψ (g i) • e i = 0 := by
    intro ψ
    refine sepA _ fun P h h' => ?_
    have hB : ∑ i, ⟪h', P.left (e i) h⟫_ℂ • g i = 0 := sepB _ fun Q k k' => by
      simpa [map_sum, inner_sum, inner_smul_right] using key P Q h h' k k'
    have := congrArg ψ hB
    simpa [map_sum, inner_sum, inner_smul_right, mul_comm] using this
  classical
  refine (TensorProduct.equivFinsuppOfBasisRight (Module.Basis.ofVectorSpace ℂ B)).injective ?_
  rw [map_zero, map_sum]
  refine Finsupp.ext fun j => ?_
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (hA ((Module.Basis.ofVectorSpace ℂ B).coord j))
  simp

end CStarMinTensor
