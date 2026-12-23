import Canon.Analysis.CStarAlgebra.MinTensor
import Canon.Lemmas.Analysis.CStarAlgebra.NormingState
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Slice maps of vector states on a minimal tensor product

A vector functional `a ↦ ⟪Ω, π a Ω⟫` of a representation of `A` gives a continuous linear map
`A ⊗ B → B` on the minimal tensor product, sending `a ⊗ b` to `⟪Ω, π a Ω⟫ • b`.  It is bounded
for the spatial norm, because the norm of an element of `B` is attained on a unit vector of some
representation.

## Main definitions

* `CStarMinTensor.vectorSlice π Ω`, with `vectorSlice_tmul`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace

universe u

namespace CStarMinTensor

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The slice by a vector functional on the algebraic tensor product. -/
def algSlice (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : A ⊗[ℂ] B →ₗ[ℂ] B :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b ↦ ⟪Ω, π a Ω⟫_ℂ • b)
    (fun a a' b ↦ by simp [inner_add_right, add_smul])
    (fun c a b ↦ by simp [inner_smul_right, smul_smul])
    (fun a b b' ↦ smul_add _ _ _)
    (fun c a b ↦ smul_comm _ c b))

/-- The slice of an elementary tensor. -/
theorem algSlice_tmul (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (a : A) (b : B) :
    algSlice π Ω (a ⊗ₜ b) = ⟪Ω, π a Ω⟫_ℂ • b := rfl

/-- The slice is bounded for the spatial norm. -/
theorem norm_algSlice_le (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (x : A ⊗[ℂ] B) :
    ‖algSlice π Ω x‖ ≤ ‖Ω‖ ^ 2 * ‖ofAlgTensor A B x‖ := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim (algSlice π Ω x) 0, norm_zero]
    positivity
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨K, _, _, _, ρ, ξ, hξ, hattain⟩ :=
    CStarAlgebra.exists_unit_vector_norm_apply (algSlice π Ω x)
  set P : CStarRepPair A B := { H := H, K := K, left := π, right := ρ }
  have key : ∀ (y : A ⊗[ℂ] B) (η : K),
      ⟪η, ρ (algSlice π Ω y) ξ⟫_ℂ =
        ⟪(Ω ⊗ₜ η : P.H ⊗[ℂ] P.K), P.tensorHom y (Ω ⊗ₜ ξ)⟫_ℂ := by
    intro y η
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [algSlice_tmul, map_smul, smul_apply, inner_smul_right]
      refine Eq.trans ?_ (congrArg _ (P.tensorHom_tmul_apply a b Ω ξ)).symm
      exact (TensorProduct.inner_tmul (𝕜 := ℂ) Ω (π a Ω) η (ρ b ξ)).symm
    | add y z hy hz =>
      simp only [map_add, add_apply, inner_add_right, hy, hz]
  set η := ρ (algSlice π Ω x) ξ with hη
  have h1 : ‖η‖ ^ 2 ≤ ‖Ω‖ ^ 2 * ‖ofAlgTensor A B x‖ * ‖η‖ := by
    have h2 : (‖η‖ : ℝ) ^ 2 = ‖⟪η, η⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
    rw [h2, show ⟪η, η⟫_ℂ = ⟪η, ρ (algSlice π Ω x) ξ⟫_ℂ from rfl, key x η]
    refine (norm_inner_le_norm (𝕜 := ℂ) (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K) _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((P.tensorHom x).le_opNorm _) (norm_nonneg _)).trans ?_
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul]
    calc ‖Ω‖ * ‖η‖ * (‖P.tensorHom x‖ * (‖Ω‖ * ‖ξ‖))
        ≤ ‖Ω‖ * ‖η‖ * (‖ofAlgTensor A B x‖ * (‖Ω‖ * 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_tensorHom_le P x)
            (mul_le_mul_of_nonneg_left hξ (norm_nonneg _)) (by positivity) (norm_nonneg _))
            (by positivity)
      _ = ‖Ω‖ ^ 2 * ‖ofAlgTensor A B x‖ * ‖η‖ := by ring
  rw [← hattain]
  rcases (norm_nonneg η).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h0

/-- The canonical map of the algebraic tensor product, as a linear map. -/
def ofAlgTensorLinear : A ⊗[ℂ] B →ₗ[ℂ] CStarMinTensor A B where
  toFun := ofAlgTensor A B
  map_add' := map_add _
  map_smul' := map_smul _

/-- The slice map of a vector functional on the minimal tensor product. -/
def vectorSlice (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : CStarMinTensor A B →L[ℂ] B :=
  (algSlice π Ω).extendOfNorm (ofAlgTensorLinear (A := A) (B := B))

/-- The slice map extends the algebraic slice. -/
theorem vectorSlice_ofAlgTensor (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (x : A ⊗[ℂ] B) :
    vectorSlice π Ω (ofAlgTensor A B x) = algSlice π Ω x := by
  have hd : DenseRange (ofAlgTensorLinear (A := A) (B := B)) := denseRange_ofAlgTensor
  have hn : ∀ y, ‖algSlice π Ω y‖ ≤ ‖Ω‖ ^ 2 * ‖ofAlgTensorLinear (A := A) (B := B) y‖ :=
    norm_algSlice_le π Ω
  exact LinearMap.extendOfNorm_eq hd ⟨_, hn⟩ x

/-- The slice of an elementary tensor. -/
theorem vectorSlice_tmul (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (a : A) (b : B) :
    vectorSlice π Ω (tmul a b) = ⟪Ω, π a Ω⟫_ℂ • b :=
  (vectorSlice_ofAlgTensor π Ω _).trans (algSlice_tmul π Ω a b)

end CStarMinTensor
