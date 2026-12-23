import Canon.Analysis.CStarAlgebra.MinTensor

/-!
# The spatial norm and representations that do not preserve the unit

A representation of a unital C*-algebra by a `*`-homomorphism that need not preserve the unit is a
unital representation on the closed subspace fixed by the image of the unit, and zero on the
orthogonal complement.  A pair of such representations therefore gives every element of the
algebraic tensor product the same norm as a pair of unital ones, and the spatial norm is also the
supremum over all pairs of such representations.

## Main results

* `CStarRepPair.exists_norm_tensorHom_eq`: the pair of unital representations.
* `CStarSeminorm.isLUB_spatial`: the spatial norm is the supremum over all pairs.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace

universe u v w

section

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A representation that need not preserve the unit is unital on the closed subspace fixed by the
image of the unit. -/
theorem NonUnitalStarAlgHom.exists_starAlgHom_of_rep (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (σ : A →⋆ₐ[ℂ] (V →L[ℂ] V)) (i : V →ₗᵢ[ℂ] H) (p : H →L[ℂ] V), ‖p‖ ≤ 1 ∧
      (∀ a v, i (σ a v) = π a (i v)) ∧ ∀ h, i (p h) = π 1 h := by
  let V : Submodule ℂ H := (π 1).toLinearMap.eqLocus (1 : H →L[ℂ] H).toLinearMap
  have hV : ∀ a h, π a h ∈ V := fun a h => by
    change π 1 (π a h) = π a h
    rw [← mul_apply_eq_comp, ← map_mul, one_mul]
  have hp : ‖π 1‖ ≤ 1 := IsStarProjection.norm_le (π 1)
    ⟨by rw [IsIdempotentElem, ← map_mul, one_mul], by rw [IsSelfAdjoint, ← map_star, star_one]⟩
  let σ : A →⋆ₐ[ℂ] (V →L[ℂ] V) :=
    { toFun := fun a => ((π a).comp V.subtypeL).codRestrict V fun v => hV a v
      map_one' := ContinuousLinearMap.ext fun v => Subtype.ext v.2
      map_mul' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (a * b) v = π a (π b v)
        rw [map_mul]; rfl)
      map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π 0 v = 0
        rw [map_zero]; rfl)
      map_add' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (a + b) v = π a v + π b v
        rw [map_add]; rfl)
      commutes' := fun c => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (algebraMap ℂ A c) v = c • (v : H)
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        exact congrArg (c • ·) v.2)
      map_star' := fun a => by
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
        change ⟪π (star a) v, (w : H)⟫_ℂ = ⟪(v : H), π a w⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  exact ⟨V, inferInstance, inferInstance, inferInstance, σ, V.subtypeₗᵢ,
    (π 1).codRestrict V (hV 1),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => (π 1).le_of_opNorm_le hp h,
    fun _ _ => rfl, fun _ => rfl⟩

end

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

section

variable {H : Type v} {K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The operators `(π ⊗ ρ) x` of two representations that need not preserve the unit. -/
def NonUnitalStarAlgHom.tensorOperator (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    A ⊗[ℂ] B →ₗ[ℂ] (H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => TensorProduct.mapL (π a) (ρ b))
    (fun a a' b => by rw [map_add, TensorProduct.mapL_add_left])
    (fun c a b => by rw [map_smul, TensorProduct.mapL_smul_left])
    (fun a b b' => by rw [map_add, TensorProduct.mapL_add_right])
    (fun c a b => by rw [map_smul, TensorProduct.mapL_smul_right]))

theorem NonUnitalStarAlgHom.tensorOperator_tmul (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (a : A) (b : B) :
    π.tensorOperator ρ (a ⊗ₜ b) = TensorProduct.mapL (π a) (ρ b) :=
  rfl

end

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a pair of unital representations this is the representation of the tensor product. -/
theorem CStarRepPair.tensorOperator_eq (P : CStarRepPair A B) (x : A ⊗[ℂ] B) :
    P.left.toNonUnitalStarAlgHom.tensorOperator P.right.toNonUnitalStarAlgHom x =
      P.tensorHom x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    refine ContinuousLinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul v w => exact (P.tensorHom_tmul_apply a b v w).symm

/-- A pair of representations that need not preserve the unit gives the same norms as a pair of
unital ones. -/
theorem CStarRepPair.exists_norm_tensorHom_eq (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ∃ P : CStarRepPair A B, ∀ x, ‖P.tensorHom x‖ = ‖π.tensorOperator ρ x‖ := by
  obtain ⟨V, _, _, _, σ, i, p, hp, hi, hpi⟩ := π.exists_starAlgHom_of_rep
  obtain ⟨W, _, _, _, τ, j, q, hq, hj, hqj⟩ := ρ.exists_starAlgHom_of_rep
  let P : CStarRepPair A B := { H := V, K := W, left := σ, right := τ }
  have hP : ∀ a b (v : V) (w : W), P.tensorHom (a ⊗ₜ b) (v ⊗ₜ w) = σ a v ⊗ₜ τ b w :=
    P.tensorHom_tmul_apply
  have h₁ : ∀ x, ∀ z : V ⊗[ℂ] W, π.tensorOperator ρ x (TensorProduct.mapIsometry i j z) =
      TensorProduct.mapIsometry i j (P.tensorHom x z) := by
    intro x z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, add_apply, add_apply, map_add, hx, hy]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      | tmul v w => simp [NonUnitalStarAlgHom.tensorOperator_tmul, hP, hi, hj]
  have h₂ : ∀ x, ∀ z : H ⊗[ℂ] K,
      π.tensorOperator ρ x (TensorProduct.mapIsometry i j (TensorProduct.mapL p q z)) =
        π.tensorOperator ρ x z := by
    intro x z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, add_apply, add_apply, hx, hy]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      | tmul v w =>
        simp only [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
          LinearIsometry.coe_toLinearMap, hpi, hqj, NonUnitalStarAlgHom.tensorOperator_tmul]
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_one, mul_one]
  refine ⟨P, fun x => le_antisymm ?_ ?_⟩
  · refine (P.tensorHom x).opNorm_le_bound (π.tensorOperator ρ x).opNorm_nonneg fun z => ?_
    rw [← (TensorProduct.mapIsometry i j).norm_map (P.tensorHom x z), ← h₁,
      ← (TensorProduct.mapIsometry i j).norm_map z]
    exact (π.tensorOperator ρ x).le_opNorm _
  · refine (π.tensorOperator ρ x).opNorm_le_bound (P.tensorHom x).opNorm_nonneg fun z => ?_
    rw [← h₂, h₁, LinearIsometry.norm_map]
    refine ((P.tensorHom x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (P.tensorHom x).opNorm_nonneg)
    refine ((TensorProduct.mapL p q).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) ?_)
    exact (TensorProduct.norm_mapL_le p q).trans (mul_le_one₀ hp (norm_nonneg q) hq)

variable (A B) in
/-- The spatial norm is the supremum over all pairs of representations, whether or not they
preserve the unit. -/
theorem CStarSeminorm.isLUB_spatial (x : A ⊗[ℂ] B) :
    IsLUB {r : ℝ | ∃ (H K : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      r = ‖π.tensorOperator ρ x‖} (CStarSeminorm.spatial A B x) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rintro _ ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
    obtain ⟨P, hP⟩ := CStarRepPair.exists_norm_tensorHom_eq π ρ
    rw [← hP]
    exact P.norm_le_iSup x
  · exact ciSup_le fun P => hc ⟨P.H, P.K, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, P.left.toNonUnitalStarAlgHom,
      P.right.toNonUnitalStarAlgHom, congrArg norm (P.tensorOperator_eq x).symm⟩
