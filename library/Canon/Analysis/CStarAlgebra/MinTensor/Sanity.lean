import Canon.Analysis.CStarAlgebra.CompactQuantumGroup
import Canon.Analysis.CStarAlgebra.MinTensor
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorDegenerate
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the minimal tensor product
-/

noncomputable section

namespace CStarMinTensorSanity

open scoped TensorProduct
open CStarMinTensor

universe u

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The minimal norm is a cross norm. -/
theorem norm_tmul_eq (a : A) (b : B) : ‖tmul a b‖ = ‖a‖ * ‖b‖ := CStarMinTensor.norm_tmul a b

/-- Nothing of the algebraic tensor product is killed. -/
theorem injective : Function.Injective (ofAlgTensor A B) := ofAlgTensor_injective

/-- The algebraic tensor product is dense. -/
theorem denseRange : DenseRange (ofAlgTensor A B) := denseRange_ofAlgTensor

/-- Elementary tensors multiply leg by leg, in this order. -/
theorem tmul_mul (a a' : A) (b b' : B) : tmul a b * tmul a' b' = tmul (a * a') (b * b') :=
  tmul_mul_tmul a a' b b'

/-- The adjoint is taken leg by leg. -/
theorem tmul_star (a : A) (b : B) : star (tmul a b) = tmul (star a) (star b) := star_tmul a b

/-- Every pair of representations gives a bounded representation of the tensor product: this is
the spatial norm. -/
theorem norm_tensorHom_le_norm (P : CStarRepPair A B) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom x‖ ≤ ‖ofAlgTensor A B x‖ := norm_tensorHom_le P x

/-- The spatial seminorm is the least one with this property. -/
theorem norm_le_of_forall_rep (x : A ⊗[ℂ] B) (C : ℝ)
    (h : ∀ P : CStarRepPair A B, ‖P.tensorHom x‖ ≤ C) : ‖ofAlgTensor A B x‖ ≤ C :=
  (norm_ofAlgTensor x).trans_le (ciSup_le h)

/-- The spatial seminorm is a cross norm. -/
theorem spatial_tmul (a : A) (b : B) : CStarSeminorm.spatial A B (a ⊗ₜ b) = ‖a‖ * ‖b‖ :=
  (norm_ofAlgTensor (a ⊗ₜ b)).symm.trans (CStarMinTensor.norm_tmul a b)

/-- The spatial seminorm is a norm on the algebraic tensor product. -/
theorem spatial_eq_zero_iff (x : A ⊗[ℂ] B) : CStarSeminorm.spatial A B x = 0 ↔ x = 0 := by
  rw [← norm_ofAlgTensor, norm_eq_zero]
  exact map_eq_zero_iff _ ofAlgTensor_injective

/-- **Representations that need not preserve the unit** give the same norms as pairs of those that
do. -/
theorem exists_norm_tensorHom_eq {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ∃ P : CStarRepPair A B, ∀ x, ‖P.tensorHom x‖ = ‖π.tensorOperator ρ x‖ :=
  CStarRepPair.exists_norm_tensorHom_eq π ρ

/-- **The spatial norm is the supremum over all pairs of representations**, whether or not they
preserve the unit. -/
theorem isLUB_spatial (x : A ⊗[ℂ] B) :
    IsLUB {r : ℝ | ∃ (H K : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      r = ‖π.tensorOperator ρ x‖} (CStarSeminorm.spatial A B x) :=
  CStarSeminorm.isLUB_spatial A B x

/-- A pair of representations is contractive on elementary tensors. -/
theorem repPair_bound (P : CStarRepPair A B) (a : A) (b : B) :
    ‖P.tensorHom (a ⊗ₜ b)‖ ≤ ‖a‖ * ‖b‖ := P.norm_tensorHom_tmul_le a b

/-- Pairs of representations act leg by leg. -/
theorem repPair_apply (P : CStarRepPair A B) (a : A) (b : B) (h : P.H) (k : P.K) :
    P.tensorHom (a ⊗ₜ b) (h ⊗ₜ k) = P.left a h ⊗ₜ P.right b k := P.tensorHom_tmul_apply a b h k

/-- A first algebra may be represented by operators that do not commute: the bounded operators on
a plane act on it. -/
theorem exists_pair_noncommutative :
    ∃ (P : CStarRepPair (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (a a' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      P.left a * P.left a' ≠ P.left a' * P.left a := by
  refine ⟨{ H := EuclideanSpace ℂ (Fin 2), K := EuclideanSpace ℂ (Fin 2),
            left := StarAlgHom.id ℂ _, right := StarAlgHom.id ℂ _ },
    Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0], Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 0; 1, 0],
    fun h => ?_⟩
  have h' := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).symm h
  simp only [StarAlgHom.coe_id, id_eq, map_mul, StarAlgEquiv.symm_apply_apply] at h'
  have h00 := congrFun (congrFun h' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Both spaces of a pair may be infinite-dimensional: the operators on `ℓ²(ℕ)` act on it. -/
theorem exists_pair_infinite_dimensional :
    ∃ P : CStarRepPair (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
        (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      ¬FiniteDimensional ℂ P.H ∧ ¬FiniteDimensional ℂ P.K := by
  have h : ¬FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := fun _ => by
    let e : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun i => lp.single 2 i (1 : ℂ)
    have he : Orthonormal ℂ e := by
      classical
      refine orthonormal_iff_ite.2 fun i j => ?_
      rw [lp.inner_single_left]
      simp [e, Pi.single_apply]
    exact not_finite_iff_infinite.2 inferInstance he.linearIndependent.finite
  exact ⟨{ H := lp (fun _ : ℕ => ℂ) 2, K := lp (fun _ : ℕ => ℂ) 2,
           left := StarAlgHom.id ℂ _, right := StarAlgHom.id ℂ _ }, h, h⟩

/-- In finite dimensions every injective `*`-homomorphism below the spatial norm is isometric. -/
theorem norm_eq_of_injective_hom [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {C : Type u}
    [CStarAlgebra C] (φ : A ⊗[ℂ] B →⋆ₐ[ℂ] C) (hle : ∀ y, ‖φ y‖ ≤ CStarSeminorm.spatial A B y)
    (hinj : Function.Injective φ) (x : A ⊗[ℂ] B) : ‖ofAlgTensor A B x‖ = ‖φ x‖ := by
  let ψ : CStarMinTensor A B →⋆ₐ[ℂ] C := (CStarSeminorm.spatial A B).extend φ hle
  have hψ : ∀ y, ψ (ofAlgTensor A B y) = φ y := fun y =>
    (CStarSeminorm.spatial A B).extend_toCompletion φ hle y
  have hsurj : Function.Surjective (ofAlgTensor A B) := by
    intro y
    have hc : IsClosed (Set.range (ofAlgTensor A B)) :=
      Submodule.closed_of_finiteDimensional (LinearMap.range (ofAlgTensor A B).toAlgHom.toLinearMap)
    exact (Set.ext_iff.1 hc.closure_eq y).1 (denseRange_ofAlgTensor y)
  rw [← hψ x]
  refine (NonUnitalStarAlgHom.norm_map ψ (fun y z hyz => ?_) _).symm
  obtain ⟨y, rfl⟩ := hsurj y
  obtain ⟨z, rfl⟩ := hsurj z
  rw [hψ, hψ] at hyz
  rw [hinj hyz]

/-- In finite dimensions the norm is computed by any one faithful pair of representations. -/
theorem norm_eq_of_injective [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (P : CStarRepPair A B)
    [CompleteSpace (P.H ⊗[ℂ] P.K)] (hinj : Function.Injective P.tensorHom)
    (x : A ⊗[ℂ] B) : ‖ofAlgTensor A B x‖ = ‖P.tensorHom x‖ :=
  norm_eq_of_injective_hom (C := P.H ⊗[ℂ] P.K →L[ℂ] P.H ⊗[ℂ] P.K)
    { P.tensorHom with
      map_star' := fun y => (ContinuousLinearMap.eq_adjoint_iff _ _).2 (P.tensorHom_adjoint y) }
    (fun y => P.norm_le_iSup y) hinj x

/-- The source's example of compact operators, in finite dimensions: the operators on two spaces
have as tensor product the operators on the tensor product of the spaces, with their norm. -/
theorem norm_operators (V W : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] [Nontrivial V] [Nontrivial W]
    (x : (V →L[ℂ] V) ⊗[ℂ] (W →L[ℂ] W)) :
    ∃ P : CStarRepPair (V →L[ℂ] V) (W →L[ℂ] W), Function.Bijective P.tensorHom ∧
      ‖ofAlgTensor (V →L[ℂ] V) (W →L[ℂ] W) x‖ = ‖P.tensorHom x‖ := by
  let P : CStarRepPair (V →L[ℂ] V) (W →L[ℂ] W) :=
    { H := V, K := W, left := StarAlgHom.id ℂ _, right := StarAlgHom.id ℂ _ }
  let e := (TensorProduct.congr (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := V)).symm
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := W) (F' := W)).symm).trans
    ((homTensorHomEquiv ℂ V W V W).trans LinearMap.toContinuousLinearMap)
  have he : ∀ y, P.tensorHom y = e y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero P.tensorHom).trans (map_zero e).symm
    | tmul a b =>
      refine ContinuousLinearMap.ext fun v => ?_
      induction v using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul h k =>
        rw [P.tensorHom_tmul_apply]
        simp [e, P, homTensorHomEquiv_apply]
      | add y z hy hz => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ _ _).symm)
    | add y z hy hz => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ _ _).symm)
  have hb : Function.Bijective P.tensorHom := by
    rw [show (P.tensorHom : _ → _) = e from funext he]
    exact e.bijective
  have : FiniteDimensional ℂ P.H := inferInstanceAs (FiniteDimensional ℂ V)
  have : FiniteDimensional ℂ P.K := inferInstanceAs (FiniteDimensional ℂ W)
  have : CompleteSpace (P.H ⊗[ℂ] P.K) := FiniteDimensional.complete ℂ _
  exact ⟨P, hb, norm_eq_of_injective P hb.1 x⟩

/-- Agreement with `MinCStarCompletion`: a completion whose norm is least among the C*-norms is
dominated by the spatial norm. -/
theorem minCStarCompletion_norm_le {A : Type u} [CStarAlgebra A]
    (M : MinCStarCompletion (A ⊗[ℂ] A)) (x : A ⊗[ℂ] A) :
    ‖M.embed x‖ ≤ ‖ofAlgTensor A A x‖ :=
  M.norm_embed_le (CStarMinTensor A A) (ofAlgTensor A A) ofAlgTensor_injective x

/-- The tensor product of two copies of `ℂ` is `ℂ`. -/
theorem bijective_smul_one :
    Function.Bijective fun z : ℂ => z • (1 : CStarMinTensor ℂ ℂ) := by
  have hiso : Isometry fun z : ℂ => z • (1 : CStarMinTensor ℂ ℂ) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, ← tmul_one_one,
      CStarMinTensor.norm_tmul, norm_one, mul_one, mul_one]
  refine ⟨hiso.injective, Set.range_eq_univ.1 ?_⟩
  rw [← hiso.isClosedEmbedding.isClosed_range.closure_eq, ← Set.univ_subset_iff,
    ← (denseRange_ofAlgTensor (A := ℂ) (B := ℂ)).closure_eq]
  refine closure_mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨TensorProduct.lid ℂ ℂ x, ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (a • b) • (1 : CStarMinTensor ℂ ℂ) = tmul a b
    have : tmul a b = a • b • tmul (1 : ℂ) (1 : ℂ) := by
      rw [← tmul_smul, ← smul_tmul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [this, tmul_one_one, smul_smul, smul_eq_mul]
  | add y z hy hz => simp only [map_add, add_smul] at *; rw [hy, hz]

end CStarMinTensorSanity

end
