import Canon.Analysis.CStarAlgebra.MinTensor
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The minimal tensor product of an isometric `*`-homomorphism

For an isometric unital `*`-homomorphism `ι : A → B` the algebraic map `ι ⊗ id` from `A ⊗ C` to
`B ⊗ C` does not decrease the spatial norm.  A vector functional of a representation of `A`
extends to a positive functional on `B` by Hahn–Banach, so every cyclic representation of `A` sits
inside a representation of `B`, and a finite sum of elementary tensors splits along finitely many
orthogonal cyclic subspaces.

## Main results

* `CStarMinTensor.norm_ofAlgTensor_le_map`: the inequality.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace ComplexOrder

universe u

namespace CStarMinTensor

variable {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- The vector functional of a representation of `A` is that of a representation of `B`. -/
theorem exists_vector_extension (ι : A →⋆ₐ[ℂ] B) (hι : ∀ a, ‖ι a‖ = ‖a‖) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
      (π' : B →⋆ₐ[ℂ] (H' →L[ℂ] H')) (Ω : H'), ∀ a, ⟪Ω, π' (ι a) Ω⟫_ℂ = ⟪ξ, π a ξ⟫_ℂ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · let P := CStarRepPair.trivial B B
    exact ⟨P.H, inferInstance, inferInstance, inferInstance, P.left, 0, fun a => by simp⟩
  let L : A →ₗ[ℂ] B := ι.toAlgHom.toLinearMap
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun a ha =>
    norm_eq_zero.1 ((hι a).symm.trans (norm_eq_zero.2 ha))
  let e : A ≃ₗ[ℂ] LinearMap.range L := LinearEquiv.ofInjective L hinj
  let f : LinearMap.range L →ₗ[ℂ] ℂ :=
    (innerSL ℂ ξ).toLinearMap ∘ₗ (ContinuousLinearMap.apply ℂ H ξ).toLinearMap ∘ₗ
      π.toAlgHom.toLinearMap ∘ₗ e.symm.toLinearMap
  have hf : ∀ y, ‖f y‖ ≤ ‖ξ‖ ^ 2 * ‖y‖ := by
    intro y
    have hy : ‖e.symm y‖ = ‖y‖ := by
      rw [← hι]
      exact congrArg (fun z : LinearMap.range L => ‖(z : B)‖) (e.apply_symm_apply y)
    change ‖⟪ξ, π (e.symm y) ξ⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((π (e.symm y)).le_opNorm ξ) (norm_nonneg ξ)).trans ?_)
    rw [← hy, sq, mul_assoc, mul_comm ‖ξ‖ ‖e.symm y‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le π _) (norm_nonneg ξ)) (norm_nonneg ξ)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq _ (f.mkContinuous _ hf)
  have hgι : ∀ a, g (ι a) = ⟪ξ, π a ξ⟫_ℂ := fun a => by
    refine (hg (e a)).trans ?_
    change ⟪ξ, π (e.symm (e a)) ξ⟫_ℂ = _
    rw [e.symm_apply_apply]
  have hg1 : g 1 = (‖ξ‖ : ℂ) ^ 2 := by
    rw [← map_one ι, hgι, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    rfl
  have hne : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := by
    simpa using hξ
  have hst : CStarAlgebra.IsState (((‖ξ‖ : ℂ) ^ 2)⁻¹ • g).toLinearMap := by
    refine CStarAlgebra.IsState.of_norm_le ?_ ?_
    · rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, norm_norm,
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact hgn.le.trans (f.mkContinuous_norm_le (by positivity) hf)
    · rw [ContinuousLinearMap.smul_apply, hg1, smul_eq_mul, inv_mul_cancel₀ hne]
  obtain ⟨H', _, _, _, π', Ω, -, hΩ⟩ := hst.exists_gns
  refine ⟨H', inferInstance, inferInstance, inferInstance, π', (‖ξ‖ : ℂ) • Ω, fun a => ?_⟩
  rw [map_smul, inner_smul_left, inner_smul_right, ← hΩ, ← hgι, Complex.conj_ofReal]
  change (‖ξ‖ : ℂ) * ((‖ξ‖ : ℂ) * (((‖ξ‖ : ℂ) ^ 2)⁻¹ * g (ι a))) = g (ι a)
  field_simp

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The norm of a sum of tensors depends only on the inner products of the factors. -/
theorem norm_sum_tmul_eq {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {ι : Type*} [Fintype ι] (v : ι → H)
    (w : ι → H') (k : ι → K) (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ‖∑ i, v i ⊗ₜ[ℂ] k i‖ = ‖∑ i, w i ⊗ₜ[ℂ] k i‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, h]

variable (ι : A →⋆ₐ[ℂ] B) (hι : ∀ a, ‖ι a‖ = ‖a‖)

include hι

/-- `π ⊗ ρ` is bounded by `ι ⊗ id` on the vectors of a cyclic subspace. -/
theorem norm_tensorHom_cyclic_le (P : CStarRepPair A C) (x : A ⊗[ℂ] C) (ξ : P.H) {n : ℕ}
    (a : Fin n → A) (η : Fin n → P.K) :
    ‖P.tensorHom x (∑ i, P.left (a i) ξ ⊗ₜ η i)‖ ≤
      ‖ofAlgTensor B C (Algebra.TensorProduct.map ι.toAlgHom (AlgHom.id ℂ C) x)‖ *
        ‖∑ i, P.left (a i) ξ ⊗ₜ[ℂ] η i‖ := by
  obtain ⟨H', _, _, _, π', Ω, hΩ⟩ := exists_vector_extension ι hι P.left ξ
  obtain ⟨l, p, q, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  let P' : CStarRepPair B C := { H := H', K := P.K, left := π', right := P.right }
  have hin : ∀ c d : A, ⟪P.left c ξ, P.left d ξ⟫_ℂ = ⟪π' (ι c) Ω, π' (ι d) Ω⟫_ℂ := by
    intro c d
    have h := hΩ (star c * d)
    rw [map_mul, map_mul, StarHomClass.map_star, StarHomClass.map_star π',
      map_mul, StarHomClass.map_star P.left, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at h
    exact h.symm
  have h₁ : ‖∑ i, P.left (a i) ξ ⊗ₜ[ℂ] η i‖ = ‖∑ i, π' (ι (a i)) Ω ⊗ₜ[ℂ] η i‖ :=
    norm_sum_tmul_eq _ _ _ fun i j => hin _ _
  have h₂ : ‖P.tensorHom (∑ j, p j ⊗ₜ q j) (∑ i, P.left (a i) ξ ⊗ₜ η i)‖ =
      ‖P'.tensorHom (Algebra.TensorProduct.map ι.toAlgHom (AlgHom.id ℂ C) (∑ j, p j ⊗ₜ q j))
        (∑ i, π' (ι (a i)) Ω ⊗ₜ η i)‖ := by
    have e := norm_sum_tmul_eq
      (fun s : Fin l × Fin n => P.left (p s.1 * a s.2) ξ)
      (fun s => π' (ι (p s.1 * a s.2)) Ω)
      (fun s => P.right (q s.1) (η s.2)) (fun s t => hin _ _)
    have hP' : ∀ (c : B) (d : C) (h : H') (k : P.K),
        P'.tensorHom (c ⊗ₜ d) (h ⊗ₜ k) = π' c h ⊗ₜ P.right d k := P'.tensorHom_tmul_apply
    simp only [Fintype.sum_prod_type, map_mul, mul_apply_eq_comp] at e
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin l)] at e
    simpa [map_sum, CStarRepPair.tensorHom_tmul_apply, hP', Finset.sum_comm (γ := Fin n)] using e
  rw [h₂, h₁]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_tensorHom_le P' _) (norm_nonneg _))

/-- `π ⊗ ρ` is bounded by `ι ⊗ id` on every sum of elementary tensors. -/
theorem norm_tensorHom_sum_le (P : CStarRepPair A C) (x : A ⊗[ℂ] C) :
    ∀ (n : ℕ) (ξ : Fin n → P.H) (η : Fin n → P.K),
      ‖P.tensorHom x (∑ i, ξ i ⊗ₜ η i)‖ ≤
        ‖ofAlgTensor B C (Algebra.TensorProduct.map ι.toAlgHom (AlgHom.id ℂ C) x)‖ *
          ‖∑ i, ξ i ⊗ₜ[ℂ] η i‖ := by
  set M := ‖ofAlgTensor B C (Algebra.TensorProduct.map ι.toAlgHom (AlgHom.id ℂ C) x)‖ with hM
  intro n
  induction n with
  | zero => intro ξ η; simp
  | succ n ih =>
    intro ξ η
    let R : Submodule ℂ P.H :=
      LinearMap.range ((ContinuousLinearMap.apply ℂ P.H (ξ 0)).toLinearMap ∘ₗ
        P.left.toAlgHom.toLinearMap)
    let V : Submodule ℂ P.H := R.topologicalClosure
    have hR : ∀ a, P.left a (ξ 0) ∈ R := fun a => ⟨a, rfl⟩
    have h₀ : ξ 0 ∈ V := R.le_topologicalClosure (by simpa using hR 1)
    have hV : ∀ a, ∀ v ∈ V, P.left a v ∈ V := by
      intro a v hv
      refine map_mem_closure (P.left a).continuous hv ?_
      rintro _ ⟨b, rfl⟩
      exact ⟨a * b, by simp⟩
    have hVo : ∀ a, ∀ w ∈ Vᗮ, P.left a w ∈ Vᗮ := by
      intro a w hw v hv
      have h := hw (P.left (star a) v) (hV _ v hv)
      rwa [StarHomClass.map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left] at h
    let v₁ := ∑ i, V.starProjection (ξ i) ⊗ₜ[ℂ] η i
    let v₂ := ∑ i, (ξ i - V.starProjection (ξ i)) ⊗ₜ[ℂ] η i
    have hv : ∑ i, ξ i ⊗ₜ[ℂ] η i = v₁ + v₂ := by
      simp only [v₁, v₂, ← Finset.sum_add_distrib, ← TensorProduct.add_tmul, add_sub_cancel]
    have horth : ⟪v₁, v₂⟫_ℂ = 0 := by
      simp only [v₁, v₂, sum_inner, inner_sum, TensorProduct.inner_tmul]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [V.sub_starProjection_mem_orthogonal _ _ (V.starProjection_apply_mem _), zero_mul]
    have horth' : ⟪P.tensorHom x v₁, P.tensorHom x v₂⟫_ℂ = 0 := by
      obtain ⟨l, p, q, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
      simp only [v₁, v₂, map_sum, sum_apply, CStarRepPair.tensorHom_tmul_apply, sum_inner,
        inner_sum, TensorProduct.inner_tmul]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      rw [hVo _ _ (V.sub_starProjection_mem_orthogonal _) _
        (hV _ _ (V.starProjection_apply_mem _)), zero_mul]
    have h₁ : ‖P.tensorHom x v₁‖ ≤ M * ‖v₁‖ := by
      let S : Set (Fin (n + 1) → P.H) := {w | ‖P.tensorHom x (∑ i, w i ⊗ₜ η i)‖ ≤
        M * ‖∑ i, w i ⊗ₜ[ℂ] η i‖}
      have hc : Continuous fun w : Fin (n + 1) → P.H => ∑ i, w i ⊗ₜ[ℂ] η i :=
        continuous_finsetSum _ fun i _ =>
          ((LinearMap.mkContinuous
            ((TensorProduct.mk ℂ P.H P.K).flip (η i)) ‖η i‖ fun h => by
              rw [LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.norm_tmul,
                mul_comm]).continuous).comp (continuous_apply i)
      have hS : IsClosed S :=
        isClosed_le ((P.tensorHom x).continuous.comp hc).norm (continuous_const.mul hc.norm)
      have hsub : Set.univ.pi (fun _ : Fin (n + 1) => (R : Set P.H)) ⊆ S := by
        intro w hw
        choose b hb using fun i => hw i (Set.mem_univ i)
        have hw' : w = fun i => P.left (b i) (ξ 0) := funext fun i => (hb i).symm
        rw [hw']
        exact norm_tensorHom_cyclic_le ι hι P x (ξ 0) b η
      exact hS.closure_subset_iff.2 hsub (by
        rw [closure_pi_set]
        exact fun i _ => V.starProjection_apply_mem (ξ i))
    have h₂ : ‖P.tensorHom x v₂‖ ≤ M * ‖v₂‖ := by
      have e : v₂ = ∑ i : Fin n,
          (ξ i.succ - V.starProjection (ξ i.succ)) ⊗ₜ[ℂ] η i.succ := by
        simp only [v₂, Fin.sum_univ_succ, V.starProjection_eq_self_iff.2 h₀, sub_self,
          TensorProduct.zero_tmul, zero_add]
      rw [e]
      exact ih _ _
    have hM0 : 0 ≤ M := norm_nonneg _
    rw [hv, map_add]
    refine (mul_self_le_mul_self_iff (norm_nonneg _) (by positivity)).2 ?_
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth', mul_mul_mul_comm,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, mul_add]
    exact add_le_add ((mul_self_le_mul_self (norm_nonneg _) h₁).trans_eq (by ring))
      ((mul_self_le_mul_self (norm_nonneg _) h₂).trans_eq (by ring))

/-- An isometric `*`-homomorphism gives `‖x‖ ≤ ‖(ι ⊗ id) x‖` in the minimal tensor products. -/
theorem norm_ofAlgTensor_le_map (x : A ⊗[ℂ] C) :
    ‖ofAlgTensor A C x‖ ≤
      ‖ofAlgTensor B C (Algebra.TensorProduct.map ι.toAlgHom (AlgHom.id ℂ C) x)‖ := by
  refine (norm_ofAlgTensor x).trans_le (ciSup_le fun P => ?_)
  refine (P.tensorHom x).opNorm_le_bound (norm_nonneg _) fun v => ?_
  obtain ⟨n, ξ, η, rfl⟩ := TensorProduct.exists_sum_tmul_eq v
  exact norm_tensorHom_sum_le ι hι P x n ξ η

end CStarMinTensor
