import Canon.Algebra.Lie.Bialgebra.QuasiPoisson.Sanity


noncomputable section
open TensorProduct HopfAlgebra LaurentPolynomial

namespace ReductionRecoversSource

variable {R : Type*} [CommRing R] {H : Type*} [CommRing H] [HopfAlgebra R H]
  {A : Type*} [CommRing A] [Algebra R A]

theorem map_ker_le_ker_coaction (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R)
    (hμ : ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor H ∘ₗ conjCoaction)
    (hξ : (TensorProduct.rid R H).toLinearMap ∘ₗ ξ.toLinearMap.lTensor H ∘ₗ conjCoaction =
      Algebra.linearMap R H ∘ₗ ξ.toLinearMap) :
    Ideal.map μ (RingHom.ker ξ) ≤ RingHom.ker ((Algebra.TensorProduct.map (AlgHom.id R H)
      (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker ξ)))).comp ρ) := by
  set I := Ideal.map μ (RingHom.ker ξ)
  have hq : ∀ h : H, Ideal.Quotient.mkₐ R I (μ h) = algebraMap R (A ⧸ I) (ξ h) := by
    intro h
    have hk : h - algebraMap R H (ξ h) ∈ RingHom.ker ξ := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
    have h0 : Ideal.Quotient.mkₐ R I (μ (h - algebraMap R H (ξ h))) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hk
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h0
    exact h0
  have hy : ∀ y : H ⊗[R] H,
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I)
          (μ.toLinearMap.lTensor H y) =
        TensorProduct.rid R H (ξ.toLinearMap.lTensor H y) ⊗ₜ 1 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hq,
        TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, TensorProduct.add_tmul]
  rw [Ideal.map_le_iff_le_comap]
  intro k hk
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply]
  have e1 : ρ (μ k) = μ.toLinearMap.lTensor H (conjCoaction k) := LinearMap.congr_fun hμ k
  have e2 : TensorProduct.rid R H (ξ.toLinearMap.lTensor H (conjCoaction k)) =
      algebraMap R H (ξ k) := LinearMap.congr_fun hξ k
  rw [e1, hy, e2, RingHom.mem_ker.mp hk, map_zero, TensorProduct.zero_tmul]

theorem hamiltonianReductionRing_eq_equalizer (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A)
    (ξ : H →ₐ[R] R)
    (hμ : ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor H ∘ₗ conjCoaction)
    (hξ : (TensorProduct.rid R H).toLinearMap ∘ₗ ξ.toLinearMap.lTensor H ∘ₗ conjCoaction =
      Algebra.linearMap R H ∘ₗ ξ.toLinearMap) :
    hamiltonianReductionRing ρ μ ξ =
      AlgHom.equalizer
        (Ideal.Quotient.liftₐ (Ideal.map μ (RingHom.ker ξ))
          ((Algebra.TensorProduct.map (AlgHom.id R H)
            (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker ξ)))).comp ρ)
          fun _ ha => RingHom.mem_ker.mp (map_ker_le_ker_coaction ρ μ ξ hμ hξ ha))
        Algebra.TensorProduct.includeRight := by
  ext x
  rw [AlgHom.mem_equalizer]
  simp only [hamiltonianReductionRing, Subalgebra.mem_map, AlgHom.mem_equalizer]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · intro hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ x
    exact ⟨f, hx, rfl⟩

theorem hamiltonianReductionRing_eq_equalizer_of_hamiltonian
    {G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ} {P : PoissonGroup R G}
    {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G} (X : HamiltonianGPoissonVariety A P r)
    (ξ : FunctionAlgebra R G →ₐ[R] R)
    (hξ : (TensorProduct.rid R (FunctionAlgebra R G)).toLinearMap ∘ₗ
        ξ.toLinearMap.lTensor (FunctionAlgebra R G) ∘ₗ conjCoaction =
      Algebra.linearMap R (FunctionAlgebra R G) ∘ₗ ξ.toLinearMap) :
    hamiltonianReductionRing X.coaction X.moment ξ =
      AlgHom.equalizer
        (Ideal.Quotient.liftₐ (Ideal.map X.moment (RingHom.ker ξ))
          ((Algebra.TensorProduct.map (AlgHom.id R (FunctionAlgebra R G))
            (Ideal.Quotient.mkₐ R (Ideal.map X.moment (RingHom.ker ξ)))).comp X.coaction)
          fun _ ha => RingHom.mem_ker.mp
            (map_ker_le_ker_coaction X.coaction X.moment ξ X.isMomentMap.1 hξ ha))
        Algebra.TensorProduct.includeRight :=
  hamiltonianReductionRing_eq_equalizer X.coaction X.moment ξ X.isMomentMap.1 hξ

theorem counit_isCentral :
    (TensorProduct.rid R H).toLinearMap ∘ₗ
        (Bialgebra.counitAlgHom R H).toLinearMap.lTensor H ∘ₗ conjCoaction =
      Algebra.linearMap R H ∘ₗ (Bialgebra.counitAlgHom R H).toLinearMap := by
  have key : ∀ x : H ⊗[R] H, TensorProduct.rid R H
      ((Bialgebra.counitAlgHom R H).toLinearMap.lTensor H
        (TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id
          ((TensorProduct.rightComm R H H H) ((Coalgebra.comul (R := R) (A := H)).rTensor H x)))) =
      LinearMap.mul' R H ((antipode R).lTensor H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      have inner : ∀ y : H ⊗[R] H, TensorProduct.rid R H
          ((Bialgebra.counitAlgHom R H).toLinearMap.lTensor H
            (TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id
              ((TensorProduct.rightComm R H H H) (y ⊗ₜ b)))) =
          TensorProduct.rid R H (Coalgebra.counit.lTensor H y) * antipode R b := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
        | tmul p q => simp
      rw [LinearMap.rTensor_tmul, inner, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
        one_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
  refine LinearMap.ext fun h => ?_
  rw [conjCoaction]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at key ⊢
  rw [key, mul_antipode_lTensor_comul_apply]
  rfl

theorem hamiltonianReductionRing_counit_eq_equalizer (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A)
    (hμ : ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor H ∘ₗ conjCoaction) :
    hamiltonianReductionRing ρ μ (Bialgebra.counitAlgHom R H) =
      AlgHom.equalizer
        (Ideal.Quotient.liftₐ (Ideal.map μ (RingHom.ker (Bialgebra.counitAlgHom R H)))
          ((Algebra.TensorProduct.map (AlgHom.id R H)
            (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker (Bialgebra.counitAlgHom R H))))).comp ρ)
          fun _ ha => RingHom.mem_ker.mp
            (map_ker_le_ker_coaction ρ μ _ hμ counit_isCentral ha))
        Algebra.TensorProduct.includeRight :=
  hamiltonianReductionRing_eq_equalizer ρ μ _ hμ counit_isCentral

end ReductionRecoversSource

end
