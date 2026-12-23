import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction

noncomputable section

namespace QuantumReductionSanity

open TensorProduct Coalgebra HopfAlgebra

section QMM

variable {k H A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]

variable (k H A) in
/-- The trivial action `h . a = ε(h) a`. -/
abbrev trivialAct : H →ₗ[k] A →ₗ[k] A := LinearMap.lsmul k A ∘ₗ counit

/-- For the trivial action the right side of the moment equation is `a μ(x)` (any coaction). -/
theorem lift_trivialAct {H' : Type*} [Ring H'] [Algebra k H'] (δ : LeftComodule k H H')
    (μ : H' →ₐ[k] A) (a : A) (x : H') :
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂ ((trivialAct k H A).flip a) μ.toLinearMap)
      (δ.coact x) = a * μ x := by
  have hx := LinearMap.congr_fun δ.counit_coact x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hx
  conv_rhs => rw [← hx]
  generalize δ.coact x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul h y => simp
  | add z w hz hw => simp only [map_add, mul_add, hz, hw]

/-- Characterisation: a quantum moment map into an algebra with the trivial action is
`H`-invariant (`μ(h . x) = ε(h) μ(x)`) and lands in the centre. -/
theorem trivialAct_invariant_and_central {H' : Type*} [Ring H'] [Algebra k H']
    {δ : LeftComodule k H H'} {ρ' : H →ₗ[k] H' →ₗ[k] H'}
    (μ : QuantumMomentMap δ ρ' (trivialAct k H A)) (h : H) (x : H') (a : A) :
    μ.toAlgHom (ρ' h x) = counit (R := k) h • μ.toAlgHom x ∧
      μ.toAlgHom x * a = a * μ.toAlgHom x :=
  ⟨by rw [μ.map_smul]; rfl, by rw [μ.mul_eq, lift_trivialAct]⟩

end QMM

section Lu

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- `ε(h₍₁₎ x S(h₍₂₎)) = ε(h) ε(x)`. -/
theorem counit_adjointAction (h x : H) :
    counit (R := k) (adjointAction (k := k) h x) = counit h * counit x := by
  have key : ∀ z : H ⊗[k] H, counit (R := k) (sandwich z x) =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ counit counit) z * counit x := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [sandwich]; ring
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, add_mul]
  have key2 : TensorProduct.lift ((LinearMap.mul k k).compl₁₂ counit counit) ∘ₗ
      (antipode k : H →ₗ[k] H).lTensor H =
      (counit : H →ₗ[k] k) ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ
        (counit : H →ₗ[k] k).rTensor H := by
    apply TensorProduct.ext'
    intro a b
    simp
  rw [adjointAction, LinearMap.comp_apply, LinearMap.comp_apply, key,
    ← LinearMap.comp_apply (TensorProduct.lift _), key2]
  simp

/-- Test (BZBJ, example (1) after Theorem 1.1, in Lu's case `H' = H`): the counit `ε : H → k`
is a quantum moment map for the trivial module algebra `k = 1_A`. -/
theorem counit_quantumMomentMap :
    ∃ μ : QuantumMomentMap (LeftComodule.self k H) (adjointAction (k := k))
      (trivialAct k H k), μ.toAlgHom = Bialgebra.counitAlgHom k H :=
  ⟨⟨Bialgebra.counitAlgHom k H, fun h x => by simp [counit_adjointAction],
    fun x a => by rw [lift_trivialAct, mul_comm]⟩, rfl⟩

/-- Test (Lu's case): the identity `H → H` is a quantum moment map for the adjoint action,
`x a = (x₍₁₎ ▷ a) x₍₂₎ = x₍₁₎ a S(x₍₂₎) x₍₃₎`. -/
theorem id_quantumMomentMap_adjoint :
    ∃ μ : QuantumMomentMap (LeftComodule.self k H) (adjointAction (k := k))
      (adjointAction (k := k)), ∀ x, μ.toAlgHom x = x := by
  refine ⟨⟨AlgHom.id k H, fun _ _ => rfl, fun x a => ?_⟩, fun _ => rfl⟩
  let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := LinearMap.mul' k H ∘ₗ
    TensorProduct.map (LinearMap.mulRight k a) (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H)
  let Ψ : H ⊗[k] k →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k a) (Algebra.linearMap k H)
  have hA : TensorProduct.lift ((LinearMap.mul k H).compl₁₂ ((adjointAction (k := k)).flip a)
      (AlgHom.id k H).toLinearMap) =
      Φ ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (comul : H →ₗ[k] H ⊗[k] H).rTensor H := by
    apply TensorProduct.ext'
    intro y z
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', AlgHom.toLinearMap_apply, AlgHom.coe_id, id_eq, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, adjointAction]
    generalize comul (R := k) y = d
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [Φ, sandwich, mul_assoc]
    | add d e hd he =>
      simp only [map_add, LinearMap.add_apply, add_mul, TensorProduct.add_tmul, hd, he]
  have hC : Φ ∘ₗ (comul : H →ₗ[k] H ⊗[k] H).lTensor H = Ψ ∘ₗ (counit : H →ₗ[k] k).lTensor H := by
    apply TensorProduct.ext'
    intro u w
    simp [Φ, Ψ]
  rw [AlgHom.id_apply, show (LeftComodule.self k H).coact = comul from rfl, hA]
  show x * a = Φ ((TensorProduct.assoc k H H H) ((comul : H →ₗ[k] H ⊗[k] H).rTensor H (comul x)))
  rw [coassoc_apply]
  show x * a = (Φ ∘ₗ (comul : H →ₗ[k] H ⊗[k] H).lTensor H) (comul x)
  rw [hC]
  simp [Ψ]

end Lu

end QuantumReductionSanity
