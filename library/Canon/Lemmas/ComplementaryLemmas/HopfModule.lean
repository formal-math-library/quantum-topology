/-
The fundamental theorem for Hopf modules with a left action and a right coaction, and the action
of the linear forms on such a module.
-/
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.HopfModule
import Canon.RingTheory.HopfAlgebra.Integral

/-!
# Hopf modules with a left action and a right coaction

Let `H` be a Hopf algebra over a field `k` and `V` a Hopf module over `H` (`HopfModule`), with
coaction `v ↦ ∑ v₀ ⊗ v₁`.

* When `H` is finite-dimensional, `V` is free over its coinvariants, the `v` with
  `∑ v₀ ⊗ v₁ = v ⊗ 1`: the map `h ⊗ v ↦ h • v` from `H ⊗ (coinvariants)` to `V` is bijective
  (`ComplementaryLemmas.bijective_hopfModule_coinvariants`).
* The linear forms on `H` act on `V` by `f • v = ∑ f (S v₁) • v₀`
  (`ComplementaryLemmas.hopfModuleDualAct`). This turns the convolution product, in the opposite order,
  into composition, and it is compatible with the action of `H` on `V` and on the linear forms by
  right translations (`ComplementaryLemmas.act_hopfModuleDualAct`).
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas

variable {k H V : Type*} [Field k] [Ring H] [AddCommGroup V] [Module k V] [HopfAlgebra k H]

/-- **Fundamental theorem of Hopf modules**, for a left action and a right coaction of a
finite-dimensional Hopf algebra: the map `h ⊗ v ↦ h • v` from `H ⊗ (coinvariants)` to a Hopf
module is bijective. -/
theorem bijective_hopfModule_coinvariants [FiniteDimensional k H] (M : HopfModule k H V) :
    Function.Bijective (TensorProduct.lift M.act.toLinearMap ∘ₗ
      (LinearMap.eqLocus M.coact ((TensorProduct.mk k V H).flip 1)).subtype.lTensor H) := by
  let a : Hopf.Cop k H →ₐ[k] Module.End k V := M.act
  let ρ : V →ₗ[k] Hopf.Cop k H ⊗[k] V := (TensorProduct.comm k V H).toLinearMap ∘ₗ M.coact
  have hcoassoc : ∀ m, TensorProduct.assoc k (Hopf.Cop k H) (Hopf.Cop k H) V
      (comul.rTensor V (ρ m)) = ρ.lTensor (Hopf.Cop k H) (ρ m) := by
    let Φ : V ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] (H ⊗[k] V) :=
      (TensorProduct.assoc k H H V).toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.rTensor V ∘ₗ
          (TensorProduct.comm k V (H ⊗[k] H)).toLinearMap
    have h1 (u : V ⊗[k] H) : Φ ((comul (R := k) (A := H)).lTensor V u) =
        TensorProduct.assoc k H H V (((TensorProduct.comm k H H).toLinearMap ∘ₗ
          comul (R := k) (A := H)).rTensor V (TensorProduct.comm k V H u)) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v c => simp [Φ]
      | add u w hu hw => simp only [map_add, hu, hw]
    have h2 (u : V ⊗[k] H) : Φ (TensorProduct.assoc k V H H (M.coact.rTensor H u)) =
        ((TensorProduct.comm k V H).toLinearMap ∘ₗ M.coact).lTensor H
          (TensorProduct.comm k V H u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v c =>
        have h3 (w : V ⊗[k] H) : Φ (TensorProduct.assoc k V H H (w ⊗ₜ c)) =
            c ⊗ₜ TensorProduct.comm k V H w := by
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul v d => simp [Φ]
          | add u w hu hw =>
            simp only [TensorProduct.add_tmul, map_add, hu, hw, TensorProduct.tmul_add]
        simp [h3]
      | add u w hu hw => simp only [map_add, hu, hw]
    exact fun m => (h1 (M.coact m)).symm.trans
      ((congrArg Φ (LinearMap.congr_fun M.coassoc m)).symm.trans (h2 (M.coact m)))
  have hcounit : ∀ m, TensorProduct.lid k V (counit.rTensor V (ρ m)) = m := by
    have h1 (u : V ⊗[k] H) : TensorProduct.lid k V ((counit (R := k) (A := H)).rTensor V
        (TensorProduct.comm k V H u)) =
          TensorProduct.rid k V ((counit (R := k) (A := H)).lTensor V u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v c => simp
      | add u w hu hw => simp only [map_add, hu, hw]
    exact fun m => (h1 (M.coact m)).trans (LinearMap.congr_fun M.coact_counit m)
  have hcompat : ∀ h m, ρ (a h m) = Hopf.tensorAct a h (ρ m) := by
    intro (h : H) m
    let T : H ⊗[k] V →ₗ[k] H ⊗[k] V := Hopf.tensorAct a h
    have hT (c : H) (v : V) : T (c ⊗ₜ[k] v) =
        ∑ i ∈ (ℛ k h).index, ((ℛ k h).right i * c) ⊗ₜ[k] M.act ((ℛ k h).left i) v := by
      have hh : TensorProduct.comm k H H (comul h) =
          ∑ i ∈ (ℛ k h).index, (ℛ k h).right i ⊗ₜ[k] (ℛ k h).left i := by
        rw [← (ℛ k h).eq]
        simp
      exact Hopf.tensorAct_tmul (H := Hopf.Cop k H) a _ _ _ hh c v
    have h1 (u : V ⊗[k] H) : TensorProduct.comm k V H
        (TensorProduct.map₂ M.act.toLinearMap (LinearMap.mul k H) (comul h) u) =
          T (TensorProduct.comm k V H u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v c =>
        rw [TensorProduct.comm_tmul, hT, ← (ℛ k h).eq]
        simp [LinearMap.sum_apply]
      | add u w hu hw => simp only [map_add, hu, hw]
    exact (congrArg _ (M.coact_act h m)).trans (h1 (M.coact m))
  have hW : Hopf.coinvariants ρ =
      LinearMap.eqLocus M.coact ((TensorProduct.mk k V H).flip 1) := by
    ext m
    exact (TensorProduct.comm k V H).injective.eq_iff (b := m ⊗ₜ[k] (1 : H))
  rw [← hW]
  exact Hopf.coinvLift_bijective a ρ hcoassoc hcounit hcompat

/-- The action of a linear form `f` on a Hopf module with coaction `v ↦ ∑ v₀ ⊗ v₁`: the map
`v ↦ ∑ f (S v₁) • v₀`. -/
def hopfModuleDualAct (M : HopfModule k H V) (f : H →ₗ[k] k) : Module.End k V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ (f ∘ₗ antipode k).lTensor V ∘ₗ M.coact

/-- The counit acts as the identity. -/
theorem hopfModuleDualAct_counit (M : HopfModule k H V) : hopfModuleDualAct M counit = 1 := by
  rw [hopfModuleDualAct, counit_comp_antipode]
  exact M.coact_counit

/-- The composite of the actions of two linear forms is the action of their convolution product
in the opposite order. -/
theorem hopfModuleDualAct_mul (M : HopfModule k H V) (f g : H →ₗ[k] k) :
    hopfModuleDualAct M f * hopfModuleDualAct M g =
      hopfModuleDualAct M (toConv g * toConv f).ofConv := by
  let Θ : V ⊗[k] (H ⊗[k] H) →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ
    (LinearMap.mul' k k ∘ₗ TensorProduct.map (f ∘ₗ antipode k) (g ∘ₗ antipode k)).lTensor V
  have h1 (u : V ⊗[k] H) : Θ (TensorProduct.assoc k V H H (M.coact.rTensor H u)) =
      hopfModuleDualAct M f (TensorProduct.rid k V ((g ∘ₗ antipode k).lTensor V u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v c =>
      have h (w : V ⊗[k] H) : Θ (TensorProduct.assoc k V H H (w ⊗ₜ c)) =
          g (antipode k c) • TensorProduct.rid k V ((f ∘ₗ antipode k).lTensor V w) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul v d => simp [Θ, smul_smul, mul_comm]
        | add u w hu hw => simp only [TensorProduct.add_tmul, map_add, hu, hw, smul_add]
      simpa [hopfModuleDualAct] using h (M.coact v)
    | add u w hu hw => simp only [map_add, hu, hw]
  have h2 (u : V ⊗[k] H) : Θ (comul.lTensor V u) = TensorProduct.rid k V
      (((toConv g * toConv f).ofConv ∘ₗ antipode k).lTensor V u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v c =>
      have h := LinearMap.convMul_apply (toConv g) (toConv f) (antipode k c)
      rw [Hopf.comul_antipode, ← (ℛ k c).eq] at h
      rw [LinearMap.lTensor_tmul, ← (ℛ k c).eq]
      simp [Θ, h, TensorProduct.tmul_sum, mul_comm]
    | add u w hu hw => simp only [map_add, hu, hw]
  exact LinearMap.ext fun m => (h1 (M.coact m)).symm.trans
    ((congrArg Θ (LinearMap.congr_fun M.coassoc m)).trans (h2 (M.coact m)))

/-- The action of the linear forms is compatible with the action of `H` on the Hopf module and on
the linear forms by right translations: `h • (f • v) = ∑ (h₂ • f) • (h₁ • v)` for
`Δ h = ∑ h₁ ⊗ h₂`. -/
theorem act_hopfModuleDualAct (M : HopfModule k H V) (f : H →ₗ[k] k) (h : H) (v : V) :
    M.act h (hopfModuleDualAct M f v) = ∑ i ∈ (ℛ k h).index, hopfModuleDualAct M
      (Bialgebra.rightTranslation k H ((ℛ k h).right i) (toConv f)).ofConv
        (M.act ((ℛ k h).left i) v) := by
  have key (u : V ⊗[k] H) : M.act h (TensorProduct.rid k V ((f ∘ₗ antipode k).lTensor V u)) =
      ∑ i ∈ (ℛ k h).index, TensorProduct.rid k V
        (((f ∘ₗ LinearMap.mulRight k ((ℛ k h).right i)) ∘ₗ antipode k).lTensor V
          (TensorProduct.map₂ M.act.toLinearMap (LinearMap.mul k H)
            (comul ((ℛ k h).left i)) u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v c =>
      let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ
        TensorProduct.map (M.act.toLinearMap.flip v) (f ∘ₗ LinearMap.mulLeft k (antipode k c) ∘ₗ
          LinearMap.mul' k H ∘ₗ (antipode k).rTensor H)
      have hΨ (x y z : H) : Ψ (x ⊗ₜ (y ⊗ₜ z)) =
          f (antipode k c * (antipode k y * z)) • M.act x v := by simp [Ψ]
      have h1 := congrArg Ψ (sum_tmul_tmul_eq (ℛ k h) (fun i => ℛ k ((ℛ k h).left i))
        (fun i => ℛ k ((ℛ k h).right i)))
      simp only [map_sum, hΨ] at h1
      have h2 (i) : TensorProduct.rid k V
          (((f ∘ₗ LinearMap.mulRight k ((ℛ k h).right i)) ∘ₗ antipode k).lTensor V
            (TensorProduct.map₂ M.act.toLinearMap (LinearMap.mul k H)
              (comul ((ℛ k h).left i)) (v ⊗ₜ[k] c))) =
          ∑ j ∈ (ℛ k ((ℛ k h).left i)).index,
            f (antipode k c * (antipode k ((ℛ k ((ℛ k h).left i)).right j) * (ℛ k h).right i)) •
              M.act ((ℛ k ((ℛ k h).left i)).left j) v := by
        rw [← (ℛ k ((ℛ k h).left i)).eq]
        simp [LinearMap.sum_apply, antipode_mul_antidistrib, mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => h2 i, h1]
      simp_rw [← Finset.sum_smul, ← map_sum, ← Finset.mul_sum, sum_antipode_mul_eq_smul]
      have h3 := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k h))
      simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h3
      conv_lhs => rw [← h3]
      simp [LinearMap.sum_apply, Finset.smul_sum, smul_smul, mul_comm]
    | add u w hu hw => simp only [map_add, hu, hw, Finset.sum_add_distrib]
  simpa [hopfModuleDualAct, M.coact_act] using key (M.coact v)

end ComplementaryLemmas
