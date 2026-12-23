/-
The twist of the weight modules of the unrolled quantum group of `sl(2)` is the only one.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.QuantumGroup.UnrolledTwist

/-!
# Uniqueness of the twist of the weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

The braiding of the category of weight modules and the duality leave no choice for the twist: an
automorphism of the identity functor that satisfies the balancing axiom and commutes with duals is
the twist of the category.

Two such automorphisms differ by an automorphism `ζ` that is multiplicative on tensor products and
commutes with duals. On `V_α` it is a scalar `f α`. The product of the highest weight vectors of
`V_α` and `V_β` gives `f α * f β = f (α + β + r - 1)`, and the duality between `V_α` and `V_(-α)`
gives `f (-α) = f α`; so `f = 1`. Every weight module becomes a direct sum of modules `V_γ` after
tensoring with a suitable `V_α`, hence `ζ = 1`.

## Main results

* `Checks.UnrolledSl2.eq_refl_of_tensor_of_dual`: an automorphism of the identity functor that is
  multiplicative and commutes with duals is the identity.
* `Checks.UnrolledSl2.isRibbon_iff_eq_twist`: the ribbon structures are the twist alone.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

namespace Checks.UnrolledSl2

section General

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The quotient of two twists of a braided category is multiplicative on tensor products. -/
theorem app_tensor_of_isTwist {θ θ' : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    (hθ' : TensorCat.IsTwist θ') (X Y : C) :
    (θ.symm ≪≫ θ').hom.app (X ⊗ Y) =
      ((θ.symm ≪≫ θ').hom.app X ⊗ₘ (θ.symm ≪≫ θ').hom.app Y : X ⊗ Y ⟶ X ⊗ Y) := by
  have h1 : ∀ Z : C, θ.hom.app Z ≫ (θ.symm ≪≫ θ').hom.app Z = θ'.hom.app Z := fun Z => by
    rw [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.hom_inv_id_app_assoc]
  have h2 : θ.hom.app (X ⊗ Y) ≫ (θ.symm ≪≫ θ').hom.app (X ⊗ Y) =
      θ.hom.app (X ⊗ Y) ≫
        ((θ.symm ≪≫ θ').hom.app X ⊗ₘ (θ.symm ≪≫ θ').hom.app Y : X ⊗ Y ⟶ X ⊗ Y) := by
    have h3 : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫
        ((θ.symm ≪≫ θ').hom.app X ⊗ₘ (θ.symm ≪≫ θ').hom.app Y) =
          (θ'.hom.app X ⊗ₘ θ'.hom.app Y) :=
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (by rw [h1 X, h1 Y])
    rw [h1, hθ' X Y, hθ X Y, Category.assoc, Category.assoc, ← h3]
  exact (cancel_epi _).mp h2

/-- The quotient of two ribbon structures commutes with duals. -/
theorem rightAdjointMate_app_of_isRibbon [RightRigidCategory C] {θ θ' : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon θ') (X : C) :
    let f : X ⟶ X := (θ.symm ≪≫ θ').hom.app X
    (fᘁ) = (θ.symm ≪≫ θ').hom.app Xᘁ := by
  intro f
  let g : X ⟶ X := θ.hom.app X
  let g' : X ⟶ X := θ'.hom.app X
  have h1 : g ≫ f = g' := θ.hom_inv_id_app_assoc X _
  have h2 : (fᘁ) ≫ θ.hom.app Xᘁ = θ'.hom.app Xᘁ := by
    rw [← hθ.2 X, ← hθ'.2 X]
    exact (comp_rightAdjointMate ..).symm.trans (congrArg _ h1)
  have h3 : θ.hom.app Xᘁ ≫ (fᘁ) = θ'.hom.app Xᘁ := (θ.hom.naturality (fᘁ)).symm.trans h2
  exact (cancel_epi (θ.hom.app Xᘁ)).mp (h3.trans (θ.hom_inv_id_app_assoc Xᘁ _).symm)

end General

variable {r : ℕ} [NeZero r]

/-- The highest weight vector of the module `V_α`. -/
noncomputable abbrev top (r : ℕ) [NeZero r] (α : ℂ) : (typicalModule r α).obj.V :=
  (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ)

/-- The highest weight vector of `V_α` is not zero. -/
theorem top_ne_zero (α : ℂ) : top r α ≠ 0 :=
  Pi.single_ne_zero_iff.mpr one_ne_zero

/-- Let a natural endomorphism of the identity functor be the scalar `a` on `V_α`. If it multiplies
by `c` a non-zero vector of weight `α + r - 1` killed by `E` in some weight module, then
`c = a`. -/
theorem eq_of_hom (ζ : 𝟭 (WeightModuleB r) ⟶ 𝟭 (WeightModuleB r)) {α a c : ℂ}
    (ha : ζ.app (typicalModule r α) = a • 𝟙 (typicalModule r α)) {N : WeightModuleB r}
    {x : N.obj.V} (hx : x ≠ 0) (hE : N.obj.ρ E x = 0) (hH : N.obj.ρ H x = (α + r - 1) • x)
    (hc : (ζ.app N).hom.1 x = c • x) : c = a := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_typicalModule (NeZero.pos r) α N hE hH
  have h1 := congrArg (fun f : typicalModule r α ⟶ N => f.hom.1 (top r α)) (ζ.naturality φ)
  have h2 : (ζ.app N).hom.1 (φ.hom.1 (top r α)) =
      φ.hom.1 ((ζ.app (typicalModule r α)).hom.1 (top r α)) := h1
  rw [hφ, hc, ha] at h2
  have h3 : φ.hom.1 ((a • 𝟙 (typicalModule r α) : typicalModule r α ⟶ _).hom.1 (top r α)) =
      a • φ.hom.1 (top r α) := by
    rw [← map_smul]
    rfl
  rw [h3, hφ] at h2
  exact smul_left_injective ℂ hx h2

/-- An automorphism of the identity functor of the category of weight modules that is
multiplicative on tensor products and commutes with duals is the identity. -/
theorem eq_refl_of_tensor_of_dual (ζ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (htensor : ∀ X Y : WeightModuleB r,
      ζ.hom.app (X ⊗ Y) = (ζ.hom.app X ⊗ₘ ζ.hom.app Y : X ⊗ Y ⟶ X ⊗ Y))
    (hdual : ∀ X : WeightModuleB r, let f := ζ.hom.app X; (fᘁ) = ζ.hom.app Xᘁ) :
    ζ = Iso.refl _ := by
  have hr : 0 < r := NeZero.pos r
  -- the scalars on the modules `V_α`
  choose f hf using fun α : ℂ => (WeightModuleB.isSimple_typicalModule (r := r) α).2 (ζ.hom.app _)
  replace hf : ∀ α, ζ.hom.app (typicalModule r α) = f α • 𝟙 (typicalModule r α) :=
    fun α => (hf α).symm
  have happ : ∀ α (w : (typicalModule r α).obj.V),
      (ζ.hom.app (typicalModule r α)).hom.1 w = f α • w := fun α w => by rw [hf]; rfl
  -- they are not zero
  have hne : ∀ α, f α ≠ 0 := by
    intro α h0
    have h1 := congrArg (fun g : typicalModule r α ⟶ typicalModule r α => g.hom.1 (top r α))
      (ζ.hom_inv_id_app (typicalModule r α))
    have h2 : (ζ.inv.app (typicalModule r α)).hom.1
        ((ζ.hom.app (typicalModule r α)).hom.1 (top r α)) = top r α := h1
    rw [happ, h0, zero_smul, map_zero] at h2
    exact top_ne_zero α h2.symm
  -- multiplicativity, from the products of highest weight vectors
  have hmul : ∀ α β, f α * f β = f (α + β + (r - 1)) := by
    intro α β
    have hx : (top r α ⊗ₜ[ℂ] top r β : (typicalModule r α).obj.V ⊗[ℂ] (typicalModule r β).obj.V) ≠
        0 := by
      have h := ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).ne_zero
        (⟨0, hr⟩, ⟨0, hr⟩)
      rwa [Module.Basis.tensorProduct_apply, Pi.basisFun_apply] at h
    refine eq_of_hom ζ.hom (hf _) (N := typicalModule r α ⊗ typicalModule r β) hx ?_ ?_ ?_
    · change Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ E _ = 0
      rw [tensorRep_E, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        highestWeightRep_E_single_zero _ hr, highestWeightRep_E_single_zero _ hr,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    · change Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ H _ = _
      rw [tensorRep_H, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        highestWeightRep_H_single, highestWeightRep_H_single, LinearMap.id_apply,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
      congr 1
      push_cast
      ring
    · rw [htensor]
      change (ζ.hom.app (typicalModule r α)).hom.1 (top r α) ⊗ₜ[ℂ]
        (ζ.hom.app (typicalModule r β)).hom.1 (top r β) = _
      rw [happ, happ, TensorProduct.smul_tmul_smul]
  -- symmetry, from the duality of `V_α` and `V_(-α)`
  have hneg : ∀ α, f (-α) = f α := by
    intro α
    have hlast : r - 1 < r := by omega
    refine eq_of_hom ζ.hom (hf α) (N := ((typicalModule r (-α))ᘁ : WeightModuleB r))
      (x := (LinearMap.proj ⟨r - 1, hlast⟩ : Module.Dual ℂ (Fin r → ℂ))) (fun h0 => ?_)
      (WeightModuleB.rightDual_typicalModule_E_proj_last (-α) _ (by simp only; omega)) ?_ ?_
    · have h1 := LinearMap.congr_fun h0 (Pi.single ⟨r - 1, hlast⟩ 1)
      rw [LinearMap.proj_apply, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · rw [WeightModuleB.rightDual_typicalModule_H_proj]
      congr 1
      rw [Nat.cast_sub hr]
      push_cast
      ring
    · rw [← hdual]
      refine LinearMap.ext fun w => ?_
      refine (WeightModuleB.rightAdjointMate_hom_val_apply _ _ w).trans ?_
      rw [happ, map_smul]
      rfl
  have hone : ∀ α, f α = 1 := by
    intro α
    have h1 := hmul α (-(α + (r - 1)) / 2)
    rw [show α + -(α + (r - 1)) / 2 + ((r : ℂ) - 1) = -(-(α + (r - 1)) / 2) by ring, hneg] at h1
    exact mul_right_cancel₀ (hne _) (h1.trans (one_mul _).symm)
  -- a weight module without integral weights is a sum of modules `V_γ`
  have hsum : ∀ M : WeightModuleB r,
      (∀ (μ : ℂ) (x : M.obj.V), x ≠ 0 → M.obj.ρ H x = μ • x → ∀ a : ℤ, μ ≠ a) →
        ζ.hom.app M = 𝟙 M := by
    intro M hM
    obtain ⟨n, γ, ι, π, -, -, h1, -⟩ := WeightModuleB.exists_typicalModule_decomposition M hM
    have h2 : ∀ i, ι i ≫ ζ.hom.app M = ι i := fun i => by
      have h3 := ζ.hom.naturality (ι i)
      rw [hf, hone, one_smul] at h3
      exact h3.trans (Category.id_comp _)
    calc ζ.hom.app M = (∑ i, π i ≫ ι i) ≫ ζ.hom.app M := by rw [h1]; exact (Category.id_comp _).symm
      _ = 𝟙 M := by
        rw [← h1, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, h2]
  refine Iso.ext (NatTrans.ext (funext fun V => ?_))
  -- tensor with a module `V_α` such that no weight of the product is an integer
  obtain ⟨κ, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  obtain ⟨α, hα⟩ : ∃ α : ℂ, ∀ (i : κ) (a : ℤ), wt i + α ≠ a := by
    by_contra! h
    refine not_countable_complex ((Set.countable_iUnion fun i : κ =>
      Set.countable_range fun a : ℤ => (a : ℂ) - wt i).mono fun α _ => ?_)
    obtain ⟨i, a, hia⟩ := h α
    exact Set.mem_iUnion.mpr ⟨i, a, sub_eq_iff_eq_add'.mpr hia.symm⟩
  have hM := hsum (V ⊗ typicalModule r α) fun μ x hx hμ a ha => by
    have hμ' : Module.End.HasEigenvalue ((V ⊗ typicalModule r α).obj.ρ H) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hμ, hx⟩
    have hT : (V ⊗ typicalModule r α).obj.ρ H =
        TensorProduct.map (V.obj.ρ H) LinearMap.id +
          TensorProduct.map LinearMap.id ((typicalModule r α).obj.ρ H) := tensorRep_H _ _
    rw [hT] at hμ'
    obtain ⟨p, hp⟩ := Module.End.exists_eq_of_hasEigenvalue_of_basis _
      (b.tensorProduct (Pi.basisFun ℂ (Fin r))) (fun p => wt p.1 + (α + r - 1 - 2 * (p.2 : ℕ)))
      (Module.End.map_add_map_tensorProduct_basis _ _ b _ wt
        (fun j : Fin r => α + r - 1 - 2 * (j : ℕ)) hb fun j => by
          rw [Pi.basisFun_apply]
          exact highestWeightRep_H_single _ j) hμ'
    refine hα p.1 (a - r + 1 + 2 * (p.2 : ℕ)) ?_
    push_cast
    linear_combination hp + ha
  have h1 : ∀ v : V.obj.V, (ζ.hom.app V).hom.1 v = v := fun v => by
    have h2 : (ζ.hom.app (V ⊗ typicalModule r α)).hom.1 (v ⊗ₜ[ℂ] top r α) = v ⊗ₜ[ℂ] top r α := by
      rw [hM]
      rfl
    rw [htensor] at h2
    have h3 : (ζ.hom.app V).hom.1 v ⊗ₜ[ℂ] (ζ.hom.app (typicalModule r α)).hom.1 (top r α) =
      v ⊗ₜ[ℂ] top r α := h2
    rw [happ, hone, one_smul] at h3
    have h4 := congrArg (fun t => TensorProduct.rid ℂ _
      (TensorProduct.map LinearMap.id (LinearMap.proj (R := ℂ) (⟨0, hr⟩ : Fin r)) t)) h3
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply,
      TensorProduct.rid_tmul, Pi.single_eq_same, one_smul] using h4
  exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext h1))

/-- **The twist is unique.** The ribbon structures on the braided category of weight modules,
that is the automorphisms of the identity functor that satisfy the balancing axiom and commute
with duals, are the twist of the category alone. -/
theorem isRibbon_iff_eq_twist (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r)) :
    TensorCat.IsRibbon θ ↔ θ = WeightModuleB.twist r := by
  have h0 : TensorCat.IsRibbon (WeightModuleB.twist r) :=
    WeightModuleB.isRibbon_of_ribbonSum _ fun V v =>
      (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v
  refine ⟨fun hθ => ?_, fun h => h ▸ h0⟩
  have h1 := eq_refl_of_tensor_of_dual _ (app_tensor_of_isTwist h0.1 hθ.1)
    (rightAdjointMate_app_of_isRibbon h0 hθ)
  rw [← (WeightModuleB.twist r).self_symm_id_assoc θ, h1, Iso.trans_refl]

end Checks.UnrolledSl2
