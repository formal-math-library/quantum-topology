/-
Tensor products over a quantum affine algebra through the coproduct of its Chevalley generators.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Tensor
import Canon.Lemmas.QuantumGroup.TensorAction

/-!
# Tensor products by the coproduct

The quantum group `U_q(ĝ)` of the affine datum is a Hopf algebra, and it acts on a module of type 1
over the quantum affine algebra through Beck's map `Ψ` from its Chevalley generators to Drinfeld's
new realisation. The library says what a tensor product of modules is by formulas for the
generators. That is the same as an isomorphism with the tensor product of representations of the
Hopf algebra.

## Main definitions

* `Checks.QuantumAffine.affineRep`: a module as a representation of `U_q(ĝ)`.

## Main results

* `Checks.QuantumAffine.isTensorProduct_iff`: `T` is a tensor product of `V` and `W` exactly when it
  is isomorphic to `V ⊗ W` as a representation of the Hopf algebra `U_q(ĝ)`.
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct

namespace Checks.QuantumAffine

section Tensor

variable {J : Type*} {D : CartanDatum J} {q : ℂˣ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Uq ℂ q (RootDatum.rootLattice D) →ₐ[ℂ] Module.End ℂ V)
  (σ : Uq ℂ q (RootDatum.rootLattice D) →ₐ[ℂ] Module.End ℂ W) (v : V) (w : W)

/-- `E_o` acts on a tensor product by `E_o ⊗ K_o + 1 ⊗ E_o`. -/
theorem tensorRep_E (o : J) : Hopf.tensorRep ρ σ (Uq.E ℂ q _ o) (v ⊗ₜ w) =
    ρ (Uq.E ℂ q _ o) v ⊗ₜ σ (Uq.K ℂ q _ (Finsupp.single o 1)) w + v ⊗ₜ σ (Uq.E ℂ q _ o) w := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_E, map_add,
    Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, map_one]
  rfl

/-- `F_o` acts on a tensor product by `F_o ⊗ 1 + K_o⁻¹ ⊗ F_o`. -/
theorem tensorRep_F (o : J) : Hopf.tensorRep ρ σ (Uq.F ℂ q _ o) (v ⊗ₜ w) =
    ρ (Uq.F ℂ q _ o) v ⊗ₜ w + ρ (Uq.K ℂ q _ (-Finsupp.single o 1)) v ⊗ₜ σ (Uq.F ℂ q _ o) w := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_F, map_add,
    Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, map_one]
  rfl

/-- `K_μ` acts on a tensor product by `K_μ ⊗ K_μ`. -/
theorem tensorRep_K (μ : J →₀ ℤ) : Hopf.tensorRep ρ σ (Uq.K ℂ q _ μ) (v ⊗ₜ w) =
    ρ (Uq.K ℂ q _ μ) v ⊗ₜ σ (Uq.K ℂ q _ μ) w := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_K, Hopf.extTensorRep_tmul]
  rfl

end Tensor

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable}

/-- A module of type 1 as a representation of the quantum group of the affine datum, through a
homomorphism to the quantum loop algebra. -/
noncomputable def affineRep
    (Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q)
    (V : TypeOneModule C q) :
    Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] Module.End ℂ V :=
  V.loopEnd.comp Ψ

variable {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hΨ

/-- The monomials in the affine `K_o` act as monomials in the `k_i`. -/
theorem affineRep_K (V : TypeOneModule C q) (μ : Option I →₀ ℤ) (v : V) :
    affineRep Ψ V (Uq.K ℂ q _ μ) v =
      (kWeight C q (C.finiteWeight μ) : QuantumAffine C q) • v := by
  rw [affineRep, AlgHom.comp_apply, hΨ.map_K, FurtherNotions.loopEnd_toLoop]

/-- The generators of `I` act as in Drinfeld's new realisation. -/
theorem affineRep_some (V : TypeOneModule C q) (i : I) (v : V) :
    affineRep Ψ V (Uq.E ℂ q _ (some i)) v = x C q 1 i 0 • v ∧
      affineRep Ψ V (Uq.F ℂ q _ (some i)) v = x C q (-1) i 0 • v ∧
      affineRep Ψ V (Uq.K ℂ q _ (Finsupp.single (some i) 1)) v = k C q 1 i • v ∧
      affineRep Ψ V (Uq.K ℂ q _ (-Finsupp.single (some i) 1)) v = k C q (-1) i • v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [affineRep, AlgHom.comp_apply, hΨ.map_E, FurtherNotions.loopEnd_toLoop]
  · rw [affineRep, AlgHom.comp_apply, hΨ.map_F, FurtherNotions.loopEnd_toLoop]
  · rw [affineRep_K hΨ, CartanDatum.finiteWeight_single_some, kWeight_single, zpow_one]
    rfl
  · rw [affineRep_K hΨ, map_neg, CartanDatum.finiteWeight_single_some, ← Pi.single_neg,
      kWeight_single, zpow_neg_one]
    rfl

/-- The generators of the node zero act by Beck's elements. -/
theorem affineRep_none (V : TypeOneModule C q) (v : V) :
    affineRep Ψ V (Uq.E ℂ q _ none) v = eZero C q l j • v ∧
      affineRep Ψ V (Uq.K ℂ q _ (Finsupp.single none 1)) v = kTheta C q l j (-1) • v ∧
      affineRep Ψ V (Uq.K ℂ q _ (-Finsupp.single none 1)) v = kTheta C q l j 1 • v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [affineRep, AlgHom.comp_apply, hΨ.map_E_none, FurtherNotions.loopEnd_toLoop]
  · rw [affineRep_K hΨ, CartanDatum.finiteWeight_single_none, kTheta_neg_one, hΨ.path.2]
  · rw [affineRep_K hΨ, map_neg, CartanDatum.finiteWeight_single_none, neg_neg, kTheta_one,
      hΨ.path.2]

/-- **Tensor products**: `T` is a tensor product of `V` and `W` exactly when it is isomorphic to
their tensor product as representations of the Hopf algebra `U_q(ĝ)`. -/
theorem isTensorProduct_iff (hq : ¬ IsOfFinOrder q) (V W T : TypeOneModule C q) :
    QuantumAffine.IsTensorProduct C q V W T ↔ ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T,
      Hopf.IsRepHom (Hopf.tensorRep (affineRep Ψ V) (affineRep Ψ W)) (affineRep Ψ T)
        φ.toLinearMap := by
  obtain ⟨c, hc0, hc⟩ := hΨ.map_F_none
  have hF (V : TypeOneModule C q) (v : V) :
      affineRep Ψ V (Uq.F ℂ q _ none) v = c • fZero C q l j • v := by
    rw [affineRep, AlgHom.comp_apply, hc, map_smul, LinearMap.smul_apply,
      FurtherNotions.loopEnd_toLoop]
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := h.forall_path hC hind (not_isOfFinOrder_qPow (C := C) hq)
    replace hφ := hφ l j hΨ.path
    have hext {f : Module.End ℂ (V ⊗[ℂ] W)} {g : Module.End ℂ T}
        (h : ∀ v w, φ (f (v ⊗ₜ w)) = g (φ (v ⊗ₜ w))) : φ.conjAlgEquiv ℂ f = g := by
      have : φ.toLinearMap ∘ₗ f = g ∘ₗ φ.toLinearMap := TensorProduct.ext' h
      rw [LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc, this, LinearMap.comp_assoc,
        LinearEquiv.comp_symm, LinearMap.comp_id]
    have key : (φ.conjAlgEquiv ℂ).toAlgHom.comp
        (Hopf.tensorRep (affineRep Ψ V) (affineRep Ψ W)) = affineRep Ψ T := by
      refine Uq.hom_ext (fun o => hext fun v w => ?_) (fun o => hext fun v w => ?_)
        (fun μ => hext fun v w => ?_)
      · refine (congrArg φ (tensorRep_E ..)).trans ?_
        rcases o with _ | i
        · rw [(affineRep_none hΨ V v).1, (affineRep_none hΨ W w).1, (affineRep_none hΨ W w).2.1,
            (affineRep_none hΨ T _).1, (hφ v w).2.2.2.1]
        · rw [(affineRep_some hΨ V i v).1, (affineRep_some hΨ W i w).1,
            (affineRep_some hΨ W i w).2.2.1, (affineRep_some hΨ T i _).1, (hφ v w).1]
      · refine (congrArg φ (tensorRep_F ..)).trans ?_
        rcases o with _ | i
        · rw [hF, hF, hF, (affineRep_none hΨ V v).2.2, (hφ v w).2.2.2.2, ← smul_tmul', tmul_smul,
            ← smul_add, map_smul]
        · rw [(affineRep_some hΨ V i v).2.1, (affineRep_some hΨ W i w).2.1,
            (affineRep_some hΨ V i v).2.2.2, (affineRep_some hΨ T i _).2.1, (hφ v w).2.1]
      · refine (congrArg φ (tensorRep_K ..)).trans ?_
        rw [affineRep_K hΨ, affineRep_K hΨ, affineRep_K hΨ]
        exact (FurtherNotions.kMonomial_smul_tmul (fun s i v w => (hφ v w).2.2.1 s i) _ v w).symm
    refine ⟨φ, fun a => ?_⟩
    rw [← key]
    ext v w
    simp
  · rintro ⟨φ, hφ⟩
    have h (a) (v : V) (w : W) : φ (Hopf.tensorRep (affineRep Ψ V) (affineRep Ψ W) a (v ⊗ₜ w)) =
      affineRep Ψ T a (φ (v ⊗ₜ w)) := LinearMap.congr_fun (hφ a) (v ⊗ₜ w)
    refine ⟨l, j, hΨ.path, φ, fun v w => ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩⟩
    · rw [← (affineRep_some hΨ T i _).1, ← h, tensorRep_E, (affineRep_some hΨ V i v).1,
        (affineRep_some hΨ W i w).1, (affineRep_some hΨ W i w).2.2.1]
    · rw [← (affineRep_some hΨ T i _).2.1, ← h, tensorRep_F, (affineRep_some hΨ V i v).2.1,
        (affineRep_some hΨ W i w).2.1, (affineRep_some hΨ V i v).2.2.2]
    · rcases Int.units_eq_one_or s with rfl | rfl
      · rw [← (affineRep_some hΨ T i _).2.2.1, ← h, tensorRep_K, (affineRep_some hΨ V i v).2.2.1,
          (affineRep_some hΨ W i w).2.2.1]
      · rw [← (affineRep_some hΨ T i _).2.2.2, ← h, tensorRep_K, (affineRep_some hΨ V i v).2.2.2,
          (affineRep_some hΨ W i w).2.2.2]
    · rw [← (affineRep_none hΨ T _).1, ← h, tensorRep_E, (affineRep_none hΨ V v).1,
        (affineRep_none hΨ W w).1, (affineRep_none hΨ W w).2.1]
    · refine smul_right_injective T hc0 ?_
      change c • _ = c • _
      rw [← hF, ← h, tensorRep_F, hF, hF, (affineRep_none hΨ V v).2.2, ← smul_tmul', tmul_smul,
        ← smul_add, map_smul]

end Checks.QuantumAffine
