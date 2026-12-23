import Canon.Bridge.Proofs.KZ.Monodromy
import Canon.Bridge.Proofs.KZ.TensorPlaces
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Transport of monodromy representations and representations of the R-matrix

Monodromy representations of the Knizhnik–Zamolodchikov equations are carried along a homomorphism
of Lie algebras and an equivalence of modules compatible with it. An intertwiner of the generators
with operators on neighbouring factors turns a representation into the one given by these operators.

## Main results

* `Bridge.KZ.isMonodromyRep_transport`, `Bridge.KZ.isFormalMonodromyRep_transport`.
* `Bridge.KZ.exists_rep_of_intertwiner`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open Function

noncomputable section

namespace Bridge.KZ

section Transport

variable {g g' V V' : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [AddCommGroup V'] [Module ℂ V'] [LieRingModule g' V'] [LieModule ℂ g' V']
  {n : ℕ} (Ψ : g' →ₗ⁅ℂ⁆ g) (f : V' ≃ₗ[ℂ] V)

/-- The image of an invariant symmetric tensor under a surjective homomorphism is one. -/
theorem isSymmInvariantTensor_map (hΨ : Surjective Ψ) {t : g' ⊗[ℂ] g'}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    LieAlgebra.IsSymmInvariantTensor ℂ
      (TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) t) := by
  constructor
  · conv_rhs => rw [← ht.1]
    exact (TensorProduct.map_comm (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) t).symm
  · intro x
    obtain ⟨y, rfl⟩ := hΨ x
    have key : ∀ u : g' ⊗[ℂ] g', ⁅Ψ y, TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) u⁆ =
        TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) ⁅y, u⁆ := fun u => by
      induction u with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul a b =>
        simp [TensorProduct.LieModule.lie_tmul_right, LieHom.map_lie]
    rw [key, ht.2, map_zero]

variable (n) in
/-- The equivalence of tensor powers of an equivalence of modules. -/
def tensorPowerCongr : (⨂[ℂ]^n V') ≃ₗ[ℂ] ⨂[ℂ]^n V :=
  PiTensorProduct.congr fun _ => f

variable {f} in
/-- The equivalence of tensor powers on a pure tensor. -/
theorem tensorPowerCongr_tprod (v : Fin n → V') :
    tensorPowerCongr n f (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ fun i => f (v i) :=
  PiTensorProduct.congr_tprod _ _

variable (hf : ∀ (x : g') (v : V'), f ⁅x, v⁆ = ⁅Ψ x, f v⁆)

/-- The equivalence carries exchanges to exchanges. -/
theorem tensorPowerCongr_swapLeg (i : Fin (n - 1)) (z : ⨂[ℂ]^n V') :
    tensorPowerCongr n f (_root_.KZ.swapLeg V' i z) =
      _root_.KZ.swapLeg V i (tensorPowerCongr n f z) := by
  refine LinearMap.congr_fun (f := (tensorPowerCongr n f).toLinearMap ∘ₗ _root_.KZ.swapLeg V' i)
    (g := _root_.KZ.swapLeg V i ∘ₗ (tensorPowerCongr n f).toLinearMap) ?_ z
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [_root_.KZ.swapLeg, tensorPowerCongr_tprod, PiTensorProduct.reindex_tprod]

include hf

/-- The equivalence carries the operator along a path to the operator of the image tensor. -/
theorem tensorPowerCongr_pathOperator (t : g' ⊗[ℂ] g') (γ : ℝ → Fin n → ℂ) (s : ℝ)
    (z : ⨂[ℂ]^n V') :
    tensorPowerCongr n f (_root_.KZ.pathOperator V' t γ s z) =
      _root_.KZ.pathOperator V (TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) t) γ s
        (tensorPowerCongr n f z) := by
  simp only [_root_.KZ.pathOperator, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  induction t with
  | zero => simp [_root_.KZ.leg]
  | add a b ha hb => simp only [_root_.KZ.leg, map_add, LinearMap.add_apply] at ha hb ⊢; rw [ha, hb]
  | tmul x y =>
    refine LinearMap.congr_fun (f := (tensorPowerCongr n f).toLinearMap ∘ₗ
      _root_.KZ.leg V' (x ⊗ₜ[ℂ] y) p.1 p.2) (g := _root_.KZ.leg V (TensorProduct.map
      (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) (x ⊗ₜ[ℂ] y)) p.1 p.2 ∘ₗ
      (tensorPowerCongr n f).toLinearMap) ?_ z
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [_root_.KZ.leg, TensorProduct.lift.tmul, TensorProduct.map_tmul,
      LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mul_apply', Module.End.mul_apply,
      LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap,
      LieModule.toEnd_apply_apply, legOne_tprod, tensorPowerCongr_tprod]
    congr 1
    funext j
    simp only [update_apply]
    split_ifs <;> simp_all

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

/-- **Transport at a complex parameter.** The conjugate of a monodromy representation by the
equivalence of tensor powers is the monodromy representation of the image tensor. -/
theorem isMonodromyRep_transport (hΨ : Surjective Ψ) {t : g' ⊗[ℂ] g'} {ħ : ℂ}
    {ρ : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V'))ˣ}
    (h : _root_.KZ.IsMonodromyRep V' ħ t n ρ) :
    _root_.KZ.IsMonodromyRep V ħ (TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) t) n
      ((Units.map ((tensorPowerCongr n f).conjAlgEquiv ℂ).toMonoidHom).comp ρ) := by
  refine ⟨isSymmInvariantTensor_map Ψ hΨ h.1, fun i => ⟨fun v => ?_, fun G hG => ?_⟩⟩
  · obtain ⟨G, hG, h0⟩ := (h.2 i).1 ((tensorPowerCongr n f).symm v)
    refine ⟨fun s => tensorPowerCongr n f (G s), fun φ s => ?_, by simp [h0]⟩
    have := hG (φ ∘ₗ (tensorPowerCongr n f).toLinearMap) s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul] at this
    rw [tensorPowerCongr_pathOperator Ψ f hf] at this
    simpa using this
  · have hG' : _root_.KZ.IsHorizontal V' ħ t (_root_.KZ.halfTurn i)
        (fun s => (tensorPowerCongr n f).symm (G s)) := fun φ s => by
      have := hG (φ ∘ₗ (tensorPowerCongr n f).symm.toLinearMap) s
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul] at this
      refine this.congr_deriv ?_
      rw [map_smul]
      congr 1
      refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
      rw [tensorPowerCongr_pathOperator Ψ f hf, LinearEquiv.apply_symm_apply]
    have := congrArg (tensorPowerCongr n f) ((h.2 i).2 _ hG')
    simpa [tensorPowerCongr_swapLeg f, LinearEquiv.conjAlgEquiv_apply] using this

/-- **Transport at a formal parameter.** The conjugate of a formal monodromy representation by the
equivalence of tensor powers is the formal monodromy representation of the image tensor. -/
theorem isFormalMonodromyRep_transport (hΨ : Surjective Ψ) {t : g' ⊗[ℂ] g'}
    {ρ : _root_.Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V')))ˣ}
    (h : _root_.KZ.IsFormalMonodromyRep V' t n ρ) :
    _root_.KZ.IsFormalMonodromyRep V (TensorProduct.map (Ψ : g' →ₗ[ℂ] g) (Ψ : g' →ₗ[ℂ] g) t) n
      ((Units.map (PowerSeries.map
        ((tensorPowerCongr n f).conjRingEquiv : Module.End ℂ _ ≃+* Module.End ℂ _).toRingHom
          ).toMonoidHom).comp ρ) := by
  refine ⟨isSymmInvariantTensor_map Ψ hΨ h.1, fun i => ⟨fun v => ?_, fun G hG hG0 m => ?_⟩⟩
  · obtain ⟨G, hG, h0, hz⟩ := (h.2 i).1 ((tensorPowerCongr n f).symm v)
    refine ⟨fun m s => tensorPowerCongr n f (G m s), fun φ s => ⟨?_, fun m => ?_⟩, by simp [h0],
      fun m => by simp [hz]⟩
    · exact (hG (φ ∘ₗ (tensorPowerCongr n f).toLinearMap) s).1
    · have := (hG (φ ∘ₗ (tensorPowerCongr n f).toLinearMap) s).2 m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [tensorPowerCongr_pathOperator Ψ f hf] at this
      exact this
  · have hG' : _root_.KZ.IsFormalHorizontal V' t (_root_.KZ.halfTurn i)
        (fun m s => (tensorPowerCongr n f).symm (G m s)) := fun φ s => by
      refine ⟨(hG (φ ∘ₗ (tensorPowerCongr n f).symm.toLinearMap) s).1, fun m => ?_⟩
      have := (hG (φ ∘ₗ (tensorPowerCongr n f).symm.toLinearMap) s).2 m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      refine this.congr_deriv (congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_))
      rw [tensorPowerCongr_pathOperator Ψ f hf, LinearEquiv.apply_symm_apply]
    have := congrArg (tensorPowerCongr n f) ((h.2 i).2 _ hG' (fun m => by simp [hG0]) m)
    simpa [tensorPowerCongr_swapLeg f, PowerSeries.coeff_map, LinearEquiv.conjRingEquiv]
      using this

end Transport

/-- A representation and an intertwiner of its generators with an operator on neighbouring factors
give the representation of that operator. -/
theorem exists_rep_of_intertwiner {k : Type*} [CommRing k] {M W : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup W] [Module k W] {n : ℕ}
    (ρ : _root_.Braid.BraidGroup n →* (Module.End k M)ˣ) (e : M ≃ₗ[k] ⨂[k]^n W)
    (X : Module.End k (W ⊗[k] W))
    (he : ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
      e.toLinearMap ∘ₗ (ρ (_root_.Braid.BraidGroup.σ i)).val =
        Canon.pairMap X h ∘ₗ e.toLinearMap) :
    ∃ ρq : _root_.Braid.BraidGroup n →* (Module.End k (⨂[k]^n W))ˣ,
      (∀ i, (ρq (_root_.Braid.BraidGroup.σ i)).val =
        _root_.TensorPower.adjacentOperator k W n i X) ∧
      ∀ β, e.toLinearMap ∘ₗ (ρ β).val = (ρq β).val ∘ₗ e.toLinearMap := by
  refine ⟨(Units.map (e.conjAlgEquiv k).toMonoidHom).comp ρ, fun i => ?_, fun β => ?_⟩
  · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Bridge.TensorPower.adjacentOperator_eq_pairMap i X hne rfl rfl]
    refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun (he i _ _ hne rfl rfl) (e.symm z)
    simpa [LinearEquiv.conjAlgEquiv_apply] using this
  · refine LinearMap.ext fun z => ?_
    simp [LinearEquiv.conjAlgEquiv_apply]

end Bridge.KZ

end
