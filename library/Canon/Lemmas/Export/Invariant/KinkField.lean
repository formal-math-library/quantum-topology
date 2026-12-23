import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.Tilting.Linkage.TwistMaximal
import Canon.Lemmas.Tilting.Ribbon.TwistHom
import Canon.Lemmas.YangBaxter.PartialTraceBasis

/-!
# The two kinks of the braiding over a field

For a finite-dimensional module of type one of the restricted quantum group over a field the
partial trace of the braiding against `K_{2ρ}` is the twist, and that of the inverse braiding is
the inverse of the twist, as the modules of type one form a ribbon category. On a module generated
by a vector of maximal weight both are scalars.

## Main results

* `Export.partialTraceRight_comm_endTensorEnd`: the partial trace of an exchange of factors.
* `Export.exists_kinks_of_cyclic`: the two kinks of a module with a generator of maximal weight.
-/

noncomputable section

open TensorProduct YangBaxter

namespace Export

universe u

section Linear

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V]

/-- The partial trace of the exchange of two copies of a module is the identity. -/
theorem partialTraceRight_comm :
    partialTraceRight k V V (TensorProduct.comm k V V).toLinearMap = LinearMap.id := by
  classical
  refine LinearMap.ext fun v => ?_
  let b := Module.Free.chooseBasis k V
  rw [partialTraceRight_apply_eq_sum b]
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, Module.Basis.coord_apply, LinearMap.id_apply]
  exact b.sum_repr v

/-- Closing the second factor of the exchange after a two-tensor `∑ α ⊗ β` through `G` gives
`∑ β G α`. -/
theorem partialTraceRight_comm_endTensorEnd (G : Module.End k V)
    (Z : Module.End k V ⊗[k] Module.End k V) :
    partialTraceRight k V V (((TensorProduct.comm k V V).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z) ∘ₗ LinearMap.lTensor V G) =
      LinearMap.mul' k (Module.End k V)
        (TensorProduct.comm k (Module.End k V) (Module.End k V) ((G ⊗ₜ[k] 1) * Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h : ((TensorProduct.comm k V V).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (a ⊗ₜ[k] b)) ∘ₗ
          LinearMap.lTensor V G =
        LinearMap.rTensor V (b * G) * (TensorProduct.comm k V V).toLinearMap *
          LinearMap.rTensor V a :=
      TensorProduct.ext' fun x y => rfl
    rw [h, partialTraceRight_mul_rTensor, partialTraceRight_rTensor_mul, partialTraceRight_comm,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply, one_mul,
      ← mul_assoc]
    rfl
  | add x y hx hy =>
    rw [map_add, LinearMap.comp_add, LinearMap.add_comp, map_add, hx, hy, mul_add, map_add,
      map_add]

end Linear

open QuantumGroup QuantumGroup.RestrictedUq CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The partial trace of the inverse braiding against `K_{2ρ}` is inverse to the twist. -/
theorem partialTraceRight_inv_mul_twist
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w)
    (d : Module.End k (M.V ⊗[k] M.V)) (hd : d ∘ₗ braiding C s M.ρ M.ρ w = LinearMap.id) :
    partialTraceRight k M.V M.V (d ∘ₗ LinearMap.lTensor M.V
        (M.ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))) *
      twist C s M.ρ w = 1 := by
  have : Fact C.IsFiniteType := ⟨(C.exists_isLongestWord_iff).1 ⟨w, hw⟩⟩
  let P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :=
    fun N => IsTypeOne N.ρ
  have : P.IsMonoidal :=
    { prop_unit := Tilting.isTypeOne_trivialRep C k (s ^ C.index)
      prop_tensor := fun _ _ h₁ h₂ => isTypeOne_tensorRep h₁ h₂ }
  have : Fact (∀ N, P N → P Nᘁ) := ⟨fun _ h => IsTypeOne.dualRep h⟩
  let _ := braidedCategoryOfIsLongestWord C s P (fun _ h => h) hw
  let X : P.FullSubcategory := ⟨M, hM⟩
  let θ := TensorCat.pivotalTwist P.FullSubcategory pivotalIso pivotalIso_naturality
  have h := (isRibbon_pivotalTwist C s P (fun _ h => h) hw).rightPartialTrace_braiding_inv_self X
  dsimp only [Pivotal.rightPartialTrace] at h
  rw [← TensorCat.leftDualPairing_evaluation_eq_twistedPairing] at h
  have hval := congrArg (fun f : X ⟶ X => f.hom.1) h
  have hd' : (β_ X X).inv.hom.1 = d := by
    have h1 : (β_ X X).inv.hom.1 ∘ₗ braiding C s M.ρ M.ρ w = LinearMap.id :=
      congrArg (fun f : X ⊗ X ⟶ X ⊗ X => f.hom.1) (β_ X X).hom_inv_id
    have hs : Function.Surjective (braiding C s M.ρ M.ρ w) :=
      (bijective_braiding C s hM hM hw).surjective
    exact LinearMap.cancel_right hs |>.1 (h1.trans hd.symm)
  let Z := (endTensorEndAlgEquiv k M.V M.V).symm
    ((TensorProduct.comm k M.V M.V).toLinearMap ∘ₗ d)
  have hZ : (β_ X X).inv.hom.1 = (TensorProduct.comm k M.V M.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z := by
    have h1 : Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z =
        (TensorProduct.comm k M.V M.V).toLinearMap ∘ₗ d :=
      (endTensorEndAlgEquiv k M.V M.V).apply_symm_apply _
    rw [h1, hd']
    exact LinearMap.ext fun x => ((TensorProduct.comm k M.V M.V).symm_apply_apply (d x)).symm
  have hr := Hopf.FDRep.rightPartialTrace_val
    (isPivotalElem_K_twoRho C (s ^ C.index) Fact.out) M (β_ X X).inv.hom Z hZ
  rw [← partialTraceRight_comm_endTensorEnd, ← hZ, hd'] at hr
  have hinv := congrArg (fun f : X ⟶ X => f.hom.1) (θ.hom_inv_id_app X)
  rw [← hr, ← pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) X]
  exact (congrArg (fun f => f ∘ₗ (θ.hom.app X).hom.1) hval).trans hinv

/-- **The two kinks of a module generated by a vector of maximal weight**, in a basis indexed by
`Fin n`: they are multiplication by `s` to the power of plus and minus the value of the Casimir
exponent. -/
theorem exists_kinks_of_cyclic (hC : C.IsFiniteType) {n : ℕ}
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k (Fin n → k))
    (hρ : IsTypeOne ρ) {x : I → ℤ} {v₀ : Fin n → k} (hv₀ : v₀ ∈ weightSpace ρ x)
    (hgen : ∀ v, ∃ a, ρ a v₀ = v)
    (hmax : ∀ y : I → ℤ, weightSpace ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x)
    {w : List I} (hw : C.IsLongestWord w) (d : Module.End k ((Fin n → k) ⊗[k] (Fin n → k)))
    (hd : d ∘ₗ braiding C s ρ ρ w = LinearMap.id) :
    partialTraceRight k _ _ (braiding C s ρ ρ w ∘ₗ LinearMap.lTensor _
        (ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))) =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : kˣ) : k) • 1 ∧
    partialTraceRight k _ _ (d ∘ₗ LinearMap.lTensor _
        (ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))) =
      ((s ^ (-(C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho)) : kˣ) : k) • 1 := by
  let M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) :=
    { V := Fin n → k, ρ := ρ }
  have htop := Tilting.twist_apply_of_maximal C s hC hw (M := M) hρ hv₀ hmax
  have hhom := isRepHom_twist_fdRep C s (M := M) hρ hw
  have htw : twist C s ρ w =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : kˣ) : k) • 1 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := hgen v
    have h1 : twist C s ρ w (ρ a v₀) = ρ a (twist C s ρ w v₀) :=
      LinearMap.congr_fun (hhom a) v₀
    rw [h1, show twist C s ρ w v₀ = _ from htop, map_smul, LinearMap.smul_apply,
      Module.End.one_apply]
  constructor
  · rw [← htw, RestrictedUq.braiding, partialTraceRight_comm_endTensorEnd]
    rfl
  · have h := partialTraceRight_inv_mul_twist C s (M := M) hρ hw d hd
    rw [show twist C s M.ρ w = _ from htw, mul_smul_comm, mul_one] at h
    rw [zpow_neg, ← h]
    exact ((smul_smul _ _ _).trans (by rw [Units.inv_mul, one_smul])).symm

end Export
