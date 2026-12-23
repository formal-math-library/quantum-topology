import Canon.Bridge.Proofs.Lie.SerreModule
import Canon.Bridge.Proofs.QuantumGroup.Hadic.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence

/-!
# Modules and weights of a simple Lie algebra with a defining form

A module of finite dimension is a module of Serre's Lie algebra on coordinate space, the weights
of its deformations are integral on the coroots, and half the form on the dual is half the form
of the weight lattice.

## Main results

* `Bridge.SimpleLie.exists_isModuleMatch`: the module of Serre's Lie algebra.
* `Bridge.SimpleLie.mem_range_weightMap`: the weights of a deformation.
* `Bridge.SimpleLie.pairing_weightMap`: the two forms.
* `Bridge.HadicWeight.withWeights`: a representation with another group of allowed weights.
-/

noncomputable section

open LieAlgebra QuantumGroup PowerSeries CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Bridge.HadicWeight

open QuantumGroup.HadicWeightRep (weightSpace)

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ Λ' : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] [Fact (∀ i, α i ∈ Λ')]

/-- A weight representation, its weights allowed in another group that contains them. -/
@[reducible]
def withWeights (M : HadicWeightRep Λ B α)
    (hΛ : ∀ l, weightSpace M.H l ≠ ⊥ → l ∈ Λ') : HadicWeightRep Λ' B α where
  M := M.M
  H := M.H
  E := M.E
  F := M.F
  K := M.K
  iSup_weightSpace := M.iSup_weightSpace
  mem_of_weightSpace_ne_bot := hΛ
  K_apply := M.K_apply
  lie_H_E := M.lie_H_E
  lie_H_F := M.lie_H_F
  lie_E_F := M.lie_E_F
  serre_E := M.serre_E
  serre_F := M.serre_F

variable {I : Type*} {Y : Type*} [AddCommGroup Y] {D : Canon.CartanDatum I}
  {R : Canon.RootDatum D Y} {φ : Y →+ Module.Dual ℂ 𝔥} {c : ℂ} {e : I ≃ ι}

/-- An R-matrix braiding of the root datum gives one on a representation whose weights come from
the root datum, whatever the group of allowed weights. -/
theorem IsRootMatch.exists_isRMatrixBraiding (h : IsRootMatch Λ' B α R φ c e)
    {κ : Y → Y → ℂ⟦X⟧ˣ}
    (hκ : ∀ μ ν, κ μ ν = hadicPow (HadicWeightRep.pairing B (φ μ) (φ ν)))
    [BraidedCategory (Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c))]
    (hb : ∀ V W : Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c),
      Canon.WeightRepresentation.IsRMatrixBraiding κ (β_ V W).hom)
    (M : HadicWeightRep Λ B α) (hΛ : ∀ l, weightSpace M.H l ≠ ⊥ → l ∈ Λ') :
    ∃ f : HadicWeightRep.Hom (M.tensorObj M) (M.tensorObj M),
      f.hom = (β_ (h.toOther (withWeights M hΛ)) (h.toOther (withWeights M hΛ))).hom.toLinearMap ∧
        HadicWeightRep.IsRMatrixBraiding f := by
  let M' := withWeights M hΛ
  let _ := h.braidedCategory
  have hc := h.isRMatrixBraiding_braidedCategory hκ hb M' M'
  exact ⟨⟨(β_ M' M').hom.hom, (β_ M' M').hom.comm_H, (β_ M' M').hom.comm_E,
    (β_ M' M').hom.comm_F⟩, rfl, hc.1, hc.2⟩

end Bridge.HadicWeight

namespace Bridge.SimpleLie

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsSimple ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H} {C : CartanDatum ι}
  {B : LinearMap.BilinForm ℂ g} {I : Type} [DecidableEq I] (e : I ≃ ι)
  (hB : IsDefiningForm b C B)

omit [Fintype ι] [FiniteDimensional ℂ g] [IsSimple ℂ g] [DecidableEq I] in
/-- The greatest common divisor of the symmetrisers is one if one of them is one. -/
theorem gcd_datum [Fintype I] (hd : ∃ i, C.d i = 1) : Finset.univ.gcd (datum C e).d = 1 := by
  obtain ⟨i, hi⟩ := hd
  exact Canon.CartanDatum.symmetriserGcd_eq_one (D := datum C e) (e.symm i) (by simpa using hi)

include hB

/-- Half the form on the dual, on weights, is half the form of the weight lattice. -/
theorem pairing_weightMap [Fintype I] (hD : (datum C e).IsFiniteType) (μ ν : I → ℤ) :
    HadicWeightRep.pairing ((1 / 2 : ℂ) • H.dualForm B) (weightMap e b μ) (weightMap e b ν) =
      ((datum C e).weightForm μ ν : ℂ) / 2 := by
  set D := datum C e
  let F : (I → ℤ) →+ ℂ := AddMonoidHom.mk' (fun ν => HadicWeightRep.pairing
    ((1 / 2 : ℂ) • H.dualForm B) (weightMap e b μ) (weightMap e b ν) -
      (D.weightForm μ ν : ℂ) / 2) fun x y => by
    have hadd : D.weightForm μ (x + y) = D.weightForm μ x + D.weightForm μ y := by
      rw [Canon.CartanDatum.weightForm_comm, Canon.CartanDatum.weightForm_add_left,
        Canon.CartanDatum.weightForm_comm (μ := x) (ν := μ), Canon.CartanDatum.weightForm_comm (μ := y) (ν := μ)]
    rw [map_add, HadicWeightRep.pairing_add_right, hadd, Rat.cast_add]
    ring
  suffices hF : F ν = 0 from sub_eq_zero.1 hF
  have hroot : ∀ j, F (fun i => D.a i j) = 0 := fun j => by
    change HadicWeightRep.pairing _ _ (weightMap e b (D.weightLattice.root j)) -
      (D.weightForm μ (D.weightLattice.root j) : ℂ) / 2 = 0
    rw [(isRootMatch e hB).map_root, (isRootMatch e hB).pairing_root, hD.weightForm_root,
      Canon.CartanDatum.symmetriserGcd, gcd_datum e hB.2.2.2.2.2.2]
    simp [Canon.CartanDatum.weightLattice, D]
    ring
  set A : Matrix I I ℤ := Matrix.of D.a
  have hdet : A.det ≠ 0 := by
    have h1 : A = ((reindex b e).A).transpose := by
      ext i j
      exact hB.1 (e i) (e j)
    rw [h1, Matrix.det_transpose]
    exact Matrix.nondegenerate_iff_det_ne_zero.1 (reindex b e).nondegen
  set k := A.adjugate.mulVec ν
  have hν : A.det • ν = ∑ j, k j • fun i => D.a i j := by
    have : A.mulVec k = A.det • ν := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← this]
    funext i
    simp [Matrix.mulVec, dotProduct, A, mul_comm]
  have h0 : A.det • F ν = 0 := by
    rw [← map_zsmul, hν, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hroot, smul_zero]
  exact (smul_eq_zero.1 h0).resolve_left hdet

omit hB
variable (hA : ∀ i j, C.cartan i j = b.A j i)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [IsSimple ℂ g] in
/-- A module of finite dimension is a module of Serre's Lie algebra on coordinate space. -/
theorem exists_isModuleMatch :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
      (_ : LieRingModule ((datum C e).lieAlgebra ℂ) V')
      (_ : LieModule ℂ ((datum C e).lieAlgebra ℂ) V') (_ : FiniteDimensional ℂ V')
      (ψ : V ≃ₗ[ℂ] V'),
      HadicWeight.IsModuleMatch (datum C e) b (weightMap e b) e ψ ∧
        ∀ x v, ψ.symm ⁅x, v⁆ = ⁅serreHom e hA x, ψ.symm v⁆ := by
  let V' := Fin (Module.finrank ℂ V) → ℂ
  let ψ : V ≃ₗ[ℂ] V' := (Module.finBasis ℂ V).equivFun
  let π : (datum C e).lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ V' := serreAction e hA V
  let _ : LieRingModule ((datum C e).lieAlgebra ℂ) V' := LieRingModule.compLieHom V' π
  have _ : LieModule ℂ ((datum C e).lieAlgebra ℂ) V' := LieModule.compLieHom V' π
  have hact : ∀ x v, ⁅x, ψ v⁆ = ψ ⁅serreHom e hA x, v⁆ := serreAction_equivFun e hA V
  refine ⟨V', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ψ,
    ⟨fun i v => ?_, fun i v => ?_, fun i v => ?_, weightMap_h' e⟩, fun x v => ?_⟩
  · rw [hact, (serreHom_gen e hA i).2.1]
  · rw [hact, (serreHom_gen e hA i).2.2]
  · rw [hact, (serreHom_gen e hA i).1]
  · obtain ⟨v, rfl⟩ := ψ.surjective v
    rw [hact, ψ.symm_apply_apply, ψ.symm_apply_apply]

variable [DecidableEq ι] {V}

omit [FiniteDimensional ℂ V] in
include hA in
/-- The weights of a deformation are integral on the coroots. -/
theorem mem_range_weightMap {V' : Type} [AddCommGroup V'] [Module ℂ V']
    [LieRingModule ((datum C e).lieAlgebra ℂ) V'] [LieModule ℂ ((datum C e).lieAlgebra ℂ) V']
    [FiniteDimensional ℂ V'] {ψ : V ≃ₗ[ℂ] V'}
    (hψ : HadicWeight.IsModuleMatch (datum C e) b (weightMap e b) e ψ)
    {Λ : AddSubgroup (Module.Dual ℂ H)} {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ H)}
    [IsCartanForm B' b.baseSupp] [Fact (∀ i, b.baseSupp i ∈ Λ)] (M : HadicWeightRep Λ B' b.baseSupp)
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V) (hπ : M.IsDeformation b V π)
    (l : Module.Dual ℂ H) (hl : HadicWeightRep.weightSpace M.H l ≠ ⊥) :
    l ∈ (weightMap e b).range := by
  obtain ⟨-, hker, hH, -⟩ := hπ
  set N := HadicWeightRep.weightSpace M.H l
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ N, π v ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hl (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {(X : ℂ⟦X⟧)}) N
      (IsNoetherian.noetherian N) (fun v hv => ?_) ?_)
    · obtain ⟨m, rfl⟩ := hker v (hc v hv)
      refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ?_
      refine HadicWeightRep.mem_weightSpace.2 fun x => smul_right_injective M.M (PowerSeries.X_ne_zero (R := ℂ)) ?_
      have h1 := HadicWeightRep.mem_weightSpace.1 hv x
      rw [map_smul] at h1
      change (X : ℂ⟦X⟧) • _ = (X : ℂ⟦X⟧) • (PowerSeries.C (l x) • m)
      rw [h1, smul_comm]
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le,
        Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
      exact not_isUnit_zero
  let W := Canon.WeightRepresentation.ofLieModule V' (isFiniteType_datum e hA)
  have hint : ∀ i, ∃ n : ℤ, l (b.h' (e i)) = n := fun i => by
    by_contra hc
    push Not at hc
    let T : Module.End ℂ V' := LieModule.toEnd ℂ _ V' ((datum C e).lieH ℂ i)
    have hw : ψ (π v) ∈ T.eigenspace (l (b.h' (e i))) := by
      rw [Module.End.mem_eigenspace_iff]
      change ⁅(datum C e).lieH ℂ i, ψ (π v)⁆ = _
      rw [← hψ.map_h, ← map_smul]
      refine congrArg ψ ((hH (b.h' (e i)) v).symm.trans ?_)
      rw [HadicWeightRep.mem_weightSpace.1 hv, map_smulₛₗ, constantCoeff_C]
    have hle : ⊤ ≤ ⨆ (c : ℂ) (_ : c ≠ l (b.h' (e i))), T.eigenspace c := by
      refine le_of_eq_of_le W.iSup_weightSpace.symm (iSup_le fun μ => le_iSup₂_of_le (μ i : ℂ) (fun h => hc _ h.symm) fun w hw => ?_)
      rw [Module.End.mem_eigenspace_iff]
      exact (Canon.WeightRepresentation.mem_lieWeightSpace (V := V')).1 hw i
    have hbot := (T.eigenspaces_iSupIndep (l (b.h' (e i)))).eq_bot_of_le (le_top.trans hle)
    rw [hbot, Submodule.mem_bot] at hw
    exact hv0 (ψ.map_eq_zero_iff.1 hw)
  choose n hn using hint
  refine ⟨n, b.corootBasis.ext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [b.corootBasis_apply, weightMap_h', hn]

end Bridge.SimpleLie
