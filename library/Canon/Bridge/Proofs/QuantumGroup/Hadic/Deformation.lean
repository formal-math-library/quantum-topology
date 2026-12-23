import Canon.Bridge.Proofs.QuantumGroup.Hadic.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.DeformationCriterion
import Canon.QuantumGroup.HadicDeformation

/-!
# Deformations of a module of a Lie algebra

A deformation of a module to the h-adic quantum group is, as a weight representation of the weight
lattice, a quantum deformation of the module read through Chevalley generators, and every quantum
deformation of the weight lattice gives a deformation to the h-adic quantum group.
-/

noncomputable section

open PowerSeries
open scoped TensorProduct

namespace Bridge.HadicWeight

open QuantumGroup (HadicWeightRep)
open QuantumGroup.HadicWeightRep (pairing weightSpace)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSemisimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {I : Type} [DecidableEq I] {D : Canon.CartanDatum I}
  {Λ : AddSubgroup (Module.Dual ℂ H)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)}
  [QuantumGroup.IsCartanForm B b.baseSupp] [Fact (∀ i, b.baseSupp i ∈ Λ)]
  {φ : (I → ℤ) →+ Module.Dual ℂ H} {c : ℂ} {e : I ≃ ι}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  {V' : Type} [AddCommGroup V'] [Module ℂ V'] [LieRingModule (D.lieAlgebra ℂ) V']
  [LieModule ℂ (D.lieAlgebra ℂ) V']

variable (D) in
/-- The module `V'` of Serre's Lie algebra of `D` is the module `V` of `g` under `ψ`, the
Chevalley generators corresponding through `e`, and `φ` writes a linear form on the Cartan
subalgebra by its values on the coroots. -/
structure IsModuleMatch (b : LieAlgebra.Basis ι H) (φ : (I → ℤ) →+ Module.Dual ℂ H) (e : I ≃ ι)
    (ψ : V ≃ₗ[ℂ] V') : Prop where
  /-- The generators `e i` correspond. -/
  map_e : ∀ i v, ψ ⁅b.e (e i), v⁆ = ⁅D.lieE ℂ i, ψ v⁆
  /-- The generators `f i` correspond. -/
  map_f : ∀ i v, ψ ⁅b.f (e i), v⁆ = ⁅D.lieF ℂ i, ψ v⁆
  /-- The generators `h i` correspond. -/
  map_h : ∀ i v, ψ ⁅b.h (e i), v⁆ = ⁅D.lieH ℂ i, ψ v⁆
  /-- The value of `φ μ` on the coroot `h i` is `μ i`. -/
  map_coroot : ∀ μ i, φ μ (b.h' (e i)) = (μ i : ℂ)

variable (h : IsRootMatch Λ B b.baseSupp D.weightLattice φ c e) {ψ : V ≃ₗ[ℂ] V'}
  (hψ : IsModuleMatch D b φ e ψ)

include hψ in
/-- A deformation to the h-adic quantum group is a quantum deformation. -/
theorem IsRootMatch.isQuantumDeformation (hD : D.IsFiniteType)
    (M : HadicWeightRep Λ B b.baseSupp) (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (hπ : M.IsDeformation b V π) :
    Canon.WeightRepresentation.IsQuantumDeformation V' (h.toOther M) := by
  obtain ⟨hsurj, hker, hH, hE, hF, -⟩ := hπ
  obtain ⟨n, u, wt, hu⟩ := (h.toOther M).exists_weightBasis
  have key : ∀ m, ψ (π m) = ∑ l, constantCoeff (u.repr m l) • ψ (π (u l)) := fun m => by
    conv_lhs => rw [← u.sum_repr m]
    simp only [map_sum, map_smulₛₗ, RingHom.id_apply]
  have hli : LinearIndependent ℂ fun j => ψ (π (u j)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h0 : π (∑ l, C (a l) • u l) = 0 := ψ.injective (by
      simpa only [map_sum, map_smulₛₗ, RingHom.id_apply, constantCoeff_C, map_zero] using ha)
    obtain ⟨m, hm⟩ := hker _ h0
    have hj := congrArg (fun x => constantCoeff (u.repr x j)) hm
    simpa [Finsupp.single_apply] using hj
  let bV : Module.Basis (Fin n) ℂ V' := Module.Basis.mk hli (by
    intro x _
    obtain ⟨m, hm⟩ := hsurj (ψ.symm x)
    rw [← ψ.apply_symm_apply x, ← hm, key]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  refine ⟨hD, fun m hm => formalExp_pow_ne_one h.ne_zero m (Nat.pos_of_ne_zero hm), ℂ⟦X⟧,
    inferInstance, inferInstance, Canon.QuantumGroup.formalExp c, h.toOther M, n, u, wt, hu,
    ⟨constantCoeff, constantCoeff_formalExp c, bV, fun j => ⟨?_, fun i => ⟨?_, ?_⟩⟩⟩,
    RingHom.id _, rfl, u, fun j => ⟨hu j, fun i => ⟨(u.sum_repr _).symm, (u.sum_repr _).symm⟩⟩⟩
  · simp only [bV, Module.Basis.mk_apply]
    refine (Submodule.mem_iInf _).2 fun i => Module.End.mem_eigenspace_iff.2 ?_
    change ⁅D.lieH ℂ i, ψ (π (u j))⁆ = _
    rw [← hψ.map_h, ← map_smul]
    refine congrArg ψ ((hH (b.h' (e i)) (u j)).symm.trans ?_)
    rw [QuantumGroup.HadicWeightRep.mem_weightSpace.1 (hu j) (b.h' (e i)), map_smulₛₗ,
      constantCoeff_C, hψ.map_coroot]
  · simp only [bV, Module.Basis.mk_apply]
    change ⁅D.lieE ℂ i, ψ (π (u j))⁆ = _
    rw [← hψ.map_e, ← hE]
    exact key _
  · simp only [bV, Module.Basis.mk_apply]
    change ⁅D.lieF ℂ i, ψ (π (u j))⁆ = _
    rw [← hψ.map_f, ← hF]
    exact key _

include hψ in
/-- A quantum deformation gives a deformation to the h-adic quantum group with a reduction map. -/
theorem IsRootMatch.exists_isDeformation_fromOther [FiniteDimensional ℂ V']
    (hD : D.IsFiniteType) (hB : ∀ i, B (b.baseSupp i) (b.baseSupp i) ≠ 0 ∧
      ∀ l : Module.Dual ℂ H, pairing B l (b.baseSupp i) =
        B (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i))
    (W : Canon.WeightRepresentation D.weightLattice (Canon.QuantumGroup.formalExp c))
    (hW : Canon.WeightRepresentation.IsQuantumDeformation V' W) :
    ∃ π : (h.fromOther W).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V,
      (h.fromOther W).IsDeformation b V π := by
  let := (constantCoeff : ℂ⟦X⟧ →+* ℂ).toAlgebra
  obtain ⟨χ, hχE, hχF, hχw⟩ := Canon.WeightRepresentation.exists_linearEquiv_of_finrank_eq
    (V := V') hD (r := Canon.WeightRepresentation.baseParameter ℂ
      (Canon.QuantumGroup.formalExp c)) (Units.ext (constantCoeff_formalExp c)) (W.baseChange ℂ)
    fun μ => (W.finrank_baseChangeWeightSpace ℂ μ).trans (hW.finrank_weightSpace μ)
  let π : (h.fromOther W).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V :=
    { toFun := fun m => ψ.symm (χ ((1 : ℂ) ⊗ₜ[ℂ⟦X⟧] m))
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun r x => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r ((1 : ℂ) ⊗ₜ[ℂ⟦X⟧] x), map_smul,
          map_smul]
        rfl }
  have hweight : ∀ μ, ∀ v ∈ W.weightSpace μ, ∀ x : H, φ μ x • π v = ⁅(x : g), π v⁆ := by
    intro μ v hv x
    obtain ⟨x, hx⟩ := x
    have hx' : x ∈ Submodule.span ℂ (Set.range b.h) := b.coe_cartan_eq_span ▸ hx
    suffices ∀ y ∈ Submodule.span ℂ (Set.range b.h),
        ∀ hy : y ∈ H, φ μ ⟨y, hy⟩ • π v = ⁅y, π v⁆ from this x hx' hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      obtain ⟨i, rfl⟩ := e.surjective j
      intro hy
      have hw := hχw μ _ (W.tmul_mem_baseChangeWeightSpace ℂ 1 hv)
      have hi := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw i)
      refine ψ.injective ?_
      rw [map_smul, hψ.map_h, show (⟨b.h (e i), hy⟩ : H) = b.h' (e i) from rfl, hψ.map_coroot]
      change (μ i : ℂ) • ψ (ψ.symm _) = ⁅D.lieH ℂ i, ψ (ψ.symm _)⁆
      rw [ψ.apply_symm_apply]
      exact hi.symm
    | zero =>
      intro hy
      rw [show (⟨0, hy⟩ : H) = 0 from rfl, map_zero, zero_smul, zero_lie]
    | add y z hy hz ihy ihz =>
      intro hyz
      have hy' : y ∈ H.toSubmodule := b.coe_cartan_eq_span.symm ▸ hy
      have hz' : z ∈ H.toSubmodule := b.coe_cartan_eq_span.symm ▸ hz
      rw [show (⟨y + z, hyz⟩ : H) = ⟨y, hy'⟩ + ⟨z, hz'⟩ from rfl, map_add, add_smul, ihy hy',
        ihz hz', add_lie]
    | smul a y hy ihy =>
      intro hay
      have hy' : y ∈ H.toSubmodule := b.coe_cartan_eq_span.symm ▸ hy
      rw [show (⟨a • y, hay⟩ : H) = a • (⟨y, hy'⟩ : H) from rfl, map_smul, smul_eq_mul, mul_smul,
        ihy hy', smul_lie]
  refine ⟨π, fun v => ?_, fun m hm => ?_, fun x m => ?_, fun j m => ?_, fun j m => ?_,
    fun i => ⟨b.sl2 i, hB i⟩⟩
  · obtain ⟨z, hz⟩ := TensorProduct.mk_surjective ℂ⟦X⟧ W.space ℂ
      (fun a => ⟨C a, constantCoeff_C a⟩) (χ.symm (ψ v))
    refine ⟨z, ?_⟩
    change ψ.symm (χ ((1 : ℂ) ⊗ₜ[ℂ⟦X⟧] z)) = v
    rw [show (1 : ℂ) ⊗ₜ[ℂ⟦X⟧] z = χ.symm (ψ v) from hz, χ.apply_symm_apply, ψ.symm_apply_apply]
  · have h0 : (1 : ℂ) ⊗ₜ[ℂ⟦X⟧] m = 0 := χ.injective (ψ.symm.injective (by
      rw [map_zero, map_zero]
      exact hm))
    let u := Module.Free.chooseBasis ℂ⟦X⟧ W.space
    have hd : ∀ l, constantCoeff (u.repr m l) = 0 := fun l => by
      have := congrArg (fun z => (Algebra.TensorProduct.basis ℂ u).repr z l) h0
      simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using this
    choose r hr using fun l => X_dvd_iff.2 (hd l)
    refine ⟨∑ l, r l • u l, ?_⟩
    conv_lhs => rw [← u.sum_repr m]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hr l, mul_smul]
  · revert m
    have hext : ∀ m ∈ ⨆ μ, W.weightSpace μ,
        π ((h.fromOther W).H x m) = ⁅(x : g), π m⁆ := by
      intro m hm
      induction hm using Submodule.iSup_induction' with
      | mem μ v hv =>
        change π (cartanAction φ W x v) = _
        rw [cartanAction_apply, W.weightScalar_apply _ hv, map_smulₛₗ, constantCoeff_C]
        exact hweight μ v hv x
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, lie_add]
    exact fun m => hext m (W.iSup_weightSpace.symm ▸ Submodule.mem_top)
  · obtain ⟨i, rfl⟩ := e.surjective j
    refine ψ.injective ?_
    rw [hψ.map_e]
    change ψ (ψ.symm (χ ((1 : ℂ) ⊗ₜ[ℂ⟦X⟧] W.E (e.symm (e i)) m))) =
      ⁅D.lieE ℂ i, ψ (ψ.symm _)⁆
    rw [e.symm_apply_apply, ψ.apply_symm_apply, ψ.apply_symm_apply]
    exact hχE i ((1 : ℂ) ⊗ₜ m)
  · obtain ⟨i, rfl⟩ := e.surjective j
    refine ψ.injective ?_
    rw [hψ.map_f]
    change ψ (ψ.symm (χ ((1 : ℂ) ⊗ₜ[ℂ⟦X⟧] W.F (e.symm (e i)) m))) =
      ⁅D.lieF ℂ i, ψ (ψ.symm _)⁆
    rw [e.symm_apply_apply, ψ.apply_symm_apply, ψ.apply_symm_apply]
    exact hχF i ((1 : ℂ) ⊗ₜ m)

end Bridge.HadicWeight
