import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reorient
import Canon.Lemmas.StringNet.StateReorient

/-!
# Operators of the cylinder for other orientations of the edges

The state space of a cell decomposition is written with an orientation of its edges, and the spaces
for two orientations are canonically isomorphic.  The isomorphisms carry the operators of the
cylinder to operators of the cylinder.

## Main results

* `BordismPresentation.StringNets.IsRealisation.comp_reorient`: the comparison of normal forms with
  string nets does not depend on the orientation.
* `BordismPresentation.StringNets.isCylinderOperator_stateReorient_iff`: the operator of the
  cylinder for other orientations.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet Filter Topology
open Set hiding inclusion
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

/-- **The comparison of normal forms with string nets does not depend on the orientation of the
edges.** -/
theorem IsRealisation.comp_reorient (o₁ : _root_.StringNet.Orientation M)
    {Φ : _root_.StringNet.space k C M o₁ base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ}
    (hΦ : IsRealisation k Δ o₁ Φ) :
    IsRealisation k Δ o (Φ ∘ₗ (_root_.StringNet.reorient k M o o₁ base.1).toLinearMap) := by
  intro X ψ G hG
  have hC : IsUnitCentral C := isUnitCentral_of_isSphericalFusion k
  obtain ⟨χ, hχ⟩ := exists_invariant (k := k) hC Δ o₁
  obtain ⟨Φ₀, hΦ₀⟩ := exists_realisationEquiv (k := k) (C := C) Δ o₁
  rw [hΦ.unique hΦ₀]
  refine netClass_eq_of_isNormalAt Φ₀ hC hΦ₀ χ (fun G z => hχ G fun _ => z) ?_
  filter_upwards [eventually_isNormalAt (k := k) hC hG,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η h hη
  exact h.reorient hη o₁

variable [CharZero k]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ' : CellDecomposition σ M' base'}
  {o' : _root_.StringNet.Orientation M'}
  {f : _root_.StringNet.stateSpace k C M o base →ₗ[k] _root_.StringNet.stateSpace k C M' o' base'}

/-- **The operators of the cylinder for other orientations of the edges** are the same operators,
written in the state spaces for those orientations. -/
theorem isCylinderOperator_stateReorient (hf : IsCylinderOperator k r Dg Δ o Δ' o' f)
    (o₁ : _root_.StringNet.Orientation M) (o₁' : _root_.StringNet.Orientation M') :
    IsCylinderOperator k r Dg Δ o₁ Δ' o₁'
      ((_root_.StringNet.stateReorient k M' o' o₁' base'.1).toLinearMap ∘ₗ f ∘ₗ
        (_root_.StringNet.stateReorient k M o o₁ base.1).symm.toLinearMap) := by
  obtain ⟨π, -, hπ, -, -, -, -, -, hop⟩ := groundSpace_cellDecomposition r Dg Δ o
  obtain ⟨π₁, -, hπ₁, -, -, -, -, -, hop₁⟩ := groundSpace_cellDecomposition r Dg Δ o₁
  obtain ⟨f₁, hf₁, -⟩ := (hop₁ M' o₁' base' Δ').1
  obtain ⟨Φ, hΦ⟩ := exists_realisationEquiv (k := k) (C := C) Δ o₁
  obtain ⟨Φ', hΦ'⟩ := exists_realisationEquiv (k := k) (C := C) Δ' o₁'
  obtain ⟨Φc', hc'⟩ := exists_closedEquiv_of_realisation Δ' o₁' Φ' hΦ'
  have e := (hop M' o' base' Δ').2 f hf _ (hΦ'.comp_reorient o₁').isDualGraphMap
  have e₁ := (hop₁ M' o₁' base' Δ').2 f₁ hf₁ _ hΦ'.isDualGraphMap
  rw [(hΦ.comp_reorient o₁).eq_of_isDualGraphMap hπ] at e
  rw [hΦ.eq_of_isDualGraphMap hπ₁] at e₁
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => _root_.StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hR := _root_.StringNet.weightedDualGraphMap_comp_stateReorient k M o o₁ base.1 r.1 r.2.2
  have hR' := _root_.StringNet.weightedDualGraphMap_comp_stateReorient k M' o' o₁' base'.1 r.1 r.2.2
  have hcyl := _root_.StringNet.weightedCylinderSum_comp_stateReorient k M' o' o₁' base'.1 base'.2
    r.1 hr r.2.2
  have key : (_root_.StringNet.stateReorient k M' o' o₁' base'.1).toLinearMap ∘ₗ f ∘ₗ
      (_root_.StringNet.stateReorient k M o o₁ base.1).symm.toLinearMap = f₁ := by
    refine _root_.StringNet.eq_of_cylinderStateSum_comp_eq k M' o₁' base'.1 base'.2 ⟨r.1, r.2.1⟩ _ _
      ?_ (cylinderStateSum_comp_cylinderOperator hf₁) (LinearMap.ext fun x => Φc'.injective ?_)
    · rw [← LinearMap.comp_assoc, hcyl, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ f]
      exact congrArg (fun g => _ ∘ₗ g ∘ₗ _) (cylinderStateSum_comp_cylinderOperator hf)
    · obtain ⟨y, rfl⟩ := (_root_.StringNet.stateReorient k M o o₁ base.1).surjective x
      have a := LinearMap.congr_fun e y
      have b := LinearMap.congr_fun e₁ (_root_.StringNet.stateReorient k M o o₁ base.1 y)
      have c := LinearMap.congr_fun hR y
      have c' := LinearMap.congr_fun hR' (f y)
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] at a b c c' ⊢
      have hDg : Dg.1⁻¹ ^ Nat.card V' ≠ 0 := pow_ne_zero _
        (inv_ne_zero (_root_.StringNet.ne_zero_of_sq_smul_id_eq_finsum_dim k Dg.2))
      rw [c']
      refine (LinearMap.congr_fun hc' _).symm.trans (.trans ?_ (LinearMap.congr_fun hc' _))
      refine smul_right_injective _ hDg (a.trans (.trans ?_ b.symm))
      exact congrArg (fun z => Dg.1⁻¹ ^ Nat.card V • inclusion k σ _ (Φ z)) c.symm
  exact key ▸ hf₁

/-- A map of state spaces is the operator of the cylinder exactly when it is so written for other
orientations of the edges. -/
theorem isCylinderOperator_stateReorient_iff (o₁ : _root_.StringNet.Orientation M)
    (o₁' : _root_.StringNet.Orientation M') :
    IsCylinderOperator k r Dg Δ o₁ Δ' o₁'
      ((_root_.StringNet.stateReorient k M' o' o₁' base'.1).toLinearMap ∘ₗ f ∘ₗ
        (_root_.StringNet.stateReorient k M o o₁ base.1).symm.toLinearMap) ↔
      IsCylinderOperator k r Dg Δ o Δ' o' f := by
  refine ⟨fun h => ?_, fun h => isCylinderOperator_stateReorient h o₁ o₁'⟩
  obtain ⟨f₀, hf₀⟩ := exists_isCylinderOperator k r Dg Δ o Δ' o'
  obtain ⟨_, _, -, -, -, -, -, -, hop⟩ := groundSpace_cellDecomposition r Dg Δ o₁
  have e := (hop M' o₁' base' Δ').1.unique (isCylinderOperator_stateReorient hf₀ o₁ o₁') h
  have : f₀ = f := LinearMap.ext fun x =>
    (_root_.StringNet.stateReorient k M' o' o₁' base'.1).injective
      (by simpa using LinearMap.congr_fun e (_root_.StringNet.stateReorient k M o o₁ base.1 x))
  exact this ▸ hf₀

end BordismPresentation.StringNets
