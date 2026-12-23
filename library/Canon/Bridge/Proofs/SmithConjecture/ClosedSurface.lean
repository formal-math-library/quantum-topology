/-
A closed incompressible surface in a periodic exterior with a parabolic representation.
-/
import Canon.Lemmas.CharacterVariety.PeriodicProjective
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The closed surface of a periodic exterior with a parabolic representation

Let `M` be a compact 3-manifold bounded by a torus, with base point on the boundary, `p` a prime,
`m` in `π₁ M` and `φ` a homomorphism to `ℤ/p` with `φ m = 1` whose kernel is the normal closure
of `m ^ p`.  If `π₁ M` has a non-commutative representation in `SL₂(ℂ)` modulo `± 1` that sends
`m` and the peripheral elements to parabolic ones, then the action on the p-adic tree has no
fixed vertex and the boundary is labelled by one, so a non-empty incompressible closed surface
exists.

## Main results

* `SmithConjecture.nonempty_boundaryLabelling_of_fixed`: the labelling of a torus by a vertex.
* `SmithConjecture.exists_closed_surface_of_parabolic`: the surface.
-/

noncomputable section

open Set Metric Matrix
open scoped Manifold ContDiff

namespace SmithConjecture

/-- A path connected subset whose fundamental group fixes a vertex is labelled. -/
theorem nonempty_boundaryLabelling_of_fixed {N : Type*} [TopologicalSpace N] {W : Set N}
    [PathConnectedSpace W] {x₀ : W} {V : Type*} [MulAction (FundamentalGroup N (x₀ : N)) V]
    {v : V} (hv : ∀ a, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) x₀ a • v = v) :
    Nonempty (Canon.Labelling (fun (g : FundamentalGroup N (x₀ : N)) (w : V) => g • w) W) := by
  let back : ∀ z, z ∈ W → Path.Homotopic.Quotient z (x₀ : N) := fun z hz =>
    .mk (((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).map continuous_subtype_val).symm)
  refine ⟨⟨fun z hz p => (FundamentalGroup.fromPath (p.trans (back z hz)))⁻¹ • v, ?_, ?_⟩⟩
  · intro z hz g p
    show _ • v = g⁻¹ • ((FundamentalGroup.fromPath (p.trans (back z hz)))⁻¹ • v)
    rw [← mul_smul, ← _root_.mul_inv_rev]
    congr 2
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  · intro z w hz hw p η hη
    let η' : Path (⟨z, hz⟩ : W) ⟨w, hw⟩ :=
      { toFun := fun t => ⟨η t, hη t⟩, source' := by simp, target' := by simp }
    let u := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) x₀
      (FundamentalGroup.fromPath (.mk ((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).trans
        (η'.trans (PathConnectedSpace.somePath x₀ ⟨w, hw⟩).symm))))
    have key : FundamentalGroup.fromPath ((p.trans (.mk η)).trans (back w hw)) =
        u * FundamentalGroup.fromPath (p.trans (back z hz)) := by
      rw [FundamentalGroup.mul_def]
      have hmap : u = FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk
            ((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).map continuous_subtype_val)).trans
            ((Path.Homotopic.Quotient.mk η).trans (back w hw))) := by
        show FundamentalGroup.fromPath (.mk (Path.map _ continuous_subtype_val)) = _
        rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans]
        rfl
      rw [hmap]
      congr 1
      simp only [Path.Homotopic.Quotient.trans_assoc]
      congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc (back z hz),
        show (back z hz).trans (Path.Homotopic.Quotient.mk _) = Path.Homotopic.Quotient.refl z from
          Path.Homotopic.Quotient.symm_trans (.mk _),
        Path.Homotopic.Quotient.refl_trans]
    show _ • v = _ • v
    rw [key, _root_.mul_inv_rev, mul_smul]
    congr 1
    rw [inv_smul_eq_iff]
    exact (hv _).symm

/-- **The closed surface of the parabolic obstruction.** -/
theorem exists_closed_surface_of_parabolic {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hT : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus))
    {b : Canon.manifoldBoundary 3 M} {m : FundamentalGroup M (b : M)} {p : ℕ} (hp : p.Prime)
    {φ : FundamentalGroup M (b : M) →* Multiplicative (ZMod p)}
    (hφm : φ m = Multiplicative.ofAdd 1) (hker : φ.ker = Subgroup.normalClosure {m ^ p})
    {Q : Type*} [Group Q] (q : SpecialLinearGroup (Fin 2) ℂ →* Q)
    (hq : ∀ A, q A = 1 ↔ A = 1 ∨ A = -1) (ρ : FundamentalGroup M (b : M) →* Q)
    (hρ : ∀ g, ρ g ∈ q.range)
    (ht : ∀ A, q A = ρ m → Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2)
    (hper : ∀ a A, q A = ρ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 M, M)) b a) →
      Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2)
    (hne : ∃ x y, ¬ Commute (ρ x) (ρ y)) :
    ∃ S : Set M, Canon.IsSmoothTwoSidedSurface S ∧ S.Nonempty ∧
      S ∩ Canon.manifoldBoundary 3 M = ∅ ∧ ¬ Canon.IsCompressibleSurface S ∧
      Canon.IsPi1Injective S ∧
      ∀ x ∈ S,
        (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ Canon.BoundsBall (connectedComponentIn S x)) ∧
        ¬ Canon.IsBoundaryParallel (connectedComponentIn S x) := by
  obtain ⟨φT⟩ := id hT
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace (Canon.manifoldBoundary 3 M) :=
    φT.symm.surjective.pathConnectedSpace φT.symm.continuous
  have := Canon.locallyPathConnectedSpace_of_modelWithCorners (N := M) (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Group.FG (FundamentalGroup M (b : M)) := Canon.fundamentalGroup_fg (𝓡∂ 3)
  obtain ⟨K, O, hO, f, hadj, hnoInv, hfix, hpair⟩ :=
    CharacterVariety.exists_tree_action_of_parabolic hp hφm hker q hq ρ hρ ht hne
  obtain ⟨e⟩ := Canon.CharacterVariety.nonempty_fundamentalGroup_torus φT b
  set ι := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(Canon.manifoldBoundary 3 M, M)) b
  let c₁ := e.symm (Multiplicative.ofAdd (1, 0))
  let c₂ := e.symm (Multiplicative.ofAdd (0, 1))
  obtain ⟨v, hv⟩ := hpair (ι c₁) (ι c₂) (((Commute.all _ _).map e.symm).map ι) (hper c₁) (hper c₂)
  let act : MulAction (FundamentalGroup M (b : M)) (BruhatTitsB.Vertex O K) :=
    MulAction.compHom (BruhatTitsB.Vertex O K) f
  have hι : ∀ a, ι a • v = v := fun a => by
    refine hv (ι a) ?_
    have ha : a = c₁ ^ (Multiplicative.toAdd (e a)).1 * c₂ ^ (Multiplicative.toAdd (e a)).2 := by
      apply e.injective
      rw [map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact Multiplicative.toAdd.injective (by simp)
    rw [ha, map_mul, map_zpow, map_zpow]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert (ι c₁) {ι c₂})) _)
      (Subgroup.zpow_mem _
        (Subgroup.subset_closure (mem_insert_of_mem (ι c₁) (mem_singleton (ι c₂)))) _)
  obtain ⟨L₀⟩ := nonempty_boundaryLabelling_of_fixed (N := M)
    (W := Canon.manifoldBoundary 3 M) (x₀ := b) (V := BruhatTitsB.Vertex O K) (v := v) hι
  obtain ⟨S, hS, hne', hd, ⟨hc, hinj⟩, hred⟩ :=
    Canon.exists_reduced_surface_of_action (V := BruhatTitsB.Vertex O K) BruhatTitsB.tree_isTree
      (fun g _ _ h => hadj g _ _ h)
      (fun g x y h hxy _ => hnoInv g x ((show f g x = y from hxy).symm ▸ h.symm))
      L₀ (Or.inr rfl) hfix
  exact ⟨S, hS.smooth, hne', hd, hc, hinj, hred⟩

end SmithConjecture
