/-
Spin surfaces are built from connected ones.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SpinIso
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.CylinderEnds

/-!
# Spin surfaces are built from connected ones

Every closed oriented surface has a Lagrangian subspace, so a property of spin surfaces that is
invariant under isomorphisms and does not see the Lagrangian subspace, and that passes from a spin
surface to its disjoint union with a connected one, holds for all of them once it holds for the
empty one.

## Main definitions

* `BordismB.ExtendedSpinSurface.withLagrangian S L hL`: the same surface and spin structure with another
  Lagrangian subspace.

## Main results

* `BordismB.ExtendedSpinSurface.exists_spinIso_withLagrangian`
* `BordismB.ExtendedSpinSurface.induction_on_components`
-/

open scoped Manifold ContDiff
open Module Manifold.OrientedFrameBundle AlgebraicTopology

noncomputable section

namespace Manifold.RigidSpinStructure

/-- An empty manifold has at most one spin structure in rigid form. -/
private theorem ext_of_isEmpty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} [IsEmpty M] (q q' : RigidSpinStructure o) : q = q' := by
  obtain ⟨f, _, _, _⟩ := q
  obtain ⟨g, _, _, _⟩ := q'
  obtain rfl : @f = @g := by funext p; exact isEmptyElim p.1.1
  rfl

end Manifold.RigidSpinStructure

namespace BordismB

namespace ExtendedSpinSurface

/-- The spin surface with another Lagrangian subspace. -/
@[reducible]
def withLagrangian (S : ExtendedSpinSurface)
    (L : Submodule ℝ (singularCohomologyB ℝ S.toExtendedSurface.surface.carrier ℝ 1))
    (hL : S.toExtendedSurface.surface.IsLagrangianB L) : ExtendedSpinSurface :=
  ⟨⟨S.toExtendedSurface.surface, L, hL⟩, S.spin⟩

/-- A diffeomorphism that preserves orientations and pulls the spin structure back exactly is an
isomorphism for a suitable Lagrangian subspace of its target. -/
theorem exists_spinIso_withLagrangian {S T : ExtendedSpinSurface}
    (φ : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hφ : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation φ)
    (hs : T.spin.transport.comap (push hφ (φ.contMDiff.of_le (by simp))) = S.spin.transport) :
    ∃ L hL, Nonempty (SpinIso S (T.withLagrangian L hL)) := by
  obtain ⟨βS, hβS, hS⟩ := S.toExtendedSurface.isLagrangian
  obtain ⟨βT, hβT, -⟩ := T.toExtendedSurface.isLagrangian
  have hL : βT.IsLagrangianB (S.toExtendedSurface.lagrangian.comap
      (singularCohomologyB.map ℝ ℝ 1 ⟨φ, φ.continuous⟩)) := by
    rw [← map_comap_map_inEnd_relabelIn_cylinder φ hφ]
    exact ((cylinder _).relabelIn φ hφ).isLagrangianB_pushLagrangian hβS hβT hS
  refine ⟨_, ⟨βT, hβT, hL⟩, ⟨⟨φ, hφ, fun v => ?_, hs⟩⟩⟩
  obtain ⟨c, rfl⟩ := (otherRealCohomologyEquiv S.toExtendedSurface.surface.carrier).surjective v
  show Canon.RealFirstCohomology.map
      (⟨φ.symm, φ.symm.continuous⟩ : C(T.toExtendedSurface.surface.carrier,
        S.toExtendedSurface.surface.carrier)) _ ∈
      Submodule.map (otherRealCohomologyEquiv T.toExtendedSurface.surface.carrier).toLinearMap _ ↔ _
  rw [← otherRealCohomologyEquiv_map, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    Submodule.mem_comap, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show (⟨φ.symm, φ.symm.continuous⟩ : C(T.toExtendedSurface.surface.carrier,
        S.toExtendedSurface.surface.carrier)).comp ⟨φ, φ.continuous⟩ = ContinuousMap.id _
      from ContinuousMap.ext φ.symm_apply_apply,
    singularCohomologyB.map_id, LinearMap.id_apply]

/-- **Induction over the components of a spin surface.**  A property of spin surfaces holds for
all of them when it passes along isomorphisms and to every other Lagrangian subspace, holds for
the empty one, and passes to the disjoint union with a connected one. -/
theorem induction_on_components {P : ExtendedSpinSurface → Prop}
    (hiso : ∀ S T, SpinIso S T → P S → P T) (hlag : ∀ S L hL, P S → P (S.withLagrangian L hL))
    (hempty : P ExtendedSpinSurface.empty)
    (hsum : ∀ C S : ExtendedSpinSurface, ConnectedSpace C.toExtendedSurface.surface.carrier → P S →
      P (C.disjointUnion S)) (S : ExtendedSpinSurface) : P S := by
  suffices H : ∀ M : ClosedOrientedManifold 2, ∀ (L) (hL : M.IsLagrangianB L)
      (q : Manifold.RigidSpinStructure M.orientation), P ⟨⟨M, L, hL⟩, q⟩ from
    H S.toExtendedSurface.surface _ S.toExtendedSurface.isLagrangian S.spin
  refine ClosedOrientedManifold.induction_on_components (fun M N φ hφ hM L hL q => ?_)
    (fun L hL q => ?_) fun C N hC hN L hL q => ?_
  · obtain ⟨L₀, hL₀⟩ := M.exists_isLagrangianB
    have hc : ContMDiff (𝓡 2) (𝓡 2) 1 φ := φ.contMDiff.of_le (by simp)
    obtain ⟨L₁, hL₁, ⟨g⟩⟩ := exists_spinIso_withLagrangian
      (S := ⟨⟨M, L₀, hL₀⟩, Manifold.RigidSpinStructure.comap hφ hc q⟩) (T := ⟨⟨N, L, hL⟩, q⟩)
      φ hφ rfl
    have h := hiso _ _ g (hM L₀ hL₀ (Manifold.RigidSpinStructure.comap hφ hc q))
    exact hlag (⟨⟨N, L₁, hL₁⟩, q⟩ : ExtendedSpinSurface) L hL h
  · have : IsEmpty (ClosedOrientedManifold.empty 2).carrier :=
      ExtendedSurface.isEmpty_surface_empty
    rw [show q = Manifold.RigidSpinStructure.ofIsEmpty _ from
      Manifold.RigidSpinStructure.ext_of_isEmpty q _]
    exact hlag ExtendedSpinSurface.empty L hL hempty
  · obtain ⟨LC, hLC⟩ := C.exists_isLagrangianB
    obtain ⟨LN, hLN⟩ := N.exists_isLagrangianB
    let C₁ : ExtendedSpinSurface := ⟨⟨C, LC, hLC⟩, Manifold.RigidSpinStructure.comap
      (Manifold.Orientation.preserves_inl C.orientation N.orientation) ContMDiff.inl q⟩
    let N₁ : ExtendedSpinSurface := ⟨⟨N, LN, hLN⟩, Manifold.RigidSpinStructure.comap
      (Manifold.Orientation.preserves_inr C.orientation N.orientation) ContMDiff.inr q⟩
    have hq : q = (C₁.disjointUnion N₁).spin := eq_disjointUnion_spin C₁ N₁ rfl rfl
    rw [hq]
    exact hlag (C₁.disjointUnion N₁) L hL (hsum C₁ N₁ hC (hN LN hLN N₁.spin))

end ExtendedSpinSurface

end BordismB

end
