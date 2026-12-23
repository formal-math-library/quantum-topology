/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Theory
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluedCobordism
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.SphereLine
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.QuantumRepresentation
import Canon.Homfly.GraphBasis.Proofs.Closing.Outside
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.Connected

/-!
# The space of every surface is not zero

The handlebody and its outside glue to the three-sphere, whose number without ribbons is not zero.
So a graph theory of a modular category gives a nonzero space to every connected surface without
marked points, and, spaces of unions being products, to every extended surface.

## Main results

* `ShortProofs.SurgeryHQFT.nontrivial_obj_of_connected`: connected surfaces.
* `ShortProofs.SurgeryHQFT.nontrivial_space`: every extended surface.
-/

open CategoryTheory DGGPR HQFT DefectTQFT FieldTheoryResults.HQFTUnique FieldTheoryResults.SurgeryHQFT Set

noncomputable section

universe v' v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)

include hθ hD in
/-- **The space of a connected surface without marked points is not zero.** -/
theorem nontrivial_obj_of_connected (S : DecoratedSurface C) (hS : S.marks = ∅)
    [ConnectedSpace S.surface.carrier] : Nontrivial (Z.obj S) := by
  obtain ⟨g, φ, hφ⟩ := SkeinStructure.GraphBasis.Model.exists_diffeomorph S.surface
  obtain ⟨L, hL⟩ := BordismB.ClosedOrientedManifold.exists_isLagrangianB
    (SkeinStructure.GraphBasis.Model.surface g)
  obtain ⟨i, -, -⟩ := MappingCylinder.exists_isCylinderOperator Z.isGraphTQFT.1 (S := S)
    (T := DecoratedSurface.ofExtended ⟨SkeinStructure.GraphBasis.Model.surface g, L, hL⟩) φ hφ
    (by rw [hS]; exact image_empty _)
  have := nontrivial_of_ne _ 0 (fillingVector_ne_zero hθ hD Z
    (S := DecoratedSurface.ofExtended ⟨SkeinStructure.GraphBasis.Model.surface g, L, hL⟩) rfl
    (SkeinStructure.GraphBasis.Model.Outside.isGluing_sphere g))
  exact i.toLinearEquiv.toEquiv.nontrivial

variable {X : Type v'} [TopologicalSpace X] {x : X}
  (hfin : ∀ S : DecoratedSurface C, S.marks = ∅ → Module.Finite k (Z.obj S))

include hθ hD in
/-- **The space of every extended surface is not zero.** -/
theorem nontrivial_space (M : ExtendedXSurface X x) :
    Nontrivial ((rtExtended X x Z.isGraphTQFT.1 hfin).space M) := by
  let E := rtExtended X x Z.isGraphTQFT.1 hfin
  -- the Lagrangian subspace does not matter
  have hchange : ∀ (N : XManifold.{0} X x 2) L hL L' hL', Nontrivial (E.space ⟨N, L, hL⟩) →
      Nontrivial (E.space ⟨N, L', hL'⟩) := fun N L hL L' hL' h => by
    obtain ⟨i, -, -⟩ := MappingCylinder.exists_isCylinderOperator Z.isGraphTQFT.1
      (S := rtSurface (C := C) ⟨N, L', hL'⟩) (T := rtSurface ⟨N, L, hL⟩) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (image_empty _)
    exact @Equiv.nontrivial _ _ i.toLinearEquiv.toEquiv h
  suffices h : ∀ (c : ℕ) (N : XManifold.{0} X x 2), Nat.card (ConnectedComponents N.M) = c →
      ∀ L hL, Nontrivial (E.space ⟨N, L, hL⟩) from
    h _ M.toXManifold rfl M.lagrangian M.isLagrangian
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro N hc L hL
  rcases isEmpty_or_nonempty N.M with hN | ⟨⟨p⟩⟩
  · exact (E.unitIso ⟨N, L, hL⟩ hN).toEquiv.nontrivial
  by_cases hall : ∀ q, q ∈ connectedComponent p
  · let S : DecoratedSurface C := rtSurface (⟨N, L, hL⟩ : ExtendedXSurface X x)
    have : ConnectedSpace S.surface.carrier := show ConnectedSpace N.M from
      { toPreconnectedSpace := ⟨(eq_univ_of_forall hall : connectedComponent p = univ) ▸
          isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
    exact nontrivial_obj_of_connected hθ hD Z S rfl
  obtain ⟨q, hq⟩ := not_forall.1 hall
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) N.M
  have : DiscreteTopology (ConnectedComponents N.M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents N.M) := finite_of_compact_of_discrete
  let V : TopologicalSpace.Opens N.M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  have hV : IsClosed (V : Set N.M) := isClosed_connectedComponent
  have hcard : ∀ (U : TopologicalSpace.Opens N.M) (hU : IsClosed (U : Set N.M)) (b : N.M),
      b ∉ U → Nat.card (ConnectedComponents (restrictManifold N U hU).M) < c := fun U hU b hb =>
    hc ▸ card_connectedComponents_piece_lt U.2.isOpenEmbedding_subtypeVal
      (Subtype.range_coe.symm ▸ hU) (fun h => hb (Subtype.range_coe.le h))
  obtain ⟨L₁, hL₁⟩ := BordismB.ClosedOrientedManifold.exists_isLagrangianB
    (toClosedSurface (restrictManifold N V hV))
  obtain ⟨L₂, hL₂⟩ := BordismB.ClosedOrientedManifold.exists_isLagrangianB
    (toClosedSurface (restrictManifold N ⟨(V : Set N.M)ᶜ, hV.isOpen_compl⟩
      (isClosed_compl_iff.2 V.2)))
  have h₁ := ih _ (hcard V hV q hq) (restrictManifold N V hV) rfl L₁ hL₁
  have h₂ := ih _ (hcard _ (isClosed_compl_iff.2 V.2) p fun h =>
    (show p ∉ connectedComponent p from h) mem_connectedComponent)
    (restrictManifold N ⟨(V : Set N.M)ᶜ, hV.isOpen_compl⟩ (isClosed_compl_iff.2 V.2)) rfl L₂ hL₂
  let D₀ := unionData ⟨_, L₁, hL₁⟩ ⟨_, L₂, hL₂⟩ (restrictUnion N V hV)
  have := h₁
  have := h₂
  exact hchange N _ _ L hL (E.tensorIso D₀).toEquiv.nontrivial

end ShortProofs.SurgeryHQFT

end
