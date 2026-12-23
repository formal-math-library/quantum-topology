/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Spanning
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Tubes

/-!
# Bridged vectors in one connected filling

In a theory of a modular category the carried vector of a filling over the point of a surface,
whatever its components, is a combination of vectors of coloured graphs in a given connected
filling of that surface whose boxes miss those of a given graph there.

## Main results

* `ShortProofs.SurgeryHQFT.act_bridgedVector_mem_span_off`: the combination.
* `ShortProofs.SurgeryHQFT.bridgedSpan_le_span_off`: the span.
-/

open Set Function CategoryTheory TensorCat DGGPR HQFT DefectTQFT
open FieldTheoryResults.SurgeryHQFT DefectTQFT.MappingCylinder

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))
  {X : Type v'} [TopologicalSpace X] {x : X}

include hθ hD in
/-- **A carried bridged vector is a combination of vectors in one connected filling**, off the
boxes of a given graph there. -/
theorem act_bridgedVector_mem_span_off {V : XCobordism.{0} X x 2} [ConnectedSpace V.W]
    [IsEmpty V.base₀.M] [Nonempty V.base₁.M]
    (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ V.base₁.M ℝ 1))
    (hL : (toClosedSurface V.xBase₁).IsLagrangianB L) (Γ₀ : RibbonGraph V.toCobordism) (n : ℤ)
    (R : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (e : R.surface.Iso (forgetSurface (⟨V.xBase₁, L, hL⟩ : ExtendedXSurface X x))) :
    (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act e
        (bridgedVector Z.isGraphTQFT.1 hfin R) ∈
      Submodule.span k (offVectors Z (E := ⟨toClosedSurface V.xBase₁, L, hL⟩)
        (baseOutlet V) Γ₀ n) := by
  classical
  have : IsEmpty R.toFilling.bare.base₀.M := R.toFilling.isEmpty₀
  let E : BordismB.ExtendedSurface := ⟨toClosedSurface V.xBase₁, L, hL⟩
  have : Nonempty E.surface.carrier := ‹Nonempty V.base₁.M›
  let g := rtIso (C := A) e
  let M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A)
      (DecoratedSurface.ofExtended E) := (bridgedCobordism R).relabelOut g
  have hvec : (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act e
      (bridgedVector Z.isGraphTQFT.1 hfin R) = DefectTQFT.fillingVector Z.map Z.unit M :=
    (LinearMap.congr_fun (congrArg (fun f => (Z.unit.hom ≫ f).hom)
      (map_relabelOut Z.isGraphTQFT.1 (bridgedCobordism R) g)) (1 : k)).symm
  rw [hvec]
  let γ := fillingColours R.toFilling
  have hfig : M.graph.figure = γ.figure :=
    γ.figure_toDecorated (baseOutlet R.toFilling.bare) R.lagrangian R.isLagrangian R.weight
  have : Nonempty M.toBordismB.carrier :=
    ⟨M.toBordismB.outEnd (Classical.arbitrary E.surface.carrier)⟩
  -- the graph read over a point, then in a connected filling
  obtain ⟨B, hB⟩ := exists_basepoints E.surface
  obtain ⟨Γ₁, γ₁, hγ₁, -⟩ := exists_sameBoxes (U' := bareOfBordism M.toBordismB B hB) γ
    (j := fun p => p) contMDiff_id injective_id fun z =>
      (toOrientation_bareOfBordism (C := A) (V := M.toBordismB) (hB := hB)).symm ▸
        M.toBordismB.orientation.preservesAt_id z
  obtain ⟨W₀, c, hW₀, _, ⟨Γ', γ', T', n', -, hT', rfl⟩, hc⟩ :=
    exists_connected_boxedVector hθ hD Z (E := E) (B := B) (hB := hB)
      (x := DefectTQFT.fillingVector Z.map Z.unit M) ⟨Γ₁, γ₁, M.graph, M.weight, subset_univ _,
        hfig.trans (hγ₁.trans (BordismFigure.map_id_eq _)).symm, rfl⟩
  refine (congrArg (· ∈ Submodule.span k _) hc).mpr (Submodule.smul_mem _ _ ?_)
  have : ConnectedSpace (bareOfBordism W₀ B hB).W := hW₀
  let O' : Outlet (bareOfBordism W₀ B hB) E.surface := bordismOutlet
  obtain ⟨T'', hT'', -⟩ := exists_carried (R := (DecoratedSurface.empty : DecoratedSurface A))
    (R' := DecoratedSurface.ofExtended E) (W' := extendedOutletBordism A O') rfl rfl rfl rfl T'
    (j := fun p => p) isOpen_univ (subset_univ _) contMDiffOn_id (injOn_id _) fun p _ _ => by
      show W₀.orientation.PreservesAt (bareOfBordism W₀ B hB).orientation.toOrientation _ p
      exact (toOrientation_bareOfBordism (C := A) (V := W₀) (hB := hB)).symm ▸
        W₀.orientation.preservesAt_id p
  have key := fillingVector_mem_span_off hθ hD Z (baseOutlet V) Γ₀ n O' γ' T''
    (hT''.trans ((BordismFigure.map_id_eq _).trans hT')) n'
  refine (congrArg (· ∈ Submodule.span k _) ?_).mp key
  refine congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k)) ?_
  refine Z.isGraphTQFT.1.map_congr _ _ ⟨Diffeomorph.refl _ _ _, ⟨fun p => ?_,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, rfl⟩
  · show (bareOfBordism W₀ B hB).orientation.toOrientation.PreservesAt W₀.orientation _ p
    exact (toOrientation_bareOfBordism (C := A) (V := W₀) (hB := hB)).symm ▸
      W₀.orientation.preservesAt_id p
  · exact (BordismFigure.map_id_eq _).trans (hT''.trans (BordismFigure.map_id_eq _))

include hθ hD in
/-- **The span of the bridged vectors lies in that of one connected filling.** -/
theorem bridgedSpan_le_span_off {V : XCobordism.{0} X x 2} [ConnectedSpace V.W]
    [IsEmpty V.base₀.M] [Nonempty V.base₁.M]
    (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ V.base₁.M ℝ 1))
    (hL : (toClosedSurface V.xBase₁).IsLagrangianB L) (Γ₀ : RibbonGraph V.toCobordism) (n : ℤ) :
    bridgedSpan Z.isGraphTQFT.1 hfin (⟨V.xBase₁, L, hL⟩ : ExtendedXSurface X x) ≤
      Submodule.span k (offVectors Z (E := ⟨toClosedSurface V.xBase₁, L, hL⟩)
        (baseOutlet V) Γ₀ n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨R, e, rfl⟩
  exact act_bridgedVector_mem_span_off hθ hD Z hfin L hL Γ₀ n R e

end ShortProofs.SurgeryHQFT

end
