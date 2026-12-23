/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Avoid
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Boxed
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.LocalTheory
import Canon.DGGPR.Proofs.Spanning.Finger.Move

/-!
# One connected filling spans off given boxes

In a theory of a modular category the vector of a coloured graph in a connected filling of a
non-empty surface is a combination, at any given weight, of vectors of coloured graphs in any
other connected filling whose boxes miss those of a given graph there.

## Main results

* `ShortProofs.SurgeryHQFT.boxedVectors_subset_span_off`: boxes moved off those of a graph.
* `ShortProofs.SurgeryHQFT.fillingVector_mem_span_off`: the span at one weight.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR Set Function HQFT DefectTQFT
open FieldTheoryResults.SurgeryHQFT

noncomputable section

universe w v' v'' v u

namespace ShortProofs.SurgeryHQFT

section Boxes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : BordismB.ExtendedSurface} {B : Set E.surface.carrier}
  {hB : ∀ m : E.surface.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m}
  {V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}
  {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- The boxed vectors are those of boxes off the boxes of a given graph. -/
theorem boxedVectors_subset_span_off (hfun : IsGraphFunctor obj map μ u)
    (Γ₀ : RibbonGraph (bareOfBordism V B hB).toCobordism) :
    boxedVectors map u B hB V univ ⊆ boxedVectors map u B hB V (boxSet Γ₀)ᶜ := by
  rintro _ ⟨Γ, γ, T, n, -, hT, rfl⟩
  obtain ⟨Φ, L, hΦ, hL, hLi, hfix, hoff⟩ :
      ∃ (Φ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier) (L : Set V.carrier),
        (bareOfBordism V B hB).orientation.toOrientation.Preserves
          (bareOfBordism V B hB).orientation.toOrientation Φ ∧
        IsCompact L ∧ L ⊆ (𝓡∂ (2 + 1)).interior V.carrier ∧ (∀ x ∉ L, Φ x = x) ∧
        ∀ x ∈ Γ.support, Φ x ∉ boxSet Γ₀ := exists_move_off Γ₀ Γ
  rw [toOrientation_bareOfBordism] at hΦ
  have he : CGP.IsBordismEquiv V V Φ := isBordismEquiv_of_eq_off Φ hΦ hL hLi hfix
  obtain ⟨Γ₁, γ₁, hγ₁, -, hsupp⟩ := exists_map_boxes (V' := bareOfBordism V B hB) γ (j := Φ)
    isOpen_univ (subset_univ _) Φ.contMDiff.contMDiffOn Φ.injective.injOn fun z _ _ => by
      rw [toOrientation_bareOfBordism]
      exact hΦ z
  obtain ⟨Γ₂, γ₂, hγ₂, -, hΓ₂⟩ := exists_narrow γ₁
    (isCompact_boxSet Γ₀).isClosed.isOpen_compl (by
      rw [hsupp]
      rintro _ ⟨p, hp, rfl⟩
      exact hoff p hp)
  obtain ⟨T₂, hT₂, -⟩ := exists_graph_of_colours γ₂
  refine ⟨Γ₂, γ₂, T₂, n, hΓ₂, hT₂, congrArg (fun m => (u.hom ≫ m).hom (1 : k))
    (hfun.map_congr _ _ ⟨Φ, he, ?_, rfl⟩)⟩
  show T.figure.map Φ = T₂.figure
  rw [hT₂, hγ₂, hγ₁, hT]
  rfl

/-- Coloured pieces carried to the same manifold with an equal orientation keep figure and
boxes. -/
theorem exists_sameBoxes {X : Type v'} [TopologicalSpace X] {x : X} {Y : Type v''}
    [TopologicalSpace Y] {y : Y} {U : XCobordism.{0} X x 2} {U' : XCobordism.{0} Y y 2}
    {A : Type u} [Category.{v} A] [MonoidalCategory A] {Γ : RibbonGraph U.toCobordism}
    (γ : GraphColours Γ A) {j : U.W → U'.W}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Injective j)
    (hpres : ∀ z, U.orientation.toOrientation.PreservesAt U'.orientation.toOrientation j z) :
    ∃ (Γ' : RibbonGraph U'.toCobordism) (γ' : GraphColours Γ' A),
      γ'.figure = γ.figure.map j ∧ boxSet Γ' = j '' boxSet Γ := by
  obtain ⟨Γ', γ', h, h', -⟩ := exists_map_boxes (V' := U') γ (j := j) isOpen_univ (subset_univ _)
    hj.contMDiffOn hinj.injOn fun z _ _ => hpres z
  exact ⟨Γ', γ', h, h'⟩

/-- Every manifold has a point chosen in each component. -/
theorem exists_basepoints (F : BordismB.ClosedOrientedManifold 2) :
    ∃ B : Set F.carrier, ∀ m : F.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m := by
  refine ⟨range (Quotient.out (s := connectedComponentSetoid F.carrier)), fun m => ?_⟩
  refine ⟨(ConnectedComponents.mk m).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [← ConnectedComponents.coe_eq_coe']
    exact Quotient.out_eq _
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    rw [← ConnectedComponents.coe_eq_coe'] at hc
    exact congrArg Quotient.out ((Quotient.out_eq c).symm.trans hc)

end Boxes

section Modular

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {E : BordismB.ExtendedSurface}
  {X : Type v'} [TopologicalSpace X] {x : X} {Y : Type v''} [TopologicalSpace Y] {y : Y}

/-- The bordism of an outlet of an extended surface. -/
abbrev extendedOutletBordism (C : Type u) {W : XCobordism.{0} X x 2} {E : BordismB.ExtendedSurface}
    (O : Outlet W E.surface) :
    BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface :=
  O.bordism

/-- The vectors at weight `n` of the graphs in the bordism of an outlet with figures of coloured
pieces whose boxes miss those of a given graph. -/
def offVectors (Z : RTTheory k θ r) {W : XCobordism.{0} X x 2} (O : Outlet W E.surface)
    (Γ₀ : RibbonGraph W.toCobordism) (n : ℤ) : Set (Z.obj (DecoratedSurface.ofExtended E)) :=
  {v | ∃ (Γ : RibbonGraph W.toCobordism) (γ : GraphColours Γ C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.ofExtended E) (extendedOutletBordism C O)),
    Disjoint (boxSet Γ) (boxSet Γ₀) ∧ T.figure = γ.figure ∧
      v = DefectTQFT.fillingVector Z.map Z.unit (⟨extendedOutletBordism C O, T, n⟩ :
        DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E))}

/-- **One connected filling spans off given boxes.**  In a theory of a modular category the
vector of a coloured graph in a connected filling of a non-empty surface lies, at every weight,
in the span of the vectors of coloured graphs in any other connected filling with boxes off
those of a graph given there. -/
theorem fillingVector_mem_span_off (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) [Nonempty E.surface.carrier]
    {W : XCobordism.{0} X x 2} [ConnectedSpace W.W] (O : Outlet W E.surface)
    (Γ₀ : RibbonGraph W.toCobordism) (n : ℤ) {W' : XCobordism.{0} Y y 2} [ConnectedSpace W'.W]
    (O' : Outlet W' E.surface) {Γ : RibbonGraph W'.toCobordism} (γ : GraphColours Γ C)
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended E) (extendedOutletBordism C O'))
    (hT : T.figure = γ.figure) (m : ℤ) :
    DefectTQFT.fillingVector Z.map Z.unit (⟨extendedOutletBordism C O', T, m⟩ :
        DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E)) ∈
      Submodule.span k (offVectors Z O Γ₀ n) := by
  obtain ⟨G, htrade⟩ := exists_hasTradeLaw hθ hr Z (𝟙_ C)
  obtain ⟨B, hB⟩ := exists_basepoints E.surface
  let V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface :=
    extendedOutletBordism C O
  let V' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface :=
    extendedOutletBordism C O'
  have : ConnectedSpace V.carrier := ‹ConnectedSpace W.W›
  have : ConnectedSpace V'.carrier := ‹ConnectedSpace W'.W›
  -- the graphs read over a point
  obtain ⟨Γ', γ', hγ', -⟩ := exists_sameBoxes (U' := bareOfBordism V' B hB) γ
    (j := fun p => p) contMDiff_id injective_id fun z => by
      rw [toOrientation_bareOfBordism]
      exact V'.orientation.preservesAt_id z
  let γ₀ : GraphColours Γ₀ C := ⟨fun _ => 𝟙_ C, fun _ => 0⟩
  obtain ⟨Γ₀', -, -, hΓ₀'⟩ := exists_sameBoxes (U' := bareOfBordism V B hB) γ₀
    (j := fun p => p) contMDiff_id injective_id fun z => by
      rw [toOrientation_bareOfBordism]
      exact V.orientation.preservesAt_id z
  refine Submodule.span_le.2 ?_ (boxedVectors_subset_span (isLocalTheory hθ hr Z) htrade
    one_ne_zero ((eval_loopExpr_unit hθ).trans (one_smul k _).symm) (V := V)
    (⟨Γ', γ', T, m, subset_univ _, hT.trans (hγ'.trans (BordismFigure.map_id_eq _)).symm, rfl⟩ :
      DefectTQFT.fillingVector Z.map Z.unit (⟨V', T, m⟩ :
        DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E)) ∈
          boxedVectors Z.map Z.unit B hB V' univ))
  intro v hv
  obtain ⟨Γ₁, γ₁, T₁, l, hΓ₁, hT₁, rfl⟩ :=
    boxedVectors_subset_span_off Z.isGraphTQFT.1 Γ₀' hv
  obtain ⟨Γ₂, γ₂, hγ₂, hΓ₂⟩ := exists_sameBoxes (U' := W) γ₁
    (j := fun p => p) contMDiff_id injective_id fun z => by
      rw [toOrientation_bareOfBordism]
      exact V.orientation.preservesAt_id z
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  let M : DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E) := ⟨V, T₁, n⟩
  show (Z.unit.hom ≫ Z.map (DefectTQFT.MappingCylinder.reweight M l)).hom (1 : k) ∈ _
  rw [hc, Linear.comp_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Γ₂, γ₂, T₁, ?_, ?_, rfl⟩)
  · rw [hΓ₂]
    exact disjoint_left.2 fun p ⟨q, hq, e⟩ h₀ =>
      hΓ₁ hq (hΓ₀'.ge ⟨p, h₀, e.symm⟩)
  · exact hT₁.trans (hγ₂.trans (BordismFigure.map_id_eq _)).symm

end Modular

end ShortProofs.SurgeryHQFT

end
