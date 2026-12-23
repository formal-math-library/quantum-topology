/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure

/-!
# The dual graph in a manifold without boundary

In a bordism without boundary a regular system without free faces has its dual graph as a ribbon
graph of the oriented manifold.

## Main results

* `DefectTQFT.TetraSystem.DualData.exists_inManifold`: the graph.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB BordismB DGGPR
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}

/-- The bordism between empty surfaces of a bordism without boundary. -/
@[reducible]
private def closedBordism (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) :
    BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface :=
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  { carrier := V.carrier
    compactSpace := V.compactSpace
    orientation := V.orientation
    inCollar := isEmptyElim
    outCollar := isEmptyElim
    isLocalDiffeomorph_inCollar := isEmptyElim
    injective_inCollar := isEmptyElim
    preserves_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := isEmptyElim
    injective_outCollar := isEmptyElim
    reverses_outCollar := isEmptyElim
    disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p
    boundary_eq := by
      simp only [image_eq_empty.2 (eq_empty_of_isEmpty _), union_empty]
      exact hB }

/-- **The dual graph in a manifold without boundary** is a ribbon graph of the manifold. -/
theorem DualData.exists_inManifold [Nonempty V.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hT : T.IsRegular)
    (hfree : ∀ a, T.mate a ≠ none) (d : T.DualData C) :
    ∃ G : InManifold C V.orientation, G.figure = d.innerFigure := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  let W := closedBordism (C := C) hB
  let T₀ : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier) := T
  let d₀ : T₀.DualData C := d
  have hd : d₀.MarksMatch :=
    ⟨fun a ha => absurd ha (hfree a), fun p _ => isEmptyElim p.pt, fun p _ => isEmptyElim p.pt⟩
  have hT₀ : T₀.IsRegular :=
    ⟨hT.chart_regular, hT.sew_regular, fun a ha => absurd ha (hfree a)⟩
  obtain ⟨Γ, hΓ, -⟩ := (d₀.ribbons hT₀ hd).exists_cobordismGraph
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty := ⟨W, Γ, 0⟩
  have : Nonempty X.toBordismB.carrier := ‹Nonempty V.carrier›
  obtain ⟨G, hG⟩ := X.exists_hasClosedGraph
  exact ⟨G, hG.trans (hΓ.trans (d₀.figure_ribbons hT₀ hd))⟩

end DefectTQFT.TetraSystem

end
