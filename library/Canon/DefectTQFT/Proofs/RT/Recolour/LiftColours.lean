/-
Decorated cobordisms with colours lifted along a full functor.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Lifting the colours of decorated cobordisms

Let `G : B ⥤ C` be full and strict on objects and `s` a section of it on objects.  A cobordism
coloured by `C` between carried surfaces whose marks have colours chosen by `s` is carried from
one coloured by `B`: a ribbon takes the chosen colour and the morphism of a coupon a preimage.

## Main definitions

* `DefectTQFT.RT.Recolour.liftBoundary s A`: the boundary with the chosen colours.
* `DefectTQFT.RT.Recolour.liftDiagram`: the diagram with chosen colours of the ribbons.

## Main results

* `DefectTQFT.RT.Recolour.exists_lift_of_section`: cobordisms lift, marks allowed.
* `DefectTQFT.RT.Recolour.mapSpaceFigure_liftDiagram`: a lifted diagram is carried back.
-/

open CategoryTheory MonoidalCategory DGGPR Set RibbonGraphB
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsStrictOnObjects mapPt mapSpaceFigure mapFigure)

noncomputable section

universe v u v' u'

namespace DefectTQFT.RT.Recolour

variable {B : Type u} {C : Type u'}

/-- A boundary with chosen colours over its colours. -/
def liftBoundary (s : C → B) (A : Boundary C) : Boundary B where
  pts := (fun a => (a.1, a.2.1, s a.2.2.1, a.2.2.2)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

variable [Category.{v} B] [Category.{v'} C] {G : B ⥤ C}

/-- The chosen colours lie over the colours. -/
theorem mapPt_liftBoundary {s : C → B} (hs : ∀ c, G.obj (s c) = c) (A : Boundary C) :
    A.pts = mapPt G '' (liftBoundary s A).pts := by
  rw [liftBoundary, image_image]
  simp only [mapPt, hs, Prod.mk.eta, image_id']

variable [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C]
  [G.Full]

/-- A diagram with chosen colours of the ribbons over their colours and preimages at the
coupons; a free ribbon is coloured as its point. -/
def liftDiagram (hG : IsStrictOnObjects G) {A A₀ : Boundary C} (D : Diagram A A₀)
    (col : Fin D.graph.ribbons → B) (hcol : ∀ r, G.obj (col r) = D.colouring.ribbon r)
    {A' A₀' : Boundary B} (hA : A.pts = mapPt G '' A'.pts) (hA₀ : A₀.pts = mapPt G '' A₀'.pts)
    (hfree : ∀ b, D.graph.IsFree b → ∀ top, ∀ a ∈ (if top then A₀' else A').pts,
      (a.1.1, a.1.2, level top) = D.strand b.1 (level b.2) → col b.1 = a.2.2.1) :
    Diagram A' A₀' where
  graph := D.graph
  colouring := ⟨col, fun c => G.preimage
    (eqToHom ((hG.obj_baseColour D.graph col c false).trans
        (congrArg (D.graph.baseColour · c false) (funext hcol))) ≫ D.colouring.coupon c ≫
      eqToHom ((hG.obj_baseColour D.graph col c true).trans
        (congrArg (D.graph.baseColour · c true) (funext hcol))).symm)⟩
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top
    · exact D.boundary_covered false _ (hA.symm.subset (mem_image_of_mem _ ha))
    · exact D.boundary_covered true _ (hA₀.symm.subset (mem_image_of_mem _ ha))
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, -, hd, hv⟩ := D.free_end b hb
    cases top
    · obtain ⟨a', ha', rfl⟩ := hA.subset ha
      exact ⟨false, a', ha', hfree b hb false a' ha' hv.1.symm, hd, hv⟩
    · obtain ⟨a', ha', rfl⟩ := hA₀.subset ha
      exact ⟨true, a', ha', hfree b hb true a' ha' hv.1.symm, hd, hv⟩

/-- A lifted diagram is carried to the figure of the diagram. -/
theorem mapSpaceFigure_liftDiagram (hG : IsStrictOnObjects G) {A A₀ : Boundary C}
    (D : Diagram A A₀) (col : Fin D.graph.ribbons → B)
    (hcol : ∀ r, G.obj (col r) = D.colouring.ribbon r) {A' A₀' : Boundary B}
    (hA : A.pts = mapPt G '' A'.pts) (hA₀ : A₀.pts = mapPt G '' A₀'.pts)
    (hfree : ∀ b, D.graph.IsFree b → ∀ top, ∀ a ∈ (if top then A₀' else A').pts,
      (a.1.1, a.1.2, level top) = D.strand b.1 (level b.2) → col b.1 = a.2.2.1) :
    mapSpaceFigure G (liftDiagram hG D col hcol hA hA₀ hfree).figure = D.figure := by
  have hbase : ∀ c top, G.obj (D.graph.baseColour col c top) =
      D.graph.baseColour D.colouring.ribbon c top := fun c top =>
    (hG.obj_baseColour D.graph col c top).trans
      (congrArg (D.graph.baseColour · c top) (funext hcol))
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, x, hx, a, ha, b, hb, c, congrArg (fun X => (D.strand r x, _, _, X)) (hcol r)⟩
  · rintro ⟨r, x, hx, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩,
      congrArg (fun X => (D.strand r x, _, _, X)) (hcol r)⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨c, Prod.ext rfl ?_⟩
    change _ = Arrow.mk (G.map (G.preimage _))
    refine ((congrArg Arrow.mk (G.map_preimage _)).trans ?_).symm
    exact Arrow.ext (hbase c false) (hbase c true) rfl
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨c, rfl⟩, Prod.ext rfl ?_⟩
    change Arrow.mk (G.map (G.preimage _)) = _
    refine (congrArg Arrow.mk (G.map_preimage _)).trans ?_
    exact Arrow.ext (hbase c false) (hbase c true) rfl

/-- **Cobordisms lift, marks allowed**, when every mark has the chosen colour over its image. -/
theorem exists_lift_of_section (hG : IsStrictOnObjects G) {s : C → B}
    (hs : ∀ c, G.obj (s c) = c) {S T : DecoratedSurface B}
    (hS : ∀ p ∈ S.marks, p.colour = s (G.obj p.colour))
    (hT : ∀ p ∈ T.marks, p.colour = s (G.obj p.colour))
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks)
    (M : DecoratedCobordism (surfaceWith G S A hA) (surfaceWith G T A' hA')) :
    ∃ N : DecoratedCobordism S T, (cobordism hG N hA hA').IsDiffeomorphic M := by
  let D' := liftDiagram hG M.graph.diagram
    (fun r => s (M.graph.diagram.colouring.ribbon r)) (fun r => hs _)
    (mapPt_liftBoundary hs M.graph.bottom) (mapPt_liftBoundary hs M.graph.top) (by
      intro b hb top a ha he
      obtain ⟨top', a', ha', hc, -, hv⟩ := M.graph.diagram.free_end b hb
      have hpt : (a'.1.1, a'.1.2, level top') = (a.1.1, a.1.2, level top) :=
        hv.1.symm.trans he.symm
      simp only [Prod.mk.injEq] at hpt
      obtain rfl := RibbonGraphB.Diagram.level_inj hpt.2.2
      cases top'
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        rw [show a' = a₀ from M.graph.bottom.position_injective _ ha' _ ha₀
          (Prod.ext hpt.1 hpt.2.1)] at hc
        exact congrArg s hc
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        rw [show a' = a₀ from M.graph.top.position_injective _ ha' _ ha₀
          (Prod.ext hpt.1 hpt.2.1)] at hc
        exact congrArg s hc)
  let N : DecoratedCobordism S T :=
    ⟨M.toBordismB,
      { bottom := liftBoundary s M.graph.bottom
        top := liftBoundary s M.graph.top
        diagram := D'
        nhd := M.graph.nhd
        chart := M.graph.chart
        isOpen_nhd := M.graph.isOpen_nhd
        support_subset_nhd := M.graph.support_subset_nhd
        contMDiffOn_chart := M.graph.contMDiffOn_chart
        injOn_chart := M.graph.injOn_chart
        preservesAt_chart := M.graph.preservesAt_chart
        bottom_end := by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨p, hp, h, hc, hrest⟩ := M.graph.bottom_end a ha
          obtain ⟨q, hq, rfl⟩ := hA.le hp
          exact ⟨q, hq, h, ((congrArg s hc).trans (hS q hq).symm), hrest⟩
        marks_bottom := fun q hq => by
          obtain ⟨a, ha, h, hc, hrest⟩ := M.graph.marks_bottom _ (hA.ge (mem_image_of_mem _ hq))
          exact ⟨_, mem_image_of_mem _ ha, h, ((congrArg s hc).trans (hS q hq).symm), hrest⟩
        top_end := by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨p, hp, h, hc, hrest⟩ := M.graph.top_end a ha
          obtain ⟨q, hq, rfl⟩ := hA'.le hp
          exact ⟨q, hq, h, ((congrArg s hc).trans (hT q hq).symm), hrest⟩
        marks_top := fun q hq => by
          obtain ⟨a, ha, h, hc, hrest⟩ := M.graph.marks_top _ (hA'.ge (mem_image_of_mem _ hq))
          exact ⟨_, mem_image_of_mem _ ha, h, ((congrArg s hc).trans (hT q hq).symm), hrest⟩ },
      M.weight⟩
  refine ⟨N, Diffeomorph.refl _ _ _, ?_, ?_, rfl⟩
  · exact ⟨fun x => M.toBordismB.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩
  · refine (BordismFigure.map_id_eq _).trans ?_
    change (⨆ h, _) = ⨆ h, _
    refine iSup_congr fun h => congrArg (Figure.image _ _) ?_
    exact congrArg (fun F : Figure C => (({z ∈ F.1 | z.1 ∈ openCube}, F.2) : Figure C))
      ((figure_diagram hG D' rfl rfl).trans (mapSpaceFigure_liftDiagram hG _ _ _ _ _ _))

end DefectTQFT.RT.Recolour

end
