/-
Graphs in bordisms without their invisible parts, and lifts with every part visible.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftColours
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnmarkedGraph
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Bordism
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Diagram

/-!
# Graphs without their invisible parts

Between surfaces without marked points a graph of tagged colours with a pure figure has a graph
with the tags forgotten and one without its invisible parts, and every graph of colours is the
image of one all whose parts are visible.

## Main results

* `FieldTheoryResults.RTDefect.exists_forgetGraph`, `FieldTheoryResults.RTDefect.exists_eraseGraph`.
* `FieldTheoryResults.RTDefect.exists_visibleGraph`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open FieldTheoryResults.RTDefect.Tagged (forget eraseFigure eraseSpace keptFigure IsPureFigure
  IsPureColouring)
open LatticeConjectures.Skein (mapFigure mapPt mapSpaceFigure)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : BordismB.ExtendedSurface} {W : BordismB S.surface T.surface}

/-- A graph with the tags forgotten. -/
theorem exists_forgetGraph
    (N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
      (S' := DecoratedSurface.ofExtended T) W) :
    ∃ G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W, G.figure = mapFigure forget N.figure :=
  ⟨DefectTQFT.RT.Recolour.graph Tagged.isStrictOnObjects_forget N (hA := (image_empty _).symm)
      (hB := (image_empty _).symm),
    DefectTQFT.RT.Recolour.figure_graph _ N⟩

omit [RightRigidCategory C] in
/-- Erasing commutes with leaving the faces of the cube out. -/
theorem eraseSpace_openCube (F : Figure (Tagged C)) :
    ((({z ∈ (eraseSpace F).1 | z.1 ∈ openCube}, (eraseSpace F).2)) : Figure C) =
      eraseSpace ({z ∈ F.1 | z.1 ∈ openCube}, F.2) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨⟨y, ⟨hy, hv⟩, rfl⟩, hc⟩
    exact ⟨y, ⟨⟨hy, hc⟩, hv⟩, rfl⟩
  · rintro ⟨y, ⟨⟨hy, hc⟩, hv⟩, rfl⟩
    exact ⟨⟨y, ⟨hy, hv⟩, rfl⟩, hc⟩

/-- The colours of a graph with a pure figure are pure. -/
theorem isPureColouring_of_isPureFigure {S T : DecoratedSurface (Tagged C)}
    {W : BordismB S.surface T.surface} (N : CobordismGraph (S := S) (S' := T) W)
    (h : IsPureFigure N.figure) : IsPureColouring N.diagram.colouring := by
  refine ⟨fun r => ?_, fun c => ?_⟩
  · have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hmem : N.diagram.strand r (1 / 2) ∈ openCube :=
      N.diagram.strand_mem_openCube r (1 / 2) hs fun e _ he => by cases e <;> norm_num [level] at he
    have hN : N.nhd.Nonempty :=
      ⟨_, N.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨r, 1 / 2, hs, rfl⟩), hmem⟩⟩
    exact h.1 _ ((N.mem_figure_fst_iff _).2
      ⟨hN, _, ⟨r, 1 / 2, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hmem, rfl⟩)
  · have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    have hN : N.nhd.Nonempty := ⟨_, N.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩), N.diagram.plaque_mem_openCube c _ hq⟩⟩
    exact h.2 (N.chart hN ∘ unitSquare.domRestrict (N.diagram.plaque c), Arrow.mk _)
      ((N.mem_figure_snd_iff _).2 ⟨hN, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩)

/-- **A pure graph has an erased graph.** -/
theorem exists_eraseGraph
    (N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
      (S' := DecoratedSurface.ofExtended T) W) (h : IsPureFigure N.figure) :
    ∃ G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W, G.figure = eraseFigure N.figure := by
  have hK := isPureColouring_of_isPureFigure N h
  have hA : (Boundary.empty : Boundary C).pts =
      mapPt forget '' {a ∈ N.bottom.pts | a.2.2.1.visible = true} := by
    rw [bottom_pts_eq_empty N rfl]
    simp [Boundary.empty]
  have hB : (Boundary.empty : Boundary C).pts =
      mapPt forget '' {a ∈ N.top.pts | a.2.2.1.visible = true} := by
    rw [top_pts_eq_empty N rfl]
    simp [Boundary.empty]
  let G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Tagged.eraseDiagram N.diagram hK hA hB
      nhd := N.nhd
      chart := N.chart
      isOpen_nhd := N.isOpen_nhd
      support_subset_nhd := by
        rintro p ⟨hp, hc⟩
        refine N.support_subset_nhd ⟨?_, hc⟩
        rcases hp with hp | hp
        · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
          exact Or.inl (mem_iUnion.2 ⟨_, s, hs, rfl⟩)
        · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
          exact Or.inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩)
      contMDiffOn_chart := N.contMDiffOn_chart
      injOn_chart := N.injOn_chart
      preservesAt_chart := N.preservesAt_chart
      bottom_end := fun a ha => absurd ha (notMem_empty a)
      marks_bottom := fun p hp => absurd hp (notMem_empty p)
      top_end := fun a ha => absurd ha (notMem_empty a)
      marks_top := fun p hp => absurd hp (notMem_empty p) }
  refine ⟨G, ?_⟩
  change (⨆ h' : N.nhd.Nonempty, _) = eraseFigure (⨆ h' : N.nhd.Nonempty, _)
  by_cases hn : N.nhd.Nonempty
  · rw [iSup_pos hn, iSup_pos hn]
    refine Eq.trans ?_ (Tagged.eraseFigure_image (N.chart hn) _).symm
    refine congrArg (Figure.image _ _) ?_
    rw [show G.diagram.figure = eraseSpace N.diagram.figure from
      Tagged.figure_eraseDiagram hA hB N.diagram hK]
    exact eraseSpace_openCube _
  · have : IsEmpty N.nhd.Nonempty := ⟨hn⟩
    rw [iSup_of_empty, iSup_of_empty]
    exact (Prod.ext ((image_eq_empty).2 (sep_empty _)) ((image_eq_empty).2 (sep_empty _))).symm

/-- **A graph is the image of a graph of visible parts alone**, which has the same erasure. -/
theorem exists_visibleGraph
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W) :
    ∃ N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
        (S' := DecoratedSurface.ofExtended T) W,
      IsPureFigure N.figure ∧ mapFigure forget N.figure = G.figure ∧
        eraseFigure N.figure = G.figure := by
  have hA : G.bottom.pts = mapPt forget '' (Boundary.empty : Boundary (Tagged C)).pts :=
    (bottom_pts_eq_empty G rfl).trans (image_empty _).symm
  have hB : G.top.pts = mapPt forget '' (Boundary.empty : Boundary (Tagged C)).pts :=
    (top_pts_eq_empty G rfl).trans (image_empty _).symm
  have hfree : ∀ b, G.diagram.graph.IsFree b → ∀ top,
      ∀ a ∈ (if top then (Boundary.empty : Boundary (Tagged C)) else Boundary.empty).pts,
        (a.1.1, a.1.2, level top) = G.diagram.strand b.1 (level b.2) →
          Tagged.ofVisible (G.diagram.colouring.ribbon b.1) = a.2.2.1 := fun b _ top a ha => by
    cases top <;> exact absurd ha (notMem_empty a)
  let D := DefectTQFT.RT.Recolour.liftDiagram Tagged.isStrictOnObjects_forget G.diagram
    (fun r => Tagged.ofVisible (G.diagram.colouring.ribbon r)) (fun _ => rfl) hA hB hfree
  let N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
      (S' := DecoratedSurface.ofExtended T) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := G.nhd
      chart := G.chart
      isOpen_nhd := G.isOpen_nhd
      support_subset_nhd := G.support_subset_nhd
      contMDiffOn_chart := G.contMDiffOn_chart
      injOn_chart := G.injOn_chart
      preservesAt_chart := G.preservesAt_chart
      bottom_end := fun a ha => absurd ha (notMem_empty a)
      marks_bottom := fun p hp => absurd hp (notMem_empty p)
      top_end := fun a ha => absurd ha (notMem_empty a)
      marks_top := fun p hp => absurd hp (notMem_empty p) }
  have hkept : ∀ c, Tagged.IsKept (Arrow.mk (D.colouring.coupon c)) := by
    have hb : ∀ c top, (D.graph.baseColour D.colouring.ribbon c top).invisible = false := by
      intro c top
      rw [RibbonGraphB.baseColour, Tagged.invisible_tensorList, List.any_map]
      refine List.any_eq_false.2 fun b _ => ?_
      rw [Function.comp_apply, (Tagged.tags_legColour D.colouring b _).2]
      exact Bool.false_ne_true
    exact fun c => ⟨hb c false, hb c true⟩
  have hz : ∀ z ∈ N.figure.1, z.2.2.2.visible = true ∧ z.2.2.2.invisible = false := by
    intro z hz
    obtain ⟨hn, w, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, -, rfl⟩ := (N.mem_figure_fst_iff z).1 hz
    exact ⟨rfl, rfl⟩
  have hw : ∀ w ∈ N.figure.2, Tagged.IsKept w.2 := by
    intro w hw
    obtain ⟨hn, w₀, ⟨c, rfl⟩, e, -⟩ := (N.mem_figure_snd_iff w).1 hw
    exact e ▸ hkept c
  have hkeep : keptFigure N.figure = N.figure :=
    Prod.ext (Set.sep_eq_self_iff_mem_true.2 fun z h => (hz z h).1)
      (Set.sep_eq_self_iff_mem_true.2 hw)
  have hfig : mapFigure forget N.figure = G.figure := by
    change mapFigure forget (⨆ h' : G.nhd.Nonempty, _) = ⨆ h' : G.nhd.Nonempty, _
    by_cases hn : G.nhd.Nonempty
    · rw [iSup_pos hn, iSup_pos hn, LatticeConjectures.Skein.mapFigure_image]
      refine congrArg (Figure.image _ _) ?_
      have e : mapSpaceFigure forget N.diagram.figure = G.diagram.figure :=
        DefectTQFT.RT.Recolour.mapSpaceFigure_liftDiagram Tagged.isStrictOnObjects_forget
          G.diagram _ (fun _ => rfl) hA hB hfree
      refine Eq.trans ?_ (congrArg
        (fun F : Figure C => (({z ∈ F.1 | z.1 ∈ openCube}, F.2) : Figure C)) e)
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hc⟩
      · rintro ⟨⟨y, hy, rfl⟩, hc⟩
        exact ⟨y, ⟨hy, hc⟩, rfl⟩
    · have : IsEmpty G.nhd.Nonempty := ⟨hn⟩
      rw [iSup_of_empty, iSup_of_empty]
      exact Prod.ext (image_empty _) (image_empty _)
  refine ⟨N, ⟨fun z h => ?_, fun w h => Or.inl (hw w h)⟩, hfig,
    (congrArg (mapFigure forget) hkeep).trans hfig⟩
  rw [Tagged.IsTag, (hz z h).1, (hz z h).2]
  rfl

end FieldTheoryResults.RTDefect

end
