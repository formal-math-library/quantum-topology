import Canon.DGGPR.StateSpace
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.DGGPR.Operations.Gluing

/-!
# Decorated cobordisms as blue bichrome cobordisms

A decorated cobordism with labels in `C` is a bichrome one without red edges. Admissibility,
diffeomorphisms and composites are those of the decorated cobordisms.

## Main definitions

* `DGGPR.DecoratedCobordism.blue`: the cobordism with blue colours.
* `DGGPR.BichromeCobordism.ofBlue`: the bichrome cobordism.

## Main results

* `DGGPR.BichromeCobordism.isBlue_ofBlue`, `DGGPR.BichromeCobordism.isAdmissible_ofBlue_iff`.
-/

open BordismB CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The points of a face with blue colours. -/
def blueBoundary (A : Boundary C) : Boundary (BichromeColour C) where
  pts := mapPt (Functor.const (Discrete C)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact congrArg _ (A.position_injective a ha b hb h)

variable {S S' : DecoratedSurface C}

omit [MonoidalCategory C] [RigidCategory C] in
/-- A product end keeps its form with blue colours. -/
theorem IsProductEnd.blue {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd c N φ top (mapPt (Functor.const (Discrete C)) a) p.blue :=
  ⟨congrArg BichromeColour.blue h.1, h.2⟩

/-- A graph in a cobordism with blue colours. -/
def CobordismGraph.blue {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) :
    CobordismGraph (S := S.blue) (S' := S'.blue) W where
  bottom := blueBoundary T.bottom
  top := blueBoundary T.top
  diagram := mapColours isStrictOnObjects_const rfl rfl T.diagram
  nhd := T.nhd
  chart := T.chart
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart := T.contMDiffOn_chart
  injOn_chart := T.injOn_chart
  preservesAt_chart := T.preservesAt_chart
  bottom_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, h'⟩ := T.bottom_end a ha
    exact ⟨p.blue, mem_image_of_mem _ hp, h, h'.blue⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, h'⟩ := T.marks_bottom p hp
    exact ⟨_, mem_image_of_mem _ ha, h, h'.blue⟩
  top_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, h'⟩ := T.top_end a ha
    exact ⟨p.blue, mem_image_of_mem _ hp, h, h'.blue⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, h'⟩ := T.marks_top p hp
    exact ⟨_, mem_image_of_mem _ ha, h, h'.blue⟩

/-- The figure of a bordism with blue colours. -/
def BordismFigure.blue {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (T : BordismFigure C X) : BordismFigure (BichromeColour C) X :=
  ((fun z => ⟨z.1, z.2.1, z.2.2.1, BichromeColour.blue z.2.2.2⟩) '' T.1,
    (fun w => (w.1, Arrow.mk ((Functor.const (Discrete C)).map w.2.hom))) '' T.2)

/-- The graph with blue colours has the figure with blue colours. -/
theorem CobordismGraph.figure_blue {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) : T.blue.figure = BordismFigure.blue T.figure := by
  have hfig : T.blue.diagram.figure =
      mapSpaceFigure (Functor.const (Discrete C)) T.diagram.figure :=
    figure_mapColours isStrictOnObjects_const rfl rfl T.diagram
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · rw [mem_figure_fst_iff, hfig]
    constructor
    · rintro ⟨h, _, ⟨w, hw, rfl⟩, hc, rfl⟩
      exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff _).1 hz
      exact ⟨h, _, ⟨w, hw, rfl⟩, hc, rfl⟩
  · rw [mem_figure_snd_iff, hfig]
    constructor
    · rintro ⟨h, _, ⟨w, hw, rfl⟩, e, hs⟩
      exact ⟨(z.1, w.2), (T.mem_figure_snd_iff _).2 ⟨h, w, hw, rfl, hs⟩, Prod.ext rfl e.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, w, hw, e, hs⟩ := (T.mem_figure_snd_iff _).1 hz
      exact ⟨h, _, ⟨w, hw, rfl⟩, congrArg
        (fun f : Arrow C => Arrow.mk ((Functor.const (Discrete C)).map f.hom)) e, hs⟩

/-- A decorated cobordism with blue colours. -/
def DecoratedCobordism.blue (M : DecoratedCobordism S S') : DecoratedCobordism S.blue S'.blue :=
  ⟨M.toBordismB, M.graph.blue, M.weight⟩

variable {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A decorated cobordism as a bichrome cobordism without red edges. -/
def BichromeCobordism.ofBlue (M : DecoratedCobordism S S') : BichromeCobordism i S S' where
  toDecorated := M.blue
  isBichrome :=
    { ribbon := fun _ => .inr ⟨_, rfl⟩
      boundary := fun _ _ => ⟨_, rfl⟩
      coupon := fun c => .inl ⟨fun _ _ _ => ⟨_, rfl⟩, Arrow.mk (M.graph.diagram.colouring.coupon c),
        fun X => congrArg (fun f : Arrow (BichromeColour C) => Arrow.mk (f.hom.app X))
          (mapColouring_arrow isStrictOnObjects_const M.graph.diagram.colouring c)⟩ }

/-- Decorated cobordisms are blue bichrome cobordisms. -/
theorem BichromeCobordism.isBlue_ofBlue [Nontrivial C] (M : DecoratedCobordism S S') :
    (ofBlue i M).IsBlue :=
  fun _ h => red_ne_blue _ h.symm

variable {i} in
/-- **Admissibility** of a decorated cobordism as a bichrome one. -/
theorem BichromeCobordism.isAdmissible_ofBlue_iff {M : DecoratedCobordism S S'} :
    (ofBlue i M).IsAdmissible ↔ M.IsAdmissible := by
  have : Nonempty C := ⟨𝟙_ C⟩
  rw [DecoratedCobordism.isAdmissible_iff]
  refine forall₂_congr fun x hx => ?_
  show (∃ z ∈ M.graph.blue.figure.1, _) ↔ _
  rw [CobordismGraph.figure_blue]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hc, V, hV, e⟩
    obtain rfl : z.2.2.2 = V := blue_injective e
    exact ⟨z, hz, hc, hV⟩
  · rintro ⟨z, hz, hc, hV⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hc, _, hV, rfl⟩

end DGGPR

end
