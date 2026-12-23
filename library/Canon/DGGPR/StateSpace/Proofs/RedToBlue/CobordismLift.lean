import Canon.DGGPR.StateSpace
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.DGGPR.Bichrome.Lift

/-!
# Bichrome cobordisms with labels on the red cycles

The red cycles of a bichrome cobordism get labels. The colours of bichrome graphs come back when the
label of each cycle varies freely or is fixed, and then the cycles with a fixed label are blue.

## Main definitions

* `DGGPR.BichromeCobordism.lift`: the cobordism with labels on the red cycles.
* `DGGPR.DecoratedCobordism.read`: a cobordism with several labels, read at given ones.

## Main results

* `DGGPR.BichromeCobordism.figure_read_lift`: the bichrome graph comes back.
* `DGGPR.BichromeCobordism.isBichrome_read_lift`: some cycles turn blue.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (IsStrictOnObjects mapColouring_arrow mapFigure mapPt mapSpaceFigure)
open DefectTQFT.RT

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] {K : Type u}

/-- A family read twice. -/
theorem relabel_relabel_obj {x : K → C} {s : C → K} (h : ∀ X, x (s X) = X) (V : BichromeColour C) :
    (relabel s).obj ((relabel x).obj V) = V :=
  Discrete.functor_ext fun X => congrArg (fun X => V.obj ⟨X⟩) (h X)

/-- A family of morphisms read twice. -/
theorem relabel_relabel_mapArrow {x : K → C} {s : C → K} (h : ∀ X, x (s X) = X)
    (f : Arrow (BichromeColour C)) :
    (relabel s).mapArrow.obj ((relabel x).mapArrow.obj f) = f :=
  discreteArrow_ext fun X => congrArg (fun X => Arrow.mk (f.hom.app ⟨X⟩)) (h X.as)

/-- A family at a fixed label. -/
theorem relabel_relabel_obj_of_fixed {x : K → C} {s : C → K} {P : C} (h : ∀ X, x (s X) = P)
    (V : BichromeColour C) : (relabel s).obj ((relabel x).obj V) = blue (V.obj ⟨P⟩) :=
  Discrete.functor_ext fun X => congrArg (fun X => V.obj ⟨X⟩) (h X)

section Diagram

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {A B A'' B'' : Boundary (BichromeColour C)} {A' B' : Boundary (Discrete K ⥤ C)} {D : Diagram A B}
  {l : ℝ × ℝ × ℝ → K → C} {s : C → K}

/-- **Some cycles turn blue**: the graph with labels on the red cycles is bichrome where each label
varies freely or is fixed. -/
theorem IsBichrome.read_lift (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts)
    (hs : ∀ p, (∀ X, l p (s X) = X) ∨ ∃ P, ∀ X, l p (s X) = P)
    (hA' : A''.pts = mapPt (relabel s) '' A'.pts) (hB' : B''.pts = mapPt (relabel s) '' B'.pts) :
    IsBichrome i (Recolour.diagram (isStrictOnObjects_relabel s) (hD.lift hl hA hB) hA' hB') := by
  refine ⟨fun r => ?_, fun b hb => ?_, fun c => ?_⟩
  · rcases hs (D.strand r 0) with h | ⟨P, h⟩
    · have e := relabel_relabel_obj h (D.colouring.ribbon r)
      exact (hD.ribbon r).imp e.trans fun ⟨V, hV⟩ => ⟨V, e.trans hV⟩
    · exact .inr ⟨_, relabel_relabel_obj_of_fixed h _⟩
  · obtain ⟨V, hV⟩ := hD.boundary b hb
    exact ⟨V, congrArg (fun c => (relabel s).obj ((relabel (l (D.strand b.1 0))).obj c)) hV⟩
  · have harr : Arrow.mk ((LatticeConjectures.Skein.mapColouring (isStrictOnObjects_relabel s)
        (hD.lift hl hA hB).colouring).coupon c) = (relabel s).mapArrow.obj
          ((relabel (l (D.plaque c 0))).mapArrow.obj (Arrow.mk (D.colouring.coupon c))) :=
      (mapColouring_arrow _ _ c).trans (congrArg (relabel s).mapArrow.obj
        ((hD.mixData hl hA hB).mk_colouring_coupon (fun x => isStrictOnObjects_relabel x) c))
    have hleg : ∀ top, ∀ b ∈ D.graph.legs c top,
        (relabel s).obj ((relabel (l (D.strand b.1 0))).obj (D.colouring.ribbon b.1)) =
          (relabel s).obj ((relabel (l (D.plaque c 0))).obj (D.colouring.ribbon b.1)) :=
      fun top b hb => congrArg _ ((hD.mixData hl hA hB).agree c top b hb)
    rcases hs (D.plaque c 0) with h | ⟨P, h⟩
    · have key : ∀ top, (D.graph.legs c top).map (fun b => ((relabel s).obj
            ((relabel (l (D.strand b.1 0))).obj (D.colouring.ribbon b.1)), D.graph.upward b !top)) =
          (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top) :=
        fun top => List.map_congr_left fun b hb =>
          Prod.ext ((hleg top b hb).trans (relabel_relabel_obj h _)) rfl
      have harr' := harr.trans (relabel_relabel_mapArrow h _)
      rcases hD.coupon c with ⟨hb, f, hf⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨fun top b hb' => ?_, f, fun X => ?_⟩
        · obtain ⟨V, hV⟩ := hb top b hb'
          exact ⟨V, ((hleg top b hb').trans (relabel_relabel_obj h _)).trans hV⟩
        · exact (congrArg (fun g : Arrow (BichromeColour C) => Arrow.mk (g.hom.app X))
            harr').trans (hf X)
      · exact .inr (.inl ⟨(key false).trans h1, (key true).trans h2, harr'.trans h3⟩)
      · exact .inr (.inr ⟨(key false).trans h1, (key true).trans h2, harr'.trans h3⟩)
    · refine .inl ⟨fun top b hb => ⟨_, (hleg top b hb).trans (relabel_relabel_obj_of_fixed h _)⟩,
        Arrow.mk ((D.colouring.coupon c).app ⟨P⟩), fun X => ?_⟩
      refine (congrArg (fun g : Arrow (BichromeColour C) => Arrow.mk (g.hom.app X)) harr).trans ?_
      exact congrArg (fun P => Arrow.mk ((D.colouring.coupon c).app ⟨P⟩)) (h X.as)

end Diagram

/-! ### Cobordisms -/

variable (K) in
/-- A decorated surface with the constant families indexed by `K` as colours. -/
abbrev DecoratedSurface.labelled (S : DecoratedSurface C) : DecoratedSurface (Discrete K ⥤ C) :=
  Recolour.surface (Functor.const (Discrete K)) S

/-- Constant families stay constant at other labels. -/
theorem DecoratedSurface.marks_blue_eq_image (S : DecoratedSurface C) (s : C → K) :
    S.blue.marks = Recolour.mark (relabel s) '' (S.labelled K).marks :=
  (image_image (Recolour.mark (relabel s)) (Recolour.mark (Functor.const (Discrete K)))
    S.marks).symm

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {S S' : DecoratedSurface C}

/-- A cobordism with several labels, read at the labels `s X`. -/
def DecoratedCobordism.read (s : C → K)
    (U : DecoratedCobordism (S.labelled K) (S'.labelled K)) : DecoratedCobordism S.blue S'.blue :=
  Recolour.cobordism (isStrictOnObjects_relabel s) U (S.marks_blue_eq_image s)
    (S'.marks_blue_eq_image s)

namespace BichromeCobordism

variable (M : BichromeCobordism i S S') {l : ℝ × ℝ × ℝ → K → C}
  (hl : IsCycleLabel M.toDecorated.graph.diagram l) {s : C → K}

/-- The graph of a bichrome cobordism with labels on the red cycles. -/
def liftGraph :
    CobordismGraph (S := S.labelled K) (S' := S'.labelled K) M.toDecorated.toBordismB where
  bottom := Recolour.boundary (relabel fun _ => 𝟙_ C) M.toDecorated.graph.bottom
  top := Recolour.boundary (relabel fun _ => 𝟙_ C) M.toDecorated.graph.top
  diagram := M.isBichrome.lift hl ⟨_, rfl⟩ ⟨_, rfl⟩
  nhd := M.toDecorated.graph.nhd
  chart := M.toDecorated.graph.chart
  isOpen_nhd := M.toDecorated.graph.isOpen_nhd
  support_subset_nhd := M.toDecorated.graph.support_subset_nhd
  contMDiffOn_chart := M.toDecorated.graph.contMDiffOn_chart
  injOn_chart := M.toDecorated.graph.injOn_chart
  preservesAt_chart := M.toDecorated.graph.preservesAt_chart
  bottom_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, h, he⟩ := M.toDecorated.graph.bottom_end a ha
    exact ⟨_, mem_image_of_mem _ hp, h, Recolour.isProductEnd he⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, he⟩ := M.toDecorated.graph.marks_bottom _ (mem_image_of_mem _ hp)
    exact ⟨_, mem_image_of_mem _ ha, h, Recolour.isProductEnd he⟩
  top_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, h, he⟩ := M.toDecorated.graph.top_end a ha
    exact ⟨_, mem_image_of_mem _ hp, h, Recolour.isProductEnd he⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, he⟩ := M.toDecorated.graph.marks_top _ (mem_image_of_mem _ hp)
    exact ⟨_, mem_image_of_mem _ ha, h, Recolour.isProductEnd he⟩

/-- A bichrome cobordism with labels on the red cycles. -/
def lift : DecoratedCobordism (S.labelled K) (S'.labelled K) :=
  ⟨M.toDecorated.toBordismB, M.liftGraph hl, M.toDecorated.weight⟩

/-- **The bichrome graph comes back** when all labels agree. -/
theorem figure_read_lift (hs : ∀ p X, l p (s X) = X) :
    ((M.lift hl).read s).graph.figure = M.toDecorated.graph.figure := by
  have h : ((M.lift hl).read s).graph.diagram.figure = M.toDecorated.graph.diagram.figure := by
    refine (Recolour.figure_diagram (isStrictOnObjects_relabel s) _ rfl rfl).trans ?_
    refine (congrArg (mapSpaceFigure (relabel s))
      (M.isBichrome.figure_lift hl _ _ ⟨0, zero_mem_unitSquare⟩)).trans ?_
    refine Prod.ext ?_ ?_
    · refine (image_image _ _ _).trans ((image_congr fun z _ => ?_).trans (image_id _))
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (relabel_relabel_obj (hs _) _)))
    · refine (image_image _ _ _).trans ((image_congr fun w _ => ?_).trans (image_id _))
      exact Prod.ext rfl (relabel_relabel_mapArrow (hs _) _)
  exact iSup_congr fun _ => congrArg (fun T : Figure (BichromeColour C) =>
    Figure.image _ _ ({z ∈ T.1 | z.1 ∈ openCube}, T.2)) h

/-- **Some cycles turn blue** where each label varies freely or is fixed. -/
theorem isBichrome_read_lift (hs : ∀ p, (∀ X, l p (s X) = X) ∨ ∃ P, ∀ X, l p (s X) = P) :
    IsBichrome i ((M.lift hl).read s).graph.diagram :=
  M.isBichrome.read_lift hl ⟨_, rfl⟩ ⟨_, rfl⟩ hs rfl rfl

end BichromeCobordism

end DGGPR

end
