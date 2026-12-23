import Canon.Lemmas.DGGPR.Bichrome.Cycles
import Canon.Lemmas.DGGPR.Bichrome.Lift

/-!
# The labelled graphs of a closed bichrome graph

When the red cycles of a closed bichrome graph have numbers, each family of labels gives a labelled
graph on the same ribbons and coupons.

## Main definitions

* `DGGPR.AreCycles.colour`: the colours of the edges, with one new colour for each cycle.
* `DGGPR.AreCycles.labelled`: the labelled graphs.

## Main results

* `DGGPR.AreCycles.isLabelled_labelled`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein

universe v u

noncomputable section

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {n : ℕ}
  {Z : Fin n → Set (ℝ × ℝ × ℝ)}

namespace AreCycles

variable (hZ : AreCycles G.figure Z) (X : Fin n → C)

open Classical in
/-- The colours with one new colour for each cycle. -/
def colour (r : Fin G.graph.ribbons) : C ⊕ Fin n :=
  if h : G.colouring.ribbon r = red C then .inr (hZ.number ⟨r, h⟩)
  else .inl ((G.colouring.ribbon r).obj ⟨𝟙_ C⟩)

theorem isStrictOnObjects_evaluation (X : Fin n → C) : IsStrictOnObjects
    ((evaluation (Discrete (Fin n → C)) C).obj ⟨X⟩ : (Discrete (Fin n → C) ⥤ C) ⥤ C) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The graph with the labels `X` of the cycles. -/
def labelled (hG : IsBichrome i G) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  mapColours (isStrictOnObjects_evaluation X) (image_empty _).symm (image_empty _).symm
    (hG.lift (A' := Boundary.empty) (B' := Boundary.empty) hZ.exists_label.choose_spec.1
      ⟨fun _ => 𝟙_ C, (image_empty _).symm⟩ ⟨fun _ => 𝟙_ C, (image_empty _).symm⟩)

/-- **The labelled graphs of a bichrome graph** with numbered cycles. -/
theorem isLabelled_labelled (hG : IsBichrome i G) :
    IsLabelled G.figure Z X (hZ.labelled X hG).figure :=
  hG.isLabelled_of_lift _ _ _ hZ (fun j p hp => congrFun (hZ.exists_label.choose_spec.2 j p hp) X)
    (figure_mapColours _ _ _ _)

/-- The colours of the labelled graph. -/
def labelColouring (hG : IsBichrome i G) : G.graph.Colouring C :=
  (hZ.labelled X hG).colouring

theorem ribbon_labelColouring (hG : IsBichrome i G) (r : Fin G.graph.ribbons) :
    (hZ.labelColouring X hG).ribbon r = Sum.elim _root_.id X (hZ.colour r) := by
  show (G.colouring.ribbon r).obj ⟨hZ.exists_label.choose (G.strand r 0) X⟩ = _
  unfold colour
  split_ifs with h
  · rw [hZ.exists_label.choose_spec.2 _ _ (hZ.redPiece_subset_iff.2 rfl
      (strand_mem_redPiece ⟨r, h⟩ ⟨le_rfl, zero_le_one⟩))]
    exact congrArg (fun c : BichromeColour C => c.obj ⟨_⟩) h
  · obtain ⟨V, hV⟩ := (hG.ribbon r).resolve_left h
    exact (congrArg (fun c : BichromeColour C => c.obj ⟨_⟩) hV).trans
      (congrArg (fun c : BichromeColour C => c.obj ⟨𝟙_ C⟩) hV).symm

/-- The coupons of the labelled graphs. -/
theorem exists_arrow_labelColouring (hG : IsBichrome i G) (c : Fin G.graph.coupons) :
    ∃ Y : C, (∀ (r : RedEdge G) top e, (r.1, e) ∈ G.graph.legs c top → Y = X (hZ.number r)) ∧
      Arrow.mk ((hZ.labelColouring X hG).coupon c) =
        Arrow.mk ((G.colouring.coupon c).app ⟨Y⟩) := by
  refine ⟨hZ.exists_label.choose (G.plaque c 0) X, fun r top e hr => ?_, ?_⟩
  · rw [hZ.exists_label.choose_spec.2 _ _ (hZ.redPiece_subset_iff.2 rfl
      (.inr (mem_iUnion.2 ⟨⟨c, top, e, hr⟩, 0, zero_mem_unitSquare, rfl⟩)))]
  · exact (mapColouring_arrow (isStrictOnObjects_evaluation X) _ c).trans
      (congrArg ((evaluation (Discrete (Fin n → C)) C).obj ⟨X⟩).mapArrow.obj
        ((hG.mixData _ _ _).mk_colouring_coupon (fun x => isStrictOnObjects_relabel x) c))

end AreCycles

end DGGPR
