/-
Figures with all their ribbons reversed and with replaced colours.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Evaluation
import Canon.Lemmas.RibbonDiagram.ClosureFigure

/-!
# Figures with reversed ribbons

The ribbons of a figure of the cube are reversed, their colours are replaced, and the colours of the
coupons are replaced as well; the coupons stay where they are.

## Main definitions

* `CGP.ReversedRibbons.turnFigure`: the figure with reversed ribbons.

## Main results

* `CGP.ReversedRibbons.cylinder_turnRow`: vertical ribbons over a row of signed colours.
* `CGP.ReversedRibbons.tubeFigure_turnRow`: ribbons over a row that are moved together.
-/

universe v u v' u'

open CategoryTheory Set RibbonGraphB RibbonDiagramB

noncomputable section

namespace CGP.ReversedRibbons

section Rows

variable {C : Type u} {D : Type u'} (c : C → D)

/-- The points of a turned row. -/
theorem pts_boundary_turnRow : ∀ X : FreeMonoidalCategory (C × Bool),
    (boundary ((turnRow c).obj X)).pts =
      (fun a => (a.1, a.2.1, c a.2.2.1, !a.2.2.2)) '' (boundary X).pts
  | .of a => (image_singleton (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
      (a.1, a.2.1, c a.2.2.1, !a.2.2.2)) (a := ((1 / 2, 1 / 2), (1, 0), a.1, a.2))).symm
  | .unit => (image_empty _).symm
  | .tensor X Y => by
    change _ '' (boundary ((turnRow c).obj X)).pts ∪ _ '' (boundary ((turnRow c).obj Y)).pts = _
    simp only [pts_boundary_turnRow X, pts_boundary_turnRow Y, boundary, Boundary.tensor,
      image_union, image_image]
    rfl

/-- The places and the ends of a turned row. -/
theorem places_ends_turnRow : ∀ X : FreeMonoidalCategory (C × Bool),
    places ((turnRow c).obj X) = places X ∧
      ends ((turnRow c).obj X) = (ends X).map fun a => (c a.1, !a.2)
  | .of _ => ⟨rfl, rfl⟩
  | .unit => ⟨rfl, rfl⟩
  | .tensor X Y => ⟨congrArg₂ (fun l l' => l.map Block.lHalf.comp ++ l'.map Block.rHalf.comp)
      (places_ends_turnRow X).1 (places_ends_turnRow Y).1,
    (congrArg₂ (· ++ ·) (places_ends_turnRow X).2 (places_ends_turnRow Y).2).trans
      List.map_append.symm⟩

theorem outward_not (b : Bool) : outward (!b) = -outward b := by
  cases b <;> simp [outward]

/-- A union over the members of a mapped list is the union over the list. -/
theorem iSup_mem_map {α β L : Type*} [CompleteLattice L] (g : α → β) (l : List α) (f : β → L) :
    ⨆ z ∈ l.map g, f z = ⨆ z ∈ l, f (g z) := by
  simp only [List.mem_map, iSup_exists, iSup_and, iSup_comm (ι := β), iSup_iSup_eq_right]

end Rows

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (c : C → D)
  (e : Arrow C → Arrow D)

/-- A figure with the directions of its ribbons reversed, their colours replaced by `c`, and the
colours of its coupons replaced by `e`. -/
def turnFigure (T : Figure C) : Figure D :=
  ((fun z => (z.1, -z.2.1, z.2.2.1, c z.2.2.2)) '' T.1, (fun w => (w.1, e w.2)) '' T.2)

theorem turnFigure_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (turnFigure c e T).map h = turnFigure c e (T.map h) := by
  simp only [turnFigure, Figure.map, image_image, map_neg]

theorem turnFigure_sup (T U : Figure C) :
    turnFigure c e (T ⊔ U) = turnFigure c e T ⊔ turnFigure c e U :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

theorem turnFigure_iSup {ι : Sort*} (T : ι → Figure C) :
    turnFigure c e (⨆ i, T i) = ⨆ i, turnFigure c e (T i) := by
  refine Prod.ext ?_ ?_
  · simp only [turnFigure, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [turnFigure, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- The vertical ribbons over a turned row. -/
theorem cylinder_turnRow (X : FreeMonoidalCategory (C × Bool)) :
    (boundary ((turnRow c).obj X)).cylinder = turnFigure c e (boundary X).cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩
    rw [pts_boundary_turnRow] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, by simp [outward_not]⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, (pts_boundary_turnRow c X).ge (mem_image_of_mem _ ha), t, ht, x, hx, y, hy, w, by
      simp [outward_not]⟩

/-- The tubes over a turned row. -/
theorem tubeFigure_turnRow (X : FreeMonoidalCategory (C × Bool)) (P : ℝ → Block) :
    (boundary ((turnRow c).obj X)).tubeFigure P =
      turnFigure c e ((boundary X).tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, cylinder_turnRow c e, turnFigure_map]

/-- The arcs over a turned colour. -/
theorem arcsFigure_turned (top : Bool) (V : C) :
    Boundary.arcsFigure top 0 (point (c V, false)) =
      turnFigure c e (Boundary.arcsFigure top 0 (point (V, true))) := by
  rw [RibbonDiagramB.arcsFigure_point, RibbonDiagramB.arcsFigure_point]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, by simp [outward]⟩
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, by simp [outward]⟩

/-- The legs of a coupon for a turned signed colour. -/
theorem legFigure_turned (top : Bool) (m : Block) (a : C × Bool) :
    legFigure top m (c a.1, !a.2) = turnFigure c e (legFigure top m a) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨s, hs, x, hx, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, b, hb, e, rfl⟩, by simp [outward_not]⟩
  · rintro ⟨_, ⟨s, hs, x, hx, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, b, hb, e, by simp [outward_not]⟩

end CGP.ReversedRibbons
