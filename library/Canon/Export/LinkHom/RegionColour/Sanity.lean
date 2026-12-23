/-
Tests for colours read from regions.
-/
import Canon.BarNatan.Movie
import Canon.Export.LinkHom.RegionColour

/-!
# Tests for colours read from regions

A circle has the colour `true` exactly if it runs counterclockwise, the two strands at the
crossing of a closed curl differ, a colour read from the regions is unique, and around a crossing
it is the same on two neighbouring darts exactly when the oriented smoothing joins them, so that
two strands of the oriented smoothing that share a crossing differ.
-/

namespace Export.RegionColourSanity

open BarNatan ClarkMorrisonWalker Sum

/-- The curl closed up: one crossing, the small lobe, region `2`, inside the large one, region
`0`, and the outside, region `1`. -/
def closedKink : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => true) 3 ![1, 0, 2, 0] 1
  start := OrientedTangleDiagram.tableStart 0 1 ![false, false, true, true]
  start_pair := by decide
  start_opp := by decide
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A counterclockwise circle has its inside, a region of depth one, on the left and so the
colour `true`; a clockwise one the colour `false`. -/
theorem isRegionColour_circle : ∀ ccw : Bool,
    IsRegionColour (OrientedTangleDiagram.circles 1 fun _ => ccw) (fun _ => ccw) := by
  intro ccw
  refine ⟨fun r => decide (r.val ≠ 0), rfl, fun x => ?_, fun l => ?_, fun x => ?_, fun l => ?_⟩
  · rcases x with q | ⟨c, _⟩
    exacts [q.elim0, c.elim0]
  · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact fun h => Bool.false_ne_true (Sym2.mk_isDiag_iff.1 h)
  · rcases x with q | ⟨c, _⟩
    exacts [q.elim0, c.elim0]
  · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases ccw <;> rfl

/-- On the closed curl the small lobe has the colour `true` and the large one `false`. -/
theorem isRegionColour_closedKink :
    IsRegionColour closedKink (Sum.elim
      (fun d => (![false, true, true, false] : Fin 4 → Bool) (d.2 : Fin 4)) Fin.elim0) := by
  refine ⟨(![true, false, false] : Fin 3 → Bool), rfl, ?_, fun l => l.elim0, ?_,
    fun l => l.elim0⟩ <;> decide

/-- A colour read from the regions is unique. -/
theorem isRegionColour_unique {X : OrientedTangleDiagram []} {k k' : CodePoint X.toCode → Bool}
    (h : IsRegionColour X k) (h' : IsRegionColour X k') : k = k' := by
  obtain ⟨f, f₀, f₁, f₂, fd, fl⟩ := h
  obtain ⟨g, g₀, g₁, g₂, gd, gl⟩ := h'
  have hfg : ∀ r, (f r ^^ g r) = (f (X.base none) ^^ g (X.base none)) := fun r =>
    X.isRegions.2.2.2.1 (fun r => f r ^^ g r)
      (fun x => by simp only [f₁, g₁]; cases f (X.region x) <;> cases g (X.region x) <;> rfl)
      (fun l => by
        have hf := f₂ l
        have hg := g₂ l
        revert hf hg
        induction X.sides l using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
          cases f a <;> cases f b <;> cases g a <;> cases g b <;> simp)
      r (X.base none)
  have heq : f = g := funext fun r => by
    have e := hfg r
    rw [f₀, g₀] at e
    revert e
    cases f r <;> cases g r <;> simp
  subst heq
  funext p
  rcases p with d | l
  · have e := (fd (inr ⟨d.1, d.2⟩)).trans (gd (inr ⟨d.1, d.2⟩)).symm
    exact e
  · exact (fl l).trans (gl l).symm

/-- The two ends of an edge have one colour. -/
theorem colour_pair {X : OrientedTangleDiagram []} {k : CodePoint X.toCode → Bool}
    (h : IsRegionColour X k) (x) :
    k (inl (OrientedTangleDiagram.dartOf (X.arcs.pair x))) =
      k (inl (OrientedTangleDiagram.dartOf x)) := by
  obtain ⟨f, -, f₁, -, fd, -⟩ := h
  refine (fd (X.arcs.pair x)).trans (Eq.trans ?_ (fd x).symm)
  have e₁ := f₁ x
  have e₂ := X.start_pair x
  exact (congrArg₂ Bool.xor e₁ e₂).trans (by cases f (X.region x) <;> cases X.start x <;> rfl)

/-- Two neighbouring darts of a crossing, the second next counterclockwise after the first, have
one colour exactly when one strand arrives and the other leaves, that is when the oriented
smoothing joins them; two arriving or two leaving ones differ. -/
theorem colour_succ_eq_iff {X : OrientedTangleDiagram []} {k : CodePoint X.toCode → Bool}
    (h : IsRegionColour X k) (c : Fin X.numCrossings) (p : Fin 4) :
    k (inl (OrientedTangleDiagram.dartOf (inr ⟨c, p + 1⟩))) =
        k (inl (OrientedTangleDiagram.dartOf (inr ⟨c, p⟩))) ↔
      X.start (inr ⟨c, p + 1⟩) ≠ X.start (inr ⟨c, p⟩) := by
  obtain ⟨f, -, f₁, -, fd, -⟩ := h
  have hrot : X.region (inr ⟨c, p + 1⟩) = X.region (X.arcs.pair (inr ⟨c, p⟩)) := by
    have e := X.isRegions.2.1 (X.arcs.pair (inr ⟨c, p⟩))
    rw [X.arcs.pair_pair] at e
    rw [← e]
    congr 1
    simp [ArcDiagram.rotPerm, finRotate_succ_apply]
  have key : ∀ u v s s' : Bool, u = !v →
      ((u ^^ s') = (v ^^ s) ↔ s' ≠ s) := by decide
  exact (iff_of_eq (congrArg₂ Eq (fd (inr ⟨c, p + 1⟩)) (fd (inr ⟨c, p⟩)))).trans
    (key _ _ _ _ ((congrArg f hrot).trans (f₁ _)))

/-- Reversing the colour of a circle loses the property. -/
theorem not_isRegionColour_circle (ccw : Bool) :
    ¬ IsRegionColour (OrientedTangleDiagram.circles 1 fun _ => ccw) (fun _ => !ccw) := fun h => by
  have e := congrFun (isRegionColour_unique h (isRegionColour_circle ccw)) (inr (0 : Fin 1))
  cases ccw <;> exact Bool.noConfusion e

end Export.RegionColourSanity
