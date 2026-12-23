/-
The trade of first Reidemeister moves for framed first moves.
-/
import Canon.Lemmas.Diagram.CuspFree
import Canon.Lemmas.Diagram.FramedTrade
import Canon.Lemmas.Diagram.KinkCancel
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PlaneMoveWrithe
import Canon.Lemmas.Diagram.BigonSigns

/-!
# From Reidemeister moves to framed moves

Knot diagrams related by isotopies of the plane and Reidemeister moves are related by isotopies of
the plane, framed first moves and second and third moves as soon as they have the same writhe.
This file feeds the standard kinks of `Canon.Lemmas.Diagram.Kink` into the abstract trade of
`Canon.Lemmas.Diagram.FramedTrade`.

## Main results

* `Diagram.PlaneDiagram.exists_curled_isKinkedAt_lt`,
  `Diagram.PlaneDiagram.exists_curled_isKinkedAt_pair_lt`: standard kinks in arbitrarily small
  discs about a place that is not a crossing, for one diagram and for two diagrams that agree near
  the place.
* `Diagram.PlaneDiagram.exists_curled_of_generator`: the kinked diagrams of two diagrams that
  differ by an isotopy of the plane or a framed move are related by framed moves.
* `Diagram.PlaneDiagram.IsOmega1.writhe_eq_add_or_sub`: a first move changes the writhe by one.
* `Diagram.PlaneDiagram.exists_writhe_eq_add`: standard kinks change the writhe of a knot diagram
  by any integer without changing the knot.
* `Diagram.PlaneDiagram.OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_cancel`:
  the trade, from the cancellation of two standard kinks of opposite turning sense.
* `Diagram.PlaneDiagram.OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_writhe_eq`:
  the trade, with the cancellation of `Canon.Lemmas.Diagram.KinkCancel`.
-/

open scoped Topology Manifold

namespace Diagram

namespace PlaneDiagram

/-- A parameter of a knot diagram whose point is not a crossing is the only parameter point of
the circle with this image. -/
theorem exists_int_of_notMem_crossings {D : PlaneDiagram 1} {l : ℝ} (hl : D 0 l ∉ D.crossings)
    (t : ℝ) (ht : D 0 t = D 0 l) : ∃ k : ℤ, t - l = k * (2 * Real.pi) := by
  by_contra hne
  exact hl (ht ▸ D.mem_crossings ht fun hsame => hne hsame.2)

/-- **Standard kinks in small windows.**  At a place of a knot diagram that is not a crossing
there are standard kinks of every type on arbitrarily short windows, inside arbitrarily small
discs. -/
theorem exists_curled_isKinkedAt_lt (τ : Bool × Bool) (D : PlaneDiagram 1) (l : ℝ)
    (hl : D 0 l ∉ D.crossings) (ε : ℝ) (hε : ε > 0) :
    ∃ (D' : PlaneDiagram 1) (w ρ s t : ℝ), w < ε ∧ ρ < ε ∧ D.IsKinkedAt D' 0 l w ρ s t ∧
      (τ.1 = true ↔ planeDet (deriv (D' 0) s) (deriv (D' 0) t) < 0) ∧
      (τ.2 = true ↔ D'.IsOver 0 s) ∧ Curled τ D D' := by
  obtain ⟨ε₀, hε₀, hall⟩ := D.exists_curled_isKinkedAt τ (exists_int_of_notMem_crossings hl)
    (half_pos hε)
  obtain ⟨D', x₀, hC, -, -, hk, hccw, hfo⟩ :=
    hall (min ε₀ (ε / 4)) (lt_min hε₀ (by linarith)) (min_le_left _ _)
  exact ⟨D', 2 * min ε₀ (ε / 4), ε / 2, l - x₀, l + x₀,
    by linarith [min_le_right ε₀ (ε / 4)], by linarith, hk, hccw, hfo, hC⟩

/-- **Standard kinks of two diagrams that agree near a place.**  If two knot diagrams agree near
a place that is a crossing of neither, they have standard kinks of every type there, in
arbitrarily small discs, which agree on their common window. -/
theorem exists_curled_isKinkedAt_pair_lt (τ : Bool × Bool) (D E : PlaneDiagram 1) (l : ℝ)
    (hlD : D 0 l ∉ D.crossings) (hlE : E 0 l ∉ E.crossings)
    (hDE : ∀ᶠ u in 𝓝 l, E 0 u = D 0 u) (ε : ℝ) (hε : ε > 0) :
    ∃ (D' E' : PlaneDiagram 1) (w ρ s t s' t' : ℝ), ρ < ε ∧ D.IsKinkedAt D' 0 l w ρ s t ∧
      E.IsKinkedAt E' 0 l w ρ s' t' ∧ (∀ u ∈ Set.Icc (l - w) (l + w), E' 0 u = D' 0 u) ∧
      (E'.IsOver 0 s ↔ D'.IsOver 0 s) ∧ Curled τ D D' ∧ Curled τ E E' := by
  obtain ⟨ε₀, hε₀, hall⟩ := D.exists_curled_isKinkedAt_pair E τ
    (exists_int_of_notMem_crossings hlD) (exists_int_of_notMem_crossings hlE)
    (hDE.mono fun u hu => hu.symm) (half_pos hε)
  obtain ⟨D', E', x₀, hC, hC', -, -, hk, hk', hag, -, -, hfo, hfo'⟩ := hall ε₀ hε₀ le_rfl
  exact ⟨D', E', 2 * ε₀, ε / 2, l - x₀, l + x₀, l - x₀, l + x₀, by linarith, hk, hk', hag,
    hfo'.symm.trans hfo, hC, hC'⟩

/-- **Standard kinks follow the framed moves.**  If two knot diagrams differ by an isotopy of the
plane, a framed first move, a second move or a third move, then they have standard kinks of every
type which are related by framed moves. -/
theorem exists_curled_of_generator (τ : Bool × Bool) (D E : PlaneDiagram 1)
    (h : D.PlaneIsotopic E ∨ D.IsFOmega1 E ∨ D.IsOmega2 E ∨ D.IsOmega3 E) :
    ∃ D' E', Curled τ D D' ∧ Curled τ E E' ∧ D'.FramedReidemeisterEquivalent E' := by
  rcases h with hPI | hmove
  · obtain ⟨D', hD'⟩ := exists_curled τ D
    obtain ⟨E', hE'⟩ := exists_curled τ E
    exact ⟨D', E', hD', hE',
      hD'.framedReidemeisterEquivalent_of_numberedIsotopic hE' hPI.numberedIsotopic⟩
  · exact exists_curled_of_move Curled exists_curled_isKinkedAt_pair_lt τ hmove

/-- A first move changes the writhe by one. -/
theorem IsOmega1.writhe_eq_add_or_sub {n : ℕ} {D D' : PlaneDiagram n} (h : D.IsOmega1 D') :
    D'.writhe = D.writhe + 1 ∨ D'.writhe = D.writhe - 1 := by
  rcases h with ⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩
  · rcases D'.localWrithe_eq_one_or_neg_one h.apply_mem_crossings with e | e
    · exact Or.inl (by rw [h.writhe_eq, e])
    · exact Or.inr (by rw [h.writhe_eq, e]; ring)
  · rcases D.localWrithe_eq_one_or_neg_one h.apply_mem_crossings with e | e
    · exact Or.inr (by rw [h.writhe_eq, e]; ring)
    · exact Or.inl (by rw [h.writhe_eq, e]; ring)

/-- **Kinks change the writhe at will.**  For every knot diagram `D` and every integer `m` there
is a diagram of the same knots whose writhe is that of `D` plus `m`: insert `|m|` standard kinks
of the suitable sign. -/
theorem exists_writhe_eq_add (D : PlaneDiagram 1) (m : ℤ) :
    ∃ D' : PlaneDiagram 1, D'.writhe = D.writhe + m ∧
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  have hK1 := exists_curled_addsKink Curled exists_curled_isKinkedAt_lt
  have step : ∀ (fo : Bool) (E : PlaneDiagram 1), ∃ E' : PlaneDiagram 1,
      E'.writhe = E.writhe + kinkSign true fo ∧
        ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          E.IsDiagramOf L ↔ E'.IsDiagramOf L := by
    intro fo E
    obtain ⟨E', -, hmove⟩ := exists_curled_isForwardMove Curled hK1 (true, fo) E
    refine ⟨E', hmove.writhe_inl, fun L => ?_⟩
    obtain ⟨c, r, i, a, b, s, t, hk, -, -⟩ := hmove
    exact hk.isDiagramOf_iff L
  induction m using Int.induction_on with
  | zero => exact ⟨D, by simp, fun L => Iff.rfl⟩
  | succ m ih =>
    obtain ⟨E, hw, hE⟩ := ih
    obtain ⟨E', hw', hE'⟩ := step false E
    refine ⟨E', ?_, fun L => (hE L).trans (hE' L)⟩
    rw [hw', hw]
    simp [kinkSign]
    ring
  | pred m ih =>
    obtain ⟨E, hw, hE⟩ := ih
    obtain ⟨E', hw', hE'⟩ := step true E
    refine ⟨E', ?_, fun L => (hE L).trans (hE' L)⟩
    rw [hw', hw]
    simp [kinkSign]
    ring

/-- **The trade of first moves for framed moves, from the cancellation of two kinks.**  Suppose
that on every knot diagram, up to framed moves, two standard kinks of opposite turning sense and
with the same first passage can be inserted one after the other and removed together by framed
moves.  Then knot diagrams that are related by isotopies of the plane and Reidemeister moves of
all oriented forms, and have the same writhe, are related by isotopies of the plane, framed first
moves and second and third moves. -/
theorem OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_cancel
    (hcancel : ∀ ccw firstOver (D : PlaneDiagram 1), ∃ D₀ D₁ D₂,
      D.FramedReidemeisterEquivalent D₀ ∧ Curled (ccw, firstOver) D₀ D₁ ∧
        Curled (!ccw, firstOver) D₁ D₂ ∧ D₂.FramedReidemeisterEquivalent D₀)
    {D D' : PlaneDiagram 1} (h : D.OrientedReidemeisterEquivalent D')
    (hw : D.writhe = D'.writhe) : D.FramedReidemeisterEquivalent D' := by
  have hK1 := exists_curled_addsKink Curled exists_curled_isKinkedAt_lt
  exact framedReidemeisterEquivalent_of_curled Curled
    (fun τ D E D' E' hD hE hDE =>
      curled_wellDefined Curled exists_curled (fun τ D D' D'' h h' =>
        h.framedReidemeisterEquivalent h') exists_curled_of_generator τ hD hE hDE)
    (exists_curled_isForwardMove Curled hK1)
    (fun ccw fo D D' hm => by
      obtain ⟨D'', hC, hF⟩ := hm.exists_isFOmega1_of_placed Curled hK1
      exact ⟨D'', hC, Relation.EqvGen.rel _ _ (Or.inr (Or.inl hF))⟩)
    hcancel (fun _ _ => IsOmega2.writhe_eq) (fun _ _ => IsOmega3.writhe_eq) h hw

/-- **The trade of first moves for framed moves.**  Knot diagrams that are related by isotopies
of the plane and Reidemeister moves of all oriented forms, and have the same writhe, are related
by isotopies of the plane, framed first moves and second and third moves. -/
theorem OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_writhe_eq
    {D D' : PlaneDiagram 1} (h : D.OrientedReidemeisterEquivalent D')
    (hw : D.writhe = D'.writhe) : D.FramedReidemeisterEquivalent D' :=
  h.framedReidemeisterEquivalent_of_cancel KinkCancel.exists_curled_cancel hw

end PlaneDiagram

end Diagram
