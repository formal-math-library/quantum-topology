/-
Substituted arc diagrams computed by following their curves for finitely many steps.
-/
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# Computing a substituted arc diagram

The arcs of the diagram `D.subst E` are found by following the arcs of `D` and of the `E i`
alternately until the seam is left.  When this happens after a known number of steps, the arc of
`D.subst E` is known, and when it happens from every marked point no closed curve arises.

## Main results

* `BarNatan.isEmpty_closedCurve_of_forall_iterate`: no closed curve arises when from every point
  a free end is reached.
* `BarNatan.ArcDiagram.subst_pair_eq_of_iterate`, `BarNatan.ArcDiagram.subst_loops_of_iterate`:
  the same for the substitution of arc diagrams.
-/

namespace BarNatan

section Steps

variable {Z : Type*} [DecidableEq Z] {a b : Z → Z}

/-- If from every point a free end is reached in finitely many steps, there is no closed
curve. -/
theorem isEmpty_closedCurve_of_forall_iterate (ha : Function.Involutive a)
    (hb : Function.Involutive b)
    (h : ∀ z, ∃ n : ℕ, b ((throughStep a b)^[n] z) = (throughStep a b)^[n] z) :
    IsEmpty (ClosedCurve ha hb) := by
  refine ⟨fun ⟨c, hc⟩ => ?_⟩
  induction c using Quotient.inductionOn with
  | _ z =>
    obtain ⟨n, hn⟩ := h z
    exact hc _ (Quotient.sound (curveSetoid_iterate_throughStep ha hb n z)) hn

end Steps

namespace ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (κ i)]
  (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))

/-- A step from a point of the outer circle stays there. -/
theorem substStep_out (q : Fin k) :
    throughStep (substArc D E) substSeam (Sum.inl (Sum.inl q)) = Sum.inl (Sum.inl q) :=
  if_pos rfl

/-- A step from a marked point of a hole of `D` follows the arc of the diagram in this hole. -/
theorem substStep_hole (i : ι) (p : Fin (ks i)) :
    throughStep (substArc D E) substSeam (Sum.inl (Sum.inr ⟨i, p⟩)) =
      Sum.inr ⟨i, (E i).pair (Sum.inl p)⟩ :=
  if_neg Sum.inr_ne_inl

/-- A step from a marked point of the outer circle of an inserted diagram follows the arc of
`D`. -/
theorem substStep_rim (i : ι) (p : Fin (ks i)) :
    throughStep (substArc D E) substSeam (Sum.inr ⟨i, Sum.inl p⟩) =
      Sum.inl (D.pair (Sum.inr ⟨i, p⟩)) :=
  if_neg Sum.inl_ne_inr

variable [Fintype ι] [∀ i, Fintype (κ i)]

/-- The arc of a substituted diagram at `x` ends at `y` if `y` is reached after some steps. -/
theorem subst_pair_eq_of_iterate (x y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) (n : ℕ)
    (h : (throughStep (substArc D E) substSeam)^[n] (substArc D E (substIncl x)) = substIncl y) :
    (D.subst E).pair x = y := by
  have h1 := through_eq_of_iterate (substArc_involutive D E) substSeam_involutive
    (substSeam_substIncl x) n h (substSeam_substIncl y)
  have h2 := substProj_substIncl (ks := ks) x y
  rw [← h1] at h2
  exact h2

/-- If from every marked point a free end is reached in some steps, the closed arcs of a
substituted diagram are those of its pieces. -/
theorem subst_loops_of_iterate
    (h : ∀ z, ∃ n : ℕ, substSeam ((throughStep (substArc D E) substSeam)^[n] z) =
      (throughStep (substArc D E) substSeam)^[n] z) :
    (D.subst E).loops = D.loops + ∑ i, (E i).loops := by
  have : IsEmpty (D.SubstLoop E) :=
    isEmpty_closedCurve_of_forall_iterate (substArc_involutive D E) substSeam_involutive h
  exact (congrArg (D.loops + ∑ i, (E i).loops + ·) Fintype.card_eq_zero).trans (add_zero _)

variable {D E}

/-- An arc from the outer circle that enters a hole and ends in a hole of the diagram there. -/
theorem subst_pair_outer_inner {q : Fin k} {i : ι} {p : Fin (ks i)} {y : Σ j, Fin (ls i j)}
    (hD : D.pair (Sum.inl q) = Sum.inr ⟨i, p⟩) (hE : (E i).pair (Sum.inl p) = Sum.inr y) :
    (D.subst E).pair (Sum.inl q) = Sum.inr ⟨⟨i, y.1⟩, y.2⟩ := by
  refine subst_pair_eq_of_iterate D E _ _ 1 ?_
  change throughStep (substArc D E) substSeam (Sum.inl (D.pair (Sum.inl q))) = _
  rw [hD, substStep_hole, hE]
  rfl

/-- An arc between two holes of the diagram in one hole. -/
theorem subst_pair_inner_self {i : ι} {j : κ i} {p : Fin (ls i j)} {y : Σ j, Fin (ls i j)}
    (hE : (E i).pair (Sum.inr ⟨j, p⟩) = Sum.inr y) :
    (D.subst E).pair (Sum.inr ⟨⟨i, j⟩, p⟩) = Sum.inr ⟨⟨i, y.1⟩, y.2⟩ := by
  refine subst_pair_eq_of_iterate D E _ _ 0 ?_
  change (Sum.inr ⟨i, (E i).pair (Sum.inr ⟨j, p⟩)⟩ : SubstEnd ι ks k κ ls) = _
  rw [hE]
  rfl

/-- An arc from a hole of an inserted diagram through the rim to the outer circle. -/
theorem subst_pair_inner_outer {i : ι} {j : κ i} {p : Fin (ls i j)} {r : Fin (ks i)} {q : Fin k}
    (hE : (E i).pair (Sum.inr ⟨j, p⟩) = Sum.inl r) (hD : D.pair (Sum.inr ⟨i, r⟩) = Sum.inl q) :
    (D.subst E).pair (Sum.inr ⟨⟨i, j⟩, p⟩) = Sum.inl q := by
  refine subst_pair_eq_of_iterate D E _ _ 1 ?_
  change throughStep (substArc D E) substSeam (Sum.inr ⟨i, (E i).pair (Sum.inr ⟨j, p⟩)⟩) = _
  rw [hE, substStep_rim, hD]
  rfl

/-- An arc from a hole of an inserted diagram through the outer diagram into another one. -/
theorem subst_pair_inner_inner {i i' : ι} {j : κ i} {p : Fin (ls i j)} {r : Fin (ks i)}
    {r' : Fin (ks i')} {y : Σ j, Fin (ls i' j)}
    (hE : (E i).pair (Sum.inr ⟨j, p⟩) = Sum.inl r)
    (hD : D.pair (Sum.inr ⟨i, r⟩) = Sum.inr ⟨i', r'⟩)
    (hE' : (E i').pair (Sum.inl r') = Sum.inr y) :
    (D.subst E).pair (Sum.inr ⟨⟨i, j⟩, p⟩) = Sum.inr ⟨⟨i', y.1⟩, y.2⟩ := by
  refine subst_pair_eq_of_iterate D E _ _ 2 ?_
  change throughStep (substArc D E) substSeam (throughStep (substArc D E) substSeam
    (Sum.inr ⟨i, (E i).pair (Sum.inr ⟨j, p⟩)⟩)) = _
  rw [hE, substStep_rim, hD, substStep_hole, hE']
  rfl

/-- When the inserted diagrams lead every outer point into a hole, no closed curve arises. -/
theorem subst_loops_of_forall_exists_inner
    (h : ∀ i p, ∃ y, (E i).pair (Sum.inl p) = Sum.inr y) :
    (D.subst E).loops = D.loops + ∑ i, (E i).loops := by
  refine subst_loops_of_iterate D E ?_
  rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
  · exact ⟨0, rfl⟩
  · refine ⟨1, ?_⟩
    obtain ⟨y, hy⟩ := h i p
    rw [Function.iterate_one, substStep_hole, hy]
    rfl
  · refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply, substStep_rim, Function.iterate_one]
    rcases D.pair (Sum.inr ⟨i, p⟩) with q | ⟨i', p'⟩
    · rw [substStep_out]
      rfl
    · obtain ⟨y, hy⟩ := h i' p'
      rw [substStep_hole, hy]
      rfl
  · exact ⟨0, rfl⟩

end ArcDiagram

end BarNatan
