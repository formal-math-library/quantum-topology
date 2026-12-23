/-
The round closure of the slots on the screen of a book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotDiagram

/-!
# The closed diagram of the slots

The slots on the screen of a book, closed by the round closure with the vertical ribbons at the
seam, are the closed braid moved by the isotopy of the screen.

## Main results

* `FieldTheoryResults.Orbifold.map_boxMap_slotDiagram`: the closed slots.
-/

open Set Filter Topology CategoryTheory MonoidalCategory Manifold
open RibbonGraphB hiding boxMap
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (spot seamPlace straightPos columnShift slant)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}

/-- **The closed slots of a screen**: with the vertical ribbons at the seam they are the closed
braid moved by the isotopy of the screen, the components in their colours. -/
theorem map_boxMap_slotDiagram (E : BookScene C) {r : ℕ} {g : Fin r → Fin n}
    {lk : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hlk : Braid.IsClosedBraidFrom w g lk)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsSupportedFamily univ Φ)
    (hvert : ∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
      Φ 1 (linkStrand lk i s + (0, 0, u)) = Φ 1 (linkStrand lk i s) + (0, 0, u))
    (hstrand : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (columnShift C.point
        (fun k => Cell.windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 1 t
        (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time t) k)))) t)
    {comp : Fin n → Fin r} (hcomp : ∀ k, (Braid.strandPerm w).SameCycle (g (comp k)) k)
    (Y : Fin r → Cat) {a : Fin n → Cat} (hY : ∀ k, a k = Y (comp k))
    (ha : ∀ k, a (Braid.strandPerm w k) = a k)
    {D : Diagram (slotBoundary a) (slotBoundary a)}
    (hD : D.figure = ⨆ k, curveFigureOn (Icc (0 : ℝ) 1) (E.slot k) (fun _ => (1, 0, 0))
      (outward false) (a k)) :
    (D.figure ⊔ (slotBoundary a).cylinder.map (stretchHeight 1 3)).map
        (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
      (linkFigure lk Y).map (Φ 1) := by
  set ε := E.margin with hεdef
  have hne := E.one_sub_pos.ne'
  have hB := E.isBox
  have hbd : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) :=
    differentiable_boxMap hB
  obtain ⟨b, hb, hτ⟩ := E.boxTime_eq
  have hτ0 : E.boxTime 0 = 1 - ε := by rw [hτ 0 ⟨by linarith, by linarith⟩]; ring
  have hτ1 : E.boxTime 1 = ε := by rw [hτ 1 ⟨by linarith, by linarith⟩]; ring
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  have hεl : ε ≤ 1 / (10 * (bookFlips w).length) := by
    have e : 1 / (10 * ((bookFlips w).length : ℝ)) =
        8 / 10 * (1 / (8 * (bookFlips w).length)) := by ring
    linarith [E.margin_lt, E.seamTime_le, E.seamTime_pos]
  have hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) → ∀ y,
      Coordinates.columnDepth C.point (fun k => Cell.windowTime (bookFlips w).length k.1 0)
        s.slopes C.width C.duration t y = 0 := fun t ht htn y =>
    (Cell.abs_columnDepth_le _ _ C.width_pos C.duration_pos C.duration_le E.seamTime_le
      C.column_le ht y).2 htn
  -- the moved strands
  set S' : Fin n → ℝ → ℝ × ℝ × ℝ := fun k t => boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
    (fun h => 1 - ε - (1 - 2 * ε) * h) (E.slot k ((1 - ε - t) / (1 - 2 * ε))) with hS'
  have hS'd : ∀ k, Differentiable ℝ (S' k) := fun k => by
    have h₁ : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
        fun h => 1 - ε - (1 - 2 * ε) * h) := by
      unfold boxMap
      fun_prop
    exact h₁.comp (((Cell.contDiff_seamSlot (bookSchedule w) C.duration_pos C.duration_lt
      k).differentiable (by simp)).comp (by fun_prop))
  have hS'eq : ∀ k t, S' k t = spot n (columnShift C.point
      (fun k => Cell.windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 1 t
      (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time t) k)))) t := fun k t =>
    Cell.boxMap_seamSlot hne (bookSchedule w) k t
  rw [Coordinates.map_linkFigure hlk hΦ hvert hS'd
    (fun k t ht => (hstrand k t ht).trans (hS'eq k t).symm) hcomp Y]
  simp only [← hY]
  -- the box
  have hin : D.figure.map (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
      ⨆ k, curveFigureOn (Icc ε (1 - ε)) (S' k) (fun _ => (0, 0, 1)) 1 (a k) := by
    rw [hD, Figure.map_iSup]
    refine iSup_congr fun k => ?_
    rw [map_curveFigureOn_eqOn (γ' := fun u => S' k (1 - ε - (1 - ε - ε) * u))
      (ν' := fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) zero_lt_one
      ((Cell.contDiff_seamSlot (bookSchedule w) C.duration_pos C.duration_lt k).differentiable
        (by simp)) ((hS'd k).comp (by fun_prop)) (fun u _ => hbd _) ?_ ?_]
    · have := curveFigure_comp_affine_rev (show ε < 1 - ε by linarith [E.margin_lt_half]) (S' k)
        (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (-1) (a k)
      rw [neg_neg] at this
      rw [show outward false = (-1 : ℝ) by simp [outward]]
      exact this
    · intro u hu
      have e : (1 - ε - (1 - ε - (1 - ε - ε) * u)) / (1 - 2 * ε) = u := by
        rw [div_eq_iff hne]
        ring
      show boxMap _ _ _ E.boxTime (E.slot k u) = boxMap _ _ _ (fun h => 1 - ε - (1 - 2 * ε) * h)
        (E.slot k ((1 - ε - (1 - ε - (1 - ε - ε) * u)) / (1 - 2 * ε)))
      have hs : (E.slot k u).2.2 = u := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
        (slot_eq_screenLanes E k hu)
      rw [e]
      simp only [boxMap, hs, hτ u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      rfl
    · intro u _
      refine ⟨1, one_pos, 0, ?_⟩
      rw [zero_smul, add_zero]
      simpa using fderiv_boxMap_fst hB _
  -- the seam
  let π := Braid.strandPerm w
  have hring : ∀ (k : Fin n) (top : Bool), EqOn (S' k)
      (boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
        (seamPlace n (.inr (bif top then k else π k)))) (seamSpan ε top) := by
    intro k top t ht
    have h := Cell.eqOn_slot_boxRing (W := bookWord w) hne (bookSchedule w) (Cell.bookFlips_pos w)
      hεl E.margin_pos.le (ε' := E.seamTime)
      (show ε < 2 * E.seamTime by linarith [E.margin_lt, E.seamTime_pos]) E.margin_lt_half.le
      hcol k top ht
    have hz : ((E.slot k (RibbonGraphB.level top)).1, (E.slot k (RibbonGraphB.level top)).2.1) =
        seamPlace n (.inr (bif top then k else π k)) := by
      have hr := endRoom_pos E
      cases top
      · rw [slot_eq_screenLanes E k (t := RibbonGraphB.level false) (by simp [RibbonGraphB.level])]
        simp only [seamPlace_slot, cond_false, π, ← Stages.strandPerm_bookWord w]
        exact (bentStrand_ends E k 0 0).1 hr.le
      · rw [slot_eq_screenLanes E k (t := RibbonGraphB.level true) (by simp [RibbonGraphB.level])]
        simp only [seamPlace_slot, cond_true]
        exact (bentStrand_ends E k 0 1).2 (by linarith)
    refine (hS'eq k t).trans (h.trans ?_)
    exact congrArg (fun p => boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 p t) hz
  have hout : ((slotBoundary a).cylinder.map (stretchHeight 1 3)).map
      (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
      ⨆ k, ⨆ top : Bool, curveFigureOn (seamSpan ε top) (S' k) (fun _ => (0, 0, 1)) 1 (a k) := by
    rw [map_boxMap_cylinder hB (slotBoundary_isCentred a) hτ0 hτ1 E.margin_pos,
      show (slotBoundary a).pts = range fun k : Fin n =>
        (seamPlace n (.inr k), ((1 : ℝ), (0 : ℝ)), a k, false) from rfl, iSup_range]
    simp only [show -outward false = (1 : ℝ) by simp [outward]]
    rw [iSup_comm (ι := Fin n), iSup_comm (ι := Fin n)]
    refine iSup_congr fun top => ?_
    have hspan : ∀ k, curveFigureOn (seamSpan ε top) (S' k) (fun _ => (0, 0, 1)) 1 (a k) =
        curveFigureOn (seamSpan ε top) (boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
          (seamPlace n (.inr (bif top then k else π k)))) (fun _ => (0, 0, 1)) 1
          (a (bif top then k else π k)) := fun k => by
      obtain ⟨c, d, hcd, hspan⟩ : ∃ c d : ℝ, c < d ∧ seamSpan ε top = Icc c d := by
        cases top
        · exact ⟨1 - ε, 1, by linarith [E.margin_pos], by simp [seamSpan]⟩
        · exact ⟨0, ε, E.margin_pos, by simp [seamSpan]⟩
      have hc : a (bif top then k else π k) = a k := by cases top <;> simp [π, ha]
      rw [hc, hspan]
      exact curveFigureOn_congr hcd (hS'd k) (differentiable_boxRing _ _ _ _)
        (hspan ▸ hring k top) (fun _ _ => rfl) _ _
    simp only [hspan]
    cases top
    · exact (Equiv.iSup_comp (g := fun k => curveFigureOn (seamSpan ε false)
        (boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (seamPlace n (.inr k))) (fun _ => (0, 0, 1)) 1
        (a k)) π).symm
    · rfl
  rw [Figure.map_sup, hin, hout, ← iSup_sup_eq]
  refine iSup_congr fun k => ?_
  rw [iSup_bool_eq, ← curveFigureOn_union, ← curveFigureOn_union]
  congr 1
  have h1 := E.margin_pos
  have h2 := E.margin_lt_half
  simp only [seamSpan, Bool.false_eq_true, if_false, if_true]
  rw [← union_assoc, union_comm (Icc ε (1 - ε)), Icc_union_Icc_eq_Icc h1.le (by linarith),
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)]

end FieldTheoryResults.Orbifold

end
