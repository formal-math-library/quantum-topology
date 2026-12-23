/-
The code read off an oriented row diagram is its planar diagram code.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Induction
import Canon.Lemmas.BorderedKnot.StateSum.Reach
import Canon.Lemmas.Diagram.SlicedDarts
import Canon.Lemmas.Diagram.SlicedPlanar

/-!
# The state sum and the code of a row diagram

For an oriented row diagram the arcs of `Diagram.Sliced.toPD` pair the ends at crossings, because
a strand that returned backwards would change its direction.  The code carries the orientation of
the picture, and is a code read off the row diagram, so the state sum is its symmetrised
Alexander polynomial.

## Main results

* `BorderedKnot.StateSum.IsRowDiagram.exists_orientation`: the orientation of the code.
* `BorderedKnot.StateSum.IsRowDiagram.value_eq_symmetrizedAlexander`: the state sum of a row
  diagram.
-/

open scoped LaurentPolynomial

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Function

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- A row with one piece that is not a vertical strand has it where `turnAt` says. -/
theorem eq_turn_of_countP {s₁ s₂ : List Elementary} {e : Elementary} (he : e ≠ Elementary.id)
    (h : (s₁ ++ e :: s₂).countP (fun e => e ≠ Elementary.id) = 1) :
    turnAt (s₁ ++ e :: s₂) = s₁.length ∧ turnPiece (s₁ ++ e :: s₂) = e ∧
      ∀ side, simpleEnds s₁ side = s₁.length := by
  have h₁ : s₁.countP (fun e => e ≠ Elementary.id) = 0 := by
    rw [List.countP_append, List.countP_cons_of_pos (by simpa using he)] at h
    omega
  have hrep : s₁ = List.replicate s₁.length Elementary.id :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => by simpa using List.countP_eq_zero.1 h₁ b hb⟩
  have hat : ∀ n, turnAt (List.replicate n Elementary.id ++ e :: s₂) = n := by
    intro n
    induction n with
    | zero => simp [turnAt, List.findIdx_cons, he]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, turnAt, List.findIdx_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, cond_false]
      exact congrArg (· + 1) ih
  have h₂ : turnAt (s₁ ++ e :: s₂) = s₁.length := by rw [hrep, hat, List.length_replicate]
  refine ⟨h₂, by simp [turnPiece, h₂], fun side => ?_⟩
  rw [hrep, simpleEnds_replicate, List.length_replicate]

/-- The direction along a strand. -/
theorem IsRowDiagram.along_iterate (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g)
    (n : ℕ) : along o ((Sliced.next w)^[n] g) = along o g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', hd.along_next (hg.iterate_next hd.sliced n), ih]

/-- The other end of an arc has the other direction. -/
theorem IsRowDiagram.along_firstCross (hd : IsRowDiagram w o) {g g' : ℕ × Bool × ℕ}
    (hg : IsEnd w g) (h : FirstCross w (Sliced.cross g) g') : along o g' = !along o g := by
  obtain ⟨k, -, -, rfl⟩ := h
  rw [hd.along_iterate (hg.cross hd.sliced), along_cross (hg.isOuter hd.sliced)]

/-- The arcs of a row diagram pair the ends at crossings. -/
theorem IsRowDiagram.edgeFun_pairing (hd : IsRowDiagram w o) :
    (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d := by
  have hw := hd.sliced
  have hfirst : ∀ d, FirstCross w (Sliced.cross (dartEnd w d)) (dartEnd w (edgeFun w d)) := by
    intro d
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    rw [dartEnd_edgeFun hw]
    exact firstCross_walk hw hD hDc
  refine ⟨fun d => dartEnd_injective ?_, fun d h => ?_⟩
  · obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    exact ((hfirst d).reverse hw hD (dartEnd w (edgeFun w (edgeFun w d)))).1
      (hfirst (edgeFun w d)) |>.unique (firstCross_self hDc)
  · have h₁ := hd.along_firstCross (mem_dartEnds_iff.mp (dartEnd_mem d)).1 (hfirst d)
    rw [h] at h₁
    simp at h₁

/-- The direction changes across a crossing of the code. -/
theorem IsRowDiagram.along_dartEnd_opp (hd : IsRowDiagram w o)
    (c : Fin ((dartEnds w).length / 4)) (i : ZMod 4) :
    along o (dartEnd w (c, i + 2)) = !along o (dartEnd w (c, i)) := by
  obtain ⟨j, s₁, e, s₂, hrow, he, h₀, h₁, h₂, h₃⟩ := exists_piece_dartEnd c
  have hexit : exit w (dartEnd w (c, i)) = dartEnd w (c, i + 2) := by
    have e2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧
        ((3 : ZMod 4) + 2 = 1) := by decide
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hk : ∀ side a, a < 2 → exit w (j, side, simpleEnds s₁ side + a) =
        (j, !side, simpleEnds s₁ (!side) + (1 - a)) := by
      intro side a ha
      rw [exit_eq w j s₁ s₂ e hrow side a (by
        cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends])]
      cases e <;> simp_all [Elementary.isCross, Elementary.through]
    have h00 := hk false 0 (by omega)
    have h01 := hk false 1 (by omega)
    have h10 := hk true 0 (by omega)
    have h11 := hk true 1 (by omega)
    rcases key i with rfl | rfl | rfl | rfl <;> simp_all
  rw [← hexit, hd.along_exit (mem_dartEnds_iff.mp (dartEnd_mem (c, i))).1]

/-- **The orientation of the code** of a row diagram. -/
theorem IsRowDiagram.exists_orientation (hd : IsRowDiagram w o) :
    ∃ O : (toPD w).Orientation,
      ∀ d, O.out d = !along o ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0)) := by
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hd.sliced hd.edgeFun_pairing)] at hD
  subst hD
  refine ⟨⟨fun d => !along o (dartEnd w d), fun d => ?_, fun d => ?_, fun _ => true⟩, fun d => rfl⟩
  · obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    show (!along o (dartEnd w (edgeFun w d))) = !!along o (dartEnd w d)
    rw [dartEnd_edgeFun hd.sliced,
      hd.along_firstCross hD (firstCross_walk hd.sliced hD hDc)]
  · show (!along o (dartEnd w (d.1, d.2 + 2))) = !!along o (dartEnd w d)
    rw [hd.along_dartEnd_opp]

/-- **The code of a row diagram is read off it.** -/
theorem IsRowDiagram.nonempty_codeOf (hd : IsRowDiagram w o) (O : (toPD w).Orientation)
    (hO : ∀ d, O.out d = !along o ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0))) :
    Nonempty (CodeOf w o (toPD w) O) := by
  revert O
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hd.sliced hd.edgeFun_pairing)] at hD
  subst hD
  intro O hO
  have hrow : ∀ c : Fin ((dartEnds w).length / 4),
      let j := (dartEnd w (c, 0)).1
      let p := turnAt (layer w j)
      j < w.length ∧ (turnPiece (layer w j)).isCross = true ∧
        dartEnd w (c, 0) = (j, false, p) ∧ dartEnd w (c, 1) = (j, false, p + 1) ∧
        dartEnd w (c, 2) = (j, true, p + 1) ∧ dartEnd w (c, 3) = (j, true, p) ∧
        isNegEnd w (dartEnd w (c, 0)) = decide (turnPiece (layer w j) = Elementary.crossNeg) := by
    intro c
    obtain ⟨j, s₁, e, s₂, hrow, he, h₀, h₁, h₂, h₃⟩ := exists_piece_dartEnd c
    obtain ⟨hat, hpiece, hends⟩ := eq_turn_of_countP (s₁ := s₁) (s₂ := s₂) (e := e)
      (by rintro rfl; simp [Elementary.isCross] at he) (hd.one_turn _ (List.mem_of_getElem? hrow))
    rw [hends] at h₀ h₁ h₂ h₃
    simp only [h₀, h₁, h₂, h₃, layer_eq_of_getElem? hrow, hat, hpiece, he, true_and]
    refine ⟨(List.getElem?_eq_some_iff.1 hrow).1, ?_⟩
    have hp := pieceAt_eq w j s₁ s₂ e hrow false 0 (by
      cases e <;> simp_all [Elementary.isCross, Elementary.ends])
    rw [hends, Nat.add_zero] at hp
    rw [isNegEnd, hp]
    cases e <;> simp_all [Elementary.isCross]
  refine ⟨⟨dartEnd w, dartEnd_injective, fun c => (dartEnd w (c, 0)).1, fun c => (hrow c).1,
    fun c => (hrow c).2.1, fun j hj hc => ?_, fun c => (hrow c).2.2.1, fun c => (hrow c).2.2.2.1,
    fun c => (hrow c).2.2.2.2.1, fun c => (hrow c).2.2.2.2.2.1, fun d => ?_, fun c => ?_,
    fun d => hO d⟩⟩
  · obtain ⟨q, hs⟩ := hd.shape hj
    obtain ⟨c, h₀, -⟩ := exists_crossing_dartEnd hs.row hc
    exact ⟨c, by simp [h₀]⟩
  · obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    show FirstCross w _ (dartEnd w (edgeFun w d))
    rw [dartEnd_edgeFun hd.sliced]
    exact firstCross_walk hd.sliced hD hDc
  · obtain ⟨-, hc, -, -, -, -, hneg⟩ := hrow c
    have hget : (dartEnds w).getD (4 * c.val) (0, false, 0) = dartEnd w (c, 0) := by
      rw [dartEnd, show (0 : ZMod 4).val = 0 from rfl, Nat.add_zero]
    dsimp only [PD.overOfOdd]
    simp only [hget, hneg]
    revert hc
    cases turnPiece (layer w (dartEnd w (c, 0)).1) <;> simp [Elementary.isCross] <;> decide

/-- A code without free components has a crossing on the strand of every leader. -/
theorem IsRowDiagram.exists_cross_of_loops (hd : IsRowDiagram w o) (hl : (toPD w).loops = 0) :
    ∀ g ∈ leaders w, ∃ x ∈ orbit w g, isCrossEnd w x = true := by
  revert hl
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hd.sliced hd.edgeFun_pairing)] at hD
  subst hD
  intro hl g hg
  have h := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 hl) g hg
  rw [List.all_eq_true] at h
  push Not at h
  simpa using h

/-- **The state sum of a row diagram with crossings and without free components is the
symmetrised Alexander polynomial of its code.** -/
theorem IsRowDiagram.value_eq_symmetrizedAlexander (hd : IsRowDiagram w o)
    (hn : 0 < (toPD w).numCrossings) (hl : (toPD w).loops = 0) (O : (toPD w).Orientation)
    (hO : ∀ d, O.out d = !along o ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0))) :
    value (Knot.CrowellMurasugi.tUnit : (ℤ[T;T⁻¹])ˣ) w o ∅
        (fun j => decide (turnPiece (layer w j) = Elementary.crossPos)) =
      LinkPoly.symmetrizedAlexander (toPD w) O := by
  obtain ⟨C⟩ := hd.nonempty_codeOf O hO
  exact C.value_eq_symmetrizedAlexander hd hn hl (toPD w).isPlanar
    (hd.reach_of_leaders (hd.exists_cross_of_loops hl))

end BorderedKnot.StateSum
