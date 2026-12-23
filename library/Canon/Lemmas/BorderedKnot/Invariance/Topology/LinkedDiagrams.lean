/-
The word of slabs of a marked sliced diagram is linked.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.LinkedWords
import Canon.Lemmas.BorderedKnot.Assembly.Circles
import Canon.Lemmas.BorderedKnot.StateSum.Knot

/-!
# The word of a marked sliced diagram is linked

A set of points that respects the slabs of a marked sliced diagram respects its rows, so it holds
all points or none.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isLinked_slabWord`: the word of a diagram is linked.
-/

open Autonomous.WordCat TangleB

namespace BorderedKnot

open Diagram Diagram.Sliced

/-- There is one slab for each directed row, and it is found from below. -/
theorem exists_getElem?_slabsOf : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    (∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) → IsOrientation w o →
      (slabsOf w o).length = w.length ∧
        ∀ j < w.length, ∃ x, rowSlabs (layer w j) (o.getD j []) (o.getD (j + 1) []) = [x] ∧
          (slabsOf w o)[w.length - 1 - j]? = some x
  | [], [_], _, _ => ⟨rfl, by simp⟩
  | [], [], _, h => absurd h (by simp [IsOrientation])
  | [], _ :: _ :: _, _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [], _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [_], _, h => absurd h (by simp [IsOrientation])
  | s :: w, t :: b :: o, hc, h => by
    obtain ⟨x, hx, -⟩ := exists_rowSlab (hc s List.mem_cons_self) h.1
    obtain ⟨hlen, ih⟩ :=
      exists_getElem?_slabsOf (fun r hr => hc r (List.mem_cons_of_mem _ hr)) h.2
    refine ⟨by simp [slabsOf, hx, hlen], fun j hj => ?_⟩
    cases j with
    | zero =>
      refine ⟨x, by simpa [layer] using hx, ?_⟩
      rw [slabsOf, hx, List.getElem?_append_right (by simp [hlen])]
      simp [hlen]
    | succ j =>
      simp only [List.length_cons] at hj
      obtain ⟨y, hy, hget⟩ := ih j (by omega)
      refine ⟨y, by simpa [layer] using hy, ?_⟩
      rw [slabsOf, List.getElem?_append_left (by simp [hlen]; omega)]
      rw [show (s :: w).length - 1 - (j + 1) = w.length - 1 - j by simp; omega]
      exact hget

/-- The slab of a row in the terms of the shape of the row. -/
theorem rowSlab_shape {w : List (List Elementary)} {o : List (List Bool)} {j p q : ℕ}
    {e : Elementary} (h : StateSum.RowShape w o j p e q)
    (hbot : (o.getD (j + 1) []).length = p + e.ends false + q) {x : Slab RibbonCat.sig}
    (hx : rowSlabs (layer w j) (o.getD j []) (o.getD (j + 1) []) = [x]) :
    x.left.length = p ∧ x.right.length = q ∧
      ((∃ g, x.gen = .box g ∧ (e = .crossPos ∨ e = .crossNeg)) ∨
        (∃ a, x.gen = .cap a ∧ e = .max) ∨ (∃ a, x.gen = .cup a ∧ e = .min)) := by
  have hk : pieceKind (layer w j) = e := (pieceKind_eq_turnPiece _).trans h.turnPiece_eq
  have hi : pieceIndex (layer w j) - 1 = p := by
    rw [pieceIndex_eq_turnAt, h.turnAt_eq, Nat.add_sub_cancel]
  cases e
  case id => exact absurd rfl h.ne_id
  all_goals
    simp only [rowSlabs, hk, hi, slabGen, Option.toList_some, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hx
    subst hx
    refine ⟨?_, ?_, by simp⟩ <;> simp [Elementary.ends] at hbot ⊢ <;> omega

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- **The word of slabs of a diagram is linked.** -/
theorem isLinked_slabWord : IsLinked D.slabWord := by
  have hd := D.isRowDiagram
  obtain ⟨hlen, hget⟩ := exists_getElem?_slabsOf hd.one_turn hd.oriented
  set L := D.word.length
  have hor : ∀ j < L, orientedRow (layer D.word j) (D.dir.getD j []) (D.dir.getD (j + 1) []) =
      true := fun j hj => StateSum.IsOrientation.orientedRow_layer hd.oriented hj
  have key : ∀ Z : ℕ → ℕ → Prop, (∀ k s, D.slabWord[k]? = some s → RespectsSlab Z k s) →
      ¬ Z 1 0 → ∀ k i, IsPoint D.slabWord k i → ¬ Z k i := by
    intro Z hZ hlast
    have hrows : ∀ j < L, StateSum.RespectsRow D.word (fun i t => Z (L - i) (t - 1)) j := by
      intro j hj
      obtain ⟨q, hs⟩ := hd.shape hj
      obtain ⟨x, hx, hxget⟩ := hget j hj
      obtain ⟨hl, hr, hg⟩ := rowSlab_shape hs
        (by rw [(length_of_orientedRow (hor j hj)).2, hs.bottom_eq, hs.bottom]) hx
      obtain ⟨r1, r2, r3⟩ := hZ _ x hxget
      rw [show L - 1 - j + 1 = L - j by omega] at r1 r2 r3
      rw [show L - 1 - j = L - (j + 1) by omega] at r1 r2 r3
      refine hs.respectsRow (fun t ht ht' => (r1 (t - 1) (by omega)).symm) (fun i hi => ?_) ?_
      · have := (r2 i (by omega)).symm
        rcases hg with ⟨a, ha, he | he⟩ | ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          simpa [hl, ha, he, Gen.dom, Gen.cod, Elementary.ends] using this
      · intro side a ha
        rcases hg with ⟨g, hgen, he | he⟩ | ⟨g, hgen, he⟩ | ⟨g, hgen, he⟩
        all_goals
          rw [hgen] at r3
          simp only [hl] at r3
          cases side <;> simp [he, Elementary.ends] at ha
          all_goals
            obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
            all_goals simp [he, StateSum.levelOf, Elementary.through, r3]
    intro k i hp
    obtain ⟨l, hk, hl, hi⟩ := hp
    cases k with
    | zero =>
      obtain rfl : [] = l := hl
      simp at hi
    | succ m =>
      have hm : m < L := hlen ▸ (show m < (slabsOf D.word D.dir).length from hk)
      obtain ⟨x, hx, hxget⟩ := hget (L - 1 - m) (by omega)
      obtain ⟨y, hy, -, htgt, -⟩ :=
        exists_rowSlab (hd.one_turn _ (by
          rw [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)) (hor (L - 1 - m) (by omega))
      obtain rfl : x = y := by rw [hx] at hy; simpa using hy
      rw [show L - 1 - (L - 1 - m) = m by omega] at hxget
      rw [show slabsOf D.word D.dir = D.slabWord from rfl] at hxget
      rw [List.take_add_one, hxget] at hl
      obtain ⟨a, -, hm'⟩ := isPath_append_iff.1 hl
      obtain rfl : x.tgt = l := hm'.2
      rw [htgt, List.length_map, (length_of_orientedRow (hor (L - 1 - m) (by omega))).1] at hi
      have := StateSum.IsRowDiagram.not_of_respects hd
        (StateSum.IsRowDiagram.sameCycle_of_leaders hd (le_of_eq D.oneComponent)) hrows
        (by
          have hpos := List.length_pos_iff.2 hd.ne_nil
          show ¬ Z (L - (L - 1)) (1 - 1)
          rw [show L - (L - 1) = 1 by omega]
          exact hlast)
        (i := L - 1 - m) (t := i + 1) (by omega) hi
      simpa [show L - (L - 1 - m) = m + 1 by omega] using this
  intro Z hZ k i k' i' hp hp'
  by_cases h : Z 1 0
  · have hn := key (fun a b => ¬ Z a b) (fun a s hs => by
      obtain ⟨h1, h2, h3⟩ := hZ a s hs
      refine ⟨fun c hc => not_congr (h1 c hc), fun c hc => not_congr (h2 c hc), ?_⟩
      obtain ⟨l, g, r⟩ := s
      cases g with
      | box g => exact ⟨not_congr h3.1, not_congr h3.2⟩
      | cup a => exact not_congr h3
      | cap a => exact not_congr h3) (fun e => e h)
    exact iff_of_true (not_not.1 (hn k i hp)) (not_not.1 (hn k' i' hp'))
  · exact iff_of_false (key Z hZ h k i hp) (key Z hZ h k' i' hp')

end MarkedSlicedDiagram

end BorderedKnot
