/-
The word of slabs of a marked sliced diagram.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Moves
import Canon.Lemmas.BorderedKnot.Euler.Rows
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# The word of slabs of a marked sliced diagram

The rows of an oriented sliced diagram, read from the bottom, are slabs of the presented ribbon
category: a minimum is a cup, a maximum is a cap, a crossing is a box with its kind, and the label
of a strand says whether it runs downwards.  The word of a closed diagram is a path from the empty
word to itself.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isPath_slabWord`: the word of a diagram is closed.
* `BorderedKnot.MarkedSlicedDiagram.map_slabPiece_slabWord`: its slabs give the pieces of the
  rows.
* `BorderedKnot.MarkedSlicedDiagram.exists_slabWord_eq_cons`: the word starts with the cup of the
  marked minimum, and the other slabs give the pieces above it.
-/

namespace BorderedKnot

open Diagram Diagram.Sliced Autonomous.WordCat TangleB

/-- The node of a piece whose left upper end has the direction `x` and whose lower ends have the
directions `y` and `z`, upwards being `true`: none for a vertical strand. -/
def slabGen (e : Elementary) (x y z : Bool) : Option (Gen RibbonCat.sig) :=
  match e with
  | .id => none
  | .crossPos => some (.box (true, !y, !z))
  | .crossNeg => some (.box (false, !y, !z))
  | .max => some (.cap y)
  | .min => some (.cup (!x))

/-- The slab of a row with directions `t` above and `b` below it, upwards being `true`: the
labels say whether a strand runs downwards. -/
def rowSlabs (s : List Elementary) (t b : List Bool) : List (Slab RibbonCat.sig) :=
  let i := pieceIndex s - 1
  (slabGen (pieceKind s) (t.getD i false) (b.getD i false) (b.getD (i + 1) false)).toList.map
    fun g => ⟨(b.take i).map not, g, (b.drop (i + (pieceKind s).ends false)).map not⟩

/-- The slabs of the rows, listed from the top down, with the directions on their lines, read
from the bottom up. -/
def slabsOf : List (List Elementary) → List (List Bool) → List (Slab RibbonCat.sig)
  | s :: w, t :: b :: o => slabsOf w (b :: o) ++ rowSlabs s t b
  | _, _ => []

/-- The piece of a slab, with its position and, for a cap, whether its left end runs upwards. -/
def slabPiece (x : Slab RibbonCat.sig) : Piece :=
  match x.gen with
  | .box g => Piece.crossing g.1 (x.left.length + 1)
  | .cup _ => (.min, x.left.length + 1, false)
  | .cap a => (.max, x.left.length + 1, a)

/-- A row that begins with a piece other than a vertical strand. -/
theorem exists_rowSlab_of_ne_id {e : Elementary} (he : e ≠ .id) {r : ℕ} {t b : List Bool}
    (h : orientedRow (e :: List.replicate r .id) t b = true) :
    ∃ x, rowSlabs (e :: List.replicate r .id) t b = [x] ∧ x.src = b.map not ∧
      x.tgt = t.map not ∧ slabPiece x = pieceOfRow (e :: List.replicate r .id) b := by
  have hk : pieceKind (e :: List.replicate r .id) = e := by simp [pieceKind, he]
  have hi : pieceIndex (e :: List.replicate r .id) = 1 := by
    simp [pieceIndex, List.findIdx_cons, he]
  cases e
  case id => exact absurd rfl he
  all_goals
    rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h
    all_goals
      obtain ⟨rfl, -⟩ := StateSum.eq_of_orientedRow_replicate h.2
      simp [rowSlabs, slabGen, slabPiece, pieceOfRow, hk, hi, Slab.src, Slab.tgt, Gen.dom,
        Gen.cod, Piece.crossing, Elementary.ends, Bool.eq_not, h.1]

/-- A vertical strand in front of a row is a passive strand in front of its slab. -/
theorem rowSlabs_id_cons (s : List Elementary) (x y : Bool)
    (t b : List Bool) :
    rowSlabs (Elementary.id :: s) (x :: t) (y :: b) =
      (rowSlabs s t b).map (Slab.addLeft [!y]) := by
  have hk : pieceKind (Elementary.id :: s) = pieceKind s := by simp [pieceKind]
  have hi : pieceIndex (Elementary.id :: s) = pieceIndex s + 1 := by
    simp [pieceIndex, List.findIdx_cons]
  obtain ⟨i, hi'⟩ : ∃ i, pieceIndex s = i + 1 := ⟨_, rfl⟩
  simp [rowSlabs, hk, hi, hi', Nat.add_right_comm i 1, List.map_map, Function.comp_def,
    Slab.addLeft]

/-- A directed row with one piece other than a vertical strand is one slab from the line below it
to the line above it. -/
theorem exists_rowSlab : ∀ {s : List Elementary} {t b : List Bool},
    s.countP (fun e => e ≠ Elementary.id) = 1 → orientedRow s t b = true →
      ∃ x, rowSlabs s t b = [x] ∧ x.src = b.map not ∧ x.tgt = t.map not ∧
        slabPiece x = pieceOfRow s b
  | [], _, _, hc, _ => by simp at hc
  | e :: s, t, b, hc, h => by
    by_cases he : e = Elementary.id
    · subst he
      rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
      obtain ⟨rfl, h⟩ := h
      have hc' : s.countP (fun e => e ≠ Elementary.id) = 1 := by simpa using hc
      obtain ⟨z, hz, hsrc, htgt, hp⟩ := exists_rowSlab hc' h
      refine ⟨z.addLeft [!x], by rw [rowSlabs_id_cons, hz]; rfl, by simp [hsrc],
        by simp [htgt], ?_⟩
      have h1 : pieceKind (Elementary.id :: s) = pieceKind s := by simp [pieceKind]
      have h2 : pieceIndex (Elementary.id :: s) = pieceIndex s + 1 := by
        simp [pieceIndex, List.findIdx_cons]
      obtain ⟨i, hi⟩ : ∃ i, pieceIndex s = i + 1 := ⟨_, rfl⟩
      have h3 : slabPiece (z.addLeft [!x]) =
          ((slabPiece z).1, (slabPiece z).2.1 + 1, (slabPiece z).2.2) := by
        obtain ⟨l, g, r⟩ := z
        cases g <;> simp [slabPiece, Slab.addLeft, Piece.crossing]
      rw [h3, hp]
      simp [pieceOfRow, h1, h2, hi]
    · obtain ⟨r, rfl⟩ : ∃ r, s = List.replicate r Elementary.id := by
        refine ⟨s.length, List.eq_replicate_iff.2 ⟨rfl, fun a ha => ?_⟩⟩
        simp [he, List.countP_eq_zero] at hc
        exact hc a ha
      exact exists_rowSlab_of_ne_id he h

/-- The slabs of directed rows lead from the last line to the first, and give their pieces. -/
theorem isPath_slabsOf : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    (∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) → IsOrientation w o →
      IsPath ((o.getLastD []).map not) (slabsOf w o) ((o.headD []).map not) ∧
        (slabsOf w o).map slabPiece =
          ((w.zip o.tail).map fun r => pieceOfRow r.1 r.2).reverse
  | [], [t], _, _ => ⟨rfl, rfl⟩
  | [], [], _, h => absurd h (by simp [IsOrientation])
  | [], _ :: _ :: _, _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [], _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [_], _, h => absurd h (by simp [IsOrientation])
  | s :: w, t :: b :: o, hc, h => by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨x, hx, hsrc, htgt, hp⟩ := exists_rowSlab (hc s List.mem_cons_self) h₁
    obtain ⟨ih₁, ih₂⟩ := isPath_slabsOf (fun r hr => hc r (List.mem_cons_of_mem _ hr)) h₂
    refine ⟨?_, by simp [slabsOf, hx, hp, ih₂]⟩
    rw [slabsOf, hx]
    exact ih₁.append (show IsPath _ [x] _ from ⟨hsrc.symm, htgt⟩)

/-- The lines of a directed row have as many directions as the row has ends. -/
theorem length_of_orientedRow : ∀ {s : List Elementary} {t b : List Bool},
    orientedRow s t b = true → t.length = simpleEnds s true ∧ b.length = simpleEnds s false
  | [], [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [orientedRow] at h
  | e :: s, t, b, h => by
    cases e <;> rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h
    all_goals
      obtain ⟨h₁, h₂⟩ := length_of_orientedRow h.2
      simp [simpleEnds, Elementary.ends] at h₁ h₂ ⊢
      omega

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The word of slabs of a diagram, read from the bottom. -/
def slabWord : List (Slab RibbonCat.sig) := slabsOf D.word D.dir

/-- The lines above the first row and below the last row have no directions. -/
theorem dir_boundary : D.dir.headD [] = [] ∧ D.dir.getLastD [] = [] := by
  have key : ∀ {w : List (List Elementary)} {o : List (List Bool)} {n m : ℕ},
      IsSliced w n m → IsOrientation w o → w ≠ [] →
        (o.headD []).length = m ∧ (o.getLastD []).length = n := by
    intro w
    induction w with
    | nil => intro o n m _ _ h; exact absurd rfl h
    | cons s w ih =>
      intro o n m hw ho _
      match o, ho with
      | [], h => simp [IsOrientation] at h
      | [_], h => simp [IsOrientation] at h
      | t :: b :: o, h =>
        have hlen := length_of_orientedRow h.1
        refine ⟨hlen.1.trans hw.1, ?_⟩
        rcases w with _ | ⟨s', w⟩
        · rcases o with _ | ⟨c, o⟩
          · simpa using hlen.2.trans (show simpleEnds s false = n from hw.2.symm)
          · simp [IsOrientation] at h
        · simpa using (ih hw.2 h.2 (by simp)).2
  have := key D.closed.1 D.oriented D.isRowDiagram.ne_nil
  exact ⟨List.length_eq_zero_iff.1 this.1, List.length_eq_zero_iff.1 this.2⟩

/-- **The word of slabs of a diagram is closed.** -/
theorem isPath_slabWord : IsPath (S := RibbonCat.sig) [] D.slabWord [] := by
  have h := (isPath_slabsOf D.closed.2 D.oriented).1
  rwa [D.dir_boundary.1, D.dir_boundary.2] at h

/-- The slabs of a diagram give the pieces of its rows, from the bottom up. -/
theorem map_slabPiece_slabWord :
    D.slabWord.map slabPiece =
      ((D.word.zip D.dir.tail).map fun r => pieceOfRow r.1 r.2).reverse :=
  (isPath_slabsOf D.closed.2 D.oriented).2

/-- The word of a diagram starts with the cup of the marked minimum, and the slabs after it give
the pieces above that minimum. -/
theorem exists_slabWord_eq_cons :
    ∃ (a : Bool) (W : List (Slab RibbonCat.sig)),
      D.slabWord = ⟨[], .cup a, []⟩ :: W ∧ W.map slabPiece = D.pieces.reverse := by
  have hne : D.slabWord ≠ [] := by
    intro h
    have h' := congrArg List.length D.map_slabPiece_slabWord
    rw [h] at h'
    have hlen : D.dir.length = D.word.length + 1 := length_eq_of_isOrientation D.oriented
    simp [hlen] at h'
    exact D.isRowDiagram.ne_nil (List.length_eq_zero_iff.1 h'.symm)
  obtain ⟨⟨l, g, r⟩, W, hW⟩ := List.exists_cons_of_ne_nil hne
  have hp := D.isPath_slabWord
  rw [hW] at hp
  have hsrc : [] = l ++ (g.dom ++ r) := hp.1
  obtain ⟨rfl, hgr⟩ := List.append_eq_nil_iff.1 hsrc.symm
  obtain ⟨hg, rfl⟩ := List.append_eq_nil_iff.1 hgr
  cases g with
  | box g => simp [Gen.dom] at hg
  | cap a => simp [Gen.dom] at hg
  | cup a =>
    refine ⟨a, W, hW, ?_⟩
    have h := congrArg List.tail D.map_slabPiece_slabWord
    rw [hW, List.map_cons, List.tail_cons, List.tail_reverse] at h
    rw [h, pieces]
    congr 1
    rw [← List.map_dropLast]
    congr 1
    have hlen : D.dir.tail.length = D.word.length := by
      simp [length_eq_of_isOrientation D.oriented]
    refine List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => ?_
    simp

end MarkedSlicedDiagram

end BorderedKnot
