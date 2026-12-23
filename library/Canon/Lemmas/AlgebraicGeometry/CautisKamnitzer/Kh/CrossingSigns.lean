/-
The signs of the crossings of a tangle diagram without ends are read off the types of its
crossings.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.FoamCategories.Sl2.SlicedShift
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FlatResolution

/-!
# The signs of the crossings of a tangle diagram without ends

The code of the rows of a diagram without ends, directed as the strands of the diagram, has one
crossing for each crossing of the diagram, and it is positive exactly when the crossing has the
type 1 or 4, that is, when the strand from the lower left is over exactly if both strands point
the same way.  So the numbers of positive and of negative crossings, which shift Khovanov
homology, are numbers of layers.

## Main definitions

* `CautisKamnitzer.layerSigns`, `CautisKamnitzer.numPositive`, `CautisKamnitzer.numNegative`

## Main results

* `CautisKamnitzer.signs_toSliced`
* `CautisKamnitzer.card_sign_eq`
-/

namespace CautisKamnitzer

open Diagram Diagram.Layered Diagram.Sliced

/-- The signs of the crossings of a layer, none or one. -/
def layerSigns (l : TangleLayer) : List ℤ :=
  match l.2.1 with
  | .inr (.inr (.inr (x, y, over))) => [if (x == y) == over then 1 else -1]
  | _ => []

/-- The number of right-handed crossings, those of the types 1 and 4. -/
def numPositive {u v : List Bool} (D : TangleDiagram u v) : ℕ :=
  (D.1.flatMap layerSigns).count 1

/-- The number of left-handed crossings, those of the types 2 and 3. -/
def numNegative {u v : List Bool} (D : TangleDiagram u v) : ℕ :=
  (D.1.flatMap layerSigns).count (-1)

/-- A new row on top keeps the signs of the crossings below it. -/
theorem signsAux_map_bump (s : List Elementary) (w : List (List Elementary)) (t : List Bool)
    (o : List (List Bool)) : ∀ gs : List (ℕ × Bool × ℕ),
    signsAux (s :: w) (t :: o) (gs.map FoamCat.bump) = signsAux w o gs
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | g₀ :: g₁ :: g₂ :: g₃ :: gs => by
    have halong : ∀ g, along (t :: o) (FoamCat.bump g) = along o g := fun g => by
      simp [along, FoamCat.bump]
    have hneg : isNegEnd (s :: w) (FoamCat.bump g₀) = isNegEnd w g₀ := by
      rw [isNegEnd, FoamCat.pieceAt_bump, isNegEnd]
    simp only [List.map_cons, signsAux, halong, hneg, signsAux_map_bump s w t o gs]

/-- The ends of one row do not see the rows below. -/
theorem isNegEnd_cons_zero (s : List Elementary) (w : List (List Elementary)) (b : Bool) (a : ℕ) :
    isNegEnd (s :: w) (0, b, a) = isNegEnd [s] (0, b, a) :=
  rfl

/-- The signs at the row of a layer, between the line of its bottom ends and that of its top. -/
theorem signsAux_layerRow (l : TangleLayer) (w : List (List Elementary)) (t : List Bool)
    (rest : List (List Bool)) (gs : List (ℕ × Bool × ℕ)) :
    signsAux (layerRow l :: w) (t :: l.dom opposite PEmpty.elim :: rest)
        (dartEnds [layerRow l] ++ gs) =
      layerSigns l ++ signsAux (layerRow l :: w) (t :: l.dom opposite PEmpty.elim :: rest) gs := by
  have hlen : (dartEnds [layerRow l]).length = 4 * FlatResolution.crossings [l] := by
    rw [← FlatResolution.countP_isCross_layerRow, Sliced.length_dartEnds]
    simp
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · rw [List.eq_nil_of_length_eq_zero hlen, List.nil_append]
    rfl
  · rw [List.eq_nil_of_length_eq_zero hlen, List.nil_append]
    rfl
  · generalize hl : ((p, .inr (.inr (.inr (x, y, over))), q) : TangleLayer) = l at hlen ⊢
    have hrow : layerRow l = List.replicate p.length .id ++
        (if over then Elementary.crossPos else .crossNeg) :: List.replicate q.length .id := by
      rw [← hl]; rfl
    have he : (if over then Elementary.crossPos else .crossNeg).isCross = true := by
      cases over <;> rfl
    obtain ⟨L₁, L₂, hd, hL₁, -⟩ := Sliced.exists_dartEnds_eq [layerRow l] 0
      (List.replicate p.length .id) (List.replicate q.length .id)
      (if over then Elementary.crossPos else .crossNeg) (by rw [hrow]; rfl) he
    have h4 : FlatResolution.crossings [l] = 1 := by rw [← hl]; rfl
    have hp : ∀ b, simpleEnds (List.replicate p.length Elementary.id) b = p.length := fun b => by
      simp [simpleEnds, Elementary.ends]
    obtain rfl : L₁ = [] := List.eq_nil_of_length_eq_zero (by
      rw [hL₁]; simp [Sliced.crossingsBefore, List.countP_replicate, Elementary.isCross])
    rw [hd, h4, List.length_append, List.length_append, Sliced.length_pieceEnds_of_isCross he,
      List.length_nil] at hlen
    obtain rfl : L₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hneg : isNegEnd (layerRow l :: w) (0, false, p.length) = !over := by
      have h := simplePiece_append_cons (List.replicate p.length .id)
        (List.replicate q.length .id) (if over then Elementary.crossPos else .crossNeg) false 0
        (by cases over <;> simp [Elementary.ends])
      rw [hp, Nat.add_zero, ← hrow] at h
      rw [isNegEnd, pieceAt, layer, List.getD_cons_zero, h]
      cases over <;> rfl
    rw [hd, hp, hp]
    have hends : pieceEnds 0 (if over then Elementary.crossPos else .crossNeg) p.length p.length =
        [(0, false, p.length), (0, false, p.length + 1), (0, true, p.length + 1),
          (0, true, p.length)] := by
      cases over <;> simp [pieceEnds, Elementary.ends, List.range_succ_eq_map]
    simp only [hends, List.nil_append, List.append_nil, List.cons_append, signsAux, hneg]
    have hsigns : layerSigns l = [if (x == y) == over then 1 else -1] := by rw [← hl]; rfl
    have hdom : Layer.dom opposite PEmpty.elim l = p ++ [x, y] ++ q := by rw [← hl]; rfl
    simp only [hsigns, hdom, along, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Bool.false_eq_true, if_false, List.append_assoc, zero_add]
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (Nat.le_add_right _ 1),
      Nat.sub_self, Nat.add_sub_cancel_left]
    cases over <;> cases x <;> cases y <;> rfl

/-- The top line of a sequence of layers is its last one. -/
theorem getLast_lines : ∀ {u v : List Bool} {ls : List TangleLayer}, IsTanglePath u ls v →
    (u :: ls.map fun l => l.cod opposite PEmpty.elim).getLast (List.cons_ne_nil _ _) = v
  | _, _, [], h => h
  | _, _, _ :: _, h => by
    obtain ⟨rfl, h⟩ := h
    simpa using getLast_lines h

/-- A sequence of layers with a last one. -/
theorem isTanglePath_concat : ∀ {ls : List TangleLayer} {u v : List Bool} {l : TangleLayer},
    IsTanglePath u (ls ++ [l]) v →
      ∃ m, IsTanglePath u ls m ∧ m = l.dom opposite PEmpty.elim ∧
        v = l.cod opposite PEmpty.elim
  | [], _, _, _, ⟨hu, hv⟩ => ⟨_, rfl, hu, hv.symm⟩
  | _ :: ls, _, _, _, h => by
    obtain ⟨hu, h⟩ := h
    obtain ⟨m, hm, hd, hc⟩ := isTanglePath_concat (ls := ls) h
    exact ⟨m, ⟨hu, hm⟩, hd, hc⟩

/-- **The signs of the rows of a sequence of layers**, from the top down. -/
theorem signs_map_layerRow {u : List Bool} (ls : List TangleLayer) :
    ∀ {v : List Bool}, IsTanglePath u ls v →
      signs (ls.map layerRow).reverse (u :: ls.map fun l => l.cod opposite PEmpty.elim).reverse =
        ls.reverse.flatMap layerSigns := by
  induction ls using List.reverseRecOn with
  | nil => intro v _; rfl
  | append_singleton ls l ih =>
    intro v h
    obtain ⟨m, hm, hd, -⟩ := isTanglePath_concat h
    obtain ⟨rest, hrest⟩ : ∃ rest,
        (u :: ls.map fun l => l.cod opposite PEmpty.elim).reverse = m :: rest := by
      refine ⟨(u :: ls.map fun l => l.cod opposite PEmpty.elim).reverse.tail, ?_⟩
      conv_lhs => rw [← List.cons_head_tail (by simp :
        (u :: ls.map fun l => l.cod opposite PEmpty.elim).reverse ≠ [])]
      rw [List.head_reverse, getLast_lines hm]
    rw [List.map_append, List.map_cons, List.map_nil, List.map_append, List.map_cons,
      List.map_nil, ← List.cons_append, List.reverse_append, List.reverse_append, hrest,
      List.reverse_singleton, List.reverse_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.singleton_append,
      List.singleton_append, List.flatMap_cons, signs, FoamCat.dartEnds_cons, hd,
      signsAux_layerRow, ← hd, signsAux_map_bump, ← hrest, ← signs, ih hm]

/-- **The signs of the rows of a diagram**, in reading order. -/
theorem signs_toSliced {u v : List Bool} (D : TangleDiagram u v) :
    signs D.toSliced D.lineDirections = D.1.reverse.flatMap layerSigns :=
  signs_map_layerRow D.1 D.2

/-- The signs of consecutive blocks of four ends. -/
theorem signsAux_eq_map (w : List (List Elementary)) (o : List (List Bool)) :
    ∀ (n : ℕ) (gs : List (ℕ × Bool × ℕ)), gs.length = 4 * n →
      signsAux w o gs = (List.range n).map fun c =>
        if (along o (gs.getD (4 * c) (0, false, 0)) ==
            along o (gs.getD (4 * c + 1) (0, false, 0))) !=
          isNegEnd w (gs.getD (4 * c) (0, false, 0)) then 1 else -1
  | 0, [], _ => rfl
  | n + 1, g₀ :: g₁ :: g₂ :: g₃ :: gs, h => by
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, signsAux,
      signsAux_eq_map w o n gs (by simp at h; omega), Function.comp_def]
    simp [Nat.mul_succ]
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h; omega
  | _ + 1, [_, _], h => by simp at h; omega
  | _ + 1, [_, _, _], h => by simp at h; omega

/-- **The signs of the code of a sliced word** directed by lines are the signs of the word. -/
theorem ofFn_sign_eq_signs {w : List (List Elementary)} (hw : IsSliced w 0 0) {P : PD}
    (hP : toPD w = P) (o : P.Orientation) (lines : List (List Bool))
    (ho : ∀ c i, o.out (c, i) =
      !along lines ((dartEnds w).getD (4 * c.val + i.val) (0, false, 0))) :
    List.ofFn (P.sign o) = signs w lines := by
  obtain rfl : P = FoamCat.wordPD w hw := hP.symm.trans (FoamCat.toPD_eq_wordPD hw)
  have hlen : (dartEnds w).length = 4 * (FoamCat.wordPD w hw).numCrossings := by
    have h := Sliced.length_dartEnds w
    change _ = 4 * ((dartEnds w).length / 4)
    omega
  rw [signs, signsAux_eq_map w lines _ _ hlen, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [PD.sign, ho, Function.comp_apply]
  have h0 : (0 : ZMod 4).val = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have hodd : (FoamCat.wordPD w hw).oddOver c =
      isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0)) := by
    simp [PD.oddOver, PD.overOfOdd, FoamCat.wordPD]
  rw [h0, h1, hodd, Nat.add_zero]
  cases along lines _ <;> cases along lines _ <;> rfl

/-- A value is taken as often as it occurs in the list of values. -/
theorem card_filter_eq_count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (f : Fin n → α) (a : α),
      (Finset.univ.filter fun c => f c = a).card = (List.ofFn f).count a
  | 0, f, a => by simp
  | n + 1, f, a => by
    rw [Fin.card_filter_univ_succ', card_filter_eq_count_ofFn, List.ofFn_succ, List.count_cons]
    by_cases h : f 0 = a <;> simp [h, add_comm]

/-- **The code of a diagram without ends has as many positive and negative crossings as the
diagram.** -/
theorem card_sign_eq (D : TangleDiagram [] []) (o : (toPD D.toSliced).Orientation)
    (ho : ∀ c i, o.out (c, i) = !along D.lineDirections
      ((dartEnds D.toSliced).getD (4 * c.val + i.val) (0, false, 0))) :
    (Finset.univ.filter fun c => (toPD D.toSliced).sign o c = 1).card = numPositive D ∧
      (Finset.univ.filter fun c => (toPD D.toSliced).sign o c = -1).card = numNegative D := by
  have h := (ofFn_sign_eq_signs (w := D.toSliced) (FlatResolution.isSliced_map_layerRow D.2) rfl o
    D.lineDirections ho).trans (signs_toSliced D)
  have hperm : (D.1.reverse.flatMap layerSigns).Perm (D.1.flatMap layerSigns) :=
    D.1.reverse_perm.flatMap_right _
  exact ⟨by rw [card_filter_eq_count_ofFn, h]; exact hperm.count_eq 1,
    by rw [card_filter_eq_count_ofFn, h]; exact hperm.count_eq (-1)⟩

end CautisKamnitzer
