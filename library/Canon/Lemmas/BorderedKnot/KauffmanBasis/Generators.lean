/-
The generators of the partial products are families of states.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.Euler.Partial
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Counting
import Mathlib.Data.List.GetD

/-!
# Generators and families

A generator of a product of pieces is a family of states of the lines with the corners it
chooses, and its gradings are the sums of those of the corners.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isTracked_box`: one more piece.
* `BorderedKnot.MarkedSlicedDiagram.isTracked_productUpTo`: all partial products.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- The Maslov contribution of the corner `c` at the crossing number `k`. -/
def maslovTerm (k : ℕ) (c : Corner) : ℤ :=
  if pieceKind (Sliced.layer D.word (D.crossingRows.getD k 0)) = .crossNeg then
    -c.maslov (upwardPoints (D.dir.getD (D.crossingRows.getD k 0 + 1) []))
      (pieceIndex (Sliced.layer D.word (D.crossingRows.getD k 0)))
  else c.maslov (upwardPoints (D.dir.getD (D.crossingRows.getD k 0 + 1) []))
      (pieceIndex (Sliced.layer D.word (D.crossingRows.getD k 0)))

/-- The Alexander contribution of the corner `c` at the crossing number `k`. -/
def alexanderTerm (k : ℕ) (c : Corner) : ℚ :=
  if pieceKind (Sliced.layer D.word (D.crossingRows.getD k 0)) = .crossNeg then
    -c.alexander (upwardPoints (D.dir.getD (D.crossingRows.getD k 0 + 1) []))
      (pieceIndex (Sliced.layer D.word (D.crossingRows.getD k 0)))
  else c.alexander (upwardPoints (D.dir.getD (D.crossingRows.getD k 0 + 1) []))
      (pieceIndex (Sliced.layer D.word (D.crossingRows.getD k 0)))

/-- The generators of a module over the line `j`, with the corners they choose, are the families
of states above that line, and their gradings the sums of those of the corners. -/
def IsTracked (j : ℕ) {m k : ℕ} {S : Finset ℕ} (X : DAOperations m k S 0 0 ∅)
    (corners : X.Gen → List Corner) : Prop :=
  ∃ τ : X.Gen → ℕ → Finset ℕ,
    (∀ g, D.IsFamily j (corners g) (τ g) ∧ τ g j = (X.left g).1 ∧ ∀ i, j < i → τ g i = ∅) ∧
    Function.Injective (fun g => (τ g, corners g)) ∧
    (∀ q x, D.IsFamily j q x → ∃ g, corners g = q ∧ ∀ i ≤ j, τ g i = x i) ∧
    ∀ g, X.maslov g = ∑ i ∈ range (corners g).length,
        D.maslovTerm i ((corners g).getD i .north) ∧
      X.alexander g = ∑ i ∈ range (corners g).length,
        D.alexanderTerm i ((corners g).getD i .north)

/-- One more row adds a crossing or none. -/
theorem crossIndex_succ (j : ℕ) :
    D.crossIndex (j + 1) = D.crossIndex j + if (piece D.word j).isCross then 1 else 0 := by
  rw [crossIndex, crossIndex, List.range_succ, List.filter_append, List.length_append]
  cases hc : (piece D.word j).isCross <;> simp [pieceKind_layer, hc]

/-- There are no fewer crossings above a lower line. -/
theorem crossIndex_mono {i j : ℕ} (h : i ≤ j) : D.crossIndex i ≤ D.crossIndex j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [crossIndex_succ]; omega)

variable {D}

/-- A row sees only its two lines and its corner. -/
theorem rowGood_congr {q q' : List Corner} {x x' : ℕ → Finset ℕ} {i : ℕ}
    (hq : (piece D.word i).isCross = true → D.cornerAt q i = D.cornerAt q' i) (h₀ : x i = x' i)
    (h₁ : x (i + 1) = x' (i + 1)) : D.RowGood q x i ↔ D.RowGood q' x' i := by
  unfold RowGood
  rw [h₀, h₁]
  cases hp : piece D.word i <;> simp only [] <;>
    rw [hq (by rw [hp]; rfl)]

/-- A corner above the line `j` lies in the list of the corners above it. -/
theorem crossIndex_lt {i j : ℕ} (h : i < j) (hc : (piece D.word i).isCross = true) :
    D.crossIndex i < D.crossIndex j :=
  lt_of_lt_of_le (by rw [crossIndex_succ, hc]; simp) (D.crossIndex_mono h)

/-- **One more piece keeps the tracking.** -/
theorem isTracked_box {j : ℕ} {m k m' k' : ℕ} {S S' : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
    {corners : X.Gen → List Corner} (hX : D.IsTracked j X corners)
    (P : DAOperations m' k' S' m k S) (ext : P.Gen → List Corner)
    (cs : (P.box X).Gen → List Corner) (hcs : ∀ p, cs p = corners p.1.2 ++ ext p.1.1)
    (hm : lineCount D.word (j + 1) = m')
    (hlen : ∀ a, D.crossIndex j + (ext a).length = D.crossIndex (j + 1))
    (hgood : ∀ a q (x : ℕ → Finset ℕ), q.length = D.crossIndex j → x j = (P.right a).1 →
      x (j + 1) = (P.left a).1 → D.RowGood (q ++ ext a) x j)
    (hdet : ∀ a a', P.left a = P.left a' → P.right a = P.right a' → ext a = ext a' → a = a')
    (hex : ∀ q e (x : ℕ → Finset ℕ) (y : IdemState m k), q.length = D.crossIndex j →
      D.crossIndex j + e.length = D.crossIndex (j + 1) → x j = y.1 →
      x (j + 1) ⊆ range (m' + 1) → D.RowGood (q ++ e) x j →
      ∃ a, P.right a = y ∧ (P.left a).1 = x (j + 1) ∧ ext a = e)
    (hgrade : ∀ a, P.maslov a = ∑ i ∈ range (ext a).length,
        D.maslovTerm (D.crossIndex j + i) ((ext a).getD i .north) ∧
      P.alexander a = ∑ i ∈ range (ext a).length,
        D.alexanderTerm (D.crossIndex j + i) ((ext a).getD i .north)) :
    D.IsTracked (j + 1) (P.box X) cs := by
  obtain ⟨τ, hτ, hinj, hsurj, hgr⟩ := hX
  refine ⟨fun p => Function.update (τ p.1.2) (j + 1) (P.left p.1.1).1, fun p => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hf, hl, hbeyond⟩ := hτ p.1.2
    have hold : ∀ i ≤ j, Function.update (τ p.1.2) (j + 1) (P.left p.1.1).1 i = τ p.1.2 i :=
      fun i hi => Function.update_of_ne (by omega) _ _
    refine ⟨⟨(hold 0 (Nat.zero_le _)).trans hf.start, fun i hi => ?_, ?_, fun i hi => ?_⟩,
      Function.update_self .., fun i hi => ?_⟩ <;> beta_reduce
    · rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · rw [hold i (by omega)]
        exact hf.bound i (by omega)
      · obtain rfl : i = j + 1 := by omega
        rw [Function.update_self, hm]
        exact (mem_powersetCard.1 (P.left p.1.1).2).1
    · rw [hcs, List.length_append, hf.length]
      exact hlen p.1.1
    · rw [hcs]
      rcases Nat.lt_or_ge i j with hlt | hge
      · refine (rowGood_congr (fun hc => ?_) (hold i hlt.le) (hold (i + 1) hlt)).2 (hf.good i hlt)
        rw [cornerAt, List.getD_append _ _ _ _ (by rw [hf.length]; exact crossIndex_lt hlt hc)]
        rfl
      · obtain rfl : i = j := by omega
        refine hgood _ _ _ hf.length ?_ (Function.update_self ..)
        rw [hold i le_rfl, hl]
        exact congrArg Subtype.val p.2.symm
    · rw [Function.update_of_ne (by omega)]
      exact hbeyond i (by omega)
  · intro p p' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ h
    beta_reduce at h₁
    have hlen₂ : (corners p.1.2).length = (corners p'.1.2).length := by
      rw [(hτ p.1.2).1.length, (hτ p'.1.2).1.length]
    rw [hcs, hcs] at h₂
    obtain ⟨hc, he⟩ := List.append_inj h₂ hlen₂
    have hb : p.1.2 = p'.1.2 := hinj <| Prod.ext (funext fun i => by
      dsimp only
      rcases eq_or_ne i (j + 1) with rfl | hi
      · rw [(hτ p.1.2).2.2 _ (Nat.lt_succ_self j), (hτ p'.1.2).2.2 _ (Nat.lt_succ_self j)]
      · have := congrFun h₁ i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this) hc
    have hl : P.left p.1.1 = P.left p'.1.1 := Subtype.ext <| by
      have := congrFun h₁ (j + 1)
      rwa [Function.update_self, Function.update_self] at this
    have hr : P.right p.1.1 = P.right p'.1.1 := by rw [p.2, p'.2, hb]
    exact Subtype.ext (Prod.ext (hdet _ _ hl hr he) hb)
  · intro q x hx
    have hmono := D.crossIndex_mono (show j ≤ j + 1 by omega)
    have hl₀ : (q.take (D.crossIndex j)).length = D.crossIndex j := by
      rw [List.length_take, hx.length]
      omega
    have hfam : D.IsFamily j (q.take (D.crossIndex j)) x := by
      refine ⟨hx.start, fun i hi => hx.bound i (by omega), hl₀, fun i hi => ?_⟩
      refine (rowGood_congr (fun hc => ?_) rfl rfl).2 (hx.good i (by omega))
      rw [cornerAt, cornerAt]
      conv_rhs => rw [← List.take_append_drop (D.crossIndex j) q]
      rw [List.getD_append _ _ _ _ (by rw [hl₀]; exact crossIndex_lt hi hc)]
    obtain ⟨g, hg, hgx⟩ := hsurj _ _ hfam
    have hxj : x j = (X.left g).1 := by rw [← hgx j le_rfl, (hτ g).2.1]
    obtain ⟨a, ha, hal, hae⟩ := hex _ (q.drop (D.crossIndex j)) x (X.left g) hl₀
      (by rw [List.length_drop, hx.length]; omega) hxj (hm ▸ hx.bound (j + 1) le_rfl)
      (by rw [List.take_append_drop]; exact hx.good j (Nat.lt_succ_self j))
    refine ⟨⟨(a, g), ha⟩, ?_, fun i hi => ?_⟩
    · refine (hcs _).trans ?_
      dsimp only
      rw [hg, hae, List.take_append_drop]
    · beta_reduce
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · rw [Function.update_of_ne (by omega)]
        exact hgx i (by omega)
      · obtain rfl : i = j + 1 := by omega
        rw [Function.update_self]
        exact hal
  · intro p
    have hl := (hτ p.1.2).1.length
    change P.maslov p.1.1 + X.maslov p.1.2 = _ ∧ P.alexander p.1.1 + X.alexander p.1.2 = _
    rw [hcs, List.length_append, sum_range_add, sum_range_add, hl]
    constructor
    · rw [(hgr p.1.2).1, (hgrade p.1.1).1, hl, add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
      · rw [List.getD_append _ _ _ _ (by rw [hl]; exact mem_range.1 hi)]
      · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
    · rw [(hgr p.1.2).2, (hgrade p.1.1).2, hl, add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
      · rw [List.getD_append _ _ _ _ (by rw [hl]; exact mem_range.1 hi)]
      · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

variable (D)

/-- The empty product is tracked. -/
theorem isTracked_start :
    D.IsTracked 0 PartialProduct.start.module PartialProduct.start.corners := by
  refine ⟨fun _ _ => ∅, fun g => ⟨⟨rfl, fun i _ => empty_subset _, rfl, fun i hi => ?_⟩, ?_,
    fun _ _ => rfl⟩, fun g g' _ => ?_, fun q x hx => ?_, fun g => ⟨?_, ?_⟩⟩
  · omega
  · exact (card_eq_zero.1 (show (g : IdemState 0 0).1.card = 0 from g.card)).symm
  · exact Subtype.ext ((card_eq_zero.1 (show (g : IdemState 0 0).1.card = 0 from g.card)).trans
      (card_eq_zero.1 (show (g' : IdemState 0 0).1.card = 0 from g'.card)).symm)
  · have hq : q = [] := List.eq_nil_of_length_eq_zero (hx.length.trans rfl)
    refine ⟨(⟨∅, by simp⟩ : IdemState 0 0), hq.symm, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hx.start.symm
  · rfl
  · rfl

/-- **The partial products are tracked.** -/
theorem isTracked_productUpTo (j : ℕ) (hj : j ≤ D.word.length) :
    D.IsTracked j (D.productUpTo j).module (D.productUpTo j).corners := by
  induction j with
  | zero => exact D.isTracked_start
  | succ j ih =>
    have hA := D.isPartialOf j (by omega)
    have hX := ih (by omega)
    rw [D.productUpTo_succ (by omega)]
    generalize D.productUpTo j = A at hA hX
    obtain ⟨m, k, S, X, corners, dfd⟩ := A
    obtain ⟨hpts, -, hup, -⟩ := hA
    dsimp only at hpts hup hX
    obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented (show j < D.word.length by omega)
    set s := Sliced.layer D.word j with hs
    set p := turnAt s with hp
    have hkind : pieceKind s = turnPiece s := pieceKind_eq_turnPiece s
    have hc : pieceIndex s = p + 1 := pieceIndex_eq_turnAt s
    have htop : simpleEnds s true = _ := h.top
    have hbot : lineCount D.word (j + 1) = _ := h.bottom
    have hne := h.ne_id
    have hsucc := D.crossIndex_succ j
    have hpiece : piece D.word j = turnPiece s := rfl
    have hplace : place D.word j = p := rfl
    have hline : lineCount D.word j = m := hpts.symm
    have hterm : (piece D.word j).isCross = true →
        D.crossingRows.getD (D.crossIndex j) 0 = j := fun hc =>
      (D.getD_crossingRows_crossIndex (by omega) hc).2
    rw [hpiece] at hsucc hterm
    cases he : turnPiece s <;> rw [he] at hkind htop hbot hne hsucc hpiece hterm <;>
      simp only [Elementary.ends, ne_eq, not_true, Elementary.isCross, if_true, if_false,
        Bool.false_eq_true] at htop hbot hne hsucc
    case crossPos | crossNeg =>
      have himg : S.image (Equiv.swap (p + 1) (p + 1 + 1)) =
          upwardPoints (D.dir.getD (j + 1) []) :=
        hup ▸ image_swap_upwardPoints h (by rw [he]; rfl)
      rw [PartialProduct.addRow, hc, hkind]
      dsimp only
      refine D.isTracked_box hX _ (fun a => [CrossingState.corner a]) _ (fun _ => rfl) (by omega)
        (fun a => by rw [hsucc]; rfl) (fun a l x hl hy hx => ?_)
        (fun a a' _ hr he' => by exact Subtype.ext (Prod.ext (List.singleton_inj.1 he') hr))
        (fun l e x y hl hel hy hxs hgood => ?_) (fun a => ?_)
      · have hcor : D.cornerAt (l ++ [CrossingState.corner a]) j = a.1.1 := by
          rw [cornerAt, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
          rfl
        unfold RowGood
        rw [hpiece, hplace, hcor, hy, hx]
        exact ⟨a.2.2, rfl⟩
      · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (show e.length = 1 by omega)
        unfold RowGood at hgood
        rw [hpiece, hplace, cornerAt, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self,
          List.getD_cons_zero, hy] at hgood
        exact ⟨⟨(c, y), ⟨⟨by omega, by omega⟩, hgood.1⟩⟩, rfl, hgood.2, rfl⟩
      · simp only [List.length_singleton, sum_range_one, Nat.add_zero, List.getD_cons_zero,
          maslovTerm, alexanderTerm, hterm rfl, ← hs, hkind, hc, ← himg, reduceCtorEq, if_false,
          if_true]
        exact ⟨rfl, rfl⟩
    case max =>
      rw [PartialProduct.addRow, hc, hkind]
      dsimp only
      refine D.isTracked_box hX _ (fun _ => []) _ (fun p => (List.append_nil _).symm) (by omega)
        (fun a => by rw [hsucc]; rfl) (fun a l x _ hy hx => ?_)
        (fun a a' hl' _ _ => Subtype.ext hl') (fun l e x y _ hel hy hxs hgood => ?_)
        fun a => by exact ⟨rfl, rfl⟩
      · unfold RowGood
        rw [hpiece, hplace, hline, hy, hx]
        exact ⟨a.2, rfl⟩
      · obtain rfl : e = [] := List.eq_nil_of_length_eq_zero (by omega)
        unfold RowGood at hgood
        rw [hpiece, hplace, hline] at hgood
        dsimp only at hgood
        obtain ⟨hall, him⟩ := hgood
        have hcard : (x (j + 1)).card = k + 1 := by
          have hinj := mergeInterval_injOn (c := p + 1) (y := (x (j + 1)).erase (p + 1)) (by omega)
            (fun e => hall.2.2 ⟨mem_of_mem_erase e.1, mem_of_mem_erase e.2⟩) (notMem_erase _ _)
          have h₂ := card_image_of_injOn hinj
          rw [him, hy, y.card, card_erase_of_mem hall.2.1] at h₂
          have := card_pos.2 ⟨_, hall.2.1⟩
          omega
        exact ⟨⟨⟨x (j + 1), mem_powersetCard.2 ⟨hxs, hcard⟩⟩, hall⟩,
          Subtype.ext (him.trans hy), rfl, rfl⟩
    case min =>
      rw [PartialProduct.addRow, hc, hkind]
      dsimp only [reducedMinimum]
      obtain ⟨f, hf⟩ := exists_minimum_eq_minimumOf m k (minimumPoints (p + 1) S) (p + 1) S
      rw [hf]
      refine D.isTracked_box hX _ (fun _ => []) _ (fun p => (List.append_nil _).symm) (by omega)
        (fun a => by rw [hsucc]; rfl) (fun a l x _ hy hx => ?_)
        (fun a a' _ hr' _ => Subtype.ext hr') (fun l e x y _ hel hy hxs hgood => ?_)
        fun a => by exact ⟨rfl, rfl⟩
      · unfold RowGood
        rw [hpiece, hplace, hline, hy, hx]
        exact ⟨a.2, rfl⟩
      · obtain rfl : e = [] := List.eq_nil_of_length_eq_zero (by omega)
        unfold RowGood at hgood
        rw [hpiece, hplace, hline, hy] at hgood
        exact ⟨⟨y, hgood.1⟩, rfl, hgood.2, rfl⟩

end BorderedKnot.MarkedSlicedDiagram
