import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Lemmas.Diagram.FlatColouring

/-!
# The flat word of a resolution of a tangle diagram

Resolving every crossing of a diagram without ends gives a word of maxima and minima, and the
circles that it draws are those of the state of the code of the diagram. So the value of a
crossingless resolution, computed by removing zigzags and bubbles, has one factor for each circle
of Khovanov's cube.

## Main results

* `CautisKamnitzer.FlatResolution.card_circle_eq_numCircles`
-/

namespace CautisKamnitzer.FlatResolution

open Diagram Diagram.Layered Diagram.Sliced FoamCat

/-- The number of crossings of a sequence of layers. -/
def crossings (ls : List TangleLayer) : ℕ :=
  ls.countP fun l => l.2.1 matches .inr (.inr (.inr _))

/-- The flat steps of a piece at the place `i`, a crossing being smoothed by `s`. -/
def pieceSteps (i : ℕ) (s : Bool) : Piece Bool PEmpty.{1} → List (Bool × ℕ)
  | .inl f => f.elim
  | .inr (.inl _) => [(true, i)]
  | .inr (.inr (.inl _)) => [(false, i)]
  | .inr (.inr (.inr (_, _, over))) => if s = over then [(true, i), (false, i)] else []

/-- The flat word of a state, the crossings being numbered from the top. -/
def flatWord : List TangleLayer → (ℕ → Bool) → List (Bool × ℕ)
  | [], _ => []
  | l :: ls, σ => pieceSteps l.1.length (σ (crossings ls)) l.2.1 ++ flatWord ls σ

theorem isPath_pieceSteps (l : TangleLayer) (s : Bool) :
    FlatWord.IsPath (l.dom Bool.not PEmpty.elim).length (pieceSteps l.1.length s l.2.1)
      (l.cod Bool.not PEmpty.elim).length := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp only [pieceSteps]
    try split_ifs
    all_goals simp [FlatWord.IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod] <;> omega

/-- The flat word of a state leads between the numbers of ends. -/
theorem isPath_flatWord : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → FlatWord.IsPath u.length (flatWord ls σ) v.length
  | [], _, _, _, h => congrArg List.length h
  | l :: ls, _, v, σ, h => by
    obtain ⟨rfl, h⟩ := h
    exact FlatWord.isPath_append.2 ⟨_, isPath_pieceSteps l _, isPath_flatWord σ h⟩

/-- Two words have as many bits below every top line, all of which have `n` bits. -/
def Agree (X Y : List (List Elementary)) (σ : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ t, Nonempty (FlatWord.Below X σ t ≃ FlatWord.Below Y (fun _ => false) t) ∧
    (Nonempty (FlatWord.Below Y (fun _ => false) t) → t.length = n)

theorem countP_isCross_layerRow (l : TangleLayer) :
    (layerRow l).countP Elementary.isCross = crossings [l] := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [layerRow, elementaryPiece, crossings, List.countP_replicate, Elementary.isCross]
  cases over <;> simp [List.countP_cons, List.countP_replicate, Elementary.isCross]

/-- Words with equal top rows and corresponding bits below them. -/
theorem nonempty_below_cons_congr {X Y : List (List Elementary)} {s r : List Elementary}
    {σ : ℕ → Bool} {t : List Bool}
    (hiff : ∀ b, RowFlips s σ t b ↔ RowFlips r (fun _ => false) t b)
    (e : ∀ b, Nonempty (FlatWord.Below X (fun n => σ (s.countP Elementary.isCross + n)) b ≃
      FlatWord.Below Y (fun _ => false) b)) :
    Nonempty (FlatWord.Below (s :: X) σ t ≃ FlatWord.Below (r :: Y) (fun _ => false) t) := by
  exact ⟨(FlatWord.belowCons s X σ t).trans
    ((Equiv.sigmaCongr (β₂ := fun b : {b // RowFlips r (fun _ => false) t b} =>
        FlatWord.Below Y (fun _ => false) b.1) (Equiv.subtypeEquivRight hiff)
      fun b => (e b.1).some).trans (FlatWord.belowCons r Y (fun _ => false) t).symm)⟩

/-- Bits below a layer are bits below its flat steps. -/
theorem agree_layer {X Y : List (List Elementary)} {σ : ℕ → Bool} (l : TangleLayer)
    (h : Agree X Y (fun n => σ (crossings [l] + n)) (l.dom Bool.not PEmpty.elim).length) :
    Agree (layerRow l :: X)
      (FlatWord.rows (l.dom Bool.not PEmpty.elim).length (pieceSteps l.1.length (σ 0) l.2.1) ++ Y)
      σ (l.cod Bool.not PEmpty.elim).length := by
  have hlen := isPath_pieceSteps l (σ 0)
  intro t
  refine ⟨?_, fun ⟨L⟩ => ?_⟩
  swap
  · -- lengths
    obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · simp only [pieceSteps, FlatWord.rows, List.nil_append, List.singleton_append] at L hlen
      rw [((isSmoothColouring_cons.1 L.2).1).length.1]
      simp [FlatWord.row, pad, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Elementary.ends] at hlen ⊢
      omega
    · simp only [pieceSteps, FlatWord.rows, List.nil_append, List.singleton_append] at L hlen
      rw [((isSmoothColouring_cons.1 L.2).1).length.1]
      simp [FlatWord.row, pad, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Elementary.ends] at hlen ⊢
      omega
    · simp only [pieceSteps] at L
      split_ifs at L with hs
      · simp only [FlatWord.rows, List.nil_append, List.cons_append] at L
        rw [((isSmoothColouring_cons.1 L.2).1).length.1]
        simp [FlatWord.row, pad, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
          Elementary.ends]
        omega
      · simp only [FlatWord.rows, List.nil_append] at L
        rw [(h t).2 ⟨L⟩]
        simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod]
  have hcount := countP_isCross_layerRow l
  have e₀ : ∀ b, Nonempty (FlatWord.Below X
      (fun n => σ ((layerRow l).countP Elementary.isCross + n)) b ≃
      FlatWord.Below Y (fun _ => false) b) := fun b => hcount ▸ (h b).1
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · -- a maximum
    have hiff : ∀ b, RowFlips (layerRow (p, .inr (.inl x), q)) σ t b ↔
        RowFlips (FlatWord.row (p.length + q.length + 2) (true, p.length)) (fun _ => false) t b :=
      fun b => by
        have : layerRow (p, .inr (.inl x), q) =
            FlatWord.row (p.length + q.length + 2) (true, p.length) := by
          simp [layerRow, elementaryPiece, FlatWord.row, pad]
        rw [this, FlatWord.rowFlips_row_true (by omega), FlatWord.rowFlips_row_true (by omega)]
    have hdom : (Layer.dom Bool.not PEmpty.elim ((p, .inr (.inl x), q) : TangleLayer)).length =
        p.length + q.length + 2 := by
      simp [Layer.dom, Piece.dom]; omega
    simp only [hdom, pieceSteps, FlatWord.rows, List.nil_append, List.singleton_append]
    exact nonempty_below_cons_congr hiff e₀
  · -- a minimum
    have hiff : ∀ b, RowFlips (layerRow (p, .inr (.inr (.inl x)), q)) σ t b ↔
        RowFlips (FlatWord.row (p.length + q.length) (false, p.length)) (fun _ => false) t b :=
      fun b => by
        have : layerRow (p, .inr (.inr (.inl x)), q) =
            FlatWord.row (p.length + q.length) (false, p.length) := by
          simp [layerRow, elementaryPiece, FlatWord.row, pad]
        rw [this, FlatWord.rowFlips_row_false (by omega), FlatWord.rowFlips_row_false (by omega)]
    have hdom : (Layer.dom Bool.not PEmpty.elim
        ((p, .inr (.inr (.inl x)), q) : TangleLayer)).length = p.length + q.length := by
      simp [Layer.dom, Piece.dom]
    simp only [hdom, pieceSteps, FlatWord.rows, List.nil_append, List.singleton_append]
    exact nonempty_below_cons_congr hiff e₀
  · -- a crossing
    have hrow : layerRow (p, .inr (.inr (.inr (x, y, over))), q) =
        pad p.length q.length [if over then .crossPos else .crossNeg] := by
      simp [layerRow, elementaryPiece, pad]
    have hdom : (Layer.dom Bool.not PEmpty.elim
        ((p, .inr (.inr (.inr (x, y, over))), q) : TangleLayer)).length =
          p.length + q.length + 2 := by
      simp [Layer.dom, Piece.dom]; omega
    simp only [hdom, pieceSteps]
    by_cases hs : σ 0 = over
    · rw [if_pos hs]
      simp only [FlatWord.rows, List.nil_append, List.cons_append]
      have hiff : ∀ b, RowFlips (layerRow (p, .inr (.inr (.inr (x, y, over))), q)) σ t b ↔
          ∃ m, RowFlips (FlatWord.row (p.length + q.length + 2 - 2) (false, p.length))
              (fun _ => false) t m ∧
            RowFlips (FlatWord.row (p.length + q.length + 2) (true, p.length))
              (fun _ => false) m b := by
        intro b
        simp only [hrow, FlatWord.rowFlips_pad, FlatWord.pieceFlips_crossing, if_pos hs,
          FlatWord.rowFlips_row_false (show p.length ≤ p.length + q.length + 2 - 2 by omega),
          FlatWord.rowFlips_row_true (show p.length + 2 ≤ p.length + q.length + 2 by omega)]
        constructor
        · rintro ⟨A, te, be, C, rfl, rfl, hA, hC, -, -, ⟨u, rfl⟩, ⟨w, rfl⟩⟩
          exact ⟨A ++ C, ⟨A, u, C, rfl, rfl, hA, by omega⟩, A, w, C, rfl, rfl, hA, by omega⟩
        · rintro ⟨m, ⟨A, u, C, rfl, rfl, hA, hC⟩, A', w, C', hm, rfl, hA', hC'⟩
          obtain ⟨rfl, rfl⟩ := FlatWord.eq_of_append_eq hm (hA.trans hA'.symm)
          exact ⟨A, [u, !u], [w, !w], C, rfl, rfl, hA, by omega, rfl, rfl, ⟨u, rfl⟩, ⟨w, rfl⟩⟩
      refine ⟨(FlatWord.belowCons _ _ _ _).trans ?_⟩
      refine Equiv.trans ?_ (FlatWord.belowTwo _ _ _ _ _ _ _).symm
      refine ((Equiv.sigmaCongrRight (β₂ := fun b : {b // RowFlips
          (layerRow (p, .inr (.inr (.inr (x, y, over))), q)) σ t b} =>
            FlatWord.Below Y (fun _ => false) b.1) fun b => (e₀ b.1).some).trans
        { toFun := fun ⟨⟨b, hb⟩, L⟩ =>
            ⟨b, Classical.indefiniteDescription _ ((hiff b).1 hb), L⟩
          invFun := fun ⟨b, m, L⟩ => ⟨⟨b, (hiff b).2 ⟨m.1, m.2⟩⟩, L⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨b, m, L⟩ => ?_ })
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) rfl))
      exact FlatWord.middle_unique_false (by omega)
        (Classical.indefiniteDescription _ ((hiff b).1 ((hiff b).2 ⟨m.1, m.2⟩))).2.1 m.2.1
    · rw [if_neg hs]
      simp only [FlatWord.rows, List.nil_append]
      have hiff : ∀ b, RowFlips (layerRow (p, .inr (.inr (.inr (x, y, over))), q)) σ t b ↔
          t = b ∧ t.length = p.length + q.length + 2 := by
        intro b
        simp only [hrow, FlatWord.rowFlips_pad, FlatWord.pieceFlips_crossing, if_neg hs]
        constructor
        · rintro ⟨A, te, be, C, rfl, rfl, hA, hC, hte, -, rfl⟩
          exact ⟨rfl, by simp; omega⟩
        · rintro ⟨rfl, hl⟩
          refine ⟨t.take p.length, (t.drop p.length).take 2, _, t.drop (p.length + 2), ?_, ?_,
            by simp; omega, by simp; omega, by simp; omega, by simp; omega, rfl⟩ <;>
          rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
      refine ⟨(FlatWord.belowCons _ _ _ _).trans
        { toFun := fun x => ((hiff x.1.1).1 x.1.2).1.symm ▸ (e₀ x.1.1).some x.2
          invFun := fun L => ⟨⟨t, (hiff t).2 ⟨rfl, (h t).2 ⟨L⟩ |>.trans hdom⟩⟩,
            (e₀ t).some.symm L⟩
          left_inv := fun ⟨⟨b, hb⟩, L⟩ => ?_
          right_inv := fun L => by simp }⟩
      obtain ⟨rfl, -⟩ := (hiff b).1 hb
      simp

/-- Bits below a sequence of layers are bits below its flat word. -/
theorem agree_flatWord : ∀ {ls : List TangleLayer} {u v : List Bool} {σ : ℕ → Bool}
    {X Y : List (List Elementary)}, IsTanglePath u ls v →
    Agree X Y (fun n => σ (crossings ls + n)) u.length →
    Agree ((ls.map layerRow).reverse ++ X) (FlatWord.rows u.length (flatWord ls σ) ++ Y) σ v.length
  | [], _, _, _, _, _, h, hXY => by
    cases h
    simpa [flatWord, FlatWord.rows, crossings] using hXY
  | l :: ls, _, v, σ, X, Y, h, hXY => by
    obtain ⟨rfl, h⟩ := h
    have hc : ∀ n, crossings (l :: ls) + n = crossings ls + (crossings [l] + n) := fun n => by
      simp only [crossings, List.countP_cons, List.countP_nil]
      omega
    have step := agree_layer (σ := fun n => σ (crossings ls + n)) l
      (by simpa only [hc] using hXY)
    have := agree_flatWord h step
    rw [Nat.add_zero] at this
    simpa [flatWord, FlatWord.rows_append (isPath_pieceSteps l _)] using this

/-- The rows of a sequence of layers are a sliced word. -/
theorem isSliced_map_layerRow : ∀ {ls : List TangleLayer} {u v : List Bool},
    IsTanglePath u ls v → IsSliced (ls.map layerRow).reverse u.length v.length
  | [], _, _, h => congrArg List.length h
  | l :: ls, _, v, h => by
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.reverse_cons]
    refine isSliced_append_singleton (isSliced_map_layerRow h) ?_ _ ?_
    all_goals
      obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
      · exact f.elim
      all_goals first
        | (simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod, Piece.dom,
            Piece.cod, Elementary.ends]; done)
        | (simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod, Piece.dom,
            Piece.cod, Elementary.ends]; omega)
        | (cases over <;> simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod,
            Piece.dom, Piece.cod, Elementary.ends] <;> omega)

/-- **The circles of a state of the code of a diagram without ends are those of its flat word.** -/
theorem card_circle_eq_numCircles (D : TangleDiagram [] []) (st : (toPD D.toSliced).State) :
    Fintype.card ((toPD D.toSliced).Circle st) =
      FlatWord.numCircles (flatWord D.1 (stateBit st)) := by
  have hs : IsSliced D.toSliced 0 0 := isSliced_map_layerRow D.2
  obtain ⟨e⟩ := FlatWord.nonempty_below_equiv hs st
  have hbase : Agree [] [] (fun n => stateBit st (crossings D.1 + n)) 0 := fun t =>
    ⟨⟨Equiv.subtypeEquivRight fun L => by simp only [isSmoothColouring_nil]⟩,
      fun ⟨L⟩ => by simp [(List.cons.inj (isSmoothColouring_nil.1 L.2)).1]⟩
  obtain ⟨e'⟩ := (agree_flatWord (σ := stateBit st) D.2 hbase [] ).1
  simp only [List.append_nil, List.length_nil] at e'
  refine Nat.pow_right_injective le_rfl ?_
  have hcard := FlatWord.nat_card_below_rows (w := flatWord D.1 (stateBit st))
    (isPath_flatWord _ D.2)
  rw [← Nat.card_congr (e'.symm.trans e).symm, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool] at hcard
  exact hcard

end CautisKamnitzer.FlatResolution
