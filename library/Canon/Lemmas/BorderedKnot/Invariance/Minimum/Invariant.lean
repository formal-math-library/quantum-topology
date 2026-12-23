/-
Invariance along the basic moves gives invariance along every move.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Moves
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step

/-!
# From basic moves to all moves

A basic move keeps the line below it, the pairing and the absence of closed circles.  So once each
basic move gives equivalent products, each move of pieces does, being a chain of basic moves.  The
step and the turns of pieces that are no maxima give equivalent products already, so it is enough
to treat the moves without minima and the four moves with a minimum at the first place.

## Main results

* `BorderedKnot.BasicMove.colourCount_eq`, `BorderedKnot.BasicMove.line_eq`: what basic moves keep.
* `BorderedKnot.isInvariantMove_of_basicMove`: every move of pieces keeps products up to
  equivalence when the basic ones do.
-/

namespace BorderedKnot

open Diagram Finset

/-- A basic move is a move of pieces, either way round, a turn or a step. -/
theorem BasicMove.pieceMove_or {x y : List Piece} (h : BasicMove x y) :
    (PieceMove x y ∨ PieceMove y x) ∨
      (∃ e c u v, e ≠ .max ∧ x = [(e, c, u)] ∧ y = [(e, c, v)]) ∨
      ∃ c, 1 ≤ c ∧ x = [Piece.crossing true c, Piece.crossing true (c + 1), Piece.cup c] ∧
        y = [Piece.cup (c + 1)] := by
  cases h with
  | other h _ => exact .inl (.inl h)
  | turn e c u v he => exact .inr (.inl ⟨e, c, u, v, he, rfl, rfl⟩)
  | step c hc => exact .inr (.inr ⟨c, hc, rfl, rfl⟩)
  | zigFirst u => exact .inl (.inl (PieceMove.zig 1 u))
  | crossingFirst d hd =>
    have := PieceMove.commute .min .crossPos 1 d false false (by simpa [Elementary.ends])
      (by decide) (by decide)
    exact .inl (.inr (by simpa [Piece.crossing, Piece.cup, Elementary.ends] using this))
  | minimaFirst =>
    have := PieceMove.commute .min .min 1 1 false false (by simp [Elementary.ends]) (by decide)
      (by decide)
    exact .inl (.inr (by simpa [Piece.cup, Elementary.ends] using this))
  | maximumFirst d hd u =>
    have := PieceMove.commute .min .max 1 d false u (by simpa [Elementary.ends]) (by decide)
      (by decide)
    exact .inl (.inr (by simpa [Piece.cup, Piece.cap, Elementary.ends] using this))

/-- A basic move keeps the number of colourings. -/
theorem BasicMove.colourCount_eq {x y : List Piece} (h : BasicMove x y)
    (g : (ℕ → Bool) → ℕ) : colourCount x g = colourCount y g := by
  rcases h.pieceMove_or with (h | h) | ⟨e, c, u, v, he, rfl, rfl⟩ | ⟨c, -, rfl, rfl⟩
  · exact h.colourCount_eq g
  · exact (h.colourCount_eq g).symm
  · cases e <;> first | exact absurd rfl he | rfl
  · funext χ
    have h₁ : ∀ b, (fillEnds c b b χ ∘ Equiv.swap (c + 1) (c + 1 + 1)) ∘ Equiv.swap c (c + 1) =
        fillEnds (c + 1) b b χ := fun b => by
      funext t
      simp only [Function.comp_apply, fillEnds, dropEnds, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega | exact congrArg χ (by omega)
    simp [Piece.colourStep, Piece.crossing, h₁]

/-- A basic move keeps the line below it. -/
theorem BasicMove.line_eq {x y : List Piece} (h : BasicMove x y) {l m m' : List Bool}
    (hx : lineAfter x l = some m) (hy : lineAfter y l = some m') : m = m' := by
  rcases h.pieceMove_or with (h | h) | ⟨e, c, u, v, he, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩
  · exact h.line_eq hx hy
  · exact (h.line_eq hy hx).symm
  · simp only [lineAfter_cons, nextLine_turn he c u v] at hx hy
    exact Option.some.inj (hx.symm.trans hy)
  · obtain ⟨hx₁, hx₂⟩ := lineAfter_spec hx
    obtain ⟨hy₁, hy₂⟩ := lineAfter_spec hy
    refine eq_of_lineDirections_eq (by simp [Elementary.ends, Piece.crossing] at hx₂ hy₂; omega) ?_
    rw [hx₁, hy₁]
    generalize lineDirections l = δ
    funext t
    simp only [List.foldl_cons, List.foldl_nil, Piece.crossing, Piece.cup, Piece.directionStep,
      if_true, Function.comp_apply, Equiv.swap_apply_def, shiftUp]
    split_ifs <;> first | rfl | omega | exact congrArg δ (by omega)

/-- Turning a piece that is no maximum changes nothing but the name. -/
theorem isInvariantMove_turn {e : Elementary} (he : e ≠ .max) (c : ℕ) (u v : Bool) :
    IsInvariantMove [(e, c, u)] [(e, c, v)] := by
  intro l m A f hA hx _ _ _
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨n, hn, -⟩ := hx
  have hid := (Piece.nextLine_spec hn).1
  have hc := (Piece.nextLine_spec hn).2.1
  obtain ⟨n, k, S, X, cX, d, hl, ht⟩ := A
  have h : (PartialProduct.addPiece ⟨n, k, S, X, cX, d, hl, ht⟩ (e, c, u) : PartialProduct) =
      PartialProduct.addPiece ⟨n, k, S, X, cX, d, hl, ht⟩ (e, c, v) := by
    cases e with
    | id => exact absurd rfl hid
    | max => exact absurd rfl he
    | min => rw [PartialProduct.addPiece_min hc, PartialProduct.addPiece_min hc]
    | crossPos | crossNeg =>
      simp only [PartialProduct.addPiece, PartialProduct.addRow,
        MarkedSlicedDiagram.pieceKind_row hid]
      rfl
  simp only [List.foldl_cons, List.foldl_nil, h]
  exact .refl _ _

/-- When each basic move without a turn or a step keeps products up to equivalence, so does each
move of pieces. -/
theorem isInvariantMove_of_basicMove
    (hother : ∀ x y, PieceMove x y → (∀ e ∈ x ++ y, e.1 ≠ Elementary.min) → IsInvariantMove x y)
    (hzig : ∀ u, IsInvariantMove [Piece.cap 2 u, Piece.cup 1] [])
    (hcrossing : ∀ d, 1 ≤ d → IsInvariantMove [Piece.crossing true (d + 2), Piece.cup 1]
      [Piece.cup 1, Piece.crossing true d])
    (hminima : IsInvariantMove [Piece.cup 3, Piece.cup 1] [Piece.cup 1, Piece.cup 1])
    (hmaximum : ∀ d, 1 ≤ d → ∀ u, IsInvariantMove [Piece.cap (d + 2) u, Piece.cup 1]
      [Piece.cup 1, Piece.cap d u])
    {x y : List Piece} (h : PieceMove x y) : IsInvariantMove x y := by
  have hbasic : ∀ {x y}, BasicMove x y → IsInvariantMove x y := fun h => by
    cases h with
    | other h hm => exact hother _ _ h hm
    | turn e c u v he => exact isInvariantMove_turn he c u v
    | step c hc => exact isInvariantMove_step c hc
    | zigFirst u => exact hzig u
    | crossingFirst d hd => exact hcrossing d hd
    | minimaFirst => exact hminima
    | maximumFirst d hd u => exact hmaximum d hd u
  intro l m A f hA hx hy hcx _
  suffices ∀ {v w}, BasicEquiv l m v w →
      (IsCircleFree f v ↔ IsCircleFree f w) ∧
        (lineAfter v l = some m → ∀ t ∈ Icc 1 m.length, pairingBelow v f t = pairingBelow w f t) ∧
          (lineAfter v l = some m → IsCircleFree f v → PartialProduct.EquivalentAlong
            (pairingBelow v f) (v.foldl PartialProduct.addPiece A)
              (w.foldl PartialProduct.addPiece A)) ∧
            (lineAfter v l = some m ↔ lineAfter w l = some m) from
    (this (h.basicEquiv hx hy)).2.2.1 hx hcx
  intro v w hvw
  induction hvw with
  | refl v =>
    exact ⟨Iff.rfl, fun _ _ _ => rfl, fun _ _ => .refl _ _, Iff.rfl⟩
  | symm v w _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨h₁.symm, fun hw t ht => (h₂ (h₄.2 hw) t ht).symm, fun hw hcw => ?_, h₄.symm⟩
    refine (h₃ (h₄.2 hw) (h₁.2 hcw)).symm.congr fun t ht => ?_
    rw [(hA.foldl hw hcw).points] at ht
    exact h₂ (h₄.2 hw) t ht
  | trans v w z _ _ ih ih' =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := ih'
    refine ⟨h₁.trans h₁', fun hv t ht => (h₂ hv t ht).trans (h₂' (h₄.1 hv) t ht),
      fun hv hcv => (h₃ hv hcv).trans ((h₃' (h₄.1 hv) (h₁.1 hcv)).congr fun t ht => ?_),
      h₄.trans h₄'⟩
    rw [(hA.foldl (h₄.1 hv) (h₁.1 hcv)).points] at ht
    exact (h₂ hv t ht).symm
  | rel v w h =>
    obtain ⟨hv, hw, before, x, y, after, hxy, rfl, rfl⟩ := h
    have hg : CountsPairs (fun χ => if RespectsPairs l.length f χ then 1 else 0) l.length f 1 :=
      fun χ => rfl
    obtain ⟨hf₁, N₁, hle, hiff₁, hg₁⟩ := colourCount_spec hv hA.isPairedLine hg one_pos
    obtain ⟨hf₂, N₂, -, hiff₂, hg₂⟩ := colourCount_spec hw hA.isPairedLine hg one_pos
    simp only [colourCount_append, hxy.colourCount_eq] at hg₁
    simp only [colourCount_append] at hg₂
    obtain ⟨rfl, hp⟩ := hg₁.unique hf₁ hf₂ hg₂ (by omega)
    refine ⟨hiff₁.symm.trans hiff₂, fun _ => hp, fun _ hcv => ?_, iff_of_true hv hw⟩
    have hcw := (hiff₁.symm.trans hiff₂).1 hcv
    simp only [isCircleFree_append, pairingBelow_append] at hcv hcw ⊢
    simp only [lineAfter_append, Option.bind_assoc, Option.bind_eq_some_iff] at hv hw
    obtain ⟨n, hn, n₁, hn₁, hv⟩ := hv
    obtain ⟨n', hn', n₂, hn₂, hw⟩ := hw
    obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
    obtain rfl : n₁ = n₂ := hxy.line_eq hn₁ hn₂
    have hB := hA.foldl hn hcv.1.1
    simp only [List.foldl_append]
    exact (hbasic hxy _ _ _ _ hB hn₁ hn₂ hcv.1.2 hcw.1.2).foldl (hB.foldl hn₁ hcv.1.2) hv hcv.2

end BorderedKnot
