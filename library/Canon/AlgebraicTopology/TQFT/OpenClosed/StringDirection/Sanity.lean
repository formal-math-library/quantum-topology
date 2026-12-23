import Canon.AlgebraicTopology.TQFT.OpenClosed.StringDirection
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces
import Canon.Lemmas.OpenClosedTFT.BoundaryDirection

/-!
# Tests for incoming and outgoing string boundaries

The examples live on the annulus `circle × [0, 1]` with the lower circle cut at the angles `0`,
`1`, `2`, `3` (`OpenClosedAnnulus.openStrings`).  Increasing angle is the positive direction of
the lower circle.
-/

noncomputable section

namespace OpenClosedBorderedSurface.StringDirection.Sanity

open Set OpenClosedBorderedSurface OpenClosedAnnulus Surface.CutExamples Skein
open scoped Manifold ContDiff

variable {L : Type} (a b : L)

/-- The lower circle, traced with increasing angle from `θ`, runs with the boundary. -/
theorem runsWithBoundary_lower (θ t : ℝ) :
    Piece.RunsWithBoundary annulusOrientation (fun s => annulusPt (θ + s)) t := by
  have h := OpenClosedTFT.runsWithBoundary_chart
    (isOrientedHalfDisc_annulusChart one_pos le_rfl θ) 0 (k := -1) (by norm_num) t
  convert h using 2 with s
  rw [annulusChart_bpt]
  ring_nf

/-- The open string that follows the positive direction is incoming. -/
theorem isIncoming_openStrings_zero (c : Option L) (ε : Bool) :
    (openStrings a b c ε).IsIncoming (0 : Fin 5) :=
  ⟨rfl, fun s => annulusPt (0 + s),
    by rw [show (fun s => annulusPt (0 + s)) = annulusPt from funext fun s => by rw [zero_add]]; rfl,
    congrArg annulusPt (add_zero 0), congrArg annulusPt (zero_add 1),
    fun t _ => runsWithBoundary_lower 0 t⟩

/-- The open string that runs against the positive direction is outgoing. -/
theorem isOutgoing_openStrings_two (c : Option L) (ε : Bool) :
    (openStrings a b c ε).IsOutgoing (2 : Fin 5) := by
  refine ⟨rfl, fun s => annulusPt (2 + s), ?_, congrArg annulusPt (add_zero 2),
    congrArg annulusPt (by norm_num), fun t _ => runsWithBoundary_lower 2 t⟩
  show (annulusPt ∘ (2 + ·)) '' Icc (0 : ℝ) 1 = annulusPt '' Icc 2 3
  rw [image_comp, image_const_add_Icc]
  norm_num

/-- A closed string is incoming when its mark says that it has the orientation of the boundary,
and outgoing otherwise. -/
theorem isIncoming_openStrings_four (ε : Bool) :
    (openStrings a b none ε).IsIncoming (4 : Fin 5) ↔ ε = true :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- A closed string with the mark of the opposite orientation is outgoing. -/
theorem isOutgoing_openStrings_four (ε : Bool) :
    (openStrings a b none ε).IsOutgoing (4 : Fin 5) ↔ ε = false := by
  refine ⟨fun h => ?_, fun h => ⟨rfl, show (!ε) = true by rw [h]; rfl⟩⟩
  have h' : (!ε) = true := h.2
  simpa using h'

/-- A boundary-sector circle is not incoming, though it is oriented as the boundary. -/
theorem not_isIncoming_sector_circle (c : L) :
    ¬ (openStrings a b (some c) true).IsIncoming (4 : Fin 5) :=
  fun h => Option.some_ne_none c h.1

/-- A boundary-sector circle is not outgoing, though it is oriented against the boundary. -/
theorem not_isOutgoing_sector_circle (c : L) :
    ¬ (openStrings a b (some c) false).IsOutgoing (4 : Fin 5) :=
  fun h => Option.some_ne_none c h.1

/-- A boundary-sector segment is neither incoming nor outgoing. -/
theorem not_isIncoming_or_isOutgoing_openStrings_one (c : Option L) (ε : Bool) :
    ¬ ((openStrings a b c ε).IsIncoming (1 : Fin 5) ∨
      (openStrings a b c ε).IsOutgoing (1 : Fin 5)) :=
  fun h => h.elim (fun h => Option.some_ne_none a h.1) fun h => Option.some_ne_none a h.1

/-- No string boundary is both incoming and outgoing. -/
theorem not_isIncoming_and_isOutgoing (S : OpenClosedBorderedSurface.{0} L) (i : Fin S.n) :
    ¬ (S.IsIncoming i ∧ S.IsOutgoing i) :=
  fun h => OpenClosedTFT.not_hasBoundaryOrientation_reverse (S.isPieceOf i) h.1.2 h.2.2

/-- An incoming or outgoing piece is a string boundary. -/
theorem label_eq_none (S : OpenClosedBorderedSurface.{0} L) (i : Fin S.n)
    (h : S.IsIncoming i ∨ S.IsOutgoing i) : S.label i = none :=
  h.elim (fun h => h.1) fun h => h.1

/-- A closed string is incoming or outgoing. -/
theorem isIncoming_or_isOutgoing_of_circle (S : OpenClosedBorderedSurface.{0} L) (i : Fin S.n)
    {C : Set S.W} {ε : Bool} (hp : S.piece i = (C, Sum.inl ε)) (hl : S.label i = none) :
    S.IsIncoming i ∨ S.IsOutgoing i := by
  cases ε
  · exact Or.inr ⟨hl, by rw [hp]; rfl⟩
  · exact Or.inl ⟨hl, by rw [hp]; rfl⟩

/-- The open string along the positive direction is not outgoing. -/
theorem not_isOutgoing_openStrings_zero (c : Option L) (ε : Bool) :
    ¬ (openStrings a b c ε).IsOutgoing (0 : Fin 5) := fun h =>
  not_isIncoming_and_isOutgoing (openStrings a b c ε) _
    ⟨isIncoming_openStrings_zero a b c ε, h⟩

/-- The open string against the positive direction is not incoming. -/
theorem not_isIncoming_openStrings_two (c : Option L) (ε : Bool) :
    ¬ (openStrings a b c ε).IsIncoming (2 : Fin 5) := fun h =>
  not_isIncoming_and_isOutgoing (openStrings a b c ε) _
    ⟨h, isOutgoing_openStrings_two a b c ε⟩

/-- One surface has an incoming and an outgoing open string boundary. -/
theorem exists_isIncoming_isOutgoing :
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (i j : Fin S.n), i ≠ j ∧
      S.IsIncoming i ∧ S.IsOutgoing j :=
  ⟨openStrings () () none true, (0 : Fin 5), (2 : Fin 5),
    show (0 : Fin 5) ≠ 2 by decide,
    isIncoming_openStrings_zero _ _ _ _, isOutgoing_openStrings_two _ _ _ _⟩

end OpenClosedBorderedSurface.StringDirection.Sanity

end
