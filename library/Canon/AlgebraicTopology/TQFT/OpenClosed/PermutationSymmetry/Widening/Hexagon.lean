/-
The closed disc with its boundary circle cut into three open string boundaries and three
boundary-sector segments.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc

/-!
# The disc with three open string boundaries

The closed unit disc with its boundary circle cut at the angles `0`, `1`, `2`, `3`, `4` and `5`
is an `OpenClosedBorderedSurface` with three open string boundaries, for the tests of the
permutation symmetry axiom of open-closed topological field theories.

* `OpenClosedHalfStrip.hexagon a b c ε`: the open string boundaries are the arcs from the angle
  `0` to `1`, from `2` to `3` and from `4` to `5`, the boundary-sector segments the arcs from
  `1` to `2`, with the label `a`, from `3` to `4`, with the label `b`, and from `5` to `2 π`,
  with the label `c`.  The first two string boundaries run counterclockwise; the mark `ε` tells
  whether the third one does.
* `OpenClosedHalfStrip.isEnumeration_hexagon_incoming`: three incoming open string boundaries.
* `OpenClosedHalfStrip.isEnumeration_hexagon_mixed`: two incoming open string boundaries and an
  outgoing one.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedHalfStrip

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory Manifold

/-! ### The six arcs -/

theorem five_lt_two_pi : (5 : ℝ) < 2 * Real.pi := by
  linarith [Real.pi_gt_three]


theorem eq_of_mem_hex_0_1 {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 1 2) : z = discPt 1 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨h, h', -⟩
  · exact h
  · linarith

theorem not_mem_hex_0_2 {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 2 3) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · linarith

theorem not_mem_hex_0_3 {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 3 4) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · linarith

theorem not_mem_hex_0_4 {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 4 5) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · linarith

theorem eq_of_mem_hex_0_5 {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 5 (2 * Real.pi)) : z = discPt 0 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) h5.le
    le_rfl hz with ⟨h, -⟩ | ⟨-, -, h⟩
  · norm_num at h
  · exact h

theorem eq_of_mem_hex_1_2 {z : ClosedBall 2}
    (hz : z ∈ discEdge 1 2 ∩ discEdge 2 3) : z = discPt 2 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨h, h', -⟩
  · exact h
  · norm_num at h

theorem not_mem_hex_1_3 {z : ClosedBall 2}
    (hz : z ∈ discEdge 1 2 ∩ discEdge 3 4) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem not_mem_hex_1_4 {z : ClosedBall 2}
    (hz : z ∈ discEdge 1 2 ∩ discEdge 4 5) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem not_mem_hex_1_5 {z : ClosedBall 2}
    (hz : z ∈ discEdge 1 2 ∩ discEdge 5 (2 * Real.pi)) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) h5.le
    le_rfl hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem eq_of_mem_hex_2_3 {z : ClosedBall 2}
    (hz : z ∈ discEdge 2 3 ∩ discEdge 3 4) : z = discPt 3 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨h, h', -⟩
  · exact h
  · norm_num at h

theorem not_mem_hex_2_4 {z : ClosedBall 2}
    (hz : z ∈ discEdge 2 3 ∩ discEdge 4 5) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem not_mem_hex_2_5 {z : ClosedBall 2}
    (hz : z ∈ discEdge 2 3 ∩ discEdge 5 (2 * Real.pi)) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) h5.le
    le_rfl hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem eq_of_mem_hex_3_4 {z : ClosedBall 2}
    (hz : z ∈ discEdge 3 4 ∩ discEdge 4 5) : z = discPt 4 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨h, h', -⟩
  · exact h
  · norm_num at h

theorem not_mem_hex_3_5 {z : ClosedBall 2}
    (hz : z ∈ discEdge 3 4 ∩ discEdge 5 (2 * Real.pi)) : False := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) h5.le
    le_rfl hz with ⟨h, -⟩ | ⟨h, h', -⟩
  · norm_num at h
  · norm_num at h

theorem eq_of_mem_hex_4_5 {z : ClosedBall 2}
    (hz : z ∈ discEdge 4 5 ∩ discEdge 5 (2 * Real.pi)) : z = discPt 5 := by
  have h5 := five_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) h5.le
    le_rfl hz with ⟨-, h⟩ | ⟨h, h', -⟩
  · exact h
  · norm_num at h

/-! ### The disc with three open string boundaries -/

variable {L : Type}

/-- The pieces of `hexagon`. -/
def hexagonPiece (ε : Bool) : Fin 6 → Piece (ClosedBall 2)
  | 0 => (discEdge 0 1, Sum.inr (discPt 0, discPt 1))
  | 1 => (discEdge 1 2, Sum.inr (discPt 1, discPt 2))
  | 2 => (discEdge 2 3, Sum.inr (discPt 2, discPt 3))
  | 3 => (discEdge 3 4, Sum.inr (discPt 3, discPt 4))
  | 4 => (discEdge 4 5, Sum.inr (edgeEnds ε 4 5))
  | 5 => (discEdge 5 (2 * Real.pi), Sum.inr (discPt 5, discPt 0))

/-- The labels of `hexagon`. -/
def hexagonLabel (a b c : L) : Fin 6 → Option L
  | 0 => none
  | 1 => some a
  | 2 => none
  | 3 => some b
  | 4 => none
  | 5 => some c

theorem mem_ends_hex_four (ε : Bool) :
    discPt 4 ∈ (hexagonPiece ε 4).ends ∧ discPt 5 ∈ (hexagonPiece ε 4).ends := by
  rw [show hexagonPiece ε 4 = (discEdge 4 5, Sum.inr (edgeEnds ε 4 5)) from rfl, ends_edge]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem eq_of_mem_ends_hex_four (ε : Bool) {z : ClosedBall 2}
    (hz : z ∈ (hexagonPiece ε 4).ends) : z = discPt 4 ∨ z = discPt 5 := by
  rw [show hexagonPiece ε 4 = (discEdge 4 5, Sum.inr (edgeEnds ε 4 5)) from rfl, ends_edge] at hz
  exact hz

/-- The closed disc with its boundary circle cut at the angles `0`, `1`, `2`, `3`, `4`, `5`:

* the pieces `0`, `2` and `4` are open string boundaries, the arcs with the angles between `0`
  and `1`, between `2` and `3` and between `4` and `5`; the first two run counterclockwise, and
  the third one runs from the angle `4` to the angle `5` for `ε = true`, and back for
  `ε = false`;
* the pieces `1`, `3` and `5` are boundary-sector segments with the labels `a`, `b` and `c`, the
  arcs from the angle `1` to `2`, from `3` to `4` and from `5` to `2 π`. -/
def hexagon (a b c : L) (ε : Bool) : OpenClosedBorderedSurface.{0} L where
  W := ClosedBall 2
  orientation := ClosedBall.orientation 2
  n := 6
  piece := hexagonPiece ε
  label := hexagonLabel a b c
  isPieceOf := by
    have h5 := five_lt_two_pi
    intro i
    fin_cases i
    · exact isPieceOf_discEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_discEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_discEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_discEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_edge ε (by norm_num) (by norm_num) (by linarith) (by linarith)
    · have h := isPieceOf_discEdge (a := 5) (b := 2 * Real.pi) (by norm_num) h5 le_rfl
        (by linarith)
      rwa [discPt_two_pi] at h
  boundary_subset := by
    rw [← range_discPt]
    rintro z ⟨t₀, rfl⟩
    obtain ⟨t, ht, e⟩ := exists_mem_Ico_discPt t₀
    rw [e]
    rcases le_total t 1 with h1 | h1
    · exact mem_iUnion.2 ⟨0, t, ⟨ht.1, h1⟩, rfl⟩
    rcases le_total t 2 with h2 | h2
    · exact mem_iUnion.2 ⟨1, t, ⟨h1, h2⟩, rfl⟩
    rcases le_total t 3 with h3 | h3
    · exact mem_iUnion.2 ⟨2, t, ⟨h2, h3⟩, rfl⟩
    rcases le_total t 4 with h4 | h4
    · exact mem_iUnion.2 ⟨3, t, ⟨h3, h4⟩, rfl⟩
    rcases le_total t 5 with h5 | h5
    · exact mem_iUnion.2 ⟨4, t, ⟨h4, h5⟩, rfl⟩
    · exact mem_iUnion.2 ⟨5, t, ⟨h5, ht.2.le⟩, rfl⟩
  meet := by
    intro i j hij z hz
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [eq_of_mem_hex_0_1 hz]
      exact ⟨Or.inr rfl, by simp [hexagonLabel]⟩
    · exact (not_mem_hex_0_2 hz).elim
    · exact (not_mem_hex_0_3 hz).elim
    · exact (not_mem_hex_0_4 hz).elim
    · rw [eq_of_mem_hex_0_5 hz]
      exact ⟨Or.inl rfl, by simp [hexagonLabel]⟩
    · rw [eq_of_mem_hex_0_1 hz.symm]
      exact ⟨Or.inl rfl, by simp [hexagonLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_hex_1_2 hz]
      exact ⟨Or.inr rfl, by simp [hexagonLabel]⟩
    · exact (not_mem_hex_1_3 hz).elim
    · exact (not_mem_hex_1_4 hz).elim
    · exact (not_mem_hex_1_5 hz).elim
    · exact (not_mem_hex_0_2 hz.symm).elim
    · rw [eq_of_mem_hex_1_2 hz.symm]
      exact ⟨Or.inl rfl, by simp [hexagonLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_hex_2_3 hz]
      exact ⟨Or.inr rfl, by simp [hexagonLabel]⟩
    · exact (not_mem_hex_2_4 hz).elim
    · exact (not_mem_hex_2_5 hz).elim
    · exact (not_mem_hex_0_3 hz.symm).elim
    · exact (not_mem_hex_1_3 hz.symm).elim
    · rw [eq_of_mem_hex_2_3 hz.symm]
      exact ⟨Or.inl rfl, by simp [hexagonLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_hex_3_4 hz]
      exact ⟨Or.inr rfl, by simp [hexagonLabel]⟩
    · exact (not_mem_hex_3_5 hz).elim
    · exact (not_mem_hex_0_4 hz.symm).elim
    · exact (not_mem_hex_1_4 hz.symm).elim
    · exact (not_mem_hex_2_4 hz.symm).elim
    · rw [eq_of_mem_hex_3_4 hz.symm]
      exact ⟨(mem_ends_hex_four ε).1, by simp [hexagonLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_hex_4_5 hz]
      exact ⟨(mem_ends_hex_four ε).2, by simp [hexagonLabel]⟩
    · rw [eq_of_mem_hex_0_5 hz.symm]
      exact ⟨Or.inr rfl, by simp [hexagonLabel]⟩
    · exact (not_mem_hex_1_5 hz.symm).elim
    · exact (not_mem_hex_2_5 hz.symm).elim
    · exact (not_mem_hex_3_5 hz.symm).elim
    · rw [eq_of_mem_hex_4_5 hz.symm]
      exact ⟨Or.inl rfl, by simp [hexagonLabel]⟩
    · exact absurd rfl hij
  ends_subset := by
    have h5 := five_lt_two_pi
    intro i z hz
    fin_cases i
    · rcases hz with rfl | rfl
      · exact ⟨5, by decide, discPt_two_pi ▸ right_mem_discEdge h5.le⟩
      · exact ⟨1, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨2, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨1, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨3, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨2, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨4, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases eq_of_mem_ends_hex_four ε hz with rfl | rfl
      · exact ⟨3, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨5, by decide, left_mem_discEdge h5.le⟩
    · rcases hz with rfl | rfl
      · exact ⟨4, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨0, by decide, left_mem_discEdge (by norm_num)⟩

/-! ### Its strings -/

/-- The piece `0` of `hexagon a b c ε` runs along the boundary orientation. -/
theorem hasDirection_hexagon_zero (a b c : L) (ε : Bool) :
    HasDirection (hexagon a b c ε).orientation true ((hexagon a b c ε).piece (0 : Fin 6)) :=
  hasDirection_discEdge (t₀ := 0) (t₁ := 1) (by norm_num) (by norm_num)

/-- The piece `2` of `hexagon a b c ε` runs along the boundary orientation. -/
theorem hasDirection_hexagon_two (a b c : L) (ε : Bool) :
    HasDirection (hexagon a b c ε).orientation true ((hexagon a b c ε).piece (2 : Fin 6)) :=
  hasDirection_discEdge (t₀ := 2) (t₁ := 3) (by norm_num) (by norm_num)

/-- The piece `4` of `hexagon a b c ε` has the direction `ε`. -/
theorem hasDirection_hexagon_four (a b c : L) (ε : Bool) :
    HasDirection (hexagon a b c ε).orientation ε ((hexagon a b c ε).piece (4 : Fin 6)) :=
  hasDirection_edge ε (s := 4) (t := 5) (by norm_num) (by norm_num)

/-- The piece `0` is an open string boundary from the curve labelled `c` to the curve labelled
`a`. -/
theorem isOpenStringBoundary_hexagon_zero (a b c : L) (ε : Bool) :
    (hexagon a b c ε).IsOpenStringBoundary (0 : Fin 6) c a :=
  ⟨rfl, discEdge 0 1, discPt 0, discPt 1, rfl,
    ⟨(5 : Fin 6), discPt_two_pi ▸ right_mem_discEdge five_lt_two_pi.le, rfl⟩,
    (1 : Fin 6), left_mem_discEdge (by norm_num), rfl⟩

/-- The piece `2` is an open string boundary from the curve labelled `a` to the curve labelled
`b`. -/
theorem isOpenStringBoundary_hexagon_two (a b c : L) (ε : Bool) :
    (hexagon a b c ε).IsOpenStringBoundary (2 : Fin 6) a b :=
  ⟨rfl, discEdge 2 3, discPt 2, discPt 3, rfl,
    ⟨(1 : Fin 6), right_mem_discEdge (by norm_num), rfl⟩,
    (3 : Fin 6), left_mem_discEdge (by norm_num), rfl⟩

/-- Read counterclockwise, the piece `4` is an open string boundary from the curve labelled `b`
to the curve labelled `c`. -/
theorem isOpenStringBoundary_hexagon_four (a b c : L) :
    (hexagon a b c true).IsOpenStringBoundary (4 : Fin 6) b c :=
  ⟨rfl, discEdge 4 5, discPt 4, discPt 5, rfl,
    ⟨(3 : Fin 6), right_mem_discEdge (by norm_num), rfl⟩,
    (5 : Fin 6), left_mem_discEdge five_lt_two_pi.le, rfl⟩

/-- Read clockwise, the piece `4` is an open string boundary from the curve labelled `c` to the
curve labelled `b`. -/
theorem isOpenStringBoundary_hexagon_four_rev (a b c : L) :
    (hexagon a b c false).IsOpenStringBoundary (4 : Fin 6) c b :=
  ⟨rfl, discEdge 4 5, discPt 5, discPt 4, rfl,
    ⟨(5 : Fin 6), left_mem_discEdge five_lt_two_pi.le, rfl⟩,
    (3 : Fin 6), right_mem_discEdge (by norm_num), rfl⟩

/-- A string of `hexagon a b c ε` is the piece `0` or the piece `2`, which run along the
boundary orientation, or the piece `4`, with the direction `ε`. -/
theorem eq_of_isString_hexagon {a b c : L} {ε e : Bool} {s : Option (L × L)} {k : Fin 6}
    (h : IsString (hexagon a b c ε) e s k) :
    (k = 0 ∧ true = e) ∨ (k = 2 ∧ true = e) ∨ (k = 4 ∧ ε = e) := by
  fin_cases k
  · exact Or.inl ⟨rfl, HasDirection.eq (hasDirection_hexagon_zero a b c ε) h.2.1⟩
  · exact absurd h.1 (by simp [hexagon, hexagonLabel])
  · exact Or.inr (Or.inl ⟨rfl, HasDirection.eq (hasDirection_hexagon_two a b c ε) h.2.1⟩)
  · exact absurd h.1 (by simp [hexagon, hexagonLabel])
  · exact Or.inr (Or.inr ⟨rfl, HasDirection.eq (hasDirection_hexagon_four a b c ε) h.2.1⟩)
  · exact absurd h.1 (by simp [hexagon, hexagonLabel])

/-! ### Enumerations -/

/-- **The disc with three incoming open strings.**  The pieces `0`, `2` and `4` are incoming
open string boundaries: from the curve labelled `c` to the one labelled `a`, from `a` to `b` and
from `b` to `c`. -/
theorem isEnumeration_hexagon_incoming (a b c : L) (d : Fin 0 → Option (L × L)) :
    IsEnumeration (hexagon a b c true) ![some (c, a), some (a, b), some (b, c)] d
      (![0, 2, 4] : Fin 3 → Fin 6) (Fin.elim0 : Fin 0 → Fin 6) := by
  have hinj : Function.Injective (![0, 2, 4] : Fin 3 → Fin 6) := by decide
  refine ⟨hinj, fun j => j.elim0, ?_, fun j => j.elim0, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨rfl, hasDirection_hexagon_zero a b c true,
        isOpenStringBoundary_hexagon_zero a b c true⟩
    · exact ⟨rfl, hasDirection_hexagon_two a b c true,
        isOpenStringBoundary_hexagon_two a b c true⟩
    · exact ⟨rfl, hasDirection_hexagon_four a b c true,
        isOpenStringBoundary_hexagon_four a b c⟩
  · intro k s hk
    rcases eq_of_isString_hexagon hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · intro k s hk
    rcases eq_of_isString_hexagon hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    all_goals exact absurd h (by decide)

/-- **The disc with two incoming open strings and an outgoing one.**  The pieces `0` and `2`
are incoming open string boundaries, from the curve labelled `c` to the one labelled `a` and
from `a` to `b`; the piece `4` is an outgoing one, from the curve labelled `c` to the one
labelled `b`. -/
theorem isEnumeration_hexagon_mixed (a b c : L) :
    IsEnumeration (hexagon a b c false) ![some (c, a), some (a, b)] ![some (c, b)]
      (![0, 2] : Fin 2 → Fin 6) (![4] : Fin 1 → Fin 6) := by
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 6) := by decide
  refine ⟨hinj, Function.injective_of_subsingleton _, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨rfl, hasDirection_hexagon_zero a b c false,
        isOpenStringBoundary_hexagon_zero a b c false⟩
    · exact ⟨rfl, hasDirection_hexagon_two a b c false,
        isOpenStringBoundary_hexagon_two a b c false⟩
  · intro j
    fin_cases j
    exact ⟨rfl, hasDirection_hexagon_four a b c false,
      isOpenStringBoundary_hexagon_four_rev a b c⟩
  · intro k s hk
    rcases eq_of_isString_hexagon hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd h (by decide)
  · intro k s hk
    rcases eq_of_isString_hexagon hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨0, rfl⟩

end OpenClosedHalfStrip

end
