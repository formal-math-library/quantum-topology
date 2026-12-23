/-
Open-closed Riemann surfaces on the closed disc: the boundary circle cut into two open string
boundaries and two boundary-sector segments.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.DiscCharts

/-!
# Open-closed Riemann surfaces on the closed disc

The closed unit disc with its boundary circle cut at the angles `0`, `1`, `2` and `3` is an
`OpenClosedBorderedSurface`: a strip with an open string boundary at each of its two ends and a
boundary-sector segment along each of its two sides.

## Main definition

* `OpenClosedHalfStrip.strip a b δ`: the two open string boundaries are the arcs from the angle
  `0` to `1` and from `2` to `3`, the boundary-sector segments the arcs from `1` to `2`, with
  the label `a`, and from `3` to `2 π`, with the label `b`.  The mark `δ 0` tells whether the
  first string boundary runs counterclockwise, from the angle `0` to the angle `1`, and `δ 1`
  whether the second one does, from `2` to `3`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedHalfStrip

open OpenClosedBorderedSurface Manifold

/-! ### Angles on the boundary circle -/

theorem discPt_two_pi : discPt (2 * Real.pi) = discPt 0 := by
  have h := discPt_add_int_mul 0 1
  simpa using h

theorem discPt_eq_cases {s t : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi))
    (ht : t ∈ Icc 0 (2 * Real.pi)) (h : discPt s = discPt t) :
    s = t ∨ (s = 0 ∧ t = 2 * Real.pi) ∨ (s = 2 * Real.pi ∧ t = 0) := by
  obtain ⟨m, hm⟩ := discPt_eq h
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    refine Or.inr (Or.inl ⟨le_antisymm ?_ hs.1, le_antisymm ht.2 ?_⟩) <;>
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  · left
    rw [hm, h0]
    simp
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
    refine Or.inr (Or.inr ⟨le_antisymm hs.2 ?_, le_antisymm ?_ ht.1⟩) <;>
      nlinarith [hs.1, hs.2, ht.1, ht.2]

theorem exists_mem_Ico_discPt (t₀ : ℝ) :
    ∃ t ∈ Ico 0 (2 * Real.pi), discPt t₀ = discPt t := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hp 0 t₀, by simpa using toIcoMod_mem_Ico hp 0 t₀, ?_⟩
  have h : toIcoMod hp 0 t₀ = t₀ + ((-toIcoDiv hp 0 t₀ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod]
    push_cast
    rw [zsmul_eq_mul]
    ring
  rw [h, discPt_add_int_mul]

/-! ### Segments of the boundary circle -/

theorem continuous_discEdgeParam (a b : ℝ) : Continuous (discEdgeParam a b) :=
  continuous_discPt.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))

theorem injective_discEdgeParam {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) (hlt : b - a < 2 * Real.pi) :
    Function.Injective (discEdgeParam a b) := by
  intro s t h
  have hs := s.2
  have ht := t.2
  have hd : 0 < b - a := sub_pos.2 hab
  have key : a + (s : ℝ) * (b - a) = a + (t : ℝ) * (b - a) := by
    rcases discPt_eq_cases (s := a + (s : ℝ) * (b - a)) (t := a + (t : ℝ) * (b - a))
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
      with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact e
    · exfalso
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · exfalso
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  exact Subtype.ext (mul_right_cancel₀ hd.ne' (add_left_cancel key))

theorem isEmbedding_discEdgeParam {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) (hlt : b - a < 2 * Real.pi) :
    Topology.IsEmbedding (discEdgeParam a b) :=
  ((continuous_discEdgeParam a b).isClosedEmbedding
    (injective_discEdgeParam h0 hab hb hlt)).isEmbedding

/-- The segment with the angles between `a` and `b`, from the angle `a` to the angle `b`. -/
theorem isPieceOf_discEdge {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi)
    (hlt : b - a < 2 * Real.pi) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary (ClosedBall 2))
      (discEdge a b, Sum.inr (discPt a, discPt b)) := by
  refine ⟨discEdge_subset_boundary a b, discEdgeParam a b,
    isEmbedding_discEdgeParam h0 hab hb hlt, range_discEdgeParam hab, ?_, ?_⟩
  · simp [discEdgeParam]
  · simp [discEdgeParam]

/-- The same segment, from the angle `b` to the angle `a`. -/
theorem isPieceOf_discEdge_rev {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi)
    (hlt : b - a < 2 * Real.pi) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary (ClosedBall 2))
      (discEdge a b, Sum.inr (discPt b, discPt a)) := by
  refine ⟨discEdge_subset_boundary a b, discEdgeParam a b ∘ unitInterval.symm,
    (isEmbedding_discEdgeParam h0 hab hb hlt).comp
      unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · exact (unitInterval.symmHomeomorph.surjective.range_comp (discEdgeParam a b)).trans
      (range_discEdgeParam hab)
  · simp [discEdgeParam]
  · simp [discEdgeParam]

/-- Two segments of the boundary circle whose intervals of angles follow each other inside
`[0, 2 π]` meet at most in the common end of the intervals and in the point of angle
`0 = 2 π`. -/
theorem mem_inter_discEdge {a b c d : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 2 * Real.pi) {z : ClosedBall 2}
    (hz : z ∈ discEdge a b ∩ discEdge c d) :
    (b = c ∧ z = discPt b) ∨ (a = 0 ∧ d = 2 * Real.pi ∧ z = discPt 0) := by
  obtain ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩ := hz
  have hpi := Real.pi_pos
  rcases discPt_eq_cases (s := s) (t := t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ e.symm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsb : s = b := le_antisymm hs.2 (by linarith [ht.1])
    exact Or.inl ⟨by linarith [hs.2, ht.1], by rw [hsb]⟩
  · exact Or.inr ⟨by linarith [hs.1], by linarith [ht.2], by rw [h1]⟩
  · exfalso
    linarith [hs.2, ht.1]

theorem left_mem_discEdge {a b : ℝ} (h : a ≤ b) : discPt a ∈ discEdge a b :=
  ⟨a, ⟨le_rfl, h⟩, rfl⟩

theorem right_mem_discEdge {a b : ℝ} (h : a ≤ b) : discPt b ∈ discEdge a b :=
  ⟨b, ⟨h, le_rfl⟩, rfl⟩

theorem three_lt_two_pi : (3 : ℝ) < 2 * Real.pi := by
  linarith [Real.pi_gt_three]

theorem eq_of_mem_01_12 {z : ClosedBall 2} (hz : z ∈ discEdge 0 1 ∩ discEdge 1 2) :
    z = discPt 1 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · linarith

theorem eq_of_mem_12_23 {z : ClosedBall 2} (hz : z ∈ discEdge 1 2 ∩ discEdge 2 3) :
    z = discPt 2 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · linarith

theorem eq_of_mem_23_3π {z : ClosedBall 2}
    (hz : z ∈ discEdge 2 3 ∩ discEdge 3 (2 * Real.pi)) : z = discPt 3 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨-, h⟩ | ⟨h, -, -⟩
  · exact h
  · norm_num at h

theorem eq_of_mem_01_3π {z : ClosedBall 2}
    (hz : z ∈ discEdge 0 1 ∩ discEdge 3 (2 * Real.pi)) : z = discPt 0 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨h, -⟩ | ⟨-, -, h⟩
  · norm_num at h
  · exact h

theorem not_mem_01_23 {z : ClosedBall 2} (hz : z ∈ discEdge 0 1 ∩ discEdge 2 3) : False := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨-, h, -⟩
  · norm_num at h
  · linarith

theorem not_mem_12_3π {z : ClosedBall 2}
    (hz : z ∈ discEdge 1 2 ∩ discEdge 3 (2 * Real.pi)) : False := by
  have h3 := three_lt_two_pi
  rcases mem_inter_discEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨h, -⟩ | ⟨h, -, -⟩
  · norm_num at h
  · norm_num at h

/-! ### The strip -/

variable {L : Type}

/-- The ends of the segment with the angles between `s` and `t`: from `s` to `t` for the mark
`true`, from `t` to `s` for the mark `false`. -/
def edgeEnds (ε : Bool) (s t : ℝ) : ClosedBall 2 × ClosedBall 2 :=
  if ε then (discPt s, discPt t) else (discPt t, discPt s)

/-- The pieces of `strip`. -/
def stripPiece (δ : Fin 2 → Bool) : Fin 4 → Piece (ClosedBall 2)
  | 0 => (discEdge 0 1, Sum.inr (edgeEnds (δ 0) 0 1))
  | 1 => (discEdge 1 2, Sum.inr (discPt 1, discPt 2))
  | 2 => (discEdge 2 3, Sum.inr (edgeEnds (δ 1) 2 3))
  | 3 => (discEdge 3 (2 * Real.pi), Sum.inr (discPt 3, discPt 0))

/-- The labels of `strip`. -/
def stripLabel (a b : L) : Fin 4 → Option L
  | 0 => none
  | 1 => some a
  | 2 => none
  | 3 => some b

/-- The ends of a segment with a mark are its two end points. -/
theorem ends_edge (P : Set (ClosedBall 2)) (ε : Bool) (s t : ℝ) :
    Piece.ends (P, Sum.inr (edgeEnds ε s t)) = {discPt s, discPt t} := by
  cases ε
  · exact Set.pair_comm _ _
  · rfl

theorem isPieceOf_edge (ε : Bool) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (ht : t ≤ 2 * Real.pi)
    (hlt : t - s < 2 * Real.pi) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary (ClosedBall 2)) (discEdge s t, Sum.inr (edgeEnds ε s t)) := by
  cases ε
  · exact isPieceOf_discEdge_rev h0 hst ht hlt
  · exact isPieceOf_discEdge h0 hst ht hlt

theorem mem_ends_zero (δ : Fin 2 → Bool) :
    discPt 0 ∈ (stripPiece δ 0).ends ∧ discPt 1 ∈ (stripPiece δ 0).ends := by
  rw [show stripPiece δ 0 = (discEdge 0 1, Sum.inr (edgeEnds (δ 0) 0 1)) from rfl, ends_edge]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem mem_ends_two (δ : Fin 2 → Bool) :
    discPt 2 ∈ (stripPiece δ 2).ends ∧ discPt 3 ∈ (stripPiece δ 2).ends := by
  rw [show stripPiece δ 2 = (discEdge 2 3, Sum.inr (edgeEnds (δ 1) 2 3)) from rfl, ends_edge]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem eq_of_mem_ends_zero (δ : Fin 2 → Bool) {z : ClosedBall 2}
    (hz : z ∈ (stripPiece δ 0).ends) : z = discPt 0 ∨ z = discPt 1 := by
  rw [show stripPiece δ 0 = (discEdge 0 1, Sum.inr (edgeEnds (δ 0) 0 1)) from rfl, ends_edge] at hz
  exact hz

theorem eq_of_mem_ends_two (δ : Fin 2 → Bool) {z : ClosedBall 2}
    (hz : z ∈ (stripPiece δ 2).ends) : z = discPt 2 ∨ z = discPt 3 := by
  rw [show stripPiece δ 2 = (discEdge 2 3, Sum.inr (edgeEnds (δ 1) 2 3)) from rfl, ends_edge] at hz
  exact hz

/-- The closed disc with its boundary circle cut at the angles `0`, `1`, `2`, `3`:

* the piece `0` is an open string boundary, the arc with the angles between `0` and `1`; it
  runs from the angle `0` to the angle `1` for `δ 0 = true`, and back for `δ 0 = false`;
* the piece `1` is a boundary-sector segment with the label `a`, from the angle `1` to `2`;
* the piece `2` is an open string boundary, the arc with the angles between `2` and `3`; it
  runs from the angle `2` to the angle `3` for `δ 1 = true`, and back for `δ 1 = false`;
* the piece `3` is a boundary-sector segment with the label `b`, from the angle `3` to `2 π`. -/
def strip (a b : L) (δ : Fin 2 → Bool) : OpenClosedBorderedSurface.{0} L where
  W := ClosedBall 2
  orientation := ClosedBall.orientation 2
  n := 4
  piece := stripPiece δ
  label := stripLabel a b
  isPieceOf := by
    have h3 := three_lt_two_pi
    intro i
    fin_cases i
    · exact isPieceOf_edge (δ 0) (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_discEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_edge (δ 1) (by norm_num) (by norm_num) (by linarith) (by linarith)
    · have h := isPieceOf_discEdge (a := 3) (b := 2 * Real.pi) (by norm_num) h3 le_rfl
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
    · exact mem_iUnion.2 ⟨3, t, ⟨h3, ht.2.le⟩, rfl⟩
  meet := by
    intro i j hij z hz
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [eq_of_mem_01_12 hz]
      exact ⟨(mem_ends_zero δ).2, by simp [stripLabel]⟩
    · exact (not_mem_01_23 hz).elim
    · rw [eq_of_mem_01_3π hz]
      exact ⟨(mem_ends_zero δ).1, by simp [stripLabel]⟩
    · rw [eq_of_mem_01_12 hz.symm]
      exact ⟨Or.inl rfl, by simp [stripLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_12_23 hz]
      exact ⟨Or.inr rfl, by simp [stripLabel]⟩
    · exact (not_mem_12_3π hz).elim
    · exact (not_mem_01_23 hz.symm).elim
    · rw [eq_of_mem_12_23 hz.symm]
      exact ⟨(mem_ends_two δ).1, by simp [stripLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_23_3π hz]
      exact ⟨(mem_ends_two δ).2, by simp [stripLabel]⟩
    · rw [eq_of_mem_01_3π hz.symm]
      exact ⟨Or.inr rfl, by simp [stripLabel]⟩
    · exact (not_mem_12_3π hz.symm).elim
    · rw [eq_of_mem_23_3π hz.symm]
      exact ⟨Or.inl rfl, by simp [stripLabel]⟩
    · exact absurd rfl hij
  ends_subset := by
    have h3 := three_lt_two_pi
    intro i z hz
    fin_cases i
    · rcases eq_of_mem_ends_zero δ hz with rfl | rfl
      · exact ⟨3, by decide, discPt_two_pi ▸ right_mem_discEdge h3.le⟩
      · exact ⟨1, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨2, by decide, left_mem_discEdge (by norm_num)⟩
    · rcases eq_of_mem_ends_two δ hz with rfl | rfl
      · exact ⟨1, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨3, by decide, left_mem_discEdge h3.le⟩
    · rcases hz with rfl | rfl
      · exact ⟨2, by decide, right_mem_discEdge (by norm_num)⟩
      · exact ⟨0, by decide, left_mem_discEdge (by norm_num)⟩

end OpenClosedHalfStrip

end
