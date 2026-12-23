import Canon.Lemmas.Bordism.IntervalColourPair
import Canon.Lemmas.Bordism.UnitSquareLinePath
import Canon.Lemmas.Bordism.ColouredUnitSquareOpposite

/-!
# The colours of the two black intervals of the coloured unit square

The black boundary of the coloured unit square consists of its lower edge `{t = 0}` and its
upper edge `{t = 1}`.  The square, whose left edge has the colour `a` and whose right edge has
the colour `b`, assigns the colour pair `(b, a)` to the lower edge and the colour pair `(a, b)`
to the upper edge: the boundary of the square runs counterclockwise, from left to right along
the lower edge and from right to left along the upper edge.

* `ColouredUnitSquare.assignsColourPair_tEdge_zero`: the pair of the lower edge.
* `ColouredUnitSquare.assignsColourPair_tEdge_one`: the pair of the upper edge.
* `ColouredUnitSquare.assignsColourPair_square_iff`: these are the only intervals of the
  square that are assigned a colour pair, and the only pairs.
* `ColouredUnitSquare.assignsColourPair_oppSquare_tEdge_zero`: with the opposite orientation of
  the square, the lower edge is assigned the pair `(a, b)`.
-/

open Set Topology Manifold SquareTwoBordism OpenClosedStrip
open scoped ContDiff

noncomputable section

namespace ColouredUnitSquare

/-- The coloured unit square assigns the colour pair `(b, a)` to its lower edge: the path
`r ↦ (r, 0)` preserves the orientation, it ends on the right edge, of colour `b`, and starts on
the left edge, of colour `a`. -/
theorem assignsColourPair_tEdge_zero {S : Type} (a b : S) :
    (square a b).AssignsColourPair (tEdge 0) b a := by
  have hm : (1 : ℝ) = 1 ∧ (0 : ℝ) = 0 ∨ (1 : ℝ) = -1 ∧ (0 : ℝ) = 1 := Or.inl ⟨rfl, rfl⟩
  have hc : (0 : unitInterval) = 0 ∨ (0 : unitInterval) = 1 := Or.inl rfl
  have h1 : sc (linePath 1 0 0 (0 : unitInterval) 1) = 1 :=
    sc_linePath_horizontal hm 0 ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have h0 : sc (linePath 1 0 0 (0 : unitInterval) 0) = 0 :=
    sc_linePath_horizontal hm 0 ⟨le_rfl, zero_le_one⟩ (by norm_num)
  exact ⟨⟨⟨pt 0 0, Or.inl rfl⟩, tEdge_eq_image_connectedComponent hc _ rfl⟩,
    linePath 1 0 0 (0 : unitInterval), fun x => 1 * (sc x : ℝ) + 0,
    contMDiffOn_linePath (horizontal_mem hm) (const_mem 0), image_linePath_horizontal hm 0,
    (contMDiff_affine_sc 1 0).contMDiffOn, fun t ht => linePath_horizontal_inverse hm 0 ht,
    fun t ht e hout hvel => (orientation_outward_velocity_iff hm hc ht e hout hvel).2
      (by simp [chartSign]),
    Or.inr h1, Or.inl h0, colouring_of_sc_eq_one a b _ h1, colouring_of_sc_eq_zero a b _ h0⟩

/-- The coloured unit square assigns the colour pair `(a, b)` to its upper edge: the path
`r ↦ (1 - r, 1)` preserves the orientation, it ends on the left edge, of colour `a`, and starts
on the right edge, of colour `b`. -/
theorem assignsColourPair_tEdge_one {S : Type} (a b : S) :
    (square a b).AssignsColourPair (tEdge 1) a b := by
  have hm : (-1 : ℝ) = 1 ∧ (1 : ℝ) = 0 ∨ (-1 : ℝ) = -1 ∧ (1 : ℝ) = 1 := Or.inr ⟨rfl, rfl⟩
  have hc : (1 : unitInterval) = 0 ∨ (1 : unitInterval) = 1 := Or.inr rfl
  have h1 : sc (linePath (-1) 1 0 (1 : unitInterval) 1) = 0 :=
    sc_linePath_horizontal hm 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have h0 : sc (linePath (-1) 1 0 (1 : unitInterval) 0) = 1 :=
    sc_linePath_horizontal hm 1 ⟨le_rfl, zero_le_one⟩ (by norm_num)
  exact ⟨⟨⟨pt 0 1, Or.inr rfl⟩, tEdge_eq_image_connectedComponent hc _ rfl⟩,
    linePath (-1) 1 0 (1 : unitInterval), fun x => -1 * (sc x : ℝ) + 1,
    contMDiffOn_linePath (horizontal_mem hm) (const_mem 1), image_linePath_horizontal hm 1,
    (contMDiff_affine_sc (-1) 1).contMDiffOn, fun t ht => linePath_horizontal_inverse hm 1 ht,
    fun t ht e hout hvel => (orientation_outward_velocity_iff hm hc ht e hout hvel).2
      (by simp [chartSign]),
    Or.inl h1, Or.inr h0, colouring_of_sc_eq_zero a b _ h1, colouring_of_sc_eq_one a b _ h0⟩

/-- The colour pair `(b, a)` is the only one that the coloured unit square assigns to its
lower edge. -/
theorem assignsColourPair_tEdge_zero_iff {S : Type} (a b c d : S) :
    (square a b).AssignsColourPair (tEdge 0) c d ↔ c = b ∧ d = a :=
  ⟨fun h => h.unique (assignsColourPair_tEdge_zero a b), fun h => by
    rw [h.1, h.2]
    exact assignsColourPair_tEdge_zero a b⟩

/-- The colour pair `(a, b)` is the only one that the coloured unit square assigns to its
upper edge. -/
theorem assignsColourPair_tEdge_one_iff {S : Type} (a b c d : S) :
    (square a b).AssignsColourPair (tEdge 1) c d ↔ c = a ∧ d = b :=
  ⟨fun h => h.unique (assignsColourPair_tEdge_one a b), fun h => by
    rw [h.1, h.2]
    exact assignsColourPair_tEdge_one a b⟩

/-- An interval that the coloured unit square assigns a colour pair to is its lower edge or its
upper edge. -/
theorem eq_tEdge_of_assignsColourPair {S : Type} {a b c d : S} {I : Set Sq}
    (h : (square a b).AssignsColourPair I c d) : I = tEdge 0 ∨ I = tEdge 1 := by
  obtain ⟨⟨x, rfl⟩, -⟩ := h
  rcases tc_eq_zero_or_one x with h0 | h1
  · exact Or.inl (tEdge_eq_image_connectedComponent (Or.inl rfl) x h0).symm
  · exact Or.inr (tEdge_eq_image_connectedComponent (Or.inr rfl) x h1).symm

/-- The coloured unit square assigns a colour pair to its lower edge, the pair `(b, a)`, and
to its upper edge, the pair `(a, b)`, and to nothing else. -/
theorem assignsColourPair_square_iff {S : Type} (a b c d : S) (I : Set Sq) :
    (square a b).AssignsColourPair I c d ↔
      I = tEdge 0 ∧ c = b ∧ d = a ∨ I = tEdge 1 ∧ c = a ∧ d = b := by
  constructor
  · intro h
    rcases eq_tEdge_of_assignsColourPair h with rfl | rfl
    · exact Or.inl ⟨rfl, (assignsColourPair_tEdge_zero_iff a b c d).1 h⟩
    · exact Or.inr ⟨rfl, (assignsColourPair_tEdge_one_iff a b c d).1 h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (assignsColourPair_tEdge_zero_iff a b c d).2 h
    · exact (assignsColourPair_tEdge_one_iff a b c d).2 h

/-- The coloured unit square with the opposite orientation assigns the colour pair `(a, b)` to
its lower edge: now the path `r ↦ (1 - r, 0)` preserves the orientation, it ends on the left
edge, of colour `a`, and starts on the right edge, of colour `b`. -/
theorem assignsColourPair_oppSquare_tEdge_zero {S : Type} (a b : S) :
    (oppSquare a b).AssignsColourPair (tEdge 0) a b := by
  have hm : (-1 : ℝ) = 1 ∧ (1 : ℝ) = 0 ∨ (-1 : ℝ) = -1 ∧ (1 : ℝ) = 1 := Or.inr ⟨rfl, rfl⟩
  have hc : (0 : unitInterval) = 0 ∨ (0 : unitInterval) = 1 := Or.inl rfl
  have h1 : sc (linePath (-1) 1 0 (0 : unitInterval) 1) = 0 :=
    sc_linePath_horizontal hm 0 ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have h0 : sc (linePath (-1) 1 0 (0 : unitInterval) 0) = 1 :=
    sc_linePath_horizontal hm 0 ⟨le_rfl, zero_le_one⟩ (by norm_num)
  exact ⟨⟨⟨pt 0 0, Or.inl rfl⟩, tEdge_eq_image_connectedComponent hc _ rfl⟩,
    linePath (-1) 1 0 (0 : unitInterval), fun x => -1 * (sc x : ℝ) + 1,
    contMDiffOn_linePath (horizontal_mem hm) (const_mem 0), image_linePath_horizontal hm 0,
    (contMDiff_affine_sc (-1) 1).contMDiffOn, fun t ht => linePath_horizontal_inverse hm 0 ht,
    fun t ht e hout hvel =>
      orientation_eq_neg_of_outward_velocity hm hc ht e hout hvel (by simp [chartSign]),
    Or.inl h1, Or.inr h0, colouring_of_sc_eq_zero a b _ h1, colouring_of_sc_eq_one a b _ h0⟩

end ColouredUnitSquare
