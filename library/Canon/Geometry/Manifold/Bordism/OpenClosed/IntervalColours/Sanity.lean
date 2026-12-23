/-
Tests for the colour pair of an interval of the black boundary.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed.IntervalColours
import Canon.Lemmas.Bordism.SquareIntervalColours

/-!
# Tests for `OpenClosedCobordism.AssignsColourPair`

An interval that is assigned a colour pair is a connected part of the black boundary, the two
colours are colours of points where it meets the coloured boundary, and the pair is unique: it
does not depend on the diffeomorphism from `[0, 1]` that is used to read it.

The examples are coloured unit squares `[0, 1]²`: the black boundary consists of the lower and
the upper edge, the left edge has the colour `a` and the right edge the colour `b`.  With the
standard orientation the boundary of the square runs counterclockwise, so the lower edge runs
from the left edge to the right edge and is assigned the pair `(b, a)`, and the upper edge runs
from the right edge to the left edge and is assigned the pair `(a, b)`.  Nothing else is
assigned a pair: not the left edge, which is coloured, not the diagonal, which joins two corners
through the interior, and not the whole black boundary, which has two components.  With the
opposite orientation of the square the lower edge is assigned the pair `(a, b)`, and no other.
-/

namespace OpenClosedCobordism

namespace IntervalColoursSanity

open ColouredUnitSquare SquareTwoBordism Set

universe u v

/-! ### General properties -/

section General

variable {S : Type v}

/-- Property. An interval that is assigned a colour pair lies in the black boundary. -/
theorem subset_face_of_assignsColourPair {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b : S} (h : C.AssignsColourPair I a b) : I ⊆ C.faces.face 0 :=
  h.subset_face

/-- Property. An interval that is assigned a colour pair is connected. -/
theorem isConnected_of_assignsColourPair {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b : S} (h : C.AssignsColourPair I a b) : IsConnected I := by
  obtain ⟨⟨x, rfl⟩, -⟩ := h
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- Property. The two colours of a pair are colours of points where the interval meets the
coloured boundary. -/
theorem exists_mem_of_assignsColourPair {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b : S} (h : C.AssignsColourPair I a b) :
    ∃ p q : C.faces.face 1, (p : C.carrier) ∈ I ∧ (q : C.carrier) ∈ I ∧
      C.colouring (.mk p) = a ∧ C.colouring (.mk q) = b := by
  obtain ⟨-, φ, ψ, -, hφI, -, -, -, h₁, h₀, ha, hb⟩ := h
  exact ⟨⟨φ 1, h₁⟩, ⟨φ 0, h₀⟩, hφI ▸ mem_image_of_mem φ ⟨zero_le_one, le_rfl⟩,
    hφI ▸ mem_image_of_mem φ ⟨le_rfl, zero_le_one⟩, ha, hb⟩

/-- Property. The colour pair of an interval is unique: two orientation preserving
diffeomorphisms from `[0, 1]` onto the interval have the same end points. -/
theorem assignsColourPair_unique {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b a' b' : S} (h : C.AssignsColourPair I a b) (h' : C.AssignsColourPair I a' b') :
    a = a' ∧ b = b' :=
  h.unique h'

end General

/-! ### The coloured unit square -/

section Square

variable {S : Type}

/-- Example. The unit square with the colour `a` on its left edge and the colour `b` on its
right edge assigns the pair `(b, a)` to its lower edge, which runs from left to right. -/
theorem assignsColourPair_square_lower (a b : S) :
    (square a b).AssignsColourPair (tEdge 0) b a :=
  assignsColourPair_tEdge_zero a b

/-- Example. The same square assigns the pair `(a, b)` to its upper edge, which runs from
right to left. -/
theorem assignsColourPair_square_upper (a b : S) :
    (square a b).AssignsColourPair (tEdge 1) a b :=
  assignsColourPair_tEdge_one a b

/-- Example and non-example. The pair `(b, a)` is the only one that the square assigns to its
lower edge. -/
theorem assignsColourPair_square_lower_iff (a b c d : S) :
    (square a b).AssignsColourPair (tEdge 0) c d ↔ c = b ∧ d = a :=
  assignsColourPair_tEdge_zero_iff a b c d

/-- Example and non-example. The square assigns a colour pair to its lower edge and to its
upper edge, the pairs above, and to no other set. -/
theorem assignsColourPair_square_iff (a b c d : S) (I : Set Sq) :
    (square a b).AssignsColourPair I c d ↔
      I = tEdge 0 ∧ c = b ∧ d = a ∨ I = tEdge 1 ∧ c = a ∧ d = b :=
  ColouredUnitSquare.assignsColourPair_square_iff a b c d I

/-- Non-example. The left edge of the square, a component of the coloured boundary, is
assigned no colour pair. -/
theorem not_assignsColourPair_square_left (a b c d : S) :
    ¬(square a b).AssignsColourPair (sEdge 0) c d := fun h => by
  have hmem : pt 0 half ∈ (square a b).faces.face 0 :=
    h.subset_face (show sc (pt 0 half) = 0 from rfl)
  have hne : (half : ℝ) ≠ 0 ∧ (half : ℝ) ≠ 1 := by norm_num [half]
  rcases hmem with h0 | h1
  · exact hne.1 (congrArg Subtype.val (h0 : tc (pt 0 half) = 0))
  · exact hne.2 (congrArg Subtype.val (h1 : tc (pt 0 half) = 1))

/-- Non-example. The diagonal of the square, which joins the corners `(0, 0)` and `(1, 1)`
through the interior, is assigned no colour pair. -/
theorem not_assignsColourPair_square_diagonal (a b c d : S) :
    ¬(square a b).AssignsColourPair {x : Sq | sc x = tc x} c d := fun h => by
  have hmem : pt half half ∈ (square a b).faces.face 0 :=
    h.subset_face (show sc (pt half half) = tc (pt half half) from rfl)
  have hne : (half : ℝ) ≠ 0 ∧ (half : ℝ) ≠ 1 := by norm_num [half]
  rcases hmem with h0 | h1
  · exact hne.1 (congrArg Subtype.val (h0 : tc (pt half half) = 0))
  · exact hne.2 (congrArg Subtype.val (h1 : tc (pt half half) = 1))

/-- Non-example. The whole black boundary of the square, which has two components, is assigned
no colour pair. -/
theorem not_assignsColourPair_square_black (a b c d : S) :
    ¬(square a b).AssignsColourPair (tEdge 0 ∪ tEdge 1) c d := fun h => by
  have h01 : (0 : unitInterval) ≠ 1 := fun e => by
    have := congrArg Subtype.val e
    norm_num at this
  rcases eq_tEdge_of_assignsColourPair h with e | e
  · have hmem : pt 0 1 ∈ tEdge 0 := e ▸ Or.inr rfl
    exact h01 (hmem : (1 : unitInterval) = 0).symm
  · have hmem : pt 0 0 ∈ tEdge 1 := e ▸ Or.inl rfl
    exact h01 (hmem : (0 : unitInterval) = 1)

/-- Example. The square with the colours `true` on the left and `false` on the right assigns
the pair `(false, true)` to its lower edge. -/
theorem assignsColourPair_boolSquare_lower :
    boolSquare.AssignsColourPair (tEdge 0) false true :=
  assignsColourPair_tEdge_zero true false

/-- Non-example. It does not assign the swapped pair `(true, false)` to its lower edge. -/
theorem not_assignsColourPair_boolSquare_lower_swapped :
    ¬boolSquare.AssignsColourPair (tEdge 0) true false := fun h =>
  Bool.noConfusion ((assignsColourPair_tEdge_zero_iff true false true false).1 h).1

/-- Example and non-example. With the opposite orientation of the square its boundary runs
clockwise, and the lower edge is assigned the pair `(a, b)`, and no other pair. -/
theorem assignsColourPair_oppSquare_lower_iff (a b c d : S) :
    (oppSquare a b).AssignsColourPair (tEdge 0) c d ↔ c = a ∧ d = b :=
  ⟨fun h => h.unique (assignsColourPair_oppSquare_tEdge_zero a b), fun h => by
    rw [h.1, h.2]
    exact assignsColourPair_oppSquare_tEdge_zero a b⟩

end Square

end IntervalColoursSanity

end OpenClosedCobordism
