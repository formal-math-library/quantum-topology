/-
Tests for the objects and cobordisms of the open-closed cobordism categories.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Geometry.Manifold.Bordism.OpenClosed.Widening.FurtherChecks
import Canon.Geometry.Manifold.Bordism.TwoBordism.Core.Sanity
import Canon.Lemmas.Bordism.AnnulusBoundaryChart
import Canon.Lemmas.Bordism.AnnulusFold
import Canon.Lemmas.Bordism.OpenClosedEquivalence
import Canon.Lemmas.Bordism.OpenClosedHexagonDisc
import Canon.Lemmas.Bordism.OpenClosedStrip
import Canon.Lemmas.Bordism.UnitSquareOrientation
import Canon.Lemmas.Bordism.WindowAnnulus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tests for open-closed cobordisms

Each notion of the module has its own section and its own namespace, named after the notion.

## Objects (`OpenClosedObject`)

* The object `((0, 1, 1), (∅, a, b), (∅, b, a))` over a set with two elements `a`, `b`, and the
  empty object.
* The two conditions on the colourings in both directions: a circle has no colour, an interval
  has a colour on each side; so the sequence is read off from either colouring.
* Over the empty set of colours every entry is a circle; an interval with two given colours is an
  object of length one.

## Two-dimensional `⟨2⟩`-manifolds (`JanichSurface`)

* The quadrant `ℝ²₊` with the ordered pair of its coordinate edges, which meet in the corner.
* The two faces cover the boundary; a surface without boundary carries the pair `(∅, ∅)` only.
* The boundary taken twice is not a pair of faces when the boundary is not empty.

## The standard one-manifold (`stdOneManifold`)

* One entry gives one component around `(a + 1, 0)`: a circle of radius `1 / 4` or a closed
  segment of half-length `1 / 4`; the set is the union of its components, which are pairwise
  disjoint, and it is empty for the empty sequence.
* The offset `a` translates the set by `(a, 0)`; a concatenated sequence gives the disjoint
  union `C_n⃗ ⊔ C_m⃗`.
* Points on and off the circle `I(1, 0)`, the segment `I(1, 1)` and the set of `(1, 0)`.

## Representatives and morphisms (`HomRep`, `Hom`)

* At both ends of every source and target interval the colours of the object are met.
* The turned square represents a morphism from one open string to itself with colours `r`, `l`.
* Between empty objects the black boundary is empty; the annuli with two windows of different
  colours give different morphisms.

## The permutation action and the shift (`OpenClosedObject.permute`, `permuteShift`)

* `σ` moves the entry in place `j`, with its colours, to the place `σ(j)`; the laws of a left
  action; the cyclic permutation of `((0, 1, 1), (∅, a, b), (∅, b, a))`.
* The shift translates the component in place `j` of the target copy onto the component in place
  `σ(j)` for the permuted object and fixes the source copy; it is a bijection of the black
  boundaries, the identity for `σ = 1`, and compatible with products of permutations.

## The black boundary (`OpenClosedObject.blackBoundary`)

* It is the standard one-manifold of the concatenated sequence, the disjoint union `C_n⃗ ⊔ C_m⃗`
  of the source copy and the target copy translated by `(|n⃗|, 0)`.
* Empty between empty objects; two segments between two intervals; from `(0, 1, 1)` to a circle
  the target circle lies around `(4, 0)`.

## Objects of `2Cob^ext` (`OpenClosedObject.ofSeq`)

* The object of `(0, 1, 1)`; over one colour every object is the object of its sequence, and
  different sequences give different objects; the permutation action permutes the sequence.

## Open-closed cobordisms (`OpenClosedCobordism`)

* The unit square with the black boundary `{t = 0} ∪ {t = 1}`, the coloured boundary
  `{s = 0} ∪ {s = 1}` and the colours `(a, b)`: its faces, the colours of its two edges, the two
  components of its coloured boundary, its orientation at a corner; the square with the opposite
  orientation.
* The quadrant `ℝ²₊` is not compact and is the surface of no open-closed cobordism.
* The colouring is constant on the components of the coloured boundary and is no datum over one
  colour; over no colour the coloured boundary is empty; the two faces are the whole boundary;
  a continuous function on the surface is bounded.

## Gluing along a circle (`OpenClosedCobordism.IsCircleGluing`)

* The circle is the standard circle of radius `1/4` about `(1, 0)`, run counterclockwise.
* The annulus `ℝ/ℤ × [0, 1]` with two windows is the gluing of two cylinders, each with one
  black circle and one window, along their black circles: the cylinders, the charts of the black
  circles by the standard circle and the two inclusions are spelled out.
* The same picture with the two cylinders exchanged is no gluing (the circle runs the wrong
  way), and neither is an annulus whose windows have other colours, nor the picture with an
  inclusion that is a homeomorphism with singular derivative.
* In every gluing the two pieces are identified exactly along the circle, the glued cobordism
  is the quotient of their disjoint union, its coloured boundary is the union of theirs, the
  seam leaves the black boundary, and the circle is glued along connected components of the
  black boundaries.
* The direction of the circle read with the outward vector first.

## The unit tangent field (`stdTangent`)

* On the circle in place `j` of any sequence and for any offset the field is the counterclockwise
  unit tangent about the centre `(a + j + 1, 0)` of that circle; it has length one and is
  orthogonal to the radius.
* On every segment of any sequence the field is `(1, 0)`.
* Values on the second circle of `(0, 0)` and in the sequence `(1, 0)`.
-/

namespace OpenClosedObject.Sanity

universe v

variable {S : Type v}

/-! ### Examples -/

/-- The object `((0, 1, 1), γ₊ = (∅, a, b), γ₋ = (∅, b, a))` over the set of colours
`{a, b} = {false, true}`: a circle followed by two intervals. -/
def circleIntervalInterval : OpenClosedObject Bool where
  length := 3
  seq := ![0, 1, 1]
  colourPlus := ![none, some false, some true]
  colourMinus := ![none, some true, some false]
  isSome_colourPlus := by decide
  isSome_colourMinus := by decide

/-- The object with the empty sequence. -/
def empty (S : Type v) : OpenClosedObject S where
  length := 0
  seq := Fin.elim0
  colourPlus := Fin.elim0
  colourMinus := Fin.elim0
  isSome_colourPlus j := j.elim0
  isSome_colourMinus j := j.elim0

/-- An interval with the colours `a` and `b` on its two sides, as an object of length one. -/
def interval (a b : S) : OpenClosedObject S where
  length := 1
  seq := fun _ => 1
  colourPlus := fun _ => some a
  colourMinus := fun _ => some b
  isSome_colourPlus _ := by simp
  isSome_colourMinus _ := by simp

/-- A circle, as an object of length one; it has no colours. -/
def circle (S : Type v) : OpenClosedObject S where
  length := 1
  seq := fun _ => 0
  colourPlus := fun _ => none
  colourMinus := fun _ => none
  isSome_colourPlus _ := by simp
  isSome_colourMinus _ := by simp

/-- The example has length three, and its data are the three given sequences. -/
theorem circleIntervalInterval_data :
    circleIntervalInterval.length = 3 ∧ circleIntervalInterval.seq = ![0, 1, 1] ∧
      circleIntervalInterval.colourPlus = ![none, some false, some true] ∧
      circleIntervalInterval.colourMinus = ![none, some true, some false] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two colourings of an object are independent: in the example they differ on both
intervals. -/
theorem circleIntervalInterval_colours_ne :
    circleIntervalInterval.colourPlus (1 : Fin 3) ≠
        circleIntervalInterval.colourMinus (1 : Fin 3) ∧
      circleIntervalInterval.colourPlus (2 : Fin 3) ≠
        circleIntervalInterval.colourMinus (2 : Fin 3) := by
  decide

/-- The empty sequence gives an object of length `0`. -/
theorem length_empty (S : Type v) : (empty S).length = 0 :=
  rfl

/-- The interval coloured `a`, `b` has the entry `1` and these two colours. -/
theorem interval_data (a b : S) (j : Fin (interval a b).length) :
    (interval a b).seq j = 1 ∧ (interval a b).colourPlus j = some a ∧
      (interval a b).colourMinus j = some b :=
  ⟨rfl, rfl, rfl⟩

/-! ### The conditions on the colourings -/

/-- Every entry of the sequence of an object is `0` or `1`. -/
theorem seq_eq_zero_or_one (x : OpenClosedObject S) (j : Fin x.length) :
    x.seq j = (0 : Fin 2) ∨ x.seq j = (1 : Fin 2) := by
  have h : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  exact h (x.seq j)

/-- Where the entry is `0`, neither colouring has a colour. -/
theorem colour_eq_none_of_seq_eq_zero (x : OpenClosedObject S) (j : Fin x.length)
    (h : x.seq j = 0) : x.colourPlus j = none ∧ x.colourMinus j = none := by
  have h01 : x.seq j ≠ 1 := by rw [h]; decide
  constructor
  · have h1 := x.isSome_colourPlus j
    cases hc : x.colourPlus j with
    | none => rfl
    | some a => rw [hc] at h1; exact absurd (h1.1 rfl) h01
  · have h1 := x.isSome_colourMinus j
    cases hc : x.colourMinus j with
    | none => rfl
    | some a => rw [hc] at h1; exact absurd (h1.1 rfl) h01

/-- Where the entry is `1`, both colourings take a value in `S`. -/
theorem exists_colour_of_seq_eq_one (x : OpenClosedObject S) (j : Fin x.length)
    (h : x.seq j = 1) : (∃ a, x.colourPlus j = some a) ∧ ∃ b, x.colourMinus j = some b :=
  ⟨Option.isSome_iff_exists.1 ((x.isSome_colourPlus j).2 h),
    Option.isSome_iff_exists.1 ((x.isSome_colourMinus j).2 h)⟩

/-- The sequence is read off from either colouring: the entry is `1` exactly where a colour is
given, and the two colourings have colours at the same places. -/
theorem seq_eq_one_iff (x : OpenClosedObject S) (j : Fin x.length) :
    (x.seq j = 1 ↔ x.colourPlus j ≠ none) ∧ (x.colourPlus j = none ↔ x.colourMinus j = none) := by
  have h1 := x.isSome_colourPlus j
  have h2 := x.isSome_colourMinus j
  rw [Option.isSome_iff_ne_none] at h1 h2
  refine ⟨h1.symm, ?_⟩
  rw [← not_iff_not]
  exact h1.trans h2.symm

/-- Over the empty set of colours an object has no intervals: all entries are `0`. -/
theorem seq_eq_zero_of_isEmpty [IsEmpty S] (x : OpenClosedObject S) (j : Fin x.length) :
    x.seq j = 0 := by
  rcases seq_eq_zero_or_one x j with h | h
  · exact h
  · obtain ⟨⟨a, -⟩, -⟩ := exists_colour_of_seq_eq_one x j h
    exact isEmptyElim a

/-- A sequence with an entry `1` whose colouring has no colour there is not an object: no object
has a circle entry with a colour or an interval entry without one. -/
theorem not_exists_interval_without_colour :
    ¬ ∃ (x : OpenClosedObject S) (j : Fin x.length), x.seq j = 1 ∧ x.colourMinus j = none := by
  rintro ⟨x, j, h1, h2⟩
  obtain ⟨-, b, hb⟩ := exists_colour_of_seq_eq_one x j h1
  rw [h2] at hb
  exact absurd hb (Option.some_ne_none b).symm

end OpenClosedObject.Sanity

namespace JanichSurface.Sanity

open Set ChartedSpace

/-- The quadrant `ℝ²₊` is Hausdorff. -/
theorem t2Space_quadrantTwo : T2Space (EuclideanQuadrant 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})

/-- The quadrant `ℝ²₊` is second countable. -/
theorem secondCountableTopology_quadrantTwo : SecondCountableTopology (EuclideanQuadrant 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})

/-- The quadrant `ℝ²₊ = {x | 0 ≤ x₀, 0 ≤ x₁}` with the ordered pair of its coordinate edges
`∂ᵢ = {xᵢ = 0}`. -/
noncomputable def quadrant : JanichSurface where
  carrier := EuclideanQuadrant 2
  t2Space := t2Space_quadrantTwo
  secondCountableTopology := secondCountableTopology_quadrantTwo
  faces := janichStructureQuadrantTwo

/-- The faces of the quadrant are the coordinate edges. -/
theorem quadrant_face (i : Fin 2) :
    quadrant.faces.face i = {x : EuclideanQuadrant 2 | x.1 i = 0} :=
  rfl

/-- The pair of faces is ordered and its two members can differ: on the quadrant `∂₀ ≠ ∂₁`. -/
theorem exists_face_zero_ne_face_one :
    ∃ M : JanichSurface.{0}, M.faces.face 0 ≠ M.faces.face 1 :=
  ⟨quadrant, quadrantTwoFace_zero_ne_one⟩

/-- The two faces of the quadrant meet in the corner point only. -/
theorem quadrant_face_zero_inter_face_one :
    quadrant.faces.face 0 ∩ quadrant.faces.face 1 = {(0 : EuclideanQuadrant 2)} := by
  ext x
  rw [quadrant_face, quadrant_face]
  constructor
  · rintro ⟨h0, h1⟩
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The two faces of a `⟨2⟩`-surface need not be disjoint: on the quadrant the corner point lies
in both. -/
theorem exists_face_zero_inter_face_one_nonempty :
    ∃ M : JanichSurface.{0}, (M.faces.face 0 ∩ M.faces.face 1).Nonempty :=
  ⟨quadrant, (0 : EuclideanQuadrant 2), quadrant_face_zero_inter_face_one ▸ mem_singleton _⟩

/-- The first condition: `∂₀M ∪ ∂₁M` is the whole boundary. -/
theorem face_zero_union_face_one (M : JanichSurface) :
    M.faces.face 0 ∪ M.faces.face 1 = (modelWithCornersEuclideanQuadrant 2).boundary M.carrier := by
  rw [← M.faces.iUnion_face]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · rintro ⟨i, h⟩
    rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
    exacts [Or.inl h, Or.inr h]

/-- A surface without boundary can only carry the pair `(∅, ∅)`. -/
theorem face_eq_empty_of_boundary_eq_empty (M : JanichSurface)
    (h : (modelWithCornersEuclideanQuadrant 2).boundary M.carrier = ∅) (i : Fin 2) :
    M.faces.face i = ∅ := by
  rw [← M.faces.iUnion_face] at h
  exact subset_empty_iff.1 (h ▸ subset_iUnion M.faces.face i)

/-- The boundary taken twice is not a pair of faces: if the boundary is not empty then
`∂₀M ≠ ∂₁M`, since `∂₀M ∩ ∂₁M` contains no connected face. -/
theorem face_zero_ne_face_one_of_boundary_nonempty (M : JanichSurface)
    (h : ((modelWithCornersEuclideanQuadrant 2).boundary M.carrier).Nonempty) :
    M.faces.face 0 ≠ M.faces.face 1 := by
  intro h01
  have h0 : (M.faces.face 0).Nonempty := by
    rw [← face_zero_union_face_one, ← h01, union_self] at h
    exact h
  obtain ⟨𝓕, h𝓕, -, hF⟩ := M.faces.isFace 0
  rw [hF] at h0
  obtain ⟨x, F, hFm, -⟩ := h0
  refine M.faces.not_subset_inter 0 1 (by decide) F (h𝓕 hFm) ?_
  rw [← h01, inter_self, hF]
  exact subset_sUnion_of_mem hFm

end JanichSurface.Sanity

namespace stdOneManifold.Sanity

open Set

/-! ### The components -/

/-- A sequence with one entry gives one component, with centre `(a + 1, 0)`: the circle of radius
`1 / 4` for the entry `0`, the closed segment of half-length `1 / 4` on the first axis for the
entry `1`. -/
theorem mem_single_iff (a : ℕ) (n : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stdOneManifold a ![n] ↔
      (n = 0 ∧ (p 0 - ((a : ℝ) + 1)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2) ∨
        (n ≠ 0 ∧ p 1 = 0 ∧ (a : ℝ) + 1 - 1 / 4 ≤ p 0 ∧ p 0 ≤ (a : ℝ) + 1 + 1 / 4) := by
  simp only [stdOneManifold, mem_iUnion, Fin.exists_fin_one, Fin.val_zero, Nat.cast_zero, add_zero,
    Matrix.cons_val_fin_one]
  by_cases h : n = 0
  · simp [h]
  · simp [h]

/-- The set is the union of its components: the one in place `j` is the component of the entry
`n j` with centre `(a + j + 1, 0)`. -/
theorem mem_iff_exists_mem_single (a : ℕ) {k : ℕ} (n : Fin k → Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stdOneManifold a n ↔ ∃ j : Fin k, p ∈ stdOneManifold (a + j) ![n j] := by
  simp only [stdOneManifold, mem_iUnion, Fin.exists_fin_one, Fin.val_zero, Nat.cast_zero, add_zero,
    Matrix.cons_val_fin_one, Nat.cast_add]

/-- The empty sequence gives the empty set. -/
theorem eq_empty_of_length_zero (a : ℕ) (n : Fin 0 → Fin 2) : stdOneManifold a n = ∅ := by
  ext p
  rw [mem_iff_exists_mem_single]
  simp only [IsEmpty.exists_iff, mem_empty_iff_false]

/-- A point of the component with centre `(a + 1, 0)` has first coordinate within `1 / 4` of
`a + 1`. -/
theorem abs_sub_le_of_mem_single {a : ℕ} {n : Fin 2} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdOneManifold a ![n]) : |p 0 - ((a : ℝ) + 1)| ≤ 1 / 4 := by
  rcases (mem_single_iff a n p).1 hp with ⟨-, h⟩ | ⟨-, -, h1, h2⟩
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The components are pairwise disjoint: a point lies on the components of one place only. -/
theorem eq_of_mem_single {a b : ℕ} {m n : Fin 2} {p : EuclideanSpace ℝ (Fin 2)}
    (ha : p ∈ stdOneManifold a ![m]) (hb : p ∈ stdOneManifold b ![n]) : a = b := by
  have h1 := abs_le.1 (abs_sub_le_of_mem_single ha)
  have h2 := abs_le.1 (abs_sub_le_of_mem_single hb)
  have h5 : a < b + 1 := by exact_mod_cast (by linarith [h1.1, h2.2] : (a : ℝ) < b + 1)
  have h6 : b < a + 1 := by exact_mod_cast (by linarith [h1.2, h2.1] : (b : ℝ) < a + 1)
  omega

/-- Translating the component with centre `(a + 1, 0)` along the first axis gives the component
of the same kind with centre `(b + 1, 0)`. -/
theorem add_mem_single_iff {a b : ℕ} {c : ℝ} (hc : (a : ℝ) + c = b) (n : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p + !₂[c, 0] ∈ stdOneManifold b ![n] ↔ p ∈ stdOneManifold a ![n] := by
  rw [mem_single_iff, mem_single_iff]
  have h0 : (p + !₂[c, 0]) 0 = p 0 + c := by simp
  have h1 : (p + !₂[c, 0]) 1 = p 1 := by simp
  rw [h0, h1, ← hc]
  have e : p 0 + c - ((a : ℝ) + c + 1) = p 0 - (a + 1) := by ring
  rw [e]
  constructor
  · rintro (h | ⟨hn, h, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hn, h, by linarith, by linarith⟩
  · rintro (h | ⟨hn, h, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hn, h, by linarith, by linarith⟩

/-! ### Translation and disjoint union -/

/-- The set with offset `a` is the translate by `(a, 0)` of the set `C_n⃗` with offset `0`. -/
theorem eq_image_add (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    stdOneManifold a n =
      (fun p : EuclideanSpace ℝ (Fin 2) => p + !₂[(a : ℝ), 0]) '' stdOneManifold 0 n := by
  ext q
  rw [mem_iff_exists_mem_single]
  constructor
  · rintro ⟨j, hj⟩
    have hc : ((a + j : ℕ) : ℝ) + -(a : ℝ) = (0 + j : ℕ) := by push_cast; ring
    refine ⟨q + !₂[-(a : ℝ), 0],
      (mem_iff_exists_mem_single _ _ _).2 ⟨j, (add_mem_single_iff hc _ q).2 hj⟩, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj⟩ := (mem_iff_exists_mem_single _ _ _).1 hp
    have hc : ((0 + j : ℕ) : ℝ) + (a : ℝ) = (a + j : ℕ) := by push_cast; ring
    exact ⟨j, (add_mem_single_iff hc _ p).2 hj⟩

/-- The set of a concatenated sequence is the union of the set of the first sequence and the
translate of the set of the second by the length of the first: `C_n⃗ ⊔ C_m⃗`. -/
theorem append_eq_union (a : ℕ) {k l : ℕ} (n : Fin k → Fin 2) (m : Fin l → Fin 2) :
    stdOneManifold a (Fin.append n m) = stdOneManifold a n ∪ stdOneManifold (a + k) m := by
  ext p
  rw [mem_union, mem_iff_exists_mem_single, mem_iff_exists_mem_single a n,
    mem_iff_exists_mem_single (a + k) m]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hj⟩
    | right i => exact Or.inr ⟨i, by simpa [add_assoc] using hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd l i, by simpa using hi⟩
    · exact ⟨Fin.natAdd k i, by simpa [add_assoc] using hi⟩

/-- The two parts of a disjoint union `C_n⃗ ⊔ C_m⃗` are disjoint. -/
theorem disjoint_add_length (a : ℕ) {k l : ℕ} (n : Fin k → Fin 2) (m : Fin l → Fin 2) :
    Disjoint (stdOneManifold a n) (stdOneManifold (a + k) m) := by
  rw [Set.disjoint_left]
  intro p hn hm
  obtain ⟨i, hi⟩ := (mem_iff_exists_mem_single _ _ p).1 hn
  obtain ⟨j, hj⟩ := (mem_iff_exists_mem_single _ _ p).1 hm
  have := eq_of_mem_single hi hj
  omega

/-! ### Examples -/

/-- The sequence `(0)` gives the circle `I(1, 0)` of radius `1 / 4` around `(1, 0)`: it passes
through `(1 ± 1/4, 0)` and `(1, ± 1/4)`, and not through its centre. -/
theorem mem_circle :
    !₂[(5 / 4 : ℝ), 0] ∈ stdOneManifold 0 ![0] ∧ !₂[(3 / 4 : ℝ), 0] ∈ stdOneManifold 0 ![0] ∧
      !₂[(1 : ℝ), 1 / 4] ∈ stdOneManifold 0 ![0] ∧ !₂[(1 : ℝ), -1 / 4] ∈ stdOneManifold 0 ![0] ∧
      !₂[(1 : ℝ), 0] ∉ stdOneManifold 0 ![0] := by
  simp only [mem_single_iff]
  norm_num

/-- The sequence `(1)` gives the segment `I(1, 1) = [3/4, 5/4] × {0}`, with its two end points
and its midpoint; the points `(1, 1/4)` and `(3/2, 0)` are not on it. -/
theorem mem_segment :
    !₂[(3 / 4 : ℝ), 0] ∈ stdOneManifold 0 ![1] ∧ !₂[(1 : ℝ), 0] ∈ stdOneManifold 0 ![1] ∧
      !₂[(5 / 4 : ℝ), 0] ∈ stdOneManifold 0 ![1] ∧ !₂[(1 : ℝ), 1 / 4] ∉ stdOneManifold 0 ![1] ∧
      !₂[(3 / 2 : ℝ), 0] ∉ stdOneManifold 0 ![1] := by
  simp only [mem_single_iff]
  norm_num

/-- The places are counted from one: for the sequence `(1, 0)` the circle is `I(2, 0)`, around
`(2, 0)`, and the point `(1, 1/4)` above the segment `I(1, 1)` is not in the set. -/
theorem mem_segment_circle :
    !₂[(2 : ℝ), 1 / 4] ∈ stdOneManifold 0 ![1, 0] ∧ !₂[(1 : ℝ), 0] ∈ stdOneManifold 0 ![1, 0] ∧
      !₂[(1 : ℝ), 1 / 4] ∉ stdOneManifold 0 ![1, 0] ∧
      !₂[(2 : ℝ), 0] ∉ stdOneManifold 0 ![1, 0] := by
  rw [mem_iff_exists_mem_single, mem_iff_exists_mem_single, mem_iff_exists_mem_single,
    mem_iff_exists_mem_single]
  simp only [Fin.exists_fin_two, mem_single_iff]
  norm_num

end stdOneManifold.Sanity

namespace OpenClosedObject.permute.Sanity

open Set stdOneManifold.Sanity
open OpenClosedObject.Sanity (circleIntervalInterval)

universe v

variable {S : Type v}

/-! ### The action of the symmetric group -/

/-- The permuted object has the same length. -/
theorem length_permute (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) :
    (x.permute σ).length = x.length :=
  rfl

/-- The entry in place `j`, with its two colours, is moved to the place `σ(j)`. -/
theorem permute_apply (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length))
    (j : Fin x.length) :
    (x.permute σ).seq (σ j) = x.seq j ∧ (x.permute σ).colourPlus (σ j) = x.colourPlus j ∧
      (x.permute σ).colourMinus (σ j) = x.colourMinus j := by
  simp [permute]

/-- The identity permutation fixes every object. -/
theorem permute_one (x : OpenClosedObject S) : x.permute 1 = x :=
  rfl

/-- The law of a left action: acting with `σ` and then with `τ` is acting with `τ σ`. -/
theorem permute_permute (x : OpenClosedObject S) (σ τ : Equiv.Perm (Fin x.length)) :
    (x.permute σ).permute τ = x.permute (τ * σ) :=
  rfl

/-- Acting with `σ⁻¹` undoes acting with `σ`. -/
theorem permute_inv_permute (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) :
    (x.permute σ).permute (σ⁻¹ : Equiv.Perm (Fin x.length)) = x := by
  rw [permute_permute, inv_mul_cancel, permute_one]

/-- The action does not change the number of circles. -/
theorem card_circles_permute (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) :
    Fintype.card {j : Fin (x.permute σ).length // (x.permute σ).seq j = 0} =
      Fintype.card {j : Fin x.length // x.seq j = 0} :=
  Fintype.card_congr (σ.symm.subtypeEquiv fun _ => Iff.rfl)

/-- The cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` sends `((0, 1, 1), (∅, a, b), (∅, b, a))` to
`((1, 0, 1), (b, ∅, a), (a, ∅, b))`: the circle moves from the first place to the second. -/
theorem permute_circleIntervalInterval :
    (circleIntervalInterval.permute (finRotate 3)).seq = ![1, 0, 1] ∧
      (circleIntervalInterval.permute (finRotate 3)).colourPlus =
        ![some true, none, some false] ∧
      (circleIntervalInterval.permute (finRotate 3)).colourMinus =
        ![some false, none, some true] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- The action is not trivial: exchanging the circle with the first interval changes the
object. -/
theorem permute_swap_ne :
    circleIntervalInterval.permute (Equiv.swap (0 : Fin 3) (1 : Fin 3)) ≠
      circleIntervalInterval := by
  intro h
  have h1 := congrArg (fun y : OpenClosedObject Bool => ∀ h : 0 < y.length, y.seq ⟨0, h⟩ = 0) h
  have h2 : (circleIntervalInterval.permute (Equiv.swap (0 : Fin 3) (1 : Fin 3))).seq
      ⟨0, show 0 < 3 by decide⟩ = 0 := h1.mpr (fun _ => rfl) _
  exact absurd h2 (by decide)

/-! ### The shift of the target copy

In the black boundary `C_n⃗ ⊔ C_n⃗` of a cobordism from an object of length `k` to itself, the
component in place `j` of the target copy is `stdOneManifold (k + j) ![n j]`, with centre
`(k + j + 1, 0)`. -/

/-- On the component in place `j` of the target copy the shift is the translation that moves the
centre `(k + j + 1, 0)` to `(k + σ(j) + 1, 0)`. -/
theorem permuteShift_of_mem (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length))
    (j : Fin x.length) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdOneManifold (x.length + j) ![x.seq j]) :
    x.permuteShift σ p = p + !₂[((σ j : ℕ) : ℝ) - (j : ℕ), 0] := by
  have h : ∃ i : Fin x.length, p ∈ stdOneManifold (x.length + i) ![x.seq i] := ⟨j, hp⟩
  have hj : h.choose = j := Fin.ext (by have := eq_of_mem_single h.choose_spec hp; omega)
  rw [permuteShift, dif_pos h, hj]

/-- Off the components of the target copy the shift moves nothing. -/
theorem permuteShift_of_forall_not_mem (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length))
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ j : Fin x.length, p ∉ stdOneManifold (x.length + j) ![x.seq j]) :
    x.permuteShift σ p = p := by
  rw [permuteShift, dif_neg (fun ⟨j, hj⟩ => hp j hj)]

/-- A point of the source copy lies on no component of a target copy. -/
theorem not_mem_single_of_mem {k : ℕ} {n : Fin k → Fin 2} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdOneManifold 0 n) (j : ℕ) (m : Fin 2) : p ∉ stdOneManifold (k + j) ![m] := by
  obtain ⟨i, hi⟩ := (mem_iff_exists_mem_single 0 n p).1 hp
  intro h
  have := eq_of_mem_single hi h
  omega

/-- The shift does not move the source copy `C_n⃗`. -/
theorem permuteShift_of_mem_source (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdOneManifold 0 x.seq) : x.permuteShift σ p = p :=
  permuteShift_of_forall_not_mem x σ fun j => not_mem_single_of_mem hp j _

/-- The shift carries the component in place `j` of the target copy onto the component in place
`σ(j)` of the target copy for the permuted object, which is of the same kind. -/
theorem image_permuteShift_single (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length))
    (j : Fin x.length) :
    x.permuteShift σ '' stdOneManifold (x.length + j) ![x.seq j] =
      stdOneManifold (x.length + σ j) ![(x.permute σ).seq (σ j)] := by
  rw [(permute_apply x σ j).1]
  have hc : ((x.length + j : ℕ) : ℝ) + (((σ j : ℕ) : ℝ) - (j : ℕ)) = (x.length + σ j : ℕ) := by
    push_cast; ring
  have hc' : ((x.length + σ j : ℕ) : ℝ) + (((j : ℕ) : ℝ) - (σ j : ℕ)) = (x.length + j : ℕ) := by
    push_cast; ring
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [permuteShift_of_mem x σ j hp]
    exact (add_mem_single_iff hc _ p).2 hp
  · intro hq
    have hp := (add_mem_single_iff hc' _ q).2 hq
    refine ⟨_, hp, ?_⟩
    rw [permuteShift_of_mem x σ j hp]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero]
      ring
    · simp

/-- The shift is a bijection from the black boundary of a cobordism from an object to itself
onto the black boundary of a cobordism from the object to the permuted object. -/
theorem bijOn_permuteShift (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) :
    BijOn (x.permuteShift σ) (x.blackBoundary x) (x.blackBoundary (x.permute σ)) := by
  have key : ∀ p ∈ stdOneManifold x.length x.seq, ∃ j : Fin x.length,
      x.permuteShift σ p = p + !₂[((σ j : ℕ) : ℝ) - (j : ℕ), 0] ∧
        x.permuteShift σ p ∈ stdOneManifold (x.length + σ j) ![(x.permute σ).seq (σ j)] := by
    intro p hp
    obtain ⟨j, hj⟩ := (mem_iff_exists_mem_single _ _ p).1 hp
    refine ⟨j, permuteShift_of_mem x σ j hj, ?_⟩
    rw [← image_permuteShift_single]
    exact mem_image_of_mem _ hj
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | hp)
    · rw [permuteShift_of_mem_source x σ hp]
      exact Or.inl hp
    · obtain ⟨j, -, h⟩ := key p hp
      exact Or.inr ((mem_iff_exists_mem_single _ _ _).2 ⟨σ j, h⟩)
  · rintro p (hp | hp) p' (hp' | hp') h
    · rwa [permuteShift_of_mem_source x σ hp, permuteShift_of_mem_source x σ hp'] at h
    · obtain ⟨j, -, hj⟩ := key p' hp'
      rw [← h, permuteShift_of_mem_source x σ hp] at hj
      exact absurd hj (not_mem_single_of_mem hp _ _)
    · obtain ⟨j, -, hj⟩ := key p hp
      rw [h, permuteShift_of_mem_source x σ hp'] at hj
      exact absurd hj (not_mem_single_of_mem hp' _ _)
    · obtain ⟨j, e, hj⟩ := key p hp
      obtain ⟨j', e', hj'⟩ := key p' hp'
      rw [h] at hj
      have hjj : j = j' := σ.injective (Fin.ext (by have := eq_of_mem_single hj hj'; omega))
      subst hjj
      rw [e, e'] at h
      exact add_right_cancel h
  · rintro q (hq | hq)
    · exact ⟨q, Or.inl hq, permuteShift_of_mem_source x σ hq⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin x.length,
          q ∈ stdOneManifold (x.length + i) ![(x.permute σ).seq i] :=
        (mem_iff_exists_mem_single _ _ q).1 hq
      have hi' : q ∈ stdOneManifold (x.length + σ (σ.symm i))
          ![(x.permute σ).seq (σ (σ.symm i))] := by
        rw [σ.apply_symm_apply]; exact hi
      rw [← image_permuteShift_single] at hi'
      obtain ⟨p, hp, rfl⟩ := hi'
      exact ⟨p, Or.inr ((mem_iff_exists_mem_single _ _ _).2 ⟨_, hp⟩), rfl⟩

/-- For the identity permutation the shift is the identity. -/
theorem permuteShift_one (x : OpenClosedObject S) (p : EuclideanSpace ℝ (Fin 2)) :
    x.permuteShift 1 p = p := by
  by_cases h : ∃ j : Fin x.length, p ∈ stdOneManifold (x.length + j) ![x.seq j]
  · obtain ⟨j, hj⟩ := h
    rw [permuteShift_of_mem x 1 j hj]
    ext i
    fin_cases i <;> simp
  · exact permuteShift_of_forall_not_mem x 1 fun j hj => h ⟨j, hj⟩

/-- On the black boundary, shifting by `σ` and then, for the permuted object, by `τ` is shifting
by `τ σ`. -/
theorem permuteShift_permuteShift (x : OpenClosedObject S) (σ τ : Equiv.Perm (Fin x.length))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ x.blackBoundary x) :
    (x.permute σ).permuteShift τ (x.permuteShift σ p) = x.permuteShift (τ * σ) p := by
  rcases hp with hp | hp
  · rw [permuteShift_of_mem_source x σ hp, permuteShift_of_mem_source x (τ * σ) hp]
    exact permuteShift_of_forall_not_mem (x.permute σ) τ fun j => not_mem_single_of_mem hp j _
  · obtain ⟨j, hj⟩ := (mem_iff_exists_mem_single _ _ p).1 hp
    have h1 : x.permuteShift σ p ∈
        stdOneManifold (x.length + σ j) ![(x.permute σ).seq (σ j)] := by
      rw [← image_permuteShift_single]
      exact mem_image_of_mem _ hj
    have h2 : (x.permute σ).permuteShift τ (x.permuteShift σ p) = x.permuteShift σ p +
        !₂[(((τ (σ j) : Fin x.length) : ℕ) : ℝ) - ((σ j : Fin x.length) : ℕ), 0] :=
      permuteShift_of_mem (x.permute σ) τ (σ j) h1
    rw [h2, permuteShift_of_mem x σ j hj, permuteShift_of_mem x (τ * σ) j hj]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero,
        Equiv.Perm.coe_mul, Function.comp_apply]
      ring
    · simp

/-- For `((0, 1, 1), (∅, a, b), (∅, b, a))` and the cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1`: the
target circle around `(4, 0)` is moved one unit to the right, the last target interval around
`(6, 0)` two units to the left, and neither the source circle around `(1, 0)` nor the origin is
moved. -/
theorem permuteShift_circleIntervalInterval :
    circleIntervalInterval.permuteShift (finRotate 3) !₂[4, 1 / 4] = !₂[5, 1 / 4] ∧
      circleIntervalInterval.permuteShift (finRotate 3) !₂[6, 0] = !₂[4, 0] ∧
      circleIntervalInterval.permuteShift (finRotate 3) !₂[1, 1 / 4] = !₂[1, 1 / 4] ∧
      circleIntervalInterval.permuteShift (finRotate 3) 0 = 0 := by
  have h0 : ((finRotate 3 (0 : Fin 3) : Fin 3) : ℕ) = 1 := by decide
  have h2 : ((finRotate 3 (2 : Fin 3) : Fin 3) : ℕ) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : !₂[(4 : ℝ), 1 / 4] ∈ stdOneManifold (3 + ((0 : Fin 3) : ℕ)) ![(0 : Fin 2)] := by
      rw [mem_single_iff]
      norm_num
    rw [permuteShift_of_mem circleIntervalInterval (finRotate 3) (0 : Fin 3) hp]
    show !₂[(4 : ℝ), 1 / 4] + !₂[(((finRotate 3 (0 : Fin 3) : Fin 3) : ℕ) : ℝ) -
      ((0 : Fin 3) : ℕ), 0] = !₂[5, 1 / 4]
    rw [h0]
    ext i
    fin_cases i
    · simp
      norm_num
    · simp
  · have hp : !₂[(6 : ℝ), 0] ∈ stdOneManifold (3 + ((2 : Fin 3) : ℕ)) ![(1 : Fin 2)] := by
      rw [mem_single_iff]
      norm_num
    rw [permuteShift_of_mem circleIntervalInterval (finRotate 3) (2 : Fin 3) hp]
    show !₂[(6 : ℝ), 0] + !₂[(((finRotate 3 (2 : Fin 3) : Fin 3) : ℕ) : ℝ) -
      ((2 : Fin 3) : ℕ), 0] = !₂[4, 0]
    rw [h2]
    ext i
    fin_cases i
    · simp
      norm_num
    · simp
  · refine permuteShift_of_mem_source _ _
      ((mem_iff_exists_mem_single _ _ _).2 ⟨(0 : Fin 3), ?_⟩)
    rw [mem_single_iff]
    left
    simp [circleIntervalInterval]
  · refine permuteShift_of_forall_not_mem _ _ fun j hj => ?_
    have := abs_le.1 (abs_sub_le_of_mem_single hj)
    simp only [PiLp.zero_apply, zero_sub, Nat.cast_add] at this
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ circleIntervalInterval.length := Nat.cast_nonneg _
    linarith [this.1]

end OpenClosedObject.permute.Sanity

namespace OpenClosedObject.blackBoundary.Sanity

open Set stdOneManifold.Sanity
open OpenClosedObject.Sanity (circleIntervalInterval interval circle empty)

universe v

variable {S : Type v}

/-- The black boundary of a cobordism from `(n⃗, γ₊, γ₋)` to `(m⃗, γ₊', γ₋')` is the standard
one-manifold of the concatenated sequence, the disjoint union `C_n⃗ ⊔ C_m⃗`. -/
theorem eq_stdOneManifold_append (x y : OpenClosedObject S) :
    x.blackBoundary y = stdOneManifold 0 (Fin.append x.seq y.seq) := by
  rw [append_eq_union, zero_add]
  rfl

/-- The target copy is the translate of `C_m⃗` by `(|n⃗|, 0)`. -/
theorem eq_union_image_add (x y : OpenClosedObject S) :
    x.blackBoundary y = stdOneManifold 0 x.seq ∪
      (fun p : EuclideanSpace ℝ (Fin 2) => p + !₂[(x.length : ℝ), 0]) ''
        stdOneManifold 0 y.seq := by
  rw [← eq_image_add]
  rfl

/-- The black boundary without the source copy is the target copy: the two copies are
disjoint. -/
theorem diff_source (x y : OpenClosedObject S) :
    x.blackBoundary y \ stdOneManifold 0 x.seq = stdOneManifold x.length y.seq := by
  have h := disjoint_add_length 0 x.seq y.seq
  rw [zero_add] at h
  exact h.sup_sdiff_cancel_left

/-- Between empty objects the black boundary is empty. -/
theorem blackBoundary_empty : (empty S).blackBoundary (empty S) = ∅ := by
  show stdOneManifold 0 (Fin.elim0 : Fin 0 → Fin 2) ∪ stdOneManifold 0 Fin.elim0 = ∅
  rw [eq_empty_of_length_zero, union_empty]

/-- Between two intervals the black boundary consists of the segments `[3/4, 5/4] × {0}` and
`[7/4, 9/4] × {0}`: the two black edges of a square. -/
theorem blackBoundary_interval (a b c d : S) :
    (interval a b).blackBoundary (interval c d) =
      {p | p 1 = 0 ∧ (3 / 4 ≤ p 0 ∧ p 0 ≤ 5 / 4 ∨ 7 / 4 ≤ p 0 ∧ p 0 ≤ 9 / 4)} := by
  ext p
  show p ∈ stdOneManifold 0 (fun _ : Fin 1 => (1 : Fin 2)) ∪
    stdOneManifold 1 (fun _ : Fin 1 => (1 : Fin 2)) ↔ _
  rw [mem_union, mem_iff_exists_mem_single, mem_iff_exists_mem_single]
  simp only [Fin.exists_fin_one, mem_single_iff, mem_ofPred_eq]
  norm_num
  constructor
  · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
    · exact ⟨h, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨h, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact Or.inl ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩

/-- From `((0, 1, 1), (∅, a, b), (∅, b, a))` to a circle: the source copy has its circle around
`(1, 0)` and a segment around `(2, 0)`, and the target circle lies around `(4, 0)`, after the
three places of the source. -/
theorem mem_blackBoundary_circleIntervalInterval_circle :
    !₂[(1 : ℝ), 1 / 4] ∈ circleIntervalInterval.blackBoundary (circle Bool) ∧
      !₂[(2 : ℝ), 0] ∈ circleIntervalInterval.blackBoundary (circle Bool) ∧
      !₂[(4 : ℝ), 1 / 4] ∈ circleIntervalInterval.blackBoundary (circle Bool) ∧
      !₂[(2 : ℝ), 1 / 4] ∉ circleIntervalInterval.blackBoundary (circle Bool) ∧
      !₂[(4 : ℝ), 0] ∉ circleIntervalInterval.blackBoundary (circle Bool) := by
  have h : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ circleIntervalInterval.blackBoundary (circle Bool) ↔
      p ∈ stdOneManifold 0 ![(0 : Fin 2)] ∨ p ∈ stdOneManifold 1 ![(1 : Fin 2)] ∨
        p ∈ stdOneManifold 2 ![(1 : Fin 2)] ∨ p ∈ stdOneManifold 3 ![(0 : Fin 2)] := by
    intro p
    rw [blackBoundary, mem_union, mem_iff_exists_mem_single, mem_iff_exists_mem_single]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · fin_cases j
        · exact Or.inl hj
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr (Or.inl hj))
      · fin_cases j
        exact Or.inr (Or.inr (Or.inr hj))
    · rintro (h | h | h | h)
      · exact Or.inl ⟨(0 : Fin 3), h⟩
      · exact Or.inl ⟨(1 : Fin 3), h⟩
      · exact Or.inl ⟨(2 : Fin 3), h⟩
      · exact Or.inr ⟨(0 : Fin 1), h⟩
  simp only [h, mem_single_iff]
  norm_num

end OpenClosedObject.blackBoundary.Sanity

namespace OpenClosedObject.ofSeq.Sanity

/-- The object of `2Cob^ext` with the sequence `(0, 1, 1)`: it has this sequence, and both
colourings give the one colour exactly at the two intervals. -/
theorem ofSeq_circleIntervalInterval :
    (ofSeq ![0, 1, 1]).length = 3 ∧ (ofSeq ![0, 1, 1]).seq = ![0, 1, 1] ∧
      (ofSeq ![0, 1, 1]).colourPlus = ![none, some (), some ()] ∧
      (ofSeq ![0, 1, 1]).colourMinus = ![none, some (), some ()] := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- Over a set with one element the colourings are forced by the sequence: every object is the
object of its sequence. -/
theorem eq_ofSeq_seq (x : OpenClosedObject Unit) : x = ofSeq x.seq := by
  obtain ⟨k, n, cp, cm, hp, hm⟩ := x
  have h : ∀ c : Fin k → Option Unit, (∀ j, (c j).isSome ↔ n j = 1) →
      c = fun j => if n j = 1 then some () else none := by
    intro c hc
    funext j
    by_cases h1 : n j = 1
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((hc j).2 h1)
      rw [if_pos h1, hu]
    · rw [if_neg h1]
      exact Option.not_isSome_iff_eq_none.1 fun hs => h1 ((hc j).1 hs)
  obtain rfl := h cp hp
  obtain rfl := h cm hm
  rfl

/-- Different sequences of the same length give different objects. -/
theorem ofSeq_injective (k : ℕ) :
    Function.Injective (ofSeq : (Fin k → Fin 2) → OpenClosedObject Unit) := by
  intro n m h
  have h1 := congrArg (fun y : OpenClosedObject Unit =>
    ∀ (hk : y.length = k) (j : Fin k), y.seq (Fin.cast hk.symm j) = n j) h
  exact funext fun j => (h1.mp (fun _ _ => rfl) rfl j).symm

/-- The circle and the interval are different objects of `2Cob^ext`. -/
theorem ofSeq_zero_ne_ofSeq_one : ofSeq ![0] ≠ ofSeq ![1] :=
  fun h => absurd (congrFun (ofSeq_injective 1 h) 0) (by decide)

/-- The permutation action on the objects of `2Cob^ext` permutes the sequence. -/
theorem permute_ofSeq {k : ℕ} (n : Fin k → Fin 2) (σ : Equiv.Perm (Fin k)) :
    (ofSeq n).permute σ = ofSeq (n ∘ σ.symm) :=
  rfl

end OpenClosedObject.ofSeq.Sanity

namespace OpenClosedCobordism.Sanity

open Set Manifold SquareTwoBordism ColouredUnitSquare

universe v

variable {S : Type v}

/-! ### The coloured unit square -/

/-- The unit square `[0, 1]²` as an `S`-coloured open-closed cobordism: the black boundary is
`∂₀ = {t = 0} ∪ {t = 1}`, the coloured boundary is `∂₁ = {s = 0} ∪ {s = 1}`, the orientation is
the standard one, and the colouring gives the edge `{s = 0}` the colour `a` and the edge
`{s = 1}` the colour `b`. -/
noncomputable def square (a b : S) : OpenClosedCobordism.{0} S where
  carrier := Sq
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology (unitInterval × unitInterval))
  faces := janichStructure
  compactSpace := inferInstanceAs (CompactSpace (unitInterval × unitInterval))
  orientation := ColouredUnitSquare.orientation
  colouring c := if continuous_side.connectedComponentsLift c then a else b

/-- The point `(0, t)` of the edge `{s = 0}` of the coloured boundary of the square. -/
def leftPt (t : unitInterval) : janichStructure.face 1 := ⟨pt 0 t, Or.inl rfl⟩

/-- The point `(1, t)` of the edge `{s = 1}` of the coloured boundary of the square. -/
def rightPt (t : unitInterval) : janichStructure.face 1 := ⟨pt 1 t, Or.inr rfl⟩

/-- The black boundary of the square consists of the edges `{t = 0}` and `{t = 1}`, the coloured
boundary of the edges `{s = 0}` and `{s = 1}`. -/
theorem square_faces (a b : S) :
    (square a b).faces.face 0 = tEdge 0 ∪ tEdge 1 ∧
      (square a b).faces.face 1 = sEdge 0 ∪ sEdge 1 :=
  ⟨rfl, rfl⟩

/-- The colouring of the square gives the edge `{s = 0}` the colour `a`. -/
theorem square_colouring_left (a b : S) (t : unitInterval) :
    (square a b).colouring (.mk (leftPt t)) = a := by
  show (if continuous_side.connectedComponentsLift (.mk (leftPt t)) then a else b) = a
  rw [show (ConnectedComponents.mk (leftPt t)) = ((leftPt t : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  simp [side, leftPt, sc, pt]

/-- The colouring of the square gives the edge `{s = 1}` the colour `b`. -/
theorem square_colouring_right (a b : S) (t : unitInterval) :
    (square a b).colouring (.mk (rightPt t)) = b := by
  show (if continuous_side.connectedComponentsLift (.mk (rightPt t)) then a else b) = b
  rw [show (ConnectedComponents.mk (rightPt t)) = ((rightPt t : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  norm_num [side, rightPt, sc, pt]

/-- The two edges of the coloured boundary of the square are coloured independently: with two
different colours the colouring is not constant. -/
theorem square_colouring_ne {a b : S} (h : a ≠ b) (t t' : unitInterval) :
    (square a b).colouring (.mk (leftPt t)) ≠
      (square a b).colouring (.mk (rightPt t')) := by
  rw [square_colouring_left, square_colouring_right]
  exact h

/-- At the corner `(0, 0)` the orientation of the square is that of the basis `(∂/∂s, ∂/∂t)`. -/
theorem square_orientation_corner (a b : S) :
    (square a b).orientation.toFun (pt 0 0) = stdBasis.orientation :=
  orientation_toFun_zero_zero

/-- The coloured boundary of the square has exactly the two components of `(0, 0)` and of
`(1, 0)`, so that the colourings of the square are the pairs of colours. -/
theorem square_component (a b : S) (c : ConnectedComponents ((square a b).faces.face 1)) :
    c = .mk (leftPt 0) ∨ c = .mk (rightPt 0) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have hl : Continuous leftPt :=
    (continuous_const.prodMk continuous_id : Continuous fun t : unitInterval =>
      ((0, t) : unitInterval × unitInterval)).subtype_mk _
  have hr : Continuous rightPt :=
    (continuous_const.prodMk continuous_id : Continuous fun t : unitInterval =>
      ((1, t) : unitInterval × unitInterval)).subtype_mk _
  rcases p.2 with h | h
  · refine Or.inl (ConnectedComponents.coe_eq_coe'.2 ?_)
    exact (isPreconnected_range hl).subset_connectedComponent (mem_range_self 0)
      ⟨tc p.1, Subtype.ext (eq_pt_iff.2 ⟨h, rfl⟩).symm⟩
  · refine Or.inr (ConnectedComponents.coe_eq_coe'.2 ?_)
    exact (isPreconnected_range hr).subset_connectedComponent (mem_range_self 0)
      ⟨tc p.1, Subtype.ext (eq_pt_iff.2 ⟨h, rfl⟩).symm⟩

/-- The square with the opposite orientation, the same faces and the same colours. -/
noncomputable def squareOpp (a b : S) : OpenClosedCobordism.{0} S :=
  { square a b with orientation := ColouredUnitSquare.orientation.neg }

/-- The orientation is a datum: the square and the square with the opposite orientation have
different orientations at the corner `(0, 0)`. -/
theorem squareOpp_orientation_corner (a b : S) :
    (squareOpp a b).orientation.toFun (pt 0 0) = -stdBasis.orientation ∧
      (squareOpp a b).orientation.toFun (pt 0 0) ≠ (square a b).orientation.toFun (pt 0 0) := by
  have h : (squareOpp a b).orientation.toFun (pt 0 0) = -stdBasis.orientation :=
    congrArg Neg.neg orientation_toFun_zero_zero
  refine ⟨h, ?_⟩
  rw [h, square_orientation_corner]
  exact (Module.Ray.ne_neg_self _).symm

/-! ### A surface that is no open-closed cobordism -/

/-- The quadrant `ℝ²₊` is not compact. -/
theorem not_compactSpace_quadrant : ¬ CompactSpace (EuclideanQuadrant 2) := by
  intro h
  have hf : Continuous fun x : EuclideanQuadrant 2 => x.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_univ.image hf).bddAbove
  have hy : ∀ i, 0 ≤ (!₂[max M 0 + 1, 0] : EuclideanSpace ℝ (Fin 2)) i := by
    intro i
    fin_cases i
    · show 0 ≤ max M 0 + 1
      positivity
    · exact le_refl _
  have := hM ⟨⟨_, hy⟩, mem_univ _, rfl⟩
  have h2 : max M 0 + 1 ≤ M := this
  linarith [le_max_left M 0]

/-- The quadrant `ℝ²₊` with its two coordinate edges is a two-dimensional `⟨2⟩`-manifold, but it
is not the surface of an open-closed cobordism, because it is not compact. -/
theorem not_exists_toJanichSurface_eq_quadrant :
    ¬ ∃ C : OpenClosedCobordism.{0} S, C.toJanichSurface = JanichSurface.Sanity.quadrant := by
  rintro ⟨C, h⟩
  have hc : @CompactSpace C.toJanichSurface.carrier C.toJanichSurface.topologicalSpace :=
    C.compactSpace
  rw [h] at hc
  exact not_compactSpace_quadrant hc

/-- A two-dimensional `⟨2⟩`-manifold need not be compact: the quadrant is one. Compactness is
asked of an open-closed cobordism only. -/
theorem exists_janichSurface_not_compactSpace :
    ∃ M : JanichSurface.{0}, ¬ CompactSpace M.carrier :=
  ⟨JanichSurface.Sanity.quadrant, not_compactSpace_quadrant⟩

/-! ### Properties of every open-closed cobordism -/

/-- The colouring is a function on the connected components of the coloured boundary: two points
of one component have the same colour. -/
theorem colouring_eq_of_mem_connectedComponent (C : OpenClosedCobordism S)
    (p q : C.faces.face 1) (h : q ∈ connectedComponent p) :
    C.colouring (.mk q) = C.colouring (.mk p) :=
  congrArg C.colouring (ConnectedComponents.coe_eq_coe'.2 h)

/-- Over a set of colours with one element the colouring is no datum: an open-closed cobordism
without colours. -/
theorem colouring_unique [Subsingleton S] (C : OpenClosedCobordism S)
    (γ : ConnectedComponents (C.faces.face 1) → S) : γ = C.colouring :=
  funext fun _ => Subsingleton.elim _ _

/-- Every component of the coloured boundary has a colour: over an empty set of colours the
coloured boundary of an open-closed cobordism is empty. -/
theorem face_one_eq_empty_of_isEmpty [IsEmpty S] (C : OpenClosedCobordism S) :
    C.faces.face 1 = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  exact fun hp => isEmptyElim (C.colouring (.mk ⟨p, hp⟩))

/-- The black and the coloured boundary together are the whole boundary of the surface. -/
theorem face_zero_union_face_one (C : OpenClosedCobordism S) :
    C.faces.face 0 ∪ C.faces.face 1 = (modelWithCornersEuclideanQuadrant 2).boundary C.carrier :=
  JanichSurface.Sanity.face_zero_union_face_one C.toJanichSurface

/-- The surface is compact: a continuous real function on it is bounded by its supremum norm. -/
theorem abs_apply_le_norm (C : OpenClosedCobordism S) (f : C(C.carrier, ℝ)) (x : C.carrier) :
    |f x| ≤ ‖f‖ :=
  f.norm_coe_le_norm x

/-- The surface is compact: every continuous real function on it is bounded. -/
theorem exists_forall_abs_le (C : OpenClosedCobordism S) (f : C.carrier → ℝ)
    (hf : Continuous f) : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp hf)).bddAbove
  exact ⟨M, fun x => hM ⟨x, rfl⟩⟩

end OpenClosedCobordism.Sanity

namespace OpenClosedCobordism.IsCircleGluing.Sanity

open Set Topology Manifold Module WindowAnnulus ColouredUnitSquare
open scoped ContDiff Real

universe u v

/-! ### The fixed orientation of the circle -/

/-- Convention. The circle of the definition is the standard circle of radius `1/4` about
`(1, 0)` and its fixed orientation is the counterclockwise one: the unit tangent at a point is
the position seen from the centre, turned counterclockwise by a right angle and scaled to
length `1`. At the rightmost point `(5/4, 0)` it points up. -/
theorem stdTangent_counterclockwise :
    (∀ q ∈ stdOneManifold 0 ![0], stdTangent 0 ![0] q = !₂[-(4 * q 1), 4 * (q 0 - 1)]) ∧
      (!₂[5 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 ![0] ∧
      stdTangent 0 ![0] !₂[5 / 4, 0] = !₂[0, 1] := by
  have h1 : ∀ q ∈ stdOneManifold 0 ![0], stdTangent 0 ![0] q = !₂[-(4 * q 1), 4 * (q 0 - 1)] :=
    fun q hq => stdTangent_circle hq
  have h2 : (!₂[5 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 ![0] := by
    rw [stdOneManifold_eq_stdCircle, mem_stdCircle]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1 _ h2]
  ext i
  fin_cases i <;> norm_num

/-! ### Two cylinders glued to an annulus -/

/-- The cobordisms of the example spelled out: both cylinders are `ℝ/ℤ × [0, 1]`. The lower one
has the black circle `u = 1` and the circle `u = 0` of the colour `a`; the upper one has the
black circle `u = 0` and the circle `u = 1` of the colour `b`. -/
theorem cylinders_spelled_out {S : Type} (a b : S) :
    (lowerCylinder a).carrier = (UnitAddCircle × unitInterval) ∧
    (lowerCylinder a).faces.face 0 = (univ ×ˢ {1} : Set (UnitAddCircle × unitInterval)) ∧
    (lowerCylinder a).faces.face 1 = (univ ×ˢ {0} : Set (UnitAddCircle × unitInterval)) ∧
    (∀ c, (lowerCylinder a).colouring c = a) ∧
    (upperCylinder b).carrier = (UnitAddCircle × unitInterval) ∧
    (upperCylinder b).faces.face 0 = (univ ×ˢ {0} : Set (UnitAddCircle × unitInterval)) ∧
    (upperCylinder b).faces.face 1 = (univ ×ˢ {1} : Set (UnitAddCircle × unitInterval)) ∧
    (∀ c, (upperCylinder b).colouring c = b) := by
  refine ⟨rfl, ?_, ?_, fun _ => rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · rw [lowerCylinder_face_zero]
    ext p
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · rw [lowerCylinder_face_one]
    ext p
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · rw [upperCylinder_face_zero]
    ext p
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · rw [upperCylinder_face_one]
    ext p
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

/-- The maps of the example spelled out. The chart of the circle `u = e` sends the point of the
standard circle at the angle of `t` turns to `(t, e)`; the two cylinders are included in the
annulus by `(z, u) ↦ (z, u / 2)` and `(z, u) ↦ (z, (1 + u) / 2)`. -/
theorem maps_spelled_out :
    (∀ (t : ℝ) (e : unitInterval)
      (h : (!₂[1 + Real.cos (2 * π * t) / 4, Real.sin (2 * π * t) / 4] :
        EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 ![0]),
      circleChart e ⟨_, h⟩ = ((t : UnitAddCircle), e)) ∧
    (∀ (z : UnitAddCircle) (u : unitInterval),
      (lowerHalf (z, u)).1 = z ∧ ((lowerHalf (z, u)).2 : ℝ) = u / 2) ∧
    (∀ (z : UnitAddCircle) (u : unitInterval),
      (upperHalf (z, u)).1 = z ∧ ((upperHalf (z, u)).2 : ℝ) = (1 + u) / 2) := by
  refine ⟨fun t e h => ?_, fun z u => ⟨rfl, rfl⟩, fun z u => ⟨rfl, rfl⟩⟩
  have h2 : circleMap e (!₂[1 + Real.cos (2 * π * t) / 4, Real.sin (2 * π * t) / 4] :
      EuclideanSpace ℝ (Fin 2)) = pt (t : UnitAddCircle) e := by
    rw [← circleInverse_coe t e, circleMap_circleInverse]
    rfl
  exact h2

/-- Example. The annulus with two windows, of the colours `a` and `b`, is the gluing along a
circle of the upper cylinder `M` and the lower cylinder `N`: the standard circle parametrises
the black circle `u = 0` of `M` and the black circle `u = 1` of `N` counterclockwise, and the
cylinders are included as the upper and the lower half of the annulus. On the bottom of `M`
the outward vector points down, so the boundary orientation (outward vector first) runs
counterclockwise and the chart preserves the orientation from the circle; on the top of `N` it
points up and the chart preserves the orientation from the reversed circle. -/
theorem isCircleGluing_cylinders {S : Type} (a b : S) :
    (upperCylinder b).IsCircleGluing (lowerCylinder a) (annulus a b) (circleChart 0)
      (circleChart 1) upperHalf lowerHalf := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := halves_clauses
  exact ⟨isBoundaryChart_circleChart (endFaces 0 1) (fun _ => b) (upperCylinder_face_zero b) _
      (ε := 1) (fun q => (one_smul ℝ _).symm) (by simp [chartSign]),
    isBoundaryChart_circleChart (endFaces 1 0) (fun _ => a) (lowerCylinder_face_zero a) _
      (ε := -1) (fun q => by simp) (by simp [chartSign]),
    h4, h5, h6, h1, h2, h3, h8, h7, (union_comm _ _).trans h9,
    (inter_comm _ _).trans (h10.trans (congrArg range h11)), h11.symm,
    (face_zero_glued a b a b).trans (union_comm _ _),
    (face_one_glued a b a b).trans (union_comm _ _),
    fun x y h => colouring_upperHalf b a b x y h,
    fun x y h => colouring_lowerHalf a a b x y h⟩

/-- Non-example. The same picture with the names of the two cylinders exchanged is no gluing
along a circle: the cylinder in the place of `M` would be glued along its top circle,
parametrised counterclockwise, and there the boundary orientation runs clockwise. -/
theorem not_isCircleGluing_exchanged {S : Type} (a b : S) :
    ¬ (lowerCylinder a).IsCircleGluing (upperCylinder b) (annulus a b) (circleChart 1)
      (circleChart 0) lowerHalf upperHalf := by
  rintro ⟨h, -⟩
  exact not_isBoundaryChart_circleChart (endFaces 1 0) (fun _ => a) (Or.inr rfl) _ (ε := 1)
    (fun q => (one_smul ℝ _).symm) (by simp [chartSign]) _ h

/-- Non-example. The glued cobordism keeps the colours of the two pieces: the cylinders with
the windows of the colours `a` and `b` are not glued to an annulus whose windows have other
colours. -/
theorem not_isCircleGluing_of_colour {S : Type} {a b c d : S} (h : a ≠ c ∨ b ≠ d) :
    ¬ (upperCylinder b).IsCircleGluing (lowerCylinder a) (annulus c d) (circleChart 0)
      (circleChart 1) upperHalf lowerHalf := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, hN⟩
  rcases h with h | h
  · have hy : pt 0 0 ∈ (lowerCylinder a).faces.face 1 := by
      rw [lowerCylinder_face_one]
      rfl
    have hxy : (innerPt 0 : WindowAnnulus.janichStructure.face 1).1 = lowerHalf (pt 0 0) := by
      refine ext_coord rfl ?_
      show ((0 : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) / 2
      simp
    have h1 := hN (innerPt 0) ⟨pt 0 0, hy⟩ hxy
    rw [colouring_lowerHalf a c d (innerPt 0) ⟨pt 0 0, hy⟩ hxy] at h1
    exact h h1.symm
  · have hy : pt 0 1 ∈ (upperCylinder b).faces.face 1 := by
      rw [upperCylinder_face_one]
      rfl
    have hxy : (outerPt 0 : WindowAnnulus.janichStructure.face 1).1 = upperHalf (pt 0 1) := by
      refine ext_coord rfl ?_
      show ((1 : unitInterval) : ℝ) = (1 + ((1 : unitInterval) : ℝ)) / 2
      norm_num
    have h1 := hM (outerPt 0) ⟨pt 0 1, hy⟩ hxy
    rw [colouring_upperHalf b c d (outerPt 0) ⟨pt 0 1, hy⟩ hxy] at h1
    exact h h1.symm

/-- Non-example. The smooth structure of the glued cobordism belongs to the gluing: with the
upper cylinder included by `(z, u) ↦ (z, (1 + 2 u - u ^ 2) / 2)`, a homeomorphism onto the upper
half of the annulus whose derivative is singular on the circle `u = 1`, the same picture is no
gluing. -/
theorem not_isCircleGluing_foldedHalf {S : Type} (a b : S) :
    ¬ (upperCylinder b).IsCircleGluing (lowerCylinder a) (annulus a b) (circleChart 0)
      (circleChart 1) foldedHalf lowerHalf := by
  rintro ⟨-, -, -, -, h, -⟩
  exact not_injective_mfderiv_foldedHalf (x := pt 0 1) rfl (h _)

/-! ### Properties of every gluing along a circle -/

section General

variable {S : Type v} {M N T : OpenClosedCobordism.{u} S}
  {f : stdOneManifold 0 ![0] → M.carrier} {g : stdOneManifold 0 ![0] → N.carrier}
  {j : M.carrier → T.carrier} {j' : N.carrier → T.carrier}

/-- Property. In the glued cobordism `f x` is identified with `g x` for every point `x` of the
circle. -/
theorem seam_eq (h : M.IsCircleGluing N T f g j j') (p : stdOneManifold 0 ![0]) :
    j (f p) = j' (g p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hseam, -⟩ := h
  exact congrFun hseam p

/-- Property. These are the only identifications: a point of `M` and a point of `N` have the
same image in the glued cobordism exactly when they are `f x` and `g x` for one point `x` of
the circle. -/
theorem eq_iff_exists_seam (h : M.IsCircleGluing N T f g j j') (x : M.carrier)
    (y : N.carrier) : j x = j' y ↔ ∃ p, x = f p ∧ y = g p := by
  constructor
  · intro hxy
    obtain ⟨-, -, -, hj, -, -, hj', -, -, -, -, hinter, hseam, -⟩ := h
    have hmem : j x ∈ range j ∩ range j' := ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
    rw [hinter] at hmem
    obtain ⟨p, hp⟩ := hmem
    refine ⟨p, (hj.injective hp).symm, hj'.injective ?_⟩
    rw [← hxy, ← hp]
    exact congrFun hseam p
  · rintro ⟨p, rfl, rfl⟩
    exact seam_eq h p

/-- Property. The glued cobordism is, as a topological space, the quotient of the disjoint
union of `M` and `N` by these identifications: the map from the disjoint union is a quotient
map. -/
theorem isQuotientMap_sumElim (h : M.IsCircleGluing N T f g j j') :
    IsQuotientMap (Sum.elim j j') := by
  obtain ⟨-, -, hjc, -, -, hj'c, -, -, -, -, hunion, -⟩ := h
  have hc : Continuous (Sum.elim j j') := hjc.continuous.sumElim hj'c.continuous
  refine hc.isClosedMap.isQuotientMap hc fun z => ?_
  have hz : z ∈ range j ∪ range j' := by
    rw [hunion]
    exact mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr y, rfl⟩

/-- Property. The coloured boundary of the glued cobordism is the union of the coloured
boundaries of `M` and of `N`. -/
theorem face_one_eq (h : M.IsCircleGluing N T f g j j') :
    T.faces.face 1 = j '' M.faces.face 1 ∪ j' '' N.faces.face 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := h
  exact h1

/-- Property. The glued circle is no longer part of the black boundary. -/
theorem seam_notMem_face_zero (h : M.IsCircleGluing N T f g j j')
    (p : stdOneManifold 0 ![0]) : j (f p) ∉ T.faces.face 0 := by
  have hs := seam_eq h
  obtain ⟨-, -, -, hj, -, -, hj', -, -, -, -, -, -, h0, -⟩ := h
  rw [h0]
  rintro (⟨x, ⟨-, hxf⟩, hx⟩ | ⟨y, ⟨-, hyg⟩, hy⟩)
  · exact hxf ⟨p, (hj.injective hx).symm⟩
  · exact hyg ⟨p, (hj'.injective (hy.trans (hs p))).symm⟩

/-- A chart of the black boundary is continuous. -/
theorem continuous_of_isBoundaryChart {C : OpenClosedCobordism.{u} S}
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {Φ : B → C.carrier}
    {A : Set C.carrier} (h : C.IsBoundaryChart B τ Φ A) : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro p
  have h1 := (h.2.2.2.2 p).1.continuousWithinAt
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ p.2] at h1
  have h2 : B.domRestrict (Function.extend Subtype.val Φ fun _ => Φ p) = Φ :=
    funext fun q => Subtype.val_injective.extend_apply Φ (fun _ => Φ p) q
  rwa [h2] at h1

/-- The image of a chart of the black boundary by a connected set is a connected component of
the black boundary: the component of each of its points. -/
theorem image_connectedComponent_of_isBoundaryChart {C : OpenClosedCobordism.{u} S}
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {Φ : B → C.carrier}
    (h : C.IsBoundaryChart B τ Φ (range Φ)) (hB : IsPreconnected B) (p : B) :
    Subtype.val '' connectedComponent (⟨Φ p, h.1 ⟨p, rfl⟩⟩ : C.faces.face 0) = range Φ := by
  have : PreconnectedSpace B := Subtype.preconnectedSpace hB
  have hc : Continuous fun q : B => (⟨Φ q, h.1 ⟨q, rfl⟩⟩ : C.faces.face 0) :=
    (continuous_of_isBoundaryChart h).subtype_mk _
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h.2.1.connectedComponent_subset (show (⟨Φ p, _⟩ : C.faces.face 0) ∈
      ((↑) : C.faces.face 0 → C.carrier) ⁻¹' range Φ from ⟨p, rfl⟩) hx
  · rintro _ ⟨q, rfl⟩
    exact ⟨⟨Φ q, h.1 ⟨q, rfl⟩⟩,
      (isPreconnected_range hc).subset_connectedComponent ⟨p, rfl⟩ ⟨q, rfl⟩, rfl⟩

/-- Property. The circle is glued along a connected component of the black boundary of `M`:
the image of `f` lies in the face `∂₀ M` and is the connected component of each of its points
there. -/
theorem image_connectedComponent_eq_range (h : M.IsCircleGluing N T f g j j')
    (p : stdOneManifold 0 ![0]) :
    ∃ hp : f p ∈ M.faces.face 0,
      Subtype.val '' connectedComponent (⟨f p, hp⟩ : M.faces.face 0) = range f :=
  ⟨h.1.1 ⟨p, rfl⟩, image_connectedComponent_of_isBoundaryChart h.1 isPreconnected_stdCircle p⟩

/-- Property. The circle is glued along a connected component of the black boundary of `N`. -/
theorem image_connectedComponent_eq_range' (h : M.IsCircleGluing N T f g j j')
    (p : stdOneManifold 0 ![0]) :
    ∃ hp : g p ∈ N.faces.face 0,
      Subtype.val '' connectedComponent (⟨g p, hp⟩ : N.faces.face 0) = range g :=
  ⟨h.2.1.1 ⟨p, rfl⟩, image_connectedComponent_of_isBoundaryChart h.2.1 isPreconnected_stdCircle p⟩

/-- Convention. `f` preserves the orientation from the counterclockwise circle and `g` from the
reversed circle, the black boundaries being oriented with the outward vector first. -/
theorem isBoundaryChart_of_isCircleGluing (M N T : OpenClosedCobordism.{u} S)
    (f : stdOneManifold 0 ![0] → M.carrier) (g : stdOneManifold 0 ![0] → N.carrier)
    (j : M.carrier → T.carrier) (j' : N.carrier → T.carrier) (h : M.IsCircleGluing N T f g j j') :
    M.IsBoundaryChart (stdOneManifold 0 ![0]) (stdTangent 0 ![0]) f (range f) ∧
      N.IsBoundaryChart (stdOneManifold 0 ![0]) (-stdTangent 0 ![0]) g (range g) :=
  ⟨h.1, h.2.1⟩

end General

end OpenClosedCobordism.IsCircleGluing.Sanity

namespace stdTangent.Sanity

open Set

/-! ### The unit tangent field of the standard one-manifolds -/

/-- Value. On the circle in place `j` of any sequence, moved `a` units to the right, the field
is the position seen from the centre `(a + j + 1, 0)` of that circle, turned counterclockwise by
a right angle and scaled to length one: every circle is run counterclockwise about its own
centre. -/
theorem of_mem_circle (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k) (hj : n j = 0)
    (q : EuclideanSpace ℝ (Fin 2))
    (hq : (q 0 - ((a : ℝ) + (j : ℕ) + 1)) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2) :
    stdTangent a n q = !₂[-(4 * q 1), 4 * (q 0 - ((a : ℝ) + (j : ℕ) + 1))] := by
  have h1 : |q 0 - ((a : ℝ) + (j : ℕ) + 1)| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q 1)]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hr : round (q 0) = ((a + (j : ℕ) + 1 : ℕ) : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold stdTangent
  rw [if_pos ⟨j, hj, hq⟩, hr]
  push_cast
  rfl

/-- Value. On every segment of any sequence, moved `a` units to the right, the field is
`(1, 0)`: the segments run in the direction of the first axis. -/
theorem of_mem_segment (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k) (hj : n j = 1)
    (q : EuclideanSpace ℝ (Fin 2)) (hq1 : q 1 = 0)
    (hq0 : q 0 ∈ Icc ((a : ℝ) + (j : ℕ) + 1 - 1 / 4) ((a : ℝ) + (j : ℕ) + 1 + 1 / 4)) :
    stdTangent a n q = !₂[1, 0] := by
  unfold stdTangent
  rw [if_neg]
  rintro ⟨i, hi, hc⟩
  have hij : (i : ℕ) ≠ (j : ℕ) := by
    intro h
    rw [Fin.ext h, hj] at hi
    exact absurd hi (by decide)
  rw [hq1] at hc
  have hsq : (q 0 - ((a : ℝ) + (i : ℕ) + 1)) ^ 2 = (1 / 4) ^ 2 := by linarith
  have h4 : |q 0 - ((a : ℝ) + (i : ℕ) + 1)| = 1 / 4 := by
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rwa [abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] at h
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [hq0.1])] at h4
    linarith [hq0.1]
  · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith [hq0.2])] at h4
    linarith [hq0.2]

/-- Property. On every circle of any sequence the field has length one and is tangent to the
circle: it is orthogonal to the position seen from the centre of that circle. -/
theorem norm_eq_one_and_tangent (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k) (hj : n j = 0)
    (q : EuclideanSpace ℝ (Fin 2))
    (hq : (q 0 - ((a : ℝ) + (j : ℕ) + 1)) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2) :
    ‖stdTangent a n q‖ = 1 ∧
      stdTangent a n q 0 * (q 0 - ((a : ℝ) + (j : ℕ) + 1)) + stdTangent a n q 1 * q 1 = 0 := by
  rw [of_mem_circle a n j hj q hq]
  constructor
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith
  · simp
    ring

/-- Value. The second circle of the sequence `(0, 0)` has the centre `(2, 0)`: at its top point
`(2, 1/4)` the field points to the left and at its rightmost point `(9/4, 0)` it points up. -/
theorem second_circle :
    stdTangent 0 ![0, 0] !₂[2, 1 / 4] = !₂[-1, 0] ∧
      stdTangent 0 ![0, 0] !₂[9 / 4, 0] = !₂[0, 1] := by
  constructor
  · rw [of_mem_circle 0 ![0, 0] 1 rfl _ (by norm_num)]
    ext i
    fin_cases i <;> norm_num
  · rw [of_mem_circle 0 ![0, 0] 1 rfl _ (by norm_num)]
    ext i
    fin_cases i <;> norm_num

/-- Value. In the sequence `(1, 0)`, a segment followed by a circle: at the midpoint `(1, 0)` of
the segment and at its two ends the field is `(1, 0)`, and at the top point `(2, 1/4)` of the
circle it points to the left. -/
theorem segment_circle :
    stdTangent 0 ![1, 0] !₂[1, 0] = !₂[1, 0] ∧ stdTangent 0 ![1, 0] !₂[3 / 4, 0] = !₂[1, 0] ∧
      stdTangent 0 ![1, 0] !₂[5 / 4, 0] = !₂[1, 0] ∧
      stdTangent 0 ![1, 0] !₂[2, 1 / 4] = !₂[-1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact of_mem_segment 0 ![1, 0] 0 rfl _ (by simp) (by constructor <;> norm_num)
  · exact of_mem_segment 0 ![1, 0] 0 rfl _ (by simp) (by constructor <;> norm_num)
  · exact of_mem_segment 0 ![1, 0] 0 rfl _ (by simp) (by constructor <;> norm_num)
  · rw [of_mem_circle 0 ![1, 0] 1 rfl _ (by norm_num)]
    ext i
    fin_cases i <;> norm_num

end stdTangent.Sanity

namespace OpenClosedObject.HomRep.Sanity

open Set OpenClosedStrip

universe u v

/-- At the right end of every source interval lies the colour `γ₊`, at the left end `γ₋`. -/
theorem source_ends {S : Type v} {x y : OpenClosedObject.{v} S} (P : HomRep.{u, v} x y)
    (j : Fin x.length) (hj : x.seq j = 1) :
    (∃ (hr : !₂[((j : ℕ) : ℝ) + 5 / 4, 0] ∈ x.blackBoundary y)
      (h : P.chart ⟨_, hr⟩ ∈ P.cob.faces.face 1),
      x.colourPlus j = some (P.cob.colouring (.mk ⟨_, h⟩))) ∧
    ∃ (hl : !₂[((j : ℕ) : ℝ) + 3 / 4, 0] ∈ x.blackBoundary y)
      (h : P.chart ⟨_, hl⟩ ∈ P.cob.faces.face 1),
      x.colourMinus j = some (P.cob.colouring (.mk ⟨_, h⟩)) := by
  obtain ⟨a, b, ha, hb, φ, ⟨h₁, h₀, hb', ha'⟩, hφ⟩ := P.equips_source j hj
  have hm : ∀ u : ℝ, ((j : ℕ) : ℝ) + 3 / 4 ≤ u → u ≤ ((j : ℕ) : ℝ) + 5 / 4 →
      !₂[u, 0] ∈ x.blackBoundary y := fun u hu hu' => by
    refine Or.inl (mem_iUnion.2 ⟨j, ?_⟩)
    rw [if_neg (by simp [hj])]
    exact ⟨by simp, by simp; linarith, by simp; linarith⟩
  constructor
  · have hr := hm (((j : ℕ) : ℝ) + 5 / 4) (by linarith) le_rfl
    have e : φ 0 = P.chart ⟨_, hr⟩ := by
      have h := hφ 0 (by convert hr using 4; simp)
      exact h.trans (congrArg P.chart (Subtype.ext (by simp)))
    refine ⟨hr, e ▸ h₀, ha.trans ?_⟩
    rw [← ha']
    exact congrArg (fun z => some (P.cob.colouring (ConnectedComponents.mk z))) (Subtype.ext e)
  · have hl := hm (((j : ℕ) : ℝ) + 3 / 4) le_rfl (by linarith)
    have e : φ 1 = P.chart ⟨_, hl⟩ := by
      have he : (!₂[((j : ℕ) : ℝ) + 5 / 4 - ((1 : unitInterval) : ℝ) / 2, 0] :
          EuclideanSpace ℝ (Fin 2)) = !₂[((j : ℕ) : ℝ) + 3 / 4, 0] := by
        ext i
        fin_cases i <;> simp
        ring
      exact (hφ 1 (he ▸ hl)).trans (congrArg P.chart (Subtype.ext he))
    refine ⟨hl, e ▸ h₁, hb.trans ?_⟩
    rw [← hb']
    exact congrArg (fun z => some (P.cob.colouring (ConnectedComponents.mk z))) (Subtype.ext e)

/-- At the right end of every target interval lies the colour `γ₊`, at the left end `γ₋`. -/
theorem target_ends {S : Type v} {x y : OpenClosedObject.{v} S} (P : HomRep.{u, v} x y)
    (j : Fin y.length) (hj : y.seq j = 1) :
    (∃ (hr : !₂[(x.length : ℝ) + (j : ℕ) + 5 / 4, 0] ∈ x.blackBoundary y)
      (h : P.chart ⟨_, hr⟩ ∈ P.cob.faces.face 1),
      y.colourPlus j = some (P.cob.colouring (.mk ⟨_, h⟩))) ∧
    ∃ (hl : !₂[(x.length : ℝ) + (j : ℕ) + 3 / 4, 0] ∈ x.blackBoundary y)
      (h : P.chart ⟨_, hl⟩ ∈ P.cob.faces.face 1),
      y.colourMinus j = some (P.cob.colouring (.mk ⟨_, h⟩)) := by
  obtain ⟨a, b, ha, hb, φ, ⟨h₁, h₀, ha', hb'⟩, hφ⟩ := P.equips_target j hj
  have hm : ∀ u : ℝ, (x.length : ℝ) + (j : ℕ) + 3 / 4 ≤ u →
      u ≤ (x.length : ℝ) + (j : ℕ) + 5 / 4 → !₂[u, 0] ∈ x.blackBoundary y := fun u hu hu' => by
    refine Or.inr (mem_iUnion.2 ⟨j, ?_⟩)
    rw [if_neg (by simp [hj])]
    exact ⟨by simp, by simp; linarith, by simp; linarith⟩
  constructor
  · have hr := hm ((x.length : ℝ) + (j : ℕ) + 5 / 4) (by linarith) le_rfl
    have e : φ 1 = P.chart ⟨_, hr⟩ := by
      have he : (!₂[(x.length : ℝ) + (j : ℕ) + 3 / 4 + ((1 : unitInterval) : ℝ) / 2, 0] :
          EuclideanSpace ℝ (Fin 2)) = !₂[(x.length : ℝ) + (j : ℕ) + 5 / 4, 0] := by
        ext i
        fin_cases i <;> simp
        ring
      exact (hφ 1 (he ▸ hr)).trans (congrArg P.chart (Subtype.ext he))
    refine ⟨hr, e ▸ h₁, ha.trans ?_⟩
    rw [← ha']
    exact congrArg (fun z => some (P.cob.colouring (ConnectedComponents.mk z))) (Subtype.ext e)
  · have hl := hm ((x.length : ℝ) + (j : ℕ) + 3 / 4) le_rfl (by linarith)
    have e : φ 0 = P.chart ⟨_, hl⟩ := by
      have he : (!₂[(x.length : ℝ) + (j : ℕ) + 3 / 4 + ((0 : unitInterval) : ℝ) / 2, 0] :
          EuclideanSpace ℝ (Fin 2)) = !₂[(x.length : ℝ) + (j : ℕ) + 3 / 4, 0] := by
        ext i
        fin_cases i <;> simp
      exact (hφ 0 (he ▸ hl)).trans (congrArg P.chart (Subtype.ext he))
    refine ⟨hl, e ▸ h₀, hb.trans ?_⟩
    rw [← hb']
    exact congrArg (fun z => some (P.cob.colouring (ConnectedComponents.mk z))) (Subtype.ext e)

/-- Example: the turned square, left edge `l`, right edge `r`, represents a morphism from the
open string of colours `(r, l)` to itself; its bottom edge is the source, its top the target. -/
theorem exists_homRep_string {S : Type} (l r : S) :
    ∃ P : HomRep.{0} (stringObject l r) (stringObject l r),
      P.cob = { ColouredUnitSquare.square l r with
        orientation := ColouredUnitSquare.orientation.neg } :=
  ⟨strip l r, rfl⟩

/-- Non-example, colours: for `l ≠ r` the strip's square and chart represent no morphism from the
string with the colours exchanged. The right end of the source carries `r`. -/
theorem not_exists_exchanged_colours {S : Type} {l r : S} (h : l ≠ r)
    (P : HomRep.{0} (stringObject r l) (stringObject l r))
    (hc : P.cob = (strip l r).cob) :
    ¬ ∀ q, HEq (P.chart q) (stripMap q.1) := by
  intro hq
  obtain ⟨⟨hr, hf, he⟩, -⟩ := source_ends P (0 : Fin 1) rfl
  obtain ⟨cob, chart, hb, hs, ht⟩ := P
  subst hc
  have hp := eq_of_heq (hq ⟨_, hr⟩)
  have hsc : (SquareTwoBordism.sc (chart ⟨_, hr⟩) : ℝ) = 1 := by
    refine (congrArg (fun x => (SquareTwoBordism.sc x : ℝ)) hp).trans
      ((stripMap_left (by constructor <;> norm_num)).1.trans ?_)
    norm_num
  have hl : some l = some r :=
    he.trans (congrArg some (colouring_of_sc_eq_one l r ⟨_, hf⟩ (Subtype.ext hsc)))
  exact h (Option.some.inj hl)

/-- The turned square with the chart of the strip: source against its standard direction, target
along it. -/
theorem isBoundaryChart_turnedSquare {S : Type} (l r : S) :
    OpenClosedCobordism.IsBoundaryChart
      { ColouredUnitSquare.square l r with orientation := ColouredUnitSquare.orientation.neg }
      ((stringObject l r).blackBoundary (stringObject l r))
      ((stringObject l r).blackTangent (stringObject l r)) (fun p => stripMap p.1)
      ((ColouredUnitSquare.square l r).faces.face 0) :=
  isBoundaryChart_stripMap l r

/-- Non-example, orientation: the square that is not turned over represents no morphism with the
chart of the strip: its bottom edge would be run along, not against, the source interval. -/
theorem not_exists_unturned {S : Type} (l r : S)
    (P : HomRep.{0} (stringObject l r) (stringObject l r))
    (hc : P.cob = ColouredUnitSquare.square l r) :
    ¬ ∀ q, HEq (P.chart q) (stripMap q.1) := by
  intro hq
  obtain ⟨cob, chart, hb, hs, ht⟩ := P
  subst hc
  obtain rfl : chart = fun q => stripMap q.1 := funext fun q => eq_of_heq (hq q)
  have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      (stringObject l r).blackBoundary (stringObject l r) :=
    (mem_blackBoundary_iff l r _).2 ⟨by simp, Or.inl ⟨by norm_num, by norm_num⟩⟩
  have hx := stripMap_left (q := !₂[(1 : ℝ), 0]) ⟨by norm_num, by norm_num⟩
  have hcorner : ChartedSpace.cornerIndex (m := 2) (stripMap !₂[(1 : ℝ), 0]) = 1 := by
    rw [SquareTwoBordism.cornerIndex_eq_edgeCount]
    exact (SquareTwoBordism.edgeCount_eq_one_iff _).2
      (Or.inr ⟨by rw [hx.1]; norm_num, by rw [hx.1]; norm_num, Or.inl (by rw [hx.2]; rfl)⟩)
  let w : Fin 2 → ℝˣ := ![Units.mk0 (-2) (by norm_num), -1]
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ((ColouredUnitSquare.stdBasis).unitsSMul w).reindex (Equiv.swap 0 1)
  have h1 : b 1 = !₂[(-2 : ℝ), 0] := by
    ext i
    fin_cases i <;>
      simp [b, w, ColouredUnitSquare.stdBasis, Units.smul_def, Module.Basis.unitsSMul_apply]
  have h0 : b 0 1 < 0 := by
    simp [b, w, ColouredUnitSquare.stdBasis, Units.smul_def, Module.Basis.unitsSMul_apply]
  have hd := mfderivWithin_stripMap_left (mem_blackBoundary_iff l r) ⟨_, hmem⟩
    ⟨by norm_num, by norm_num⟩
  have hbt := blackTangent_source l r (p := !₂[(1 : ℝ), 0])
    ((mem_stdOneManifold_interval 0 _).2 ⟨by simp, by norm_num, by norm_num⟩)
  have hb1 := h1.trans hd.symm
  rw [← hbt] at hb1
  have hout : EuclideanQuadrant.IsOutward
      (extChartAt (modelWithCornersEuclideanQuadrant 2) (stripMap !₂[(1 : ℝ), 0])
        (stripMap !₂[(1 : ℝ), 0])) (b 0) := by
    refine ⟨1, ?_, h0⟩
    show (chartAt (EuclideanQuadrant 2) _).extend (modelWithCornersEuclideanQuadrant 2) _ 1 = 0
    rw [ColouredUnitSquare.extend_chartAt_apply, hx.2]
    simp [ColouredUnitSquare.chartCoord]
  have e := ((hb.2.2.2.2 ⟨_, hmem⟩).2 hcorner b hb1 hout).symm.trans
    ((stripMap_clauses l r ⟨_, hmem⟩).2 hcorner b hb1 hout)
  exact Module.Ray.ne_neg_self _ e

/-- Non-example: between empty objects no representative has any black boundary. -/
theorem face_zero_eq_empty_of_length_zero {S : Type v} {x y : OpenClosedObject.{v} S}
    (P : HomRep.{u, v} x y) (hx : x.length = 0) (hy : y.length = 0) :
    P.cob.faces.face 0 = ∅ := by
  rw [← P.isBoundaryChart.2.2.1, range_eq_empty_iff]
  refine ⟨fun ⟨_, hq⟩ => ?_⟩
  rcases hq with hq | hq
  · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
    exact (hx ▸ j).elim0
  · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
    exact (hy ▸ j).elim0

end OpenClosedObject.HomRep.Sanity

namespace OpenClosedObject.Hom.Sanity

open Set WindowAnnulus

universe u v

/-- Whether some coloured boundary component has the colour `c` does not change along the
equivalence of representatives. -/
theorem exists_colour_of_equivalent {S : Type v} {x y : OpenClosedObject.{v} S} (c : S)
    (P Q : HomRep.{u, v} x y)
    (h : P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) :
    (∃ z, P.cob.colouring (.mk z) = c) ↔ ∃ z, Q.cob.colouring (.mk z) = c := by
  obtain ⟨e, -, -, hc⟩ := h
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨e.toDiffeomorph z.1, e.image_face 1 ▸ mem_image_of_mem _ z.2⟩, hc z _ rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ : z.1 ∈ e.toDiffeomorph '' P.cob.faces.face 1 := by
      rw [e.image_face 1]
      exact z.2
    exact ⟨⟨w, hw⟩, (hc ⟨w, hw⟩ z hwz.symm).symm⟩

/-- Example and separation: the annuli with two windows of colour `true` and with two windows
of colour `false` are different endomorphisms of the empty object. -/
theorem annulus_ne {x : OpenClosedObject Bool} (hx : x.length = 0) :
    (Quot.mk _ (annulusHomRep true true x x hx hx) : Hom.{0} x x) ≠
      Quot.mk _ (annulusHomRep false false x x hx hx) := by
  intro h
  have h' := congrArg (Quot.lift (fun P : HomRep.{0} x x => ∃ z, P.cob.colouring (.mk z) = true)
    fun P Q e => propext (exists_colour_of_equivalent true P Q e)) h
  have : ∃ z, (annulus true true).colouring (.mk z) = true :=
    ⟨innerPt 0, colouring_innerPt true true 0⟩
  obtain ⟨z, hz⟩ : ∃ z, (annulus false false).colouring (.mk z) = true := (iff_of_eq h').1 this
  revert hz
  show ((if _ then false else false) = true) → False
  simp

/-- Equivalent representatives give one morphism, and every morphism has a representative. -/
theorem mk_eq_and_exists_rep {S : Type v} {x y : OpenClosedObject.{v} S} :
    (∀ P Q : HomRep.{u, v} x y,
      P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart →
        (Quot.mk _ P : Hom.{u, v} x y) = Quot.mk _ Q) ∧
      ∀ f : Hom.{u, v} x y, ∃ P : HomRep.{u, v} x y, Quot.mk _ P = f :=
  ⟨fun _ _ h => Quot.sound h, Quot.exists_rep⟩

/-- Two representatives give one morphism exactly when they are equivalent: the relation is
reflexive, symmetric and transitive. -/
theorem mk_eq_mk_iff {S : Type v} {x y : OpenClosedObject.{v} S} (P Q : HomRep.{u, v} x y) :
    (Quot.mk _ P : Hom.{u, v} x y) = Quot.mk _ Q ↔
      P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  induction Quot.eq.1 h with
  | rel A B hr => exact hr
  | refl A =>
    exact ⟨ChartedSpace.JanichStructure.Diffeomorph.refl _,
      TangentOrientation.isPreservedBy_diffeomorph_refl _, rfl, fun a b hab => by
        rw [show b = a from Subtype.ext hab]⟩
  | symm A B _ ih =>
    obtain ⟨e, ho, he, hc⟩ := ih (Quot.eqvGen_sound ‹_›)
    refine ⟨e.symm, ho.symm_diffeomorph, ?_, fun b a hab =>
      (hc a b ((e.toDiffeomorph.toEquiv.symm_apply_eq).1 hab.symm)).symm⟩
    funext q
    exact (e.toDiffeomorph.toEquiv.symm_apply_eq).2 (congrFun he q).symm
  | trans A B C hAB hBC ih₁ ih₂ =>
    obtain ⟨e, ho, he, hc⟩ := ih₁ (Quot.eqvGen_sound hAB)
    obtain ⟨g, ho', he', hc'⟩ := ih₂ (Quot.eqvGen_sound hBC)
    refine ⟨e.trans g, ho.trans_diffeomorph ho', ?_, fun a c hac => ?_⟩
    · funext q
      exact (congrArg g.toDiffeomorph (congrFun he q)).trans (congrFun he' q)
    · have hy : e.toDiffeomorph a ∈ B.cob.faces.face 1 := e.image_face 1 ▸ mem_image_of_mem _ a.2
      exact (hc' ⟨_, hy⟩ c hac).trans (hc a ⟨_, hy⟩ rfl)

open OpenClosedHexagon in
/-- Separation: the parametrisation of the black boundary matters. The multiplication and the
multiplication after the exchange of the factors have one surface and are different morphisms
from two open strings to one: in the first a coloured side runs between the two sources. -/
theorem exists_ne_of_cob_eq :
    ∃ (x y : OpenClosedObject.{0} Unit) (P Q : HomRep.{0} x y), x.length = 2 ∧ P.cob = Q.cob ∧
      (Quot.mk _ P : Hom.{0} x y) ≠ Quot.mk _ Q := by
  refine ⟨_, _, unitDisc false, unitDisc true, rfl, rfl, fun h => ?_⟩
  obtain ⟨e, -, he, -⟩ := (mk_eq_mk_iff _ _).1 h
  have hmem : ∀ (i : Fin 3) (u : ℝ), ((i : ℕ) : ℝ) + 3 / 4 ≤ u → u ≤ ((i : ℕ) : ℝ) + 5 / 4 →
      !₂[u, 0] ∈ threeIntervals := fun i u h1 h2 =>
    mem_threeIntervals.2 ⟨rfl, i, by simpa using h1, by simpa using h2⟩
  have ha := hmem 0 (5 / 4) (by norm_num) (by norm_num)
  have hb := hmem 1 (7 / 4) (by norm_num) (by norm_num)
  obtain ⟨fa, -⟩ := end_colour false () () () 0 true ha (by norm_num)
  obtain ⟨fb, -⟩ := end_colour false () () () 1 false hb (by norm_num)
  obtain ⟨ta, -⟩ := end_colour true () () () 0 true ha (by norm_num)
  obtain ⟨tb, -⟩ := end_colour true () () () 1 false hb (by norm_num)
  let φ : faces.face 1 → faces.face 1 := fun z =>
    ⟨e.toDiffeomorph z.1, (e.image_face 1).subset (mem_image_of_mem e.toDiffeomorph z.2)⟩
  have hφ : Continuous φ :=
    (e.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨xa, ya⟩ := val_sidesChart false 0 (u := 5 / 4) (by norm_num) (by norm_num) ha
  obtain ⟨xb, yb⟩ := val_sidesChart false 1 (u := 7 / 4) (by norm_num) (by norm_num) hb
  obtain ⟨Xa, Ya⟩ := val_sidesChart true 0 (u := 5 / 4) (by norm_num) (by norm_num) ha
  obtain ⟨Xb, Yb⟩ := val_sidesChart true 1 (u := 7 / 4) (by norm_num) (by norm_num) hb
  norm_num [OpenClosedHexagon.shift, OpenClosedHexagon.slope, OpenClosedHexagon.height] at xa ya xb yb Xa Ya Xb Yb
  have hsame : arcIdx ⟨_, fa⟩ = arcIdx ⟨_, fb⟩ := by
    simp [arcIdx, ya, yb]
    norm_num
  have h2 := congrArg hφ.connectedComponentsMap ((mk_eq_iff _ _).2 hsame)
  have h3 : (ConnectedComponents.mk (⟨_, ta⟩ : faces.face 1)) = .mk ⟨_, tb⟩ := by
    have k : ∀ q hq hq', φ ⟨sidesChart false q, hq⟩ = ⟨sidesChart true q, hq'⟩ :=
      fun q hq hq' => Subtype.ext (congrFun he q)
    rw [← k _ fa ta, ← k _ fb tb]
    exact h2
  have h4 := (mk_eq_iff _ _).1 h3
  simp [arcIdx, Xa, Ya, Xb, Yb] at h4
  norm_num at h4

end OpenClosedObject.Hom.Sanity
