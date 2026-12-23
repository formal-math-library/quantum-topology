/-
Tests for the circle-removal map of flat tangles.
-/
import Canon.Khovanov.CircleRemoval
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat.Sanity
import Canon.Lemmas.FlatTangle.CircleFreeExamples
import Canon.Lemmas.FlatTangle.EndsJoined
import Canon.Lemmas.Topology.ComponentRepresentatives

/-!
# Tests for the circle-removal map

The tests come in four groups.

* Discarding circles: what is left of a parametrised flat tangle is the union of its arcs; the
  round circle leaves the empty tangle; tangles of bumped strands are left as they are; the end
  points stay; the operation is continuous on the space of flat tangles.
* Base points: sets of base points exist, through any given flat tangle without circles; for
  flat tangles without end points the only one is the singleton of the empty tangle; a set of
  base points has at most one point in a component, which excludes the set of all flat tangles
  without circles.
* The map: its value is characterised as the member of `B` in the component of the remainder;
  it fixes `B`, is idempotent and onto `B`, forgets circles, is constant on the connected
  components of the space, sends every flat tangle without end points to the empty tangle, and
  sends a tangle of bumped strands to the chosen one and not to itself.
* Two matchings and a circle, for two bottom and two top end points: two flat tangles have the
  same image exactly when what is left of them is isotopic; the image joins the same end points
  as the tangle, so tangles that join different end points have different images; the
  turn-back, whose arcs join the two bottom end points and the two top end points, is not
  isotopic to the bumped strands, the images of the two join the end points as the two tangles
  do, and the map is not constant; the turn-back with a round circle between its arcs is sent
  to the base point of the turn-back.
-/

namespace FlatTangleCircleRemovalSanity

open Set FlatTangle

variable {m n : ℕ}

/-! ### Discarding the circles -/

/-- The picture that is left is given by `FlatTangle.discardCircles`. -/
theorem carrier_withoutCircles (b : FlatTangle m n) :
    (withoutCircles b).carrier = discardCircles b.carrier :=
  rfl

/-- A flat tangle is left unchanged exactly when it is circle-free in the sense of
`FlatTangle.HasNoCircles`. -/
theorem withoutCircles_eq_self_iff (b : FlatTangle m n) :
    withoutCircles b = b ↔ HasNoCircles b.carrier :=
  ⟨fun h => congrArg FlatTangle.carrier h, fun h => FlatTangle.ext h⟩

/-- What is left of the picture of a parametrised flat tangle is the union of its arcs: the loops
are discarded and nothing else. -/
theorem carrier_withoutCircles_image (p : FlatTangleEmbedding m n) :
    (withoutCircles ⟨p.image, p, rfl⟩).carrier = ⋃ i, p.arc i '' Icc 0 1 :=
  p.sep_image_eq_iUnion_arc

/-- Example: the round circle is discarded entirely. -/
theorem withoutCircles_roundCircle : withoutCircles roundCircle = emptyTangle :=
  FlatTangle.ext (sep_boundary_carrier_roundCircle.trans carrier_emptyTangle.symm)

/-- Example: the tangle of two bumped strands has no circle, and is left as it is. -/
theorem withoutCircles_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) :
    withoutCircles (bumpedStrands lam hlam) = bumpedStrands lam hlam :=
  FlatTangle.ext (sep_boundary_carrier_bumpedStrands lam hlam)

/-- A flat tangle and what is left of it have the same points on the bottom and the top line:
the end points stay. -/
theorem carrier_withoutCircles_inter_boundary (b : FlatTangle m n) :
    (withoutCircles b).carrier ∩ {x | x.2 = 0 ∨ x.2 = 1} =
      b.carrier ∩ {x | x.2 = 0 ∨ x.2 = 1} :=
  Subset.antisymm (fun _ hx => ⟨hx.1.1, hx.2⟩)
    fun x hx => ⟨⟨hx.1, x, mem_connectedComponentIn hx.1, hx.2⟩, hx.2⟩

/-- A flat tangle without end points and without circles is the empty tangle. -/
theorem eq_emptyTangle_of_withoutCircles_eq {T : FlatTangle 0 0} (h : withoutCircles T = T) :
    T = emptyTangle :=
  FlatTangle.ext ((carrier_eq_empty_of_sep_boundary_eq (congrArg FlatTangle.carrier h)).trans
    carrier_emptyTangle.symm)

/-- Of a flat tangle without end points nothing is left. -/
theorem withoutCircles_eq_emptyTangle (b : FlatTangle 0 0) : withoutCircles b = emptyTangle :=
  eq_emptyTangle_of_withoutCircles_eq (withoutCircles_withoutCircles b)

/-- Discarding the circles is a continuous map of the space of flat tangles to itself, so it
sends connected components into connected components. -/
theorem continuous_withoutCircles :
    Continuous (withoutCircles : FlatTangle m n → FlatTangle m n) := by
  obtain ⟨D, hDc, hD⟩ := FlatTangleEmbedding.exists_continuous_dropCircles (m := m) (n := n)
  apply continuous_coinduced_dom.2
  have h : (withoutCircles : FlatTangle m n → FlatTangle m n) ∘
      (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) =
        (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) ∘ D := by
    funext p
    exact FlatTangle.ext (hD p).1.symm
  rw [h]
  exact continuous_coinduced_rng.comp hDc

/-! ### Sets of base points -/

/-- The condition on a set of base points, in terms of `FlatTangle.HasNoCircles`. -/
theorem isBasePoints_iff (B : Set (FlatTangle m n)) :
    IsBasePoints B ↔ (∀ P ∈ B, HasNoCircles P.carrier) ∧
      ∀ T : FlatTangle m n, HasNoCircles T.carrier → ∃! P, P ∈ B ∧ P ∈ connectedComponent T :=
  and_congr (forall₂_congr fun P _ => withoutCircles_eq_self_iff P)
    (forall_congr' fun T => imp_congr (withoutCircles_eq_self_iff T) Iff.rfl)

/-- Sets of base points exist, and any flat tangle without circles can be taken as a base
point. -/
theorem exists_isBasePoints_mem {P₀ : FlatTangle m n} (h₀ : withoutCircles P₀ = P₀) :
    ∃ B : Set (FlatTangle m n), IsBasePoints B ∧ P₀ ∈ B := by
  obtain ⟨B, h1, h2, h3⟩ := exists_subset_existsUnique_mem_connectedComponent
    {T : FlatTangle m n | withoutCircles T = T} {P₀} (singleton_subset_iff.2 h₀)
    (fun P hP Q hQ _ => hP.trans hQ.symm)
  exact ⟨B, ⟨fun P hP => h2 hP, fun T hT => h3 T hT⟩, h1 rfl⟩

/-- For all numbers of end points there is a set of base points. -/
theorem exists_isBasePoints (m n : ℕ) : ∃ B : Set (FlatTangle m n), IsBasePoints B := by
  obtain ⟨B, -, h2, h3⟩ := exists_subset_existsUnique_mem_connectedComponent
    {T : FlatTangle m n | withoutCircles T = T} ∅ (empty_subset _) (fun P hP => absurd hP id)
  exact ⟨B, fun P hP => h2 hP, fun T hT => h3 T hT⟩

/-- A set of base points has at most one point in each connected component. -/
theorem eq_of_mem_of_mem_connectedComponent {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    {P Q : FlatTangle m n} (hP : P ∈ B) (hQ : Q ∈ B) (h : Q ∈ connectedComponent P) : P = Q :=
  (hB.2 P (hB.1 P hP)).unique ⟨hP, mem_connectedComponent⟩ ⟨hQ, h⟩

/-- The base points have no circles. -/
theorem isCircleFree_of_mem {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    {P : FlatTangle m n} (hP : P ∈ B) : HasNoCircles P.carrier :=
  (withoutCircles_eq_self_iff P).1 (hB.1 P hP)

/-- Example: for flat tangles without end points, the empty tangle alone is a set of base
points. -/
theorem isBasePoints_singleton_emptyTangle :
    IsBasePoints ({emptyTangle} : Set (FlatTangle 0 0)) := by
  refine ⟨fun P hP => ?_, fun T hT => ?_⟩
  · rw [mem_singleton_iff.1 hP]
    exact withoutCircles_eq_emptyTangle _
  · rw [eq_emptyTangle_of_withoutCircles_eq hT]
    exact ⟨emptyTangle, ⟨rfl, mem_connectedComponent⟩, fun Q hQ => hQ.1⟩

/-- For flat tangles without end points this is the only set of base points. -/
theorem isBasePoints_iff_eq_singleton (B : Set (FlatTangle 0 0)) :
    IsBasePoints B ↔ B = {emptyTangle} := by
  refine ⟨fun hB => ?_, fun h => h ▸ isBasePoints_singleton_emptyTangle⟩
  have h1 : ∀ P ∈ B, P = emptyTangle := fun P hP =>
    eq_emptyTangle_of_withoutCircles_eq (hB.1 P hP)
  obtain ⟨P, ⟨hP, -⟩, -⟩ := hB.2 emptyTangle (withoutCircles_eq_emptyTangle _)
  refine Subset.antisymm (fun Q hQ => h1 Q hQ) fun Q hQ => ?_
  rw [mem_singleton_iff.1 hQ, ← h1 P hP]
  exact hP

/-- Non-example: the empty set is not a set of base points of the flat tangles with two bottom
and two top end points, since there are such tangles without circles. -/
theorem not_isBasePoints_empty : ¬ IsBasePoints (∅ : Set (FlatTangle 1 1)) := fun hB => by
  obtain ⟨P, ⟨hP, -⟩, -⟩ := hB.2 _ (withoutCircles_bumpedStrands 1 le_rfl)
  exact hP

/-- Non-example: a set that contains the round circle is not a set of base points. -/
theorem not_isBasePoints_of_roundCircle_mem {B : Set (FlatTangle 0 0)} (h : roundCircle ∈ B) :
    ¬ IsBasePoints B := fun hB =>
  roundCircle_ne_emptyTangle (eq_emptyTangle_of_withoutCircles_eq (hB.1 _ h))

/-- Non-example: a set that contains the bumped strands with parameters `1` and `2` is not a set
of base points: these two flat tangles are different and lie in one connected component. -/
theorem not_isBasePoints_of_bumpedStrands_mem {B : Set (FlatTangle 1 1)}
    (h1 : bumpedStrands 1 le_rfl ∈ B) (h2 : bumpedStrands 2 one_le_two ∈ B) :
    ¬ IsBasePoints B := fun hB =>
  bumpedStrands_one_ne_two (eq_of_mem_of_mem_connectedComponent hB h1 h2
    (bumpedStrands_mem_connectedComponent le_rfl one_le_two))

/-- Non-example: the set of all flat tangles without circles, with two bottom and two top end
points, is not a set of base points: a base point is chosen in each component. -/
theorem not_isBasePoints_setOf_withoutCircles_eq :
    ¬ IsBasePoints {T : FlatTangle 1 1 | withoutCircles T = T} :=
  not_isBasePoints_of_bumpedStrands_mem (withoutCircles_bumpedStrands 1 le_rfl)
    (withoutCircles_bumpedStrands 2 one_le_two)

/-! ### The circle-removal map -/

/-- The value of the circle-removal map is characterised: it is the member of `B` in the
connected component of what is left of `b`, and there is only one. -/
theorem coe_circleRemoval_eq_iff {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b P : FlatTangle m n) :
    (circleRemoval hB b : FlatTangle m n) = P ↔
      P ∈ B ∧ P ∈ connectedComponent (withoutCircles b) := by
  constructor
  · rintro rfl
    exact (hB.exists_mem_connectedComponent b).choose_spec.1
  · intro hP
    exact ((hB.exists_mem_connectedComponent b).choose_spec.2 P hP).symm

/-- The value is isotopic to what is left of `b`: it lies in the same connected component. -/
theorem circleRemoval_mem_connectedComponent {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b : FlatTangle m n) :
    (circleRemoval hB b : FlatTangle m n) ∈ connectedComponent (withoutCircles b) :=
  ((coe_circleRemoval_eq_iff hB b _).1 rfl).2

/-- The value has no circles. -/
theorem isCircleFree_circleRemoval {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b : FlatTangle m n) : HasNoCircles (circleRemoval hB b : FlatTangle m n).carrier :=
  isCircleFree_of_mem hB (circleRemoval hB b).2

/-- The map fixes the base points. -/
theorem circleRemoval_of_mem {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    {b : FlatTangle m n} (hb : b ∈ B) : (circleRemoval hB b : FlatTangle m n) = b :=
  (coe_circleRemoval_eq_iff hB b b).2 ⟨hb, by rw [hB.1 b hb]; exact mem_connectedComponent⟩

/-- The map is idempotent. -/
theorem circleRemoval_circleRemoval {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b : FlatTangle m n) :
    circleRemoval hB (circleRemoval hB b : FlatTangle m n) = circleRemoval hB b :=
  Subtype.ext (circleRemoval_of_mem hB (circleRemoval hB b).2)

/-- The map is onto the set of base points. -/
theorem surjective_circleRemoval {B : Set (FlatTangle m n)} (hB : IsBasePoints B) :
    Function.Surjective (circleRemoval hB) := fun P =>
  ⟨P, Subtype.ext (circleRemoval_of_mem hB P.2)⟩

/-- Flat tangles that differ only by circles have the same image. -/
theorem circleRemoval_eq_of_withoutCircles_eq {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    {b b' : FlatTangle m n} (h : withoutCircles b = withoutCircles b') :
    circleRemoval hB b = circleRemoval hB b' :=
  Subtype.ext ((coe_circleRemoval_eq_iff hB b _).2
    ⟨(circleRemoval hB b').2, h ▸ circleRemoval_mem_connectedComponent hB b'⟩)

/-- A flat tangle and what is left of it have the same image. -/
theorem circleRemoval_withoutCircles {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b : FlatTangle m n) : circleRemoval hB (withoutCircles b) = circleRemoval hB b :=
  circleRemoval_eq_of_withoutCircles_eq hB (withoutCircles_withoutCircles b)

/-- The map is constant on the connected components of the space of flat tangles: isotopic flat
tangles, with or without circles, have the same image. -/
theorem circleRemoval_eq_of_mem_connectedComponent {B : Set (FlatTangle m n)}
    (hB : IsBasePoints B) {b b' : FlatTangle m n} (h : b' ∈ connectedComponent b) :
    circleRemoval hB b' = circleRemoval hB b := by
  have h1 : withoutCircles b' ∈ connectedComponent (withoutCircles b) :=
    continuous_withoutCircles.image_connectedComponent_subset b ⟨b', h, rfl⟩
  refine Subtype.ext ((coe_circleRemoval_eq_iff hB b' _).2 ⟨(circleRemoval hB b).2, ?_⟩)
  rw [← connectedComponent_eq h1]
  exact circleRemoval_mem_connectedComponent hB b

/-- Two sets of base points give isotopic values: the choice of the base points changes the
value inside its connected component only. -/
theorem circleRemoval_mem_connectedComponent_circleRemoval {B B' : Set (FlatTangle m n)}
    (hB : IsBasePoints B) (hB' : IsBasePoints B') (b : FlatTangle m n) :
    (circleRemoval hB' b : FlatTangle m n) ∈
      connectedComponent (circleRemoval hB b : FlatTangle m n) := by
  rw [← connectedComponent_eq (circleRemoval_mem_connectedComponent hB b)]
  exact circleRemoval_mem_connectedComponent hB' b

/-- Example: every flat tangle without end points is sent to the empty tangle. -/
theorem circleRemoval_eq_emptyTangle {B : Set (FlatTangle 0 0)} (hB : IsBasePoints B)
    (b : FlatTangle 0 0) : (circleRemoval hB b : FlatTangle 0 0) = emptyTangle :=
  eq_emptyTangle_of_withoutCircles_eq (hB.1 _ (circleRemoval hB b).2)

/-- Example: the round circle is sent to the empty tangle. -/
theorem circleRemoval_roundCircle {B : Set (FlatTangle 0 0)} (hB : IsBasePoints B) :
    (circleRemoval hB roundCircle : FlatTangle 0 0) = emptyTangle :=
  circleRemoval_eq_emptyTangle hB roundCircle

/-- Example: if the bumped strands with parameter `1` are a base point, every tangle of bumped
strands is sent to them. -/
theorem circleRemoval_bumpedStrands {B : Set (FlatTangle 1 1)} (hB : IsBasePoints B)
    (h1 : bumpedStrands 1 le_rfl ∈ B) {lam : ℝ} (hlam : 1 ≤ lam) :
    (circleRemoval hB (bumpedStrands lam hlam) : FlatTangle 1 1) = bumpedStrands 1 le_rfl := by
  refine (coe_circleRemoval_eq_iff hB _ _).2 ⟨h1, ?_⟩
  rw [withoutCircles_bumpedStrands]
  exact bumpedStrands_mem_connectedComponent hlam le_rfl

/-- The value is the base point and not the remainder: the bumped strands with parameter `2` have
no circle, and they are moved to the base point of their component. -/
theorem circleRemoval_bumpedStrands_ne_withoutCircles {B : Set (FlatTangle 1 1)}
    (hB : IsBasePoints B) (h1 : bumpedStrands 1 le_rfl ∈ B) :
    (circleRemoval hB (bumpedStrands 2 one_le_two) : FlatTangle 1 1) ≠
      withoutCircles (bumpedStrands 2 one_le_two) := by
  rw [circleRemoval_bumpedStrands hB h1, withoutCircles_bumpedStrands]
  exact bumpedStrands_one_ne_two

/-- There is a set of base points for which the last two examples apply. -/
theorem exists_circleRemoval_bumpedStrands :
    ∃ (B : Set (FlatTangle 1 1)) (hB : IsBasePoints B),
      (circleRemoval hB (bumpedStrands 2 one_le_two) : FlatTangle 1 1) =
        bumpedStrands 1 le_rfl := by
  obtain ⟨B, hB, h1⟩ := exists_isBasePoints_mem (withoutCircles_bumpedStrands 1 le_rfl)
  exact ⟨B, hB, circleRemoval_bumpedStrands hB h1 one_le_two⟩

/-! ### Two matchings that are not isotopic, and a circle between arcs -/

section TurnBack

open FlatTangleSpaceSanity FlatTangleEmbeddingSanity FlatTangleCompSanity
  FlatTangleRemoveCirclesSanity

/-- The cap, the flip of the cup, is a flat tangle with two bottom end points and no top end
point. -/
theorem isFlatTangle_flip_cupPicture : IsFlatTangle 0 1 (flip cupPicture) :=
  FlatTangleFlipSanity.isFlatTangle_flip_iff.2 isFlatTangle_cupPicture

/-- The cap has no circle: it is left as it is. -/
theorem removeCircles_flip_cupPicture : discardCircles (flip cupPicture) = flip cupPicture :=
  (isCircleFree_flip_iff isFlatTangle_cupPicture).2 isCircleFree_cupPicture

/-- The empty picture is a flat tangle without end points. -/
theorem isFlatTangle_empty : IsFlatTangle 0 0 ∅ :=
  carrier_emptyTangle ▸ emptyTangle.isFlatTangle

/-- The *turn-back*: the flat tangle with two bottom and two top end points that consists of the
cup, an arc between the two top end points, in the upper half of the strip, and of the cap, an
arc between the two bottom end points, in its lowest quarter. -/
noncomputable def turnBack : FlatTangle 1 1 :=
  ⟨comp cupPicture (comp ∅ (flip cupPicture)),
    isFlatTangle_comp_of_zero (isFlatTangle_comp_of_zero isFlatTangle_flip_cupPicture
      isFlatTangle_empty) isFlatTangle_cupPicture⟩

/-- The turn-back with a round circle between its two arcs, in the second quarter of the strip;
`c` is the abscissa of the centre of the circle. -/
noncomputable def turnBackWithCircle (c : ℝ) : FlatTangle 1 1 :=
  ⟨comp cupPicture (comp (range (circleLoop c)) (flip cupPicture)),
    isFlatTangle_comp_of_zero (isFlatTangle_comp_of_zero isFlatTangle_flip_cupPicture
      (isFlatTangle_range_circleLoop c)) isFlatTangle_cupPicture⟩

/-- Example with end points and a circle: when the circle of the turn-back with a circle is
discarded, the turn-back is left, with both its arcs. -/
theorem withoutCircles_turnBackWithCircle (c : ℝ) :
    withoutCircles (turnBackWithCircle c) = turnBack := by
  refine FlatTangle.ext ?_
  show discardCircles (comp cupPicture (comp (range (circleLoop c)) (flip cupPicture))) =
    comp cupPicture (comp ∅ (flip cupPicture))
  rw [removeCircles_comp_of_zero (isFlatTangle_comp_of_zero isFlatTangle_flip_cupPicture
      (isFlatTangle_range_circleLoop c)) isFlatTangle_cupPicture,
    removeCircles_comp_of_zero isFlatTangle_flip_cupPicture (isFlatTangle_range_circleLoop c),
    removeCircles_range_circleLoop, removeCircles_cupPicture, removeCircles_flip_cupPicture]

/-- The turn-back has no circle, and is left as it is. -/
theorem withoutCircles_turnBack : withoutCircles turnBack = turnBack := by
  rw [← withoutCircles_turnBackWithCircle 0, withoutCircles_withoutCircles]

/-- The circle is there: the turn-back with a circle is not the turn-back. -/
theorem turnBackWithCircle_ne_turnBack (c : ℝ) : turnBackWithCircle c ≠ turnBack := fun h => by
  have h1 : HasNoCircles (turnBackWithCircle c).carrier := by
    rw [h]
    exact (withoutCircles_eq_self_iff _).1 withoutCircles_turnBack
  obtain ⟨p, hp⟩ := isFlatTangle_flip_cupPicture
  have h2 : (turnBackWithCircle c).carrier =
      (stack cupEmbedding (stack (circleEmbedding c) p)).image := by
    rw [stack_image, stack_image, cupEmbedding_image, circleEmbedding_image, hp]
    rfl
  rw [h2, FlatTangle.isCircleFree_image_iff_nL_eq_zero] at h1
  have h3 : (stack cupEmbedding (stack (circleEmbedding c) p)).nL = p.nL + 1 + 0 := rfl
  omega

/-- The point `(1, 0)` is the first bottom end point of the flat tangles with two bottom and two
top end points. -/
theorem one_zero_mem_markedPoints : ((1 : ℝ), (0 : ℝ)) ∈ markedPoints 1 1 :=
  ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- The point `(2, 0)` is their second bottom end point. -/
theorem two_zero_mem_markedPoints : ((2 : ℝ), (0 : ℝ)) ∈ markedPoints 1 1 :=
  ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- The point `(1, 1)` is their first top end point. -/
theorem one_one_mem_markedPoints : ((1 : ℝ), (1 : ℝ)) ∈ markedPoints 1 1 :=
  ⟨0, Or.inr ⟨by norm_num, by norm_num⟩⟩

/-- The point `(2, 1)` is their second top end point. -/
theorem two_one_mem_markedPoints : ((2 : ℝ), (1 : ℝ)) ∈ markedPoints 1 1 :=
  ⟨1, Or.inr ⟨by norm_num, by norm_num⟩⟩

/-- The two bottom end points are different. -/
theorem one_zero_ne_two_zero : ((1 : ℝ), (0 : ℝ)) ≠ ((2 : ℝ), (0 : ℝ)) := fun h => by
  have := congrArg Prod.fst h
  norm_num at this

/-- The two top end points are different. -/
theorem one_one_ne_two_one : ((1 : ℝ), (1 : ℝ)) ≠ ((2 : ℝ), (1 : ℝ)) := fun h => by
  have := congrArg Prod.fst h
  norm_num at this

/-- A bottom end point is not a top end point. -/
theorem zero_ne_one_snd (x y : ℝ) : (x, (0 : ℝ)) ≠ (y, (1 : ℝ)) := fun h => by
  have := congrArg Prod.snd h
  norm_num at this

/-- In the turn-back the two bottom end points lie in one connected component: the cap joins
them. -/
theorem two_zero_mem_connectedComponentIn_turnBack :
    ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn turnBack.carrier ((1 : ℝ), (0 : ℝ)) := by
  have hst : Continuous stadium := contDiff_stadium.continuous
  have hhalf : Continuous fun s : ℝ => (s + 1) / 2 := by fun_prop
  have hcup : Continuous cupArc :=
    (continuous_fst.comp (hst.comp hhalf)).prodMk
      (continuous_const.mul (continuous_snd.comp (hst.comp hhalf)))
  have hcont : Continuous fun s : ℝ => ((cupArc s).1, (1 - (cupArc s).2) / 2 / 2) :=
    (continuous_fst.comp hcup).prodMk
      (((continuous_const.sub (continuous_snd.comp hcup)).div_const 2).div_const 2)
  have hsub : (fun s : ℝ => ((cupArc s).1, (1 - (cupArc s).2) / 2 / 2)) '' Icc 0 1 ⊆
      turnBack.carrier := by
    rintro _ ⟨s, hs, rfl⟩
    exact Or.inl ⟨((cupArc s).1, (1 - (cupArc s).2) / 2),
      Or.inl ⟨((cupArc s).1, 1 - (cupArc s).2), ⟨cupArc s, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩ hsub ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
  · simp [cupArc_zero]
  · simp [cupArc_one]

/-- In the turn-back the two top end points lie in one connected component: the cup joins
them. -/
theorem two_one_mem_connectedComponentIn_turnBack :
    ((2 : ℝ), (1 : ℝ)) ∈ connectedComponentIn turnBack.carrier ((1 : ℝ), (1 : ℝ)) := by
  have hst : Continuous stadium := contDiff_stadium.continuous
  have hhalf : Continuous fun s : ℝ => (s + 1) / 2 := by fun_prop
  have hcup : Continuous cupArc :=
    (continuous_fst.comp (hst.comp hhalf)).prodMk
      (continuous_const.mul (continuous_snd.comp (hst.comp hhalf)))
  have hcont : Continuous fun s : ℝ => ((cupArc s).1, ((cupArc s).2 + 1) / 2) :=
    (continuous_fst.comp hcup).prodMk
      (((continuous_snd.comp hcup).add continuous_const).div_const 2)
  have hsub : (fun s : ℝ => ((cupArc s).1, ((cupArc s).2 + 1) / 2)) '' Icc 0 1 ⊆
      turnBack.carrier := by
    rintro _ ⟨s, hs, rfl⟩
    exact Or.inr ⟨cupArc s, ⟨s, hs, rfl⟩, rfl⟩
  refine (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩ hsub ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
  · simp [cupArc_zero]
  · simp [cupArc_one]

/-- The arcs of the parametrised bumped strands start at the bottom end points. -/
theorem arc_bumpedStrandsEmbedding_zero (lam : ℝ) (hlam : 1 ≤ lam) (i : Fin 2) :
    (bumpedStrandsEmbedding lam hlam).arc i 0 = (((i : ℕ) : ℝ) + 1, 0) := by
  have h0 : strandBump (lam * 0) = 0 := strandBump_of_le (by norm_num)
  show (((i : ℕ) : ℝ) + 1 + strandBump (lam * 0) / 2, (0 : ℝ)) = _
  rw [h0, zero_div, add_zero]

/-- The arcs of the parametrised bumped strands end at the top end points above. -/
theorem arc_bumpedStrandsEmbedding_one (lam : ℝ) (hlam : 1 ≤ lam) (i : Fin 2) :
    (bumpedStrandsEmbedding lam hlam).arc i 1 = (((i : ℕ) : ℝ) + 1, 1) := by
  have h1 : strandBump (lam * 1) = 0 := strandBump_of_ge (by linarith)
  show (((i : ℕ) : ℝ) + 1 + strandBump (lam * 1) / 2, (1 : ℝ)) = _
  rw [h1, zero_div, add_zero]

/-- In a tangle of bumped strands the first bottom end point and the first top end point lie in
one connected component. -/
theorem one_one_mem_connectedComponentIn_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) :
    ((1 : ℝ), (1 : ℝ)) ∈
      connectedComponentIn (bumpedStrands lam hlam).carrier ((1 : ℝ), (0 : ℝ)) :=
  ((bumpedStrandsEmbedding lam hlam).mem_connectedComponentIn_image_iff (zero_ne_one_snd 1 1)
    (Or.inl rfl) (Or.inr rfl)).2 ⟨(0 : Fin 2), Or.inl
      ⟨by rw [arc_bumpedStrandsEmbedding_zero]; norm_num,
        by rw [arc_bumpedStrandsEmbedding_one]; norm_num⟩⟩

/-- In a tangle of bumped strands the second bottom end point and the second top end point lie
in one connected component. -/
theorem two_one_mem_connectedComponentIn_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) :
    ((2 : ℝ), (1 : ℝ)) ∈
      connectedComponentIn (bumpedStrands lam hlam).carrier ((2 : ℝ), (0 : ℝ)) :=
  ((bumpedStrandsEmbedding lam hlam).mem_connectedComponentIn_image_iff (zero_ne_one_snd 2 2)
    (Or.inl rfl) (Or.inr rfl)).2 ⟨(1 : Fin 2), Or.inl
      ⟨by rw [arc_bumpedStrandsEmbedding_zero]; norm_num,
        by rw [arc_bumpedStrandsEmbedding_one]; norm_num⟩⟩

/-- In a tangle of bumped strands the two bottom end points do not lie in one connected
component: each strand joins a bottom end point to a top end point. -/
theorem two_zero_notMem_connectedComponentIn_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) :
    ((2 : ℝ), (0 : ℝ)) ∉
      connectedComponentIn (bumpedStrands lam hlam).carrier ((1 : ℝ), (0 : ℝ)) := fun h => by
  obtain ⟨i, ⟨-, h1⟩ | ⟨-, h1⟩⟩ :=
    ((bumpedStrandsEmbedding lam hlam).mem_connectedComponentIn_image_iff one_zero_ne_two_zero
      (Or.inl rfl) (Or.inl rfl)).1 h
  · exact one_ne_zero (congrArg Prod.snd h1)
  · exact one_ne_zero (congrArg Prod.snd h1)

/-- The turn-back and the bumped strands are not isotopic: no tangle of bumped strands lies in
the connected component of the turn-back in the space of flat tangles. -/
theorem bumpedStrands_notMem_connectedComponent_turnBack (lam : ℝ) (hlam : 1 ≤ lam) :
    bumpedStrands lam hlam ∉ connectedComponent turnBack := fun h =>
  two_zero_notMem_connectedComponentIn_bumpedStrands lam hlam
    ((mem_connectedComponentIn_iff_of_mem_connectedComponent one_zero_mem_markedPoints
      two_zero_mem_markedPoints one_zero_ne_two_zero h).2
        two_zero_mem_connectedComponentIn_turnBack)

/-- Discarding the circles of a flat tangle does not change the connected component of an end
point: the end points that an arc joins stay joined, and no others are. -/
theorem mem_connectedComponentIn_withoutCircles_iff (b : FlatTangle m n) {P : ℝ × ℝ}
    (hP : P ∈ markedPoints m n) (Q : ℝ × ℝ) :
    Q ∈ connectedComponentIn (withoutCircles b).carrier P ↔
      Q ∈ connectedComponentIn b.carrier P := by
  have hPb : P ∈ b.carrier ∩ {x | x.2 = 0 ∨ x.2 = 1} := by
    rw [carrier_inter_boundary]
    exact hP
  have hx : P ∈ {x ∈ b.carrier | ∃ y ∈ connectedComponentIn b.carrier x, y.2 = 0 ∨ y.2 = 1} :=
    ⟨hPb.1, P, mem_connectedComponentIn hPb.1, hPb.2⟩
  show Q ∈ connectedComponentIn
    {x ∈ b.carrier | ∃ y ∈ connectedComponentIn b.carrier x, y.2 = 0 ∨ y.2 = 1} P ↔ _
  rw [connectedComponentIn_sep_boundary b.carrier hx]

/-- The fibres of the circle-removal map: two flat tangles have the same image exactly when the
flat tangles left of them, when their circles are discarded, are isotopic, that is, lie in one
connected component of the space of flat tangles. -/
theorem circleRemoval_eq_iff {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b b' : FlatTangle m n) :
    circleRemoval hB b' = circleRemoval hB b ↔
      withoutCircles b' ∈ connectedComponent (withoutCircles b) := by
  constructor
  · intro h
    have h1 := circleRemoval_mem_connectedComponent hB b
    have h2 := circleRemoval_mem_connectedComponent hB b'
    rw [h] at h2
    rw [connectedComponent_eq h1, ← connectedComponent_eq h2]
    exact mem_connectedComponent
  · intro h
    rw [← circleRemoval_withoutCircles hB b', ← circleRemoval_withoutCircles hB b]
    exact circleRemoval_eq_of_mem_connectedComponent hB h

/-- The image of a flat tangle under the circle-removal map joins the same end points as the
tangle: two different end points lie in one connected component of the image exactly when they
lie in one connected component of the tangle. -/
theorem mem_connectedComponentIn_circleRemoval_iff {B : Set (FlatTangle m n)}
    (hB : IsBasePoints B) (b : FlatTangle m n) {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n)
    (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) :
    Q ∈ connectedComponentIn (circleRemoval hB b : FlatTangle m n).carrier P ↔
      Q ∈ connectedComponentIn b.carrier P :=
  (mem_connectedComponentIn_iff_of_mem_connectedComponent hP hQ hPQ
    (circleRemoval_mem_connectedComponent hB b)).trans
      (mem_connectedComponentIn_withoutCircles_iff b hP Q)

/-- Flat tangles that join different pairs of end points have different images: if two
different end points lie in one connected component of `b` and not in one connected component of
`b'`, the circle-removal map takes different values on `b` and `b'`. -/
theorem circleRemoval_ne_of_mem_of_notMem {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    {b b' : FlatTangle m n} {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n)
    (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) (h : Q ∈ connectedComponentIn b.carrier P)
    (h' : Q ∉ connectedComponentIn b'.carrier P) :
    circleRemoval hB b ≠ circleRemoval hB b' := fun he =>
  h' ((mem_connectedComponentIn_circleRemoval_iff hB b' hP hQ hPQ).1
    (he ▸ (mem_connectedComponentIn_circleRemoval_iff hB b hP hQ hPQ).2 h))

/-- The circle-removal map tells the two matchings apart: for every set of base points the
turn-back and a tangle of bumped strands have different images. -/
theorem circleRemoval_turnBack_ne_bumpedStrands {B : Set (FlatTangle 1 1)} (hB : IsBasePoints B)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    circleRemoval hB turnBack ≠ circleRemoval hB (bumpedStrands lam hlam) :=
  circleRemoval_ne_of_mem_of_notMem hB one_zero_mem_markedPoints two_zero_mem_markedPoints
    one_zero_ne_two_zero two_zero_mem_connectedComponentIn_turnBack
    (two_zero_notMem_connectedComponentIn_bumpedStrands lam hlam)

/-- Value: the image of the turn-back is a base point in which the two bottom end points are
joined, and the two top end points are joined. -/
theorem mem_connectedComponentIn_circleRemoval_turnBack {B : Set (FlatTangle 1 1)}
    (hB : IsBasePoints B) :
    ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB turnBack : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) ∧
      ((2 : ℝ), (1 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB turnBack : FlatTangle 1 1).carrier ((1 : ℝ), (1 : ℝ)) :=
  ⟨(mem_connectedComponentIn_circleRemoval_iff hB turnBack one_zero_mem_markedPoints
      two_zero_mem_markedPoints one_zero_ne_two_zero).2 two_zero_mem_connectedComponentIn_turnBack,
    (mem_connectedComponentIn_circleRemoval_iff hB turnBack one_one_mem_markedPoints
      two_one_mem_markedPoints one_one_ne_two_one).2 two_one_mem_connectedComponentIn_turnBack⟩

/-- Value: the image of a tangle of bumped strands is a base point in which each bottom end
point is joined to the top end point above it, and the two bottom end points are not joined. -/
theorem mem_connectedComponentIn_circleRemoval_bumpedStrands {B : Set (FlatTangle 1 1)}
    (hB : IsBasePoints B) (lam : ℝ) (hlam : 1 ≤ lam) :
    ((1 : ℝ), (1 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB (bumpedStrands lam hlam) : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) ∧
      ((2 : ℝ), (1 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB (bumpedStrands lam hlam) : FlatTangle 1 1).carrier ((2 : ℝ), (0 : ℝ)) ∧
      ((2 : ℝ), (0 : ℝ)) ∉ connectedComponentIn
        (circleRemoval hB (bumpedStrands lam hlam) : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) :=
  ⟨(mem_connectedComponentIn_circleRemoval_iff hB _ one_zero_mem_markedPoints
      one_one_mem_markedPoints (zero_ne_one_snd 1 1)).2
        (one_one_mem_connectedComponentIn_bumpedStrands lam hlam),
    (mem_connectedComponentIn_circleRemoval_iff hB _ two_zero_mem_markedPoints
      two_one_mem_markedPoints (zero_ne_one_snd 2 2)).2
        (two_one_mem_connectedComponentIn_bumpedStrands lam hlam),
    fun h => two_zero_notMem_connectedComponentIn_bumpedStrands lam hlam
      ((mem_connectedComponentIn_circleRemoval_iff hB _ one_zero_mem_markedPoints
        two_zero_mem_markedPoints one_zero_ne_two_zero).1 h)⟩

/-- For two bottom and two top end points the circle-removal map is not constant, whatever the
set of base points: it takes a value in which the two bottom end points `(1, 0)` and `(2, 0)`
are joined and a value in which they are not.  So a set of base points is not a single point. -/
theorem exists_circleRemoval_mem_and_notMem {B : Set (FlatTangle 1 1)} (hB : IsBasePoints B) :
    ∃ b b' : FlatTangle 1 1,
      ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB b : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) ∧
      ((2 : ℝ), (0 : ℝ)) ∉ connectedComponentIn
        (circleRemoval hB b' : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) ∧
      circleRemoval hB b ≠ circleRemoval hB b' :=
  ⟨turnBack, bumpedStrands 1 le_rfl, (mem_connectedComponentIn_circleRemoval_turnBack hB).1,
    (mem_connectedComponentIn_circleRemoval_bumpedStrands hB 1 le_rfl).2.2,
    circleRemoval_turnBack_ne_bumpedStrands hB 1 le_rfl⟩

/-- Example with end points and a circle: the turn-back with a circle and the turn-back have the
same image, wherever the circle is. -/
theorem circleRemoval_turnBackWithCircle {B : Set (FlatTangle 1 1)} (hB : IsBasePoints B)
    (c : ℝ) : circleRemoval hB (turnBackWithCircle c) = circleRemoval hB turnBack :=
  circleRemoval_eq_of_withoutCircles_eq hB
    ((withoutCircles_turnBackWithCircle c).trans withoutCircles_turnBack.symm)

/-- Value, with end points and a circle: the image of the turn-back with a circle is a base
point in which the two bottom end points are joined and the two top end points are joined; it
is not the turn-back with a circle, whose circle has been discarded. -/
theorem mem_connectedComponentIn_circleRemoval_turnBackWithCircle {B : Set (FlatTangle 1 1)}
    (hB : IsBasePoints B) (c : ℝ) :
    ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1).carrier ((1 : ℝ), (0 : ℝ)) ∧
      ((2 : ℝ), (1 : ℝ)) ∈ connectedComponentIn
        (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1).carrier ((1 : ℝ), (1 : ℝ)) ∧
      (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1) ≠ turnBackWithCircle c := by
  rw [circleRemoval_turnBackWithCircle hB c]
  refine ⟨(mem_connectedComponentIn_circleRemoval_turnBack hB).1,
    (mem_connectedComponentIn_circleRemoval_turnBack hB).2, fun h => ?_⟩
  have h1 := hB.1 _ (circleRemoval hB turnBack).2
  rw [h, withoutCircles_turnBackWithCircle] at h1
  exact turnBackWithCircle_ne_turnBack c h1.symm

/-- Example with end points and a circle: if the turn-back is a base point, the turn-back with a
circle is sent to it, and so not to itself. -/
theorem circleRemoval_turnBackWithCircle_of_mem {B : Set (FlatTangle 1 1)} (hB : IsBasePoints B)
    (h : turnBack ∈ B) (c : ℝ) :
    (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1) = turnBack ∧
      (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1) ≠ turnBackWithCircle c := by
  have h1 : (circleRemoval hB (turnBackWithCircle c) : FlatTangle 1 1) = turnBack := by
    rw [circleRemoval_turnBackWithCircle hB c]
    exact circleRemoval_of_mem hB h
  exact ⟨h1, fun h2 => turnBackWithCircle_ne_turnBack c (h2.symm.trans h1)⟩

/-- The turn-back with a circle and the bumped strands have different images. -/
theorem circleRemoval_turnBackWithCircle_ne_bumpedStrands {B : Set (FlatTangle 1 1)}
    (hB : IsBasePoints B) (c lam : ℝ) (hlam : 1 ≤ lam) :
    circleRemoval hB (turnBackWithCircle c) ≠ circleRemoval hB (bumpedStrands lam hlam) := by
  rw [circleRemoval_turnBackWithCircle hB c]
  exact circleRemoval_turnBack_ne_bumpedStrands hB lam hlam

/-- There is a set of base points that holds the turn-back and the bumped strands with parameter
`1`; for it the turn-back with a circle is sent to the turn-back and the bumped strands with
parameter `2` to those with parameter `1`. -/
theorem exists_circleRemoval_turnBackWithCircle_bumpedStrands :
    ∃ (B : Set (FlatTangle 1 1)) (hB : IsBasePoints B),
      (circleRemoval hB (turnBackWithCircle 0) : FlatTangle 1 1) = turnBack ∧
      (circleRemoval hB (bumpedStrands 2 one_le_two) : FlatTangle 1 1) =
        bumpedStrands 1 le_rfl := by
  obtain ⟨B, h1, h2, h3⟩ := exists_subset_existsUnique_mem_connectedComponent
    {T : FlatTangle 1 1 | withoutCircles T = T} {turnBack, bumpedStrands 1 le_rfl}
    (by
      rintro T (rfl | rfl)
      exacts [withoutCircles_turnBack, withoutCircles_bumpedStrands 1 le_rfl])
    (by
      rintro P (rfl | rfl) Q (rfl | rfl) hQ
      · rfl
      · exact absurd hQ (bumpedStrands_notMem_connectedComponent_turnBack 1 le_rfl)
      · exact absurd (connectedComponent_eq hQ ▸ mem_connectedComponent)
          (bumpedStrands_notMem_connectedComponent_turnBack 1 le_rfl)
      · rfl)
  have hB : IsBasePoints B := ⟨fun P hP => h2 hP, fun T hT => h3 T hT⟩
  exact ⟨B, hB, (circleRemoval_turnBackWithCircle_of_mem hB (h1 (Or.inl rfl)) 0).1,
    circleRemoval_bumpedStrands hB (h1 (Or.inr rfl)) one_le_two⟩

end TurnBack

end FlatTangleCircleRemovalSanity
