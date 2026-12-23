/-
Tests of the tangles in the strip.
-/
import Canon.Diagram.StripTangle
import Canon.Diagram.Sliced.Sanity
import Canon.Lemmas.Diagram.SlicedColouring
import Canon.Lemmas.Links3.Tangle.BracketOperator

/-!
# Tests of the tangles in the strip

* The moves: rows with vertical strands on their sides, the list of the moves, in which the
  first Reidemeister move does not occur, a move made between other rows, and the numbers of
  end points of the two sides of a move.
* Tangles and their product: every tangle has a diagram, the product of the tangles of two
  diagrams is the tangle of the first diagram on top of the second, and `n` vertical strands are
  the unit.
* The second and third Reidemeister moves: a crossing is invertible, also between other strands,
  the braid relation, the third move with crossings of both kinds, and crossings of different
  strands commute.
* Isotopies of the strip: a maximum and a minimum cancel, which gives the relation
  `e₁ e₂ e₁ = e₁` of the Temperley–Lieb diagrams, and a crossing passes over a maximum, which
  gives the second Reidemeister move for a strand and a maximum.
* Invariants: the parity of the number of crossings and the Fox colourings by integers do not
  change under the moves.  So a curl cannot be removed, the two crossings are different tangles,
  a crossing has infinite order, a maximum above a minimum is not invertible, and the product is
  not commutative.
* The Kauffman bracket: its operators represent the tangles, so a circle cannot be removed.
* The generator `σ₃` of the braids on five strands and the diagram `e₃` on five points.
-/

namespace Diagram

namespace StripTangleSanity

open Sliced StripTangle

/-! ### The moves -/

/-- Rows with vertical strands on their sides: the generator `σ₃` of the braids on five strands
is a crossing with two strands on its left and one on its right, and an empty row with three
strands is a row of three vertical strands. -/
theorem pad_examples :
    pad 2 1 [.crossPos] = [.id, .id, .crossPos, .id] ∧ pad 0 0 [.max, .id] = [.max, .id] ∧
      pad 1 2 [] = [.id, .id, .id] := by
  decide

/-- Vertical strands on the sides of a row add their end points to the end points of the row, at
the top and at the bottom. -/
theorem simpleEnds_pad (l r : ℕ) (s : List Elementary) (b : Bool) :
    simpleEnds (pad l r s) b = l + simpleEnds s b + r := by
  simp [pad, simpleEnds_append, simpleEnds_replicate_id, add_assoc]

/-- The moves other than the changes of heights, one by one. -/
theorem mem_regularMoves_iff {L R : List (List Elementary)} :
    (L, R) ∈ regularMoves ↔
      L = [[]] ∧ R = [] ∨
      L = [[.crossPos], [.crossNeg]] ∧ R = [[.id, .id]] ∨
      L = [[.crossNeg], [.crossPos]] ∧ R = [[.id, .id]] ∨
      L = [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] ∧
        R = [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] ∨
      L = [[.max, .id], [.id, .min]] ∧ R = [[.id]] ∨
      L = [[.id, .max], [.min, .id]] ∧ R = [[.id]] ∨
      L = [[.id, .max], [.crossPos, .id]] ∧ R = [[.max, .id], [.id, .crossNeg]] ∨
      L = [[.id, .max], [.crossNeg, .id]] ∧ R = [[.max, .id], [.id, .crossPos]] := by
  simp [regularMoves]

/-- A row without pieces may be removed. -/
theorem isLocalRegularMove_strands : IsLocalRegularMove [[]] [] :=
  Or.inl (by decide)

/-- The second Reidemeister move, with either crossing above, is a move. -/
theorem isLocalRegularMove_second :
    IsLocalRegularMove [[.crossPos], [.crossNeg]] [[.id, .id]] ∧
      IsLocalRegularMove [[.crossNeg], [.crossPos]] [[.id, .id]] :=
  ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-- The third Reidemeister move, in the form of the braid relation, is a move. -/
theorem isLocalRegularMove_third :
    IsLocalRegularMove [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
      [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  Or.inl (by decide)

/-- A maximum followed by a minimum next to it, on either side, may be straightened. -/
theorem isLocalRegularMove_zigzag :
    IsLocalRegularMove [[.max, .id], [.id, .min]] [[.id]] ∧
      IsLocalRegularMove [[.id, .max], [.min, .id]] [[.id]] :=
  ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-- A crossing under the left end of a maximum may be replaced by the opposite elementary
crossing under its right end. -/
theorem isLocalRegularMove_turn :
    IsLocalRegularMove [[.id, .max], [.crossPos, .id]] [[.max, .id], [.id, .crossNeg]] ∧
      IsLocalRegularMove [[.id, .max], [.crossNeg, .id]] [[.max, .id], [.id, .crossPos]] :=
  ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-- Two rows side by side may be drawn at different heights, either one above the other. -/
theorem isLocalRegularMove_heights (s₁ s₂ : List Elementary) :
    IsLocalRegularMove [s₁ ++ s₂]
        [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
          List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] ∧
      IsLocalRegularMove [s₁ ++ s₂]
        [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
          s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] :=
  ⟨Or.inr ⟨s₁, s₂, rfl, Or.inl rfl⟩, Or.inr ⟨s₁, s₂, rfl, Or.inr rfl⟩⟩

/-- The first Reidemeister move is not among the moves: a curl, with either crossing, is not
replaced by a vertical strand, and neither is a crossing replaced by the opposite crossing. -/
theorem not_isLocalRegularMove_first :
    ¬ IsLocalRegularMove [[.id, .max], [.crossPos, .id], [.id, .min]] [[.id]] ∧
      ¬ IsLocalRegularMove [[.id, .max], [.crossNeg, .id], [.id, .min]] [[.id]] ∧
      ¬ IsLocalRegularMove [[.crossPos]] [[.crossNeg]] := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨s₁, s₂, h, -⟩)
    · exact absurd h (by decide)
    · simp at h
  · rintro (h | ⟨s₁, s₂, h, -⟩)
    · exact absurd h (by decide)
    · simp at h
  · rintro (h | ⟨s₁, s₂, -, h | h⟩)
    · exact absurd h (by decide)
    · simp at h
    · simp at h

/-- A move drawn on the strands that take part is a move. -/
theorem isRegularMove_of_local {L R : List (List Elementary)} (h : IsLocalRegularMove L R) :
    IsRegularMove L R := by
  have h₀ : pad 0 0 = id := funext fun s => by simp [pad]
  exact ⟨[], [], L, R, 0, 0, h, by simp [h₀], by simp [h₀]⟩

/-- The second Reidemeister move on the second and third of three strands, under a row with a
crossing of the first two: the rows above and below stay, and the first strand stays. -/
theorem isRegularMove_example :
    IsRegularMove [[.crossPos, .id], [.id, .crossPos], [.id, .crossNeg]]
      [[.crossPos, .id], [.id, .id, .id]] :=
  ⟨[[.crossPos, .id]], [], _, _, 1, 0, isLocalRegularMove_second.1, by decide, by decide⟩

/-- The two sides of a move drawn on the strands that take part have the same numbers of end
points: when the first side is a tangle diagram, so is the second, with the same numbers. -/
theorem IsLocalRegularMove.isSliced {L R : List (List Elementary)} (h : IsLocalRegularMove L R)
    {b t : ℕ} (hL : IsSliced L b t) : IsSliced R b t := by
  have key : ∀ p ∈ regularMoves, p.1 ≠ [] ∧
      ∃ b' ≤ 3, ∃ t' ≤ 3, IsSliced p.1 b' t' ∧ IsSliced p.2 b' t' := by
    decide
  rcases h with h | ⟨s₁, s₂, rfl, rfl | rfl⟩
  · obtain ⟨hne, b', -, t', -, h₁, h₂⟩ := key _ h
    obtain ⟨rfl, rfl⟩ := IsSliced.unique hne hL h₁
    exact h₂
  · obtain ⟨h₁, h₂⟩ := hL
    have h₂' : b = simpleEnds (s₁ ++ s₂) false := h₂
    rw [simpleEnds_append] at h₁ h₂'
    have := (isSliced_move_zero s₁ s₂).1
    rwa [h₁, ← h₂'] at this
  · obtain ⟨h₁, h₂⟩ := hL
    have h₂' : b = simpleEnds (s₁ ++ s₂) false := h₂
    rw [simpleEnds_append] at h₁ h₂'
    have := (isSliced_move_zero s₁ s₂).2
    rwa [h₁, ← h₂'] at this

/-! ### Tangles and their product -/

/-- Every tangle is the tangle of a tangle diagram. -/
theorem exists_mk {n : ℕ} (x : StripTangle n) :
    ∃ (w : List (List Elementary)) (hw : IsSliced w n n), x = mk w hw :=
  Quotient.inductionOn x fun a => ⟨a.1, a.2, rfl⟩

/-- The product of the tangles of two diagrams is the tangle of the first diagram placed on top
of the second one. -/
theorem mk_mul_mk {n : ℕ} (a b : List (List Elementary)) (ha : IsSliced a n n)
    (hb : IsSliced b n n) : mk a ha * mk b hb = mk (a ++ b) (isSliced_stack ha hb) :=
  rfl

/-- The unit is the tangle of the diagram without rows. -/
theorem one_eq_mk (n : ℕ) : (1 : StripTangle n) = mk [] rfl :=
  rfl

/-- Two tangle diagrams that differ by a move give the same tangle. -/
theorem mk_eq_of_isRegularMove {n : ℕ} {w w' : List (List Elementary)} (h : IsRegularMove w w')
    (hw : IsSliced w n n) (hw' : IsSliced w' n n) : mk w hw = mk w' hw' :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- Two tangle diagrams that differ by a move made between the rows `u` and `v`, with `l`
vertical strands on the left and `r` on the right, give the same tangle. -/
theorem mk_eq_of_local {n : ℕ} {L R : List (List Elementary)} (h : IsLocalRegularMove L R)
    (u v : List (List Elementary)) (l r : ℕ) (hw : IsSliced (u ++ L.map (pad l r) ++ v) n n)
    (hw' : IsSliced (u ++ R.map (pad l r) ++ v) n n) :
    mk (u ++ L.map (pad l r) ++ v) hw = mk (u ++ R.map (pad l r) ++ v) hw' :=
  mk_eq_of_isRegularMove ⟨u, v, L, R, l, r, h, rfl, rfl⟩ hw hw'

/-- A row of `n` vertical strands is a tangle diagram with `n` end points on each line. -/
theorem isSliced_replicate_id (n : ℕ) : IsSliced [List.replicate n Elementary.id] n n := by
  simp [IsSliced, simpleEnds_replicate_id]

/-- The tangle of `n` vertical strands is the unit. -/
theorem mk_replicate_id (n : ℕ) :
    mk [List.replicate n Elementary.id] (isSliced_replicate_id n) = 1 :=
  mk_eq_of_isRegularMove ⟨[], [], [[]], [], n, 0, isLocalRegularMove_strands, by simp [pad], rfl⟩
    _ _

/-! ### The second and third Reidemeister moves -/

/-- Two opposite crossings of the same two strands, one above the other in either order, are
the tangle of two vertical strands. -/
theorem mk_second :
    mk [[.crossPos], [.crossNeg]] (by decide) = (1 : StripTangle 2) ∧
      mk [[.crossNeg], [.crossPos]] (by decide) = (1 : StripTangle 2) :=
  ⟨(mk_eq_of_local isLocalRegularMove_second.1 [] [] 0 0 (by decide) (by decide)).trans
      (mk_replicate_id 2),
    (mk_eq_of_local isLocalRegularMove_second.2 [] [] 0 0 (by decide) (by decide)).trans
      (mk_replicate_id 2)⟩

/-- A crossing is an invertible tangle, with the opposite crossing as its inverse. -/
theorem isUnit_mk_crossPos : IsUnit (mk [[.crossPos]] (by decide) : StripTangle 2) :=
  isUnit_iff_exists.2 ⟨mk [[.crossNeg]] (by decide), mk_second.1, mk_second.2⟩

/-- A crossing between `l` vertical strands on its left and `r` on its right, with the opposite
crossing of the same strands under it, is a tangle diagram. -/
theorem isSliced_pad_cross (l r : ℕ) :
    IsSliced [pad l r [.crossPos], pad l r [.crossNeg]] (l + 2 + r) (l + 2 + r) := by
  have h : ∀ b, simpleEnds [Elementary.crossPos] b = 2 ∧
      simpleEnds [Elementary.crossNeg] b = 2 := by
    decide
  simp [IsSliced, simpleEnds_pad, h]

/-- The second Reidemeister move between other strands: a crossing of two neighbouring strands
among `l + 2 + r` strands, above the opposite crossing of the same strands, is the unit. -/
theorem mk_second_pad (l r : ℕ) :
    mk [pad l r [.crossPos], pad l r [.crossNeg]] (isSliced_pad_cross l r) = 1 := by
  have h₀ : pad l r [Elementary.id, Elementary.id] = List.replicate (l + 2 + r) Elementary.id := by
    rw [pad, List.replicate_add, List.replicate_add]
    rfl
  have h : [List.replicate (l + 2 + r) Elementary.id] =
      [] ++ [[Elementary.id, Elementary.id]].map (pad l r) ++ [] := by
    rw [← h₀]
    rfl
  refine (mk_eq_of_isRegularMove ⟨[], [], _, _, l, r, isLocalRegularMove_second.1, rfl, h⟩ _
    (isSliced_replicate_id _)).trans (mk_replicate_id _)

/-- The braid relation, the third Reidemeister move on three strands. -/
theorem mk_third :
    mk [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] (by decide) =
      (mk [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] (by decide) : StripTangle 3) :=
  mk_eq_of_local isLocalRegularMove_third [] [] 0 0 (by decide) (by decide)

/-- The braid relation between the tangles `σ₁` and `σ₂` of a crossing of the first two and of
the last two of three strands: `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem mk_braid_relation :
    mk [[.crossPos, .id]] (by decide) * mk [[.id, .crossPos]] (by decide) *
        mk [[.crossPos, .id]] (by decide) =
      (mk [[.id, .crossPos]] (by decide) * mk [[.crossPos, .id]] (by decide) *
        mk [[.id, .crossPos]] (by decide) : StripTangle 3) :=
  mk_third

/-- Crossings of different strands commute: on four strands `σ₁ σ₃ = σ₃ σ₁`, both being the
tangle of the two crossings drawn side by side. -/
theorem mk_far_commute :
    mk [[.crossPos, .id, .id]] (by decide) * mk [[.id, .id, .crossPos]] (by decide) =
        (mk [[.crossPos, .crossPos]] (by decide) : StripTangle 4) ∧
      mk [[.id, .id, .crossPos]] (by decide) * mk [[.crossPos, .id, .id]] (by decide) =
        (mk [[.crossPos, .crossPos]] (by decide) : StripTangle 4) :=
  ⟨(mk_eq_of_local (isLocalRegularMove_heights [.crossPos] [.crossPos]).1 [] [] 0 0
      (by decide) (by decide)).symm,
    (mk_eq_of_local (isLocalRegularMove_heights [.crossPos] [.crossPos]).2 [] [] 0 0
      (by decide) (by decide)).symm⟩

/-- The third Reidemeister move with crossings of both kinds follows from the braid relation and
the second move: `σ₂⁻¹ σ₁ σ₂ = σ₁ σ₂ σ₁⁻¹` on three strands. -/
theorem mk_third_mixed :
    mk [[.id, .crossNeg], [.crossPos, .id], [.id, .crossPos]] (by decide) =
      (mk [[.crossPos, .id], [.id, .crossPos], [.crossNeg, .id]] (by decide) : StripTangle 3) := by
  have ha : mk [[.crossPos, .id]] (by decide) * mk [[.crossNeg, .id]] (by decide) =
      (1 : StripTangle 3) := mk_second_pad 0 1
  have hb : mk [[.id, .crossNeg]] (by decide) * mk [[.id, .crossPos]] (by decide) =
      (1 : StripTangle 3) :=
    (mk_eq_of_local isLocalRegularMove_second.2 [] [] 1 0 (by decide) (by decide)).trans
      (mk_replicate_id 3)
  have h := mk_braid_relation
  calc mk [[.id, .crossNeg], [.crossPos, .id], [.id, .crossPos]] (by decide)
      = mk [[.id, .crossNeg]] (by decide) * mk [[.crossPos, .id]] (by decide) *
          mk [[.id, .crossPos]] (by decide) *
          (mk [[.crossPos, .id]] (by decide) * mk [[.crossNeg, .id]] (by decide)) := by
        rw [ha, mul_one]
        rfl
    _ = mk [[.id, .crossNeg]] (by decide) *
          (mk [[.crossPos, .id]] (by decide) * mk [[.id, .crossPos]] (by decide) *
            mk [[.crossPos, .id]] (by decide)) * mk [[.crossNeg, .id]] (by decide) := by
        simp only [mul_assoc]
    _ = mk [[.id, .crossNeg]] (by decide) * mk [[.id, .crossPos]] (by decide) *
          mk [[.crossPos, .id]] (by decide) * mk [[.id, .crossPos]] (by decide) *
          mk [[.crossNeg, .id]] (by decide) := by
        rw [h]
        simp only [mul_assoc]
    _ = mk [[.crossPos, .id], [.id, .crossPos], [.crossNeg, .id]] (by decide) := by
        rw [hb, one_mul]
        rfl

/-! ### Isotopies of the strip -/

/-- A maximum followed by a minimum next to it, on either side, is the tangle of one vertical
strand. -/
theorem mk_zigzag :
    mk [[.max, .id], [.id, .min]] (by decide) = (1 : StripTangle 1) ∧
      mk [[.id, .max], [.min, .id]] (by decide) = (1 : StripTangle 1) :=
  ⟨(mk_eq_of_local isLocalRegularMove_zigzag.1 [] [] 0 0 (by decide) (by decide)).trans
      (mk_replicate_id 1),
    (mk_eq_of_local isLocalRegularMove_zigzag.2 [] [] 0 0 (by decide) (by decide)).trans
      (mk_replicate_id 1)⟩

/-- The relation `e₁ e₂ e₁ = e₁` of the Temperley–Lieb diagrams on three points, where `eᵢ` is a
minimum above a maximum in the places `i` and `i + 1`: the two zigzags between the three
factors are straightened and the rows of vertical strands removed. -/
theorem mk_temperleyLieb :
    mk [[.min, .id], [.max, .id]] (by decide) * mk [[.id, .min], [.id, .max]] (by decide) *
        mk [[.min, .id], [.max, .id]] (by decide) =
      (mk [[.min, .id], [.max, .id]] (by decide) : StripTangle 3) :=
  (mk_eq_of_local isLocalRegularMove_zigzag.1 [[.min, .id]]
      [[.id, .max], [.min, .id], [.max, .id]] 0 0 (by decide) (by decide)).trans <|
    (mk_eq_of_local isLocalRegularMove_zigzag.2 [[.min, .id], [.id]] [[.max, .id]] 0 0
      (by decide) (by decide)).trans <|
    (mk_eq_of_local isLocalRegularMove_strands [[.min, .id]] [[.id], [.max, .id]] 1 0
      (by decide) (by decide)).trans <|
    mk_eq_of_local isLocalRegularMove_strands [[.min, .id]] [[.max, .id]] 1 0
      (by decide) (by decide)

/-- A crossing passes over a maximum and becomes the opposite elementary crossing: under a
minimum and a maximum on three strands, the crossing `crossPos` of the first two strands is the
crossing `crossNeg` of the last two, and the same with the two crossings exchanged. -/
theorem mk_turn :
    mk [[.id, .min], [.id, .max], [.crossPos, .id]] (by decide) =
        (mk [[.id, .min], [.max, .id], [.id, .crossNeg]] (by decide) : StripTangle 3) ∧
      mk [[.id, .min], [.id, .max], [.crossNeg, .id]] (by decide) =
        (mk [[.id, .min], [.max, .id], [.id, .crossPos]] (by decide) : StripTangle 3) :=
  ⟨mk_eq_of_local isLocalRegularMove_turn.1 [[.id, .min]] [] 0 0 (by decide) (by decide),
    mk_eq_of_local isLocalRegularMove_turn.2 [[.id, .min]] [] 0 0 (by decide) (by decide)⟩

/-- The second Reidemeister move for a strand and a maximum follows: a strand that crosses both
ends of a maximum from the same side is pulled off it.  The crossing under the left end is passed
over the maximum, where it cancels the crossing under the right end. -/
theorem mk_second_max :
    mk [[.id, .min], [.id, .max], [.crossPos, .id], [.id, .crossPos]] (by decide) =
      (mk [[.id, .min], [.max, .id]] (by decide) : StripTangle 3) :=
  (mk_eq_of_local isLocalRegularMove_turn.1 [[.id, .min]] [[.id, .crossPos]] 0 0
      (by decide) (by decide)).trans <|
    (mk_eq_of_local isLocalRegularMove_second.2 [[.id, .min], [.max, .id]] [] 1 0
      (by decide) (by decide)).trans <|
    mk_eq_of_local isLocalRegularMove_strands [[.id, .min], [.max, .id]] [] 3 0
      (by decide) (by decide)

/-! ### The parity of the number of crossings -/

/-- The two sides of a move have numbers of crossings of the same parity. -/
theorem IsLocalRegularMove.crossingNumber_mod {L R : List (List Elementary)}
    (h : IsLocalRegularMove L R) : crossingNumber L % 2 = crossingNumber R % 2 := by
  have key : ∀ p ∈ regularMoves, crossingNumber p.1 % 2 = crossingNumber p.2 % 2 := by
    decide
  rcases h with h | ⟨s₁, s₂, rfl, rfl | rfl⟩
  · exact key _ h
  · rw [crossingNumber_heights]
  · rw [crossingNumber_heights']

/-- A move does not change the parity of the number of crossings of a word. -/
theorem IsRegularMove.crossingNumber_mod {w w' : List (List Elementary)}
    (h : IsRegularMove w w') : crossingNumber w % 2 = crossingNumber w' % 2 := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  have h := IsLocalRegularMove.crossingNumber_mod hm
  have hL : crossingNumber (L.map (pad l r)) = crossingNumber L := crossingNumber_map_pad L l r
  have hR : crossingNumber (R.map (pad l r)) = crossingNumber R := crossingNumber_map_pad R l r
  simp only [crossingNumber_append]
  omega

/-- The parity of the number of crossings is an invariant of tangles. -/
theorem crossingNumber_mod_of_mk_eq {n : ℕ} {w w' : List (List Elementary)}
    {hw : IsSliced w n n} {hw' : IsSliced w' n n} (h : mk w hw = mk w' hw') :
    crossingNumber w % 2 = crossingNumber w' % 2 := by
  have key : ∀ a b : {w : List (List Elementary) // IsSliced w n n},
      (regularSetoid n).r a b → crossingNumber a.1 % 2 = crossingNumber b.1 % 2 := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact IsRegularMove.crossingNumber_mod hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (Quotient.exact h)

/-- The first Reidemeister move is not permitted: a vertical strand with a curl, with either
crossing, is not the tangle of a vertical strand. -/
theorem mk_curl_ne_one :
    mk [[.id, .max], [.crossPos, .id], [.id, .min]] (by decide) ≠ (1 : StripTangle 1) ∧
      mk [[.id, .max], [.crossNeg, .id], [.id, .min]] (by decide) ≠ (1 : StripTangle 1) :=
  ⟨fun h => absurd (crossingNumber_mod_of_mk_eq h) (by decide),
    fun h => absurd (crossingNumber_mod_of_mk_eq h) (by decide)⟩

/-! ### Colourings -/

/-- A move does not change the Fox colourings of a tangle diagram with given colours at the top
and at the bottom. -/
theorem IsRegularMove.isColouring_iff {w w' : List (List Elementary)} {b' t' : ℕ}
    (h : IsRegularMove w w') (hw : IsSliced w b' t') {t : List ℤ} (ht : t.length = t')
    (b : List ℤ) : IsColouring w t b ↔ IsColouring w' t b := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  rcases hm with hm | ⟨s₁, s₂, rfl, rfl | rfl⟩
  · rcases mem_regularMoves_iff.1 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [List.map_nil, List.append_nil]
      exact isColouring_strands hw ht b
    · exact isColouring_replace (by simp) (by simp) isColouring_second u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_second' u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_third u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_zigzag u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_zigzag' u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_turn u v l r t b
    · exact isColouring_replace (by simp) (by simp) isColouring_turn' u v l r t b
  · exact isColouring_replace (by simp) (by simp) (isColouring_heights s₁ s₂) u v l r t b
  · exact isColouring_replace (by simp) (by simp) (isColouring_heights' s₁ s₂) u v l r t b

/-- The Fox colourings by integers with given colours on the end points are an invariant of
tangles. -/
theorem isColouring_iff_of_mk_eq {n : ℕ} {w w' : List (List Elementary)} {hw : IsSliced w n n}
    {hw' : IsSliced w' n n} (h : mk w hw = mk w' hw') {t : List ℤ} (ht : t.length = n)
    (b : List ℤ) : IsColouring w t b ↔ IsColouring w' t b := by
  have key : ∀ a c : {w : List (List Elementary) // IsSliced w n n},
      (regularSetoid n).r a c → (IsColouring a.1 t b ↔ IsColouring c.1 t b) := by
    intro a c hac
    induction hac with
    | rel x y hxy => exact IsRegularMove.isColouring_iff hxy x.2 ht b
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (Quotient.exact h)

/-- The colourings of the two crossings: with the colours `0` and `1` at the top, the crossing
`crossPos` has the colours `1` and `2` at the bottom and the crossing `crossNeg` the colours
`-1` and `0`. -/
theorem isColouring_cross (b : List ℤ) :
    (IsColouring [[.crossPos]] [0, 1] b ↔ b = [1, 2]) ∧
      (IsColouring [[.crossNeg]] [0, 1] b ↔ b = [-1, 0]) := by
  simp [IsColouring, IsRowColouring, IsPieceColouring, eq_comm]

/-- The two crossings are different tangles. -/
theorem mk_crossPos_ne_mk_crossNeg :
    mk [[.crossPos]] (by decide) ≠ (mk [[.crossNeg]] (by decide) : StripTangle 2) := by
  intro h
  have h' := (isColouring_iff_of_mk_eq h (t := [0, 1]) rfl [1, 2]).1
    ((isColouring_cross _).1.2 rfl)
  simpa using (isColouring_cross _).2.1 h'

/-- Two equal crossings of the same two strands do not cancel. -/
theorem mk_cross_cross_ne_one :
    mk [[.crossPos], [.crossPos]] (by decide) ≠ (1 : StripTangle 2) := by
  intro h
  have h' := (isColouring_iff_of_mk_eq h (t := [0, 1]) rfl [0, 1]).2 rfl
  simp [IsColouring, IsRowColouring, IsPieceColouring] at h'

/-- The colourings of `k` crossings `crossPos` of the same two strands one above the other: the
colours `x` and `x + 1` at the top give the colours `x + k` and `x + k + 1` at the bottom. -/
theorem isColouring_replicate_cross (k : ℕ) (x : ℤ) (b : List ℤ) :
    IsColouring (List.replicate k [Elementary.crossPos]) [x, x + 1] b ↔
      b = [x + k, x + k + 1] := by
  induction k generalizing x with
  | zero => simp [IsColouring, eq_comm]
  | succ k ih =>
    have h : ∀ m : List ℤ, IsRowColouring [Elementary.crossPos] [x, x + 1] m ↔
        m = [x + 1, x + 1 + 1] := by
      intro m
      simp [IsRowColouring, IsPieceColouring]
      constructor
      · rintro rfl
        ring_nf
      · rintro rfl
        ring_nf
    simp only [List.replicate_succ, IsColouring, h, exists_eq_left, ih]
    push_cast
    ring_nf

/-- Crossings `crossPos` of the same two strands one above the other form a tangle diagram. -/
theorem isSliced_replicate_cross (k : ℕ) :
    IsSliced (List.replicate k [Elementary.crossPos]) 2 2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl, ih⟩

/-- A crossing has infinite order: `k ≥ 1` crossings `crossPos` of two strands, one above the
other, are not the tangle of two vertical strands. -/
theorem mk_replicate_cross_ne_one (k : ℕ) (hk : 0 < k) :
    mk (List.replicate k [Elementary.crossPos]) (isSliced_replicate_cross k) ≠ 1 := by
  intro h
  have h' := (isColouring_iff_of_mk_eq h (t := [0, 0 + 1]) rfl [0, 0 + 1]).2 rfl
  rw [isColouring_replicate_cross] at h'
  simp only [List.cons.injEq, zero_add, and_true] at h'
  have : (k : ℤ) = 0 := by omega
  omega

/-- A minimum above a maximum, the diagram `e₁` of the Temperley–Lieb diagrams on two points, is
not the unit, and it is not invertible: its two top end points have the same colour in every
colouring, also when another diagram is put under it. -/
theorem not_isUnit_mk_min_max :
    mk [[.min], [.max]] (by decide) ≠ (1 : StripTangle 2) ∧
      ¬ IsUnit (mk [[.min], [.max]] (by decide) : StripTangle 2) := by
  have key : ∀ x : StripTangle 2, mk [[.min], [.max]] (by decide) * x ≠ 1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := exists_mk x
    have hx' : mk ([[Elementary.min], [Elementary.max]] ++ w) (isSliced_stack (by decide) hw) =
        mk [] rfl := hx
    have h' := (isColouring_iff_of_mk_eq hx' (t := [0, 1]) rfl [0, 1]).2 rfl
    simp [IsColouring, IsRowColouring, IsPieceColouring] at h'
  refine ⟨fun h => key 1 (by rw [mul_one]; exact h), fun h => ?_⟩
  obtain ⟨x, hx⟩ := h.exists_right_inv
  exact key x hx

/-- The product is not commutative, and the first factor is the one on top: for the diagrams
`e₁` and `e₂` on three points, `e₁ e₂` is the tangle of `e₁` drawn above `e₂`, in which the first
two top end points are joined, and it is not `e₂ e₁`, in which the last two are. -/
theorem mk_mul_mk_example :
    mk [[.min, .id], [.max, .id]] (by decide) * mk [[.id, .min], [.id, .max]] (by decide) =
        (mk [[.min, .id], [.max, .id], [.id, .min], [.id, .max]] (by decide) : StripTangle 3) ∧
      mk [[.min, .id], [.max, .id]] (by decide) * mk [[.id, .min], [.id, .max]] (by decide) ≠
        (mk [[.id, .min], [.id, .max]] (by decide) * mk [[.min, .id], [.max, .id]] (by decide) :
          StripTangle 3) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := (isColouring_iff_of_mk_eq
    (w := [[.min, .id], [.max, .id], [.id, .min], [.id, .max]])
    (w' := [[.id, .min], [.id, .max], [.min, .id], [.max, .id]]) h
    (t := [0, 0, 1]) rfl [1, 0, 0]).1 (by simp [IsColouring, IsRowColouring, IsPieceColouring])
  simp [IsColouring, IsRowColouring, IsPieceColouring] at h'

/-- When a crossing passes over a maximum it does not stay the same elementary crossing. -/
theorem mk_turn_ne :
    mk [[.id, .min], [.id, .max], [.crossPos, .id]] (by decide) ≠
      (mk [[.id, .min], [.max, .id], [.id, .crossPos]] (by decide) : StripTangle 3) := by
  intro h
  have h' := (isColouring_iff_of_mk_eq h (t := [0, 0, 0]) rfl [1, 2, 1]).1
    (by simp [IsColouring, IsRowColouring, IsPieceColouring])
  simp [IsColouring, IsRowColouring, IsPieceColouring] at h'

/-- The same in terms of the product: under the diagram with a minimum above a maximum of the
last two of three strands, the crossing `σ₁` of the first two strands passes over the maximum and
becomes the crossing `crossNeg` of the last two strands, the inverse of `σ₂`, and not `σ₂`. -/
theorem mk_turn_mul :
    mk [[.id, .min], [.id, .max]] (by decide) * mk [[.crossPos, .id]] (by decide) =
        (mk [[.id, .min], [.max, .id]] (by decide) * mk [[.id, .crossNeg]] (by decide) :
          StripTangle 3) ∧
      mk [[.id, .min], [.id, .max]] (by decide) * mk [[.crossPos, .id]] (by decide) ≠
        (mk [[.id, .min], [.max, .id]] (by decide) * mk [[.id, .crossPos]] (by decide) :
          StripTangle 3) :=
  ⟨mk_turn.1, mk_turn_ne⟩

/-- The three crossings of the third Reidemeister move are of the same kind: with the last
crossing of one side replaced by the opposite crossing the two sides are different tangles. -/
theorem mk_third_ne :
    mk [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] (by decide) ≠
      (mk [[.id, .crossPos], [.crossPos, .id], [.id, .crossNeg]] (by decide) : StripTangle 3) := by
  intro h
  have h' := (isColouring_iff_of_mk_eq h (t := [0, 1, 0]) rfl [0, -1, -2]).1
    (by simp [IsColouring, IsRowColouring, IsPieceColouring])
  simp [IsColouring, IsRowColouring, IsPieceColouring] at h'

/-- The same in terms of the product: the braid relation holds between three crossings of the
same kind only, and `σ₁ σ₂ σ₁` is not `σ₂ σ₁ σ₂⁻¹`. -/
theorem mk_braid_relation_ne :
    mk [[.crossPos, .id]] (by decide) * mk [[.id, .crossPos]] (by decide) *
        mk [[.crossPos, .id]] (by decide) ≠
      (mk [[.id, .crossPos]] (by decide) * mk [[.crossPos, .id]] (by decide) *
        mk [[.id, .crossNeg]] (by decide) : StripTangle 3) :=
  mk_third_ne

/-! ### The Kauffman bracket -/

open Published3.BracketOperator in
/-- The operators of the Kauffman bracket represent the tangles. -/
def bracket {R : Type*} [CommRing R] (A : Rˣ) (n : ℕ) :
    StripTangle n →* Module.End R (Space R) where
  toFun := Quotient.lift (fun a => word A a.1) fun a b h => by
    induction h with
    | rel x y h =>
      obtain ⟨u, v, L, M, l, r, hm, hx, hy⟩ := h
      simp only [hx, hy, word_append, word_map_pad, word_eq_of_isLocalRegularMove A hm]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun a b => word_append A a.1 b.1

/-- The bracket of a circle is `-A² - A⁻²`. -/
theorem bracket_circle {R : Type*} [CommRing R] (A : Rˣ) :
    bracket A 0 (mk [[.max], [.min]] (by decide)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 1 :=
  Published3.BracketOperator.cap_mul_cup A

/-- Different numbers of circles are different tangles. -/
theorem circle_pow_injective :
    Function.Injective fun k : ℕ => (mk [[.max], [.min]] (by decide) : StripTangle 0) ^ k := by
  intro k l h
  have h1 := congrArg (bracket (1 : ℤˣ) 0) h
  simp only [map_pow, bracket_circle, smul_pow, one_pow] at h1
  have h2 : (-2 : ℤ) ^ k * 1 = (-2) ^ l * 1 :=
    congrFun (LinearMap.congr_fun h1 fun _ => 1) (Stream'.const true)
  simpa using congrArg Int.natAbs h2

/-! ### The braid `σ₃` on five strands and the diagram `e₃` on five points -/

/-- The generator `σ₃` of the braids on five strands, drawn as a tangle diagram: a crossing of
the third and the fourth strand. -/
def sigma₃ : StripTangle 5 :=
  mk [pad 2 1 [.crossPos]] (by decide)

/-- The diagram `e₃` of the Temperley–Lieb diagrams on five points: the third and the fourth
point are joined at the top and at the bottom, and the other three strands are vertical. -/
def e₃ : StripTangle 5 :=
  mk [pad 2 1 [.min], pad 2 1 [.max]] (by decide)

/-- The rows of `σ₃` and of `e₃`. -/
theorem sigma₃_e₃_eq :
    sigma₃ = mk [[.id, .id, .crossPos, .id]] (by decide) ∧
      e₃ = mk [[.id, .id, .min, .id], [.id, .id, .max, .id]] (by decide) :=
  ⟨rfl, rfl⟩

/-- The braid `σ₃` is invertible: its inverse is the crossing `crossNeg` of the same strands. -/
theorem isUnit_sigma₃ : IsUnit sigma₃ :=
  isUnit_iff_exists.2 ⟨mk [pad 2 1 [.crossNeg]] (by decide),
    (mk_eq_of_local isLocalRegularMove_second.1 [] [] 2 1 (by decide) (by decide)).trans
      (mk_replicate_id 5),
    (mk_eq_of_local isLocalRegularMove_second.2 [] [] 2 1 (by decide) (by decide)).trans
      (mk_replicate_id 5)⟩

/-- The diagram `e₃` is not invertible, and the braid `σ₃` is not the unit. -/
theorem not_isUnit_e₃ : ¬ IsUnit e₃ ∧ sigma₃ ≠ 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_right_inv
    obtain ⟨w, hw, rfl⟩ := exists_mk x
    have hx' : mk ([[Elementary.id, Elementary.id, Elementary.min, Elementary.id],
        [Elementary.id, Elementary.id, Elementary.max, Elementary.id]] ++ w)
        (isSliced_stack (by decide) hw) = mk [] rfl := hx
    have h' := (isColouring_iff_of_mk_eq hx' (t := [0, 0, 0, 1, 0]) rfl [0, 0, 0, 1, 0]).2 rfl
    simp [IsColouring, IsRowColouring, IsPieceColouring] at h'
  · intro h
    have hx' : mk [[Elementary.id, Elementary.id, Elementary.crossPos, Elementary.id]]
        (by decide) = (mk [] rfl : StripTangle 5) := h
    have h' := (isColouring_iff_of_mk_eq hx' (t := [0, 0, 0, 1, 0]) rfl [0, 0, 0, 1, 0]).2 rfl
    simp [IsColouring, IsRowColouring, IsPieceColouring] at h'

/-- The product `σ₃ e₃` is the diagram `e₃` with a curl on its upper arc, and the curl cannot be
removed: `σ₃ e₃ ≠ e₃`, and in the same way `e₃ σ₃ ≠ e₃`. -/
theorem sigma₃_mul_e₃_ne :
    sigma₃ * e₃ =
        mk [[.id, .id, .crossPos, .id], [.id, .id, .min, .id], [.id, .id, .max, .id]]
          (by decide) ∧
      sigma₃ * e₃ ≠ e₃ ∧ e₃ * sigma₃ ≠ e₃ :=
  ⟨rfl, fun h => absurd (crossingNumber_mod_of_mk_eq h) (by decide),
    fun h => absurd (crossingNumber_mod_of_mk_eq h) (by decide)⟩

/-- The square of the diagram `e₃` is `e₃` with a circle, and the circle cannot be removed. -/
theorem e₃_mul_e₃_ne : e₃ * e₃ ≠ e₃ := by
  intro h
  have h1 := congrArg (bracket (1 : ℤˣ) 5) h
  have h2 := congrFun (LinearMap.congr_fun h1 fun t => if t.get 2 then 0 else 1)
    (.cons true (.cons true (.cons true (.cons false (.const true)))))
  revert h2
  decide

/-! ### Words that are not tangle diagrams of the strip -/

/-- A single maximum is not a tangle diagram with the same number of end points on the two
lines, and neither is a crossing with a strand missing under it. -/
theorem not_isSliced_examples (n : ℕ) :
    ¬ IsSliced [[.max]] n n ∧ ¬ IsSliced [[.crossPos, .id], [.crossNeg]] n n := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : 0 = n := h₁
    have h₂' : n = 2 := h₂
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact absurd h₂ (by decide)

end StripTangleSanity

end Diagram
