import Canon.ChordDiagram.GeneralizedFourTerm
import Canon.Lemmas.ChordDiagram.GeneralizedFourTerm
import Canon.Lemmas.ChordDiagram.CrossWeight
import Mathlib.Tactic

/-!
# Tests for the generalized four-term relations

The generalized four-term relations hold in the space of chord diagrams and contain the four-term
relations, so that they span the same submodule (`generalizedFourTerm_eq_fourTerm`). In terms of
words the relation reads `D₁⁻ + D₂⁻ = D₁⁺ + D₂⁺` for two stretches that are closed together, and
`D_before = D_after` for one closed stretch. Examples with three and with four chords are given,
and a configuration whose arc is not closed, for which the identity fails.
-/

noncomputable section

namespace ChordDiagram

namespace GeneralizedFourTermSanity

open Finsupp

/-! ### Stretches of a word -/

/-- The stretch of `5 6 7 8 9` from place one to place three is `6 7`. -/
theorem stretch_one_three : stretch [5, 6, 7, 8, 9] 1 3 = [6, 7] := by decide

/-- The stretch from the start of a word to its end is the word. -/
theorem stretch_zero_length : stretch [5, 6, 7] 0 3 = [5, 6, 7] := by decide

/-- A stretch that ends where it begins has no letter. -/
theorem stretch_two_two : stretch [5, 6, 7, 8, 9] 2 2 = [] := by decide

/-- A stretch of length one is the letter at its place. -/
theorem stretch_three_four : stretch [5, 6, 7, 8, 9] 3 4 = [8] := by decide

/-- The number of letters of a stretch inside the word. -/
theorem length_stretch (l : List ℕ) {i j : ℕ} (hj : j ≤ l.length) :
    (stretch l i j).length = j - i :=
  length_drop_take l hj

/-- The stretch that begins behind `x` and has the length of `u` in the word `x ++ u ++ y`. -/
theorem stretch_middle (x u y : List ℕ) :
    stretch (x ++ (u ++ y)) x.length (x.length + u.length) = u :=
  stretch_append x u y

/-! ### The relations hold modulo the four-term relations -/

variable (R : Type*) [CommRing R]

/-- Both identities hold in the quotient by the four-term relations: every generalized four-term
combination is a combination of four-term relations. -/
theorem generalizedFourTerm_le : generalizedFourTerm R ≤ fourTerm R 1 :=
  generalizedFourTerm_le_fourTerm R

/-- When each arc is one foot of the same chord, the generalized relation is the four-term
relation: the four-term relations are among the generalized ones. -/
theorem fourTerm_le : fourTerm R 1 ≤ generalizedFourTerm R :=
  fourTerm_le_generalizedFourTerm R

/-- Link: the generalized four-term relations span the submodule of the four-term relations. -/
theorem generalizedFourTerm_eq : generalizedFourTerm R = fourTerm R 1 :=
  generalizedFourTerm_eq_fourTerm R

/-- A generalized four-term combination maps to zero in the space of chord diagrams. -/
theorem mkQ_eq_zero_of_mem {x : OnCircles 1 →₀ R} (hx : x ∈ generalizedFourTerm R) :
    Space.mkQ R 1 x = 0 :=
  (Space.mkQ_eq_zero_iff R).mpr (generalizedFourTerm_le_fourTerm R hx)

/-- The space of chord diagrams on a circle is the quotient of the free module on the diagrams by
the generalized four-term relations: an element maps to zero in it exactly when it is a
combination of generalized four-term relations. -/
theorem mkQ_eq_zero_iff_mem {x : OnCircles 1 →₀ R} :
    Space.mkQ R 1 x = 0 ↔ x ∈ generalizedFourTerm R := by
  rw [generalizedFourTerm_eq_fourTerm]
  exact Space.mkQ_eq_zero_iff R

/-- A function on the chord diagrams that satisfies the four-term relations, extended linearly
to the free module, vanishes on the generalized four-term combinations. -/
theorem linearCombination_eq_zero_of_mem (f : OnCircles 1 → R)
    (hf : fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R f)) {x : OnCircles 1 →₀ R}
    (hx : x ∈ generalizedFourTerm R) : Finsupp.linearCombination R f x = 0 :=
  LinearMap.mem_ker.mp (hf (generalizedFourTerm_le_fourTerm R hx))

/-! ### The two identities in terms of words -/

/-- Identity (b) as a relation: for a word `x ++ u₁ ++ y ++ u₂ ++ z` in which the arcs `u₁` and
`u₂` together hold both feet of each of their chords, the combination of the four diagrams with
the foot of `b` in front of `u₁`, behind `u₁`, in front of `u₂` and behind `u₂` is a generalized
four-term relation. -/
theorem words_mem (x u₁ y u₂ z : List ℕ) (b : ℕ)
    (h₁ : IsCode ![x ++ (b :: (u₁ ++ (y ++ (u₂ ++ z))))])
    (h₂ : IsCode ![x ++ (u₁ ++ (b :: (y ++ (u₂ ++ z))))])
    (h₃ : IsCode ![x ++ (u₁ ++ (y ++ (b :: (u₂ ++ z))))])
    (h₄ : IsCode ![x ++ (u₁ ++ (y ++ (u₂ ++ (b :: z))))])
    (hS : ∀ a ∈ u₁ ++ u₂, (u₁ ++ u₂).count a = 2) :
    single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ generalizedFourTerm R :=
  words_mem_generalizedFourTerm R x u₁ y u₂ z b h₁ h₂ h₃ h₄ hS

/-- Identity (b) in the space of chord diagrams: `D₁⁻ + D₂⁻ = D₁⁺ + D₂⁺`, where the foot of `b`
stands in front of the arc `u₁` in `D₁⁻`, behind it in `D₁⁺`, in front of the arc `u₂` in `D₂⁻`
and behind it in `D₂⁺`, the two arcs together holding both feet of each of their chords. -/
theorem of_add_of_eq (x u₁ y u₂ z : List ℕ) (b : ℕ)
    (h₁ : IsCode ![x ++ (b :: (u₁ ++ (y ++ (u₂ ++ z))))])
    (h₂ : IsCode ![x ++ (u₁ ++ (b :: (y ++ (u₂ ++ z))))])
    (h₃ : IsCode ![x ++ (u₁ ++ (y ++ (b :: (u₂ ++ z))))])
    (h₄ : IsCode ![x ++ (u₁ ++ (y ++ (u₂ ++ (b :: z))))])
    (hS : ∀ a ∈ u₁ ++ u₂, (u₁ ++ u₂).count a = 2) :
    Space.of R (OnCircles.mk _ h₁) + Space.of R (OnCircles.mk _ h₃)
      = Space.of R (OnCircles.mk _ h₂) + Space.of R (OnCircles.mk _ h₄) := by
  have h := mkQ_eq_zero_of_mem R (words_mem R x u₁ y u₂ z b h₁ h₂ h₃ h₄ hS)
  rw [map_sub, map_add, map_sub, ← Space.of_eq_mkQ, ← Space.of_eq_mkQ, ← Space.of_eq_mkQ,
    ← Space.of_eq_mkQ] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- Identity (a) as a relation, the case of (b) in which the second arc holds no foot: for one
arc `u` that holds both feet of each of its chords, the difference of the diagrams with the foot
of `b` in front of `u` and behind `u` is a generalized four-term relation. -/
theorem arc_mem (x u y : List ℕ) (b : ℕ) (h₁ : IsCode ![x ++ (b :: (u ++ y))])
    (h₂ : IsCode ![x ++ (u ++ (b :: y))]) (hS : ∀ a ∈ u, u.count a = 2) :
    single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1 ∈ generalizedFourTerm R := by
  have k₁ : IsCode ![x ++ (b :: (u ++ ([] ++ ([] ++ y))))] := h₁
  have k₂ : IsCode ![x ++ (u ++ (b :: ([] ++ ([] ++ y))))] := h₂
  have k₃ : IsCode ![x ++ (u ++ ([] ++ (b :: ([] ++ y))))] := h₂
  have k₄ : IsCode ![x ++ (u ++ ([] ++ ([] ++ (b :: y))))] := h₂
  have h := words_mem R x u [] [] y b k₁ k₂ k₃ k₄ (by simpa using hS)
  have e : single (OnCircles.mk _ k₁) (1 : R) - single (OnCircles.mk _ k₂) 1
      + single (OnCircles.mk _ k₃) 1 - single (OnCircles.mk _ k₄) 1
      = single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1 := by
    show single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₂) 1 - single (OnCircles.mk _ h₂) 1 = _
    abel
  rw [← e]
  exact h

/-- Identity (a) in the space of chord diagrams: `D_before = D_after`, where the foot of `b`
stands in front of an arc `u` that holds both feet of each of its chords, and behind it. -/
theorem of_before_eq_of_after (x u y : List ℕ) (b : ℕ) (h₁ : IsCode ![x ++ (b :: (u ++ y))])
    (h₂ : IsCode ![x ++ (u ++ (b :: y))]) (hS : ∀ a ∈ u, u.count a = 2) :
    Space.of R (OnCircles.mk _ h₁) = Space.of R (OnCircles.mk _ h₂) := by
  have h := mkQ_eq_zero_of_mem R (arc_mem R x u y b h₁ h₂ hS)
  rw [map_sub, ← Space.of_eq_mkQ, ← Space.of_eq_mkQ] at h
  exact sub_eq_zero.mp h

/-! ### Examples -/

/-- An example of identity (b) with four chords. The chords `1` and `2` each have one foot on the
arc `1 2` at the start of the word `1 2 3 1 2 0 3` and one on its second arc `1 2`; the free foot
of the chord `0` stands in front of and behind the two arcs. -/
theorem four_chords_mem :
    single (OnCircles.mk ![[0, 1, 2, 3, 1, 2, 0, 3]] (by decide)) (1 : R)
      - single (OnCircles.mk ![[1, 2, 0, 3, 1, 2, 0, 3]] (by decide)) 1
      + single (OnCircles.mk ![[1, 2, 3, 0, 1, 2, 0, 3]] (by decide)) 1
      - single (OnCircles.mk ![[1, 2, 3, 1, 2, 0, 0, 3]] (by decide)) 1
      ∈ generalizedFourTerm R :=
  words_mem R [] [1, 2] [3] [1, 2] [0, 3] 0 (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The identity of the example with four chords in the space of chord diagrams. -/
theorem four_chords_of :
    Space.of R (OnCircles.mk ![[0, 1, 2, 3, 1, 2, 0, 3]] (by decide))
      + Space.of R (OnCircles.mk ![[1, 2, 3, 0, 1, 2, 0, 3]] (by decide))
      = Space.of R (OnCircles.mk ![[1, 2, 0, 3, 1, 2, 0, 3]] (by decide))
        + Space.of R (OnCircles.mk ![[1, 2, 3, 1, 2, 0, 0, 3]] (by decide)) :=
  of_add_of_eq R [] [1, 2] [3] [1, 2] [0, 3] 0 (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The four diagrams of the example with four chords are different from one another. -/
theorem four_chords_distinct :
    [OnCircles.mk ![[0, 1, 2, 3, 1, 2, 0, 3]] (by decide),
      OnCircles.mk ![[1, 2, 0, 3, 1, 2, 0, 3]] (by decide),
      OnCircles.mk ![[1, 2, 3, 0, 1, 2, 0, 3]] (by decide),
      OnCircles.mk ![[1, 2, 3, 1, 2, 0, 0, 3]] (by decide)].Nodup := by
  decide

/-- An example of identity (a) with three chords: the foot of the chord `0` moves across the arc
`1 1`, which holds both feet of the chord `1`. -/
theorem three_chords_mem :
    single (OnCircles.mk ![[0, 1, 1, 0, 2, 2]] (by decide)) (1 : R)
      - single (OnCircles.mk ![[1, 1, 0, 0, 2, 2]] (by decide)) 1 ∈ generalizedFourTerm R :=
  arc_mem R [] [1, 1] [0, 2, 2] 0 (by decide) (by decide) (by decide)

/-- The two diagrams of three chords that do not cross have the same class in the space of chord
diagrams, by identity (a); the two diagrams are different. -/
theorem three_chords_of :
    Space.of R (OnCircles.mk ![[0, 1, 1, 0, 2, 2]] (by decide))
      = Space.of R (OnCircles.mk ![[1, 1, 0, 0, 2, 2]] (by decide)) ∧
    OnCircles.mk ![[0, 1, 1, 0, 2, 2]] (by decide)
      ≠ OnCircles.mk ![[1, 1, 0, 0, 2, 2]] (by decide) :=
  ⟨of_before_eq_of_after R [] [1, 1] [0, 2, 2] 0 (by decide) (by decide) (by decide), by decide⟩

/-! ### Configurations that are not closed -/

/-- The arc `1` of the word `1 0 1` holds only one foot of the chord `1`. Moving the free foot of
the chord `0` across it turns two crossing chords into two chords that do not cross, and the
difference of these diagrams is not a generalized four-term relation. -/
theorem cross_sub_parallel_not_mem :
    single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (1 : ℚ)
      - single (OnCircles.mk ![[1, 0, 0, 1]] (by decide)) 1 ∉ generalizedFourTerm ℚ := by
  intro h
  have h0 := apply_cross_eq_zero_of_mem_fourTerm ℚ (generalizedFourTerm_le_fourTerm ℚ h)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_apply,
    if_neg (by decide)] at h0
  norm_num at h0

/-- The classes of the two diagrams with two chords are different: the identity `D_before =
D_after` fails for an arc that holds only one foot of a chord. -/
theorem of_cross_ne_of_parallel :
    Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
      ≠ Space.of ℚ (OnCircles.mk ![[1, 0, 0, 1]] (by decide)) := by
  intro h
  refine cross_sub_parallel_not_mem ((mkQ_eq_zero_iff_mem ℚ).mp ?_)
  rw [map_sub, ← Space.of_eq_mkQ, ← Space.of_eq_mkQ, h, sub_self]

/-- A single diagram is not a generalized four-term relation: the diagram of two crossing chords
is not zero in the space of chord diagrams. -/
theorem single_cross_not_mem :
    single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (1 : ℚ) ∉ generalizedFourTerm ℚ := by
  intro h
  have h0 := apply_cross_eq_zero_of_mem_fourTerm ℚ (generalizedFourTerm_le_fourTerm ℚ h)
  rw [Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

end GeneralizedFourTermSanity

end ChordDiagram

end
