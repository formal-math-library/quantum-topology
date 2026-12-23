/-
The generalized four-term relations span the same submodule as the four-term relations.
-/
import Canon.ChordDiagram.GeneralizedFourTerm
import Canon.Lemmas.ChordDiagram.TwoStretches
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The generalized four-term relations and the four-term relations

Every generalized four-term combination is a sum of four-term combinations, one for each chord
with its feet on the two arcs, and a four-term combination is the generalized one in which each
arc is one foot of the fixed chord. So the two families of relations span the same submodule of
the free module on the chord diagrams on a circle
(`ChordDiagram.generalizedFourTerm_eq_fourTerm`).

The combinations are also given in terms of words: for a word `x ++ u₁ ++ y ++ u₂ ++ z` in which
the stretches `u₁` and `u₂` together name each of their chords twice, the foot of `b` is put in
front of `u₁`, behind `u₁`, in front of `u₂` and behind `u₂`
(`ChordDiagram.words_mem_generalizedFourTerm`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

/-- The stretch from a place to the next one is the letter at that place. -/
theorem stretch_succ {l : List ℕ} {i a : ℕ} (h : l[i]? = some a) : stretch l i (i + 1) = [a] := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp h
  unfold stretch
  rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hi, List.take_succ_cons,
    List.take_zero, ha]

/-- The stretch from a place to itself is empty. -/
theorem stretch_self (l : List ℕ) (i : ℕ) : stretch l i i = [] := by
  unfold stretch
  rw [List.drop_take, Nat.sub_self, List.take_zero]

/-- The stretch of a word `x ++ u ++ y` that begins behind `x` and has the length of `u` is
`u`. -/
theorem stretch_append (x u y : List ℕ) :
    stretch (x ++ (u ++ y)) x.length (x.length + u.length) = u := by
  unfold stretch
  rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_left, List.take_left]

/-- A family of one word is the family of its word. -/
theorem eq_cons_zero (w : Fin 1 → List ℕ) : w = ![w 0] := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rfl

/-- Putting a letter into the word of a family of one word. -/
theorem insertAt_cons (l : List ℕ) (i b : ℕ) : insertAt ![l] 0 i b = ![l.insertIdx i b] := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  simp [insertAt]

variable (R : Type*) [CommRing R]

/-- Every generalized four-term combination is a combination of four-term relations: the
generalized four-term relations hold in the space of chord diagrams. -/
theorem generalizedFourTerm_le_fourTerm : generalizedFourTerm R ≤ fourTerm R 1 := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, b, i₁, j₁, i₂, j₂, h₁, h₂, h₃, h₄, hij₁, hji, hij₂, hlen, hs, rfl⟩
  have hmiss : IsCodeMissing w b :=
    IsCodeMissing.of_isCode_insertAt (hij₁.trans (hji.trans (hij₂.trans hlen))) h₁
  have rel := Space.ofWords_insertAt_two_stretches R hmiss 0 hij₁ hji hij₂ hlen hs
  rw [Space.ofWords_of_isCode R h₁, Space.ofWords_of_isCode R h₂, Space.ofWords_of_isCode R h₃,
    Space.ofWords_of_isCode R h₄, Space.of_eq_mkQ, Space.of_eq_mkQ, Space.of_eq_mkQ,
    Space.of_eq_mkQ, ← map_sub, ← map_add, ← map_sub, Space.mkQ_eq_zero_iff] at rel
  exact rel

/-- A four-term combination is the generalized four-term combination in which each of the two
arcs is one foot of the fixed chord. -/
theorem fourTerm_le_generalizedFourTerm : fourTerm R 1 ≤ generalizedFourTerm R := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hne' : i₁ ≠ i₂ := fun h' => hne (by rw [h'])
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  have hclosed : ∀ x ∈ stretch (w 0) i₁ (i₁ + 1) ++ stretch (w 0) i₂ (i₂ + 1),
      (stretch (w 0) i₁ (i₁ + 1) ++ stretch (w 0) i₂ (i₂ + 1)).count x = 2 := by
    rw [stretch_succ ha₁, stretch_succ ha₂]
    intro x hx
    obtain rfl : x = a := by simpa using hx
    simp
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact Submodule.subset_span ⟨w, b, i₁, i₁ + 1, i₂, i₂ + 1, h₁, h₂, h₃, h₄, Nat.le_succ _,
      hlt, Nat.le_succ _, hi₂, hclosed, rfl⟩
  · have hclosed' : ∀ x ∈ stretch (w 0) i₂ (i₂ + 1) ++ stretch (w 0) i₁ (i₁ + 1),
        (stretch (w 0) i₂ (i₂ + 1) ++ stretch (w 0) i₁ (i₁ + 1)).count x = 2 := by
      rw [stretch_succ ha₁, stretch_succ ha₂]
      intro x hx
      obtain rfl : x = a := by simpa using hx
      simp
    have hcomm : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
        + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1
        = single (OnCircles.mk _ h₃) (1 : R) - single (OnCircles.mk _ h₄) 1
          + single (OnCircles.mk _ h₁) 1 - single (OnCircles.mk _ h₂) 1 := by
      abel
    rw [SetLike.mem_coe, hcomm]
    exact Submodule.subset_span ⟨w, b, i₂, i₂ + 1, i₁, i₁ + 1, h₃, h₄, h₁, h₂, Nat.le_succ _,
      hgt, Nat.le_succ _, hi₁, hclosed', rfl⟩

/-- The generalized four-term relations span the same submodule as the four-term relations. -/
theorem generalizedFourTerm_eq_fourTerm : generalizedFourTerm R = fourTerm R 1 :=
  le_antisymm (generalizedFourTerm_le_fourTerm R) (fourTerm_le_generalizedFourTerm R)

/-- The generalized four-term combination of a word `x ++ u₁ ++ y ++ u₂ ++ z` in which the two
stretches `u₁` and `u₂` together name each of their chords twice: the foot of `b` stands in front
of `u₁`, behind `u₁`, in front of `u₂` and behind `u₂`. -/
theorem words_mem_generalizedFourTerm (x u₁ y u₂ z : List ℕ) (b : ℕ)
    (h₁ : IsCode ![x ++ (b :: (u₁ ++ (y ++ (u₂ ++ z))))])
    (h₂ : IsCode ![x ++ (u₁ ++ (b :: (y ++ (u₂ ++ z))))])
    (h₃ : IsCode ![x ++ (u₁ ++ (y ++ (b :: (u₂ ++ z))))])
    (h₄ : IsCode ![x ++ (u₁ ++ (y ++ (u₂ ++ (b :: z))))])
    (hS : ∀ a ∈ u₁ ++ u₂, (u₁ ++ u₂).count a = 2) :
    single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ generalizedFourTerm R := by
  have e₁ : insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0 x.length b
      = ![x ++ (b :: (u₁ ++ (y ++ (u₂ ++ z))))] := by
    rw [insertAt_cons]
    have := insertIdx_append_right x (u₁ ++ (y ++ (u₂ ++ z))) 0 b
    rw [Nat.add_zero, List.insertIdx_zero] at this
    rw [this]
  have e₂ : insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0 (x.length + u₁.length) b
      = ![x ++ (u₁ ++ (b :: (y ++ (u₂ ++ z))))] := by
    rw [insertAt_cons, insertIdx_append_right]
    have := insertIdx_append_right u₁ (y ++ (u₂ ++ z)) 0 b
    rw [Nat.add_zero, List.insertIdx_zero] at this
    rw [this]
  have e₃ : insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0 (x.length + u₁.length + y.length) b
      = ![x ++ (u₁ ++ (y ++ (b :: (u₂ ++ z))))] := by
    rw [insertAt_cons, Nat.add_assoc, insertIdx_append_right, insertIdx_append_right]
    have := insertIdx_append_right y (u₂ ++ z) 0 b
    rw [Nat.add_zero, List.insertIdx_zero] at this
    rw [this]
  have e₄ : insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0
      (x.length + u₁.length + y.length + u₂.length) b
      = ![x ++ (u₁ ++ (y ++ (u₂ ++ (b :: z))))] := by
    rw [insertAt_cons, Nat.add_assoc, Nat.add_assoc, insertIdx_append_right,
      insertIdx_append_right, insertIdx_append_right]
    have := insertIdx_append_right u₂ z 0 b
    rw [Nat.add_zero, List.insertIdx_zero] at this
    rw [this]
  have s₁ : stretch (x ++ (u₁ ++ (y ++ (u₂ ++ z)))) x.length (x.length + u₁.length) = u₁ :=
    stretch_append x u₁ _
  have s₂ : stretch (x ++ (u₁ ++ (y ++ (u₂ ++ z)))) (x.length + u₁.length + y.length)
      (x.length + u₁.length + y.length + u₂.length) = u₂ := by
    have := stretch_append (x ++ (u₁ ++ y)) u₂ z
    simpa [List.append_assoc, Nat.add_assoc] using this
  have g₁ : IsCode (insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0 x.length b) := by
    rw [e₁]; exact h₁
  have g₂ : IsCode (insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0 (x.length + u₁.length) b) := by
    rw [e₂]; exact h₂
  have g₃ : IsCode (insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0
      (x.length + u₁.length + y.length) b) := by
    rw [e₃]; exact h₃
  have g₄ : IsCode (insertAt ![x ++ (u₁ ++ (y ++ (u₂ ++ z)))] 0
      (x.length + u₁.length + y.length + u₂.length) b) := by
    rw [e₄]; exact h₄
  have m₁ : OnCircles.mk _ g₁ = OnCircles.mk _ h₁ := by congr 1
  have m₂ : OnCircles.mk _ g₂ = OnCircles.mk _ h₂ := by congr 1
  have m₃ : OnCircles.mk _ g₃ = OnCircles.mk _ h₃ := by congr 1
  have m₄ : OnCircles.mk _ g₄ = OnCircles.mk _ h₄ := by congr 1
  rw [← m₁, ← m₂, ← m₃, ← m₄]
  refine Submodule.subset_span ⟨![x ++ (u₁ ++ (y ++ (u₂ ++ z)))], b, x.length,
    x.length + u₁.length, x.length + u₁.length + y.length,
    x.length + u₁.length + y.length + u₂.length, g₁, g₂, g₃, g₄, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_, rfl⟩
  · simp only [Matrix.cons_val_zero, List.length_append]
    omega
  · simp only [Matrix.cons_val_zero]
    rw [s₁, s₂]
    exact hS

end ChordDiagram

end
