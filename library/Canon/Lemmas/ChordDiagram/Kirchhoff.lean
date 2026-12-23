/-
Moving a foot of a chord across a closed stretch of a circle does not change the class of a chord
diagram modulo the four-term relations.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Code

/-!
# The generalised four-term relation

Take a chord diagram on circles and one foot of a chord `b`. If a stretch of a circle is closed,
that is, every chord other than `b` with a foot in the stretch has both feet in it, then the foot
of `b` may be moved from one end of the stretch to the other without changing the class of the
diagram modulo the four-term relations (`ChordDiagram.Space.ofWords_insertAt_stretch`). This is
the lemma behind the connected sum of chord diagrams: each step of the move changes the class by
a term `T`, the terms of the two feet of a chord cancel by a four-term relation, and the term at
the other foot of `b` vanishes.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

variable (R : Type*) [CommRing R]

/-- The projection of the free module on the chord diagrams onto the space of chord diagrams. -/
def Space.mkQ (k : ℕ) : (OnCircles k →₀ R) →ₗ[R] Space R k :=
  (fourTerm R k).mkQ

/-- The class of a diagram is the image of the corresponding basis vector. -/
theorem Space.of_eq_mkQ (D : OnCircles k) : Space.of R D = Space.mkQ R k (single D 1) := rfl

/-- An element of the free module maps to zero in the space of chord diagrams exactly when it is
a combination of four-term relations. -/
theorem Space.mkQ_eq_zero_iff {x : OnCircles k →₀ R} : Space.mkQ R k x = 0 ↔ x ∈ fourTerm R k :=
  Submodule.Quotient.mk_eq_zero _

/-- The projection onto the space of chord diagrams is surjective. -/
theorem Space.mkQ_surjective : Function.Surjective (Space.mkQ R k) :=
  Submodule.mkQ_surjective _

/-- The class in the space of chord diagrams of a family of words: the class of its diagram when
the family is a Gauss code, and zero otherwise. -/
def Space.ofWords (w : Fin k → List ℕ) : Space R k :=
  if h : IsCode w then Space.of R (OnCircles.mk w h) else 0

/-- The class of a Gauss code is the class of its diagram. -/
theorem Space.ofWords_of_isCode {w : Fin k → List ℕ} (h : IsCode w) :
    Space.ofWords R w = Space.of R (OnCircles.mk w h) :=
  dif_pos h

/-- The four-term relation in the space of chord diagrams: if `a` has feet at two different
places of a code with one foot of `b` missing, the alternating sum of the classes of the four
codes with the foot of `b` put just before and just after each foot of `a` is zero. -/
theorem Space.fourTerm_relation {w : Fin k → List ℕ} {b : ℕ} (h : IsCodeMissing w b) {a : ℕ}
    {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.ofWords R (insertAt w c₁ i₁ b) - Space.ofWords R (insertAt w c₁ (i₁ + 1) b)
      + Space.ofWords R (insertAt w c₂ i₂ b) - Space.ofWords R (insertAt w c₂ (i₂ + 1) b) = 0 := by
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  have k₁ := h.isCode_insertAt c₁ hi₁.le
  have k₂ := h.isCode_insertAt c₁ (Nat.succ_le_of_lt hi₁)
  have k₃ := h.isCode_insertAt c₂ hi₂.le
  have k₄ := h.isCode_insertAt c₂ (Nat.succ_le_of_lt hi₂)
  rw [Space.ofWords_of_isCode R k₁, Space.ofWords_of_isCode R k₂, Space.ofWords_of_isCode R k₃,
    Space.ofWords_of_isCode R k₄]
  rw [Space.of_eq_mkQ, Space.of_eq_mkQ, Space.of_eq_mkQ, Space.of_eq_mkQ, ← map_sub, ← map_add,
    ← map_sub, Space.mkQ_eq_zero_iff]
  exact Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩

/-- Inserting a letter just after an occurrence of the same letter gives the same word as
inserting it just before. -/
theorem insertIdx_succ_of_getElem? {l : List ℕ} {i b : ℕ} (h : l[i]? = some b) :
    l.insertIdx (i + 1) b = l.insertIdx i b := by
  induction l generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.insertIdx_succ_cons, List.insertIdx_succ_cons, ih h]

/-- Putting the missing foot of `b` just after the present foot of `b` gives the same family as
putting it just before. -/
theorem insertAt_succ_of_getElem? (w : Fin k → List ℕ) (c : Fin k) {i b : ℕ}
    (h : (w c)[i]? = some b) : insertAt w c (i + 1) b = insertAt w c i b := by
  unfold insertAt
  rw [insertIdx_succ_of_getElem? h]

/-- The number of places of a list at which a given letter stands is its number of occurrences. -/
theorem card_filter_getElem_eq_count (l : List ℕ) (a : ℕ) :
    (Finset.univ.filter fun j : Fin l.length => l[j] = a).card = l.count a := by
  have h := Fin.card_filter_univ_eq_vector_get_eq_count a (⟨l, rfl⟩ : List.Vector ℕ l.length)
  simp only [List.Vector.get, List.Vector.toList] at h
  rw [← h]
  congr 1

/-- The generalised four-term relation. In a Gauss code with one foot of `b` missing, let `s` be
a stretch of the word of a circle in which every letter other than `b` occurs twice. Then putting
the missing foot just after the stretch gives the same class, modulo the four-term relations,
as putting it just before the stretch. -/
theorem Space.ofWords_insertAt_stretch {w : Fin k → List ℕ} {b : ℕ} (h : IsCodeMissing w b)
    (c : Fin k) (l₁ s l₂ : List ℕ) (hwc : w c = l₁ ++ s ++ l₂)
    (hs : ∀ x ∈ s, x ≠ b → s.count x = 2) :
    Space.ofWords R (insertAt w c (l₁.length + s.length) b)
      = Space.ofWords R (insertAt w c l₁.length b) := by
  set F : ℕ → Space R k := fun j => Space.ofWords R (insertAt w c (l₁.length + j) b) with hF
  have hget : ∀ j : Fin s.length, (w c)[l₁.length + j]? = some s[j] := by
    intro j
    rw [hwc, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left j.2, List.getElem?_eq_getElem j.2]
    rfl
  have tel := Finset.sum_range_sub' F s.length
  have key : ∑ j ∈ Finset.range s.length, (F j - F (j + 1)) = 0 := by
    rw [Finset.sum_range]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin s.length => s[j]) (t := s.toFinset)
      (fun j _ => List.mem_toFinset.mpr (List.getElem_mem j.2))]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hab : a = b
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : s[j] = b := by
        rw [← hab]
        exact (Finset.mem_filter.mp hj).2
      have h1 : (w c)[l₁.length + j]? = some b := by rw [hget j, hj']
      show Space.ofWords R (insertAt w c (l₁.length + j) b)
        - Space.ofWords R (insertAt w c (l₁.length + j + 1) b) = 0
      rw [insertAt_succ_of_getElem? w c h1, sub_self]
    · have hcount : s.count a = 2 := hs a (List.mem_toFinset.mp ha) hab
      have hcard : (Finset.univ.filter fun j : Fin s.length => s[j] = a).card = 2 := by
        rw [card_filter_getElem_eq_count, hcount]
      obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.mp hcard
      rw [hfib, Finset.sum_pair hxy]
      have hx : s[x] = a := by
        have : x ∈ (Finset.univ.filter fun j : Fin s.length => s[j] = a) := by
          rw [hfib]; simp
        exact (Finset.mem_filter.mp this).2
      have hy : s[y] = a := by
        have : y ∈ (Finset.univ.filter fun j : Fin s.length => s[j] = a) := by
          rw [hfib]; simp
        exact (Finset.mem_filter.mp this).2
      have h1 : (w c)[l₁.length + x]? = some a := by rw [hget x, hx]
      have h2 : (w c)[l₁.length + y]? = some a := by rw [hget y, hy]
      have hne : (c, l₁.length + (x : ℕ)) ≠ (c, l₁.length + (y : ℕ)) := by
        intro hcon
        have := (Prod.mk.injEq _ _ _ _ ▸ hcon).2
        exact hxy (Fin.ext (Nat.add_left_cancel this))
      have rel := Space.fourTerm_relation R h h1 h2 hne
      show Space.ofWords R (insertAt w c (l₁.length + x) b)
        - Space.ofWords R (insertAt w c (l₁.length + x + 1) b)
        + (Space.ofWords R (insertAt w c (l₁.length + y) b)
        - Space.ofWords R (insertAt w c (l₁.length + y + 1) b)) = 0
      rw [← rel]
      abel
  rw [key] at tel
  have h0 : F 0 = F s.length := sub_eq_zero.mp tel.symm
  exact h0.symm


end ChordDiagram

end
