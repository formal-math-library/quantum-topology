/-
Unframed chord diagrams: isolated chords and chords that join neighbouring points.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Splice

/-!
# One-term relations from chords that join neighbouring points

The space of unframed chord diagrams divides by the diagrams with an isolated chord. Some sources
divide only by the diagrams with a chord that joins two neighbouring points of a circle. Modulo
the four-term relations both families span the same submodule, so the quotients are equal.

## Main results

* `ChordDiagram.fourTerm_sup_oneTerm_eq_adjacent`: the two submodules are equal.
-/

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- Modulo the four-term relations, a diagram with an isolated chord equals a diagram with a chord
that joins two neighbouring points: one foot of the isolated chord is moved across the arc between
its feet. -/
theorem OnCircles.HasIsolatedChord.exists_adjacent (R : Type*) [CommRing R] {D : OnCircles k}
    (h : D.HasIsolatedChord) :
    ∃ D' : OnCircles k, (∃ w ∈ D'.1, ∃ (c : Fin k) (a : ℕ) (v : List ℕ), w c = a :: a :: v) ∧
      single D 1 - single D' 1 ∈ fourTerm R k := by
  obtain ⟨S, hS, c, a, -, u, -, v, -, hSc, hu⟩ := h
  obtain ⟨hcode, rfl⟩ := OnCircles.exists_mk_of_mem hS
  set w := Function.update S c ([a] ++ u ++ v) with hw
  have hwc : w c = [a] ++ u ++ v := Function.update_self ..
  have e1 : insertAt w c ([a].length + u.length) a = S := by
    unfold insertAt
    rw [hwc, hw, Function.update_idem, ← List.length_append, insertIdx_append_length]
    have : [a] ++ u ++ a :: v = S c := by rw [hSc]; simp
    rw [this, Function.update_eq_self]
  have e2 : insertAt w c [a].length a = Function.update S c (a :: a :: (u ++ v)) := by
    unfold insertAt
    rw [hwc, hw, Function.update_idem]
    simp
  have hmiss : IsCodeMissing w a :=
    IsCodeMissing.of_isCode_insertAt (c := c) (p := [a].length + u.length)
      (by rw [hwc]; simp; omega) (by rw [e1]; exact hcode)
  have hcode2 : IsCode (Function.update S c (a :: a :: (u ++ v))) := by
    rw [← e2]
    exact hmiss.isCode_insertAt c (by rw [hwc]; simp)
  have key := Space.ofWords_insertAt_stretch R hmiss c [a] u v hwc (fun x hx _ => hu x hx)
  rw [e1, e2, Space.ofWords_of_isCode R hcode, Space.ofWords_of_isCode R hcode2] at key
  refine ⟨OnCircles.mk _ hcode2, ?_, (Submodule.Quotient.eq _).mp key⟩
  set T := Function.update S c (a :: a :: (u ++ v)) with hT
  refine ⟨standardize T, standardize_mem_codes T, c, (flat T).idxOf a,
    (u ++ v).map (fun x => (flat T).idxOf x), ?_⟩
  rw [standardize_apply, hT, Function.update_self, List.map_cons, List.map_cons]

/-- The submodule by which the space of unframed chord diagrams `ReducedSpace` is the quotient is
also spanned by the four-term relations and the diagrams with a chord that joins two neighbouring
points of one circle. Such a chord is a letter written twice at the start of a word in some code of
the diagram; the codes of a diagram start at every point of each circle. -/
theorem fourTerm_sup_oneTerm_eq_adjacent (R : Type*) [CommRing R] (k : ℕ) :
    fourTerm R k ⊔ oneTerm R k = fourTerm R k ⊔ Submodule.span R
      {x | ∃ D : OnCircles k,
        (∃ w ∈ D.1, ∃ (c : Fin k) (a : ℕ) (v : List ℕ), w c = a :: a :: v) ∧ x = single D 1} := by
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro x ⟨D, hD, rfl⟩
    obtain ⟨D', hD', h⟩ := hD.exists_adjacent R
    rw [← sub_add_cancel (single D (1 : R)) (single D' 1)]
    exact Submodule.add_mem_sup h (Submodule.subset_span ⟨D', hD', rfl⟩)
  · refine sup_le_sup_left (Submodule.span_mono ?_) _
    rintro x ⟨D, ⟨w, hw, c, a, v, hwc⟩, rfl⟩
    refine ⟨D, ⟨w, hw, c, a, ?_, [], ?_, v, ?_, ?_, ?_⟩, rfl⟩
    · rw [hwc]; exact List.mem_cons_self
    · rw [List.mem_inits]; exact List.nil_prefix
    · rw [hwc, List.mem_tails]; exact ⟨[a, a], rfl⟩
    · rw [hwc]; rfl
    · intro x hx; simp at hx

end ChordDiagram
