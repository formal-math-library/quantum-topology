import Canon.Braid.Homogeneous
import Mathlib.Tactic

/-!
# Tests of homogeneous words

Positive words in all generators, the word of the figure-eight knot, the empty word on one strand,
and words that miss a generator or use one with both signs. A word is homogeneous exactly when
every generator occurs in it and the sign of a letter depends on its generator alone; mirror
images, inverses and cyclic permutations of homogeneous words are homogeneous.
-/

namespace Braid.HomogeneousTests

/-- The trefoil word `σ₁³` is homogeneous. -/
theorem isHomogeneous_cube :
    IsHomogeneous (m := 2) [(0, true), (0, true), (0, true)] := by
  intro i
  fin_cases i
  simp

/-- The word `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` of the figure-eight knot is homogeneous, though not positive. -/
theorem isHomogeneous_figureEight :
    IsHomogeneous (m := 3) [(0, true), (1, false), (0, true), (1, false)] := by
  intro i
  fin_cases i <;> simp

/-- The empty word on one strand is homogeneous. -/
theorem isHomogeneous_nil : IsHomogeneous (m := 1) [] := fun i => i.elim0

/-- A non-example: both signs of one generator. -/
theorem not_isHomogeneous_mixed :
    ¬ IsHomogeneous (m := 2) [(0, true), (0, false), (0, true)] := fun h => by
  simpa using (h 0).2

/-- A non-example: a generator is missing. -/
theorem not_isHomogeneous_missing : ¬ IsHomogeneous (m := 3) [(0, true), (0, true)] := fun h => by
  simpa using (h 1).1

/-- On two strands the homogeneous words are the non-empty ones with one sign. -/
theorem isHomogeneous_two_iff (w : List (Fin (2 - 1) × Bool)) :
    IsHomogeneous w ↔ w ≠ [] ∧ ∀ a ∈ w, ∀ b ∈ w, a.2 = b.2 := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hn⟩ := h 0
    refine ⟨List.ne_nil_of_mem hs, fun a ha b hb => ?_⟩
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    subst hi hj
    cases x <;> cases y <;> simp_all
  · rintro ⟨hne, hsame⟩ i
    obtain ⟨⟨j, s⟩, hs⟩ := List.exists_mem_of_ne_nil w hne
    have hj : j = i := Subsingleton.elim (α := Fin 1) j i
    subst hj
    exact ⟨⟨s, hs⟩, fun hb => by simpa using hsame _ hb.1 _ hb.2⟩

/-- A word is homogeneous exactly when every generator occurs in it and the sign of a letter is a
function of its generator: all exponents of one generator have the same sign, and different
generators may have different signs. -/
theorem isHomogeneous_iff_exists_sign {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    IsHomogeneous w ↔ (∀ i, ∃ s, (i, s) ∈ w) ∧ ∃ ε : Fin (m - 1) → Bool, ∀ a ∈ w, a.2 = ε a.1 := by
  constructor
  · intro h
    choose ε hε using fun i => (h i).1
    refine ⟨fun i => (h i).1, ε, fun ⟨i, s⟩ hs => ?_⟩
    have hi := hε i
    have hn := (h i).2
    cases s <;> cases hi' : ε i <;> simp_all
  · rintro ⟨hall, ε, hε⟩ i
    exact ⟨hall i, fun hb => by simpa using (hε _ hb.1).trans (hε _ hb.2).symm⟩

/-- A word in the generators themselves, without inverses, is homogeneous exactly when every
generator occurs in it. -/
theorem isHomogeneous_positive_iff {m : ℕ} (v : List (Fin (m - 1))) :
    IsHomogeneous (v.map fun i => (i, true)) ↔ ∀ i, i ∈ v := by
  simp [IsHomogeneous]

/-- The mirror image of a word, with all signs changed, is homogeneous exactly when the word
is. -/
theorem isHomogeneous_mirror_iff {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    IsHomogeneous (w.map fun a => (a.1, !a.2)) ↔ IsHomogeneous w := by
  refine forall_congr' fun i => and_congr ?_ (not_congr ?_)
  · simp [or_comm]
  · simp [and_comm]

/-- The word of the inverse braid, the letters inverted and in the opposite order, is homogeneous
exactly when the word is. -/
theorem isHomogeneous_invRev_iff {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    IsHomogeneous (FreeGroup.invRev w) ↔ IsHomogeneous w := by
  rw [← isHomogeneous_mirror_iff w]
  simp [IsHomogeneous, FreeGroup.invRev]

/-- A cyclic permutation of a homogeneous word, which has the same closure, is homogeneous. -/
theorem isHomogeneous_append_comm {m : ℕ} (v w : List (Fin (m - 1) × Bool)) :
    IsHomogeneous (v ++ w) ↔ IsHomogeneous (w ++ v) := by
  simp only [IsHomogeneous, List.mem_append, or_comm]

end Braid.HomogeneousTests
