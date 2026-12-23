import Canon.Lemmas.Braid.Dehornoy.HandleReduction
import Canon.Lemmas.Braid.Dehornoy.PropertyA
import Canon.Lemmas.Braid.Positive

/-!
# Property C from a finite arena of positive braids

A word in the letters `σ_j^{±1}` is `σ_i`-positive when it contains the letter `σ_i`, does not
contain `σ_i⁻¹`, and contains no letter of smaller index. Property C says that every braid is
trivial, or represented by a `σ_i`-positive word for some `i`, or the inverse of such a braid.

This file derives Property C for the braid of a word that can be walked inside a finite arena
of the positive braid monoid (`Braid.BraidGroup.eq_one_or_exists_pos_of_walk`): handle reduction
(`HandleReduction.exists_definite`) turns the walk into a walk with the same end points along a
word that is empty or definite, Property A (`Braid.BraidGroup.mk_mk_ne_one_of_pos`) being the
acyclicity that makes the reduction terminate.

Words are lists of letters; a letter is a pair of an index and a flag, where `true` marks a
generator and `false` the inverse of one, as for `FreeGroup.mk`.
-/

namespace Braid

namespace BraidGroup

open HandleReduction

variable {n : ℕ}

/-- The braid of a word is the value of the word at the Artin generators. -/
theorem mk_mk_eq_val (w : List (Fin (n - 1) × Bool)) : mk n (FreeGroup.mk w) = val σ w := by
  have h : mk n = FreeGroup.lift σ := by
    ext i
    simp
  rw [h]
  exact FreeGroup.lift_mk

/-- Property A, in the form that handle reduction uses: the images of the generators of the
positive braid monoid in the braid group are acyclic. -/
theorem acyclic_toBraidGroup (n : ℕ) :
    Acyclic (PositiveBraidMonoid.σ (n := n)) (PositiveBraidMonoid.toBraidGroup n) := by
  intro i w hw hn ⟨l, hl, hli⟩
  have hσ : (fun j => PositiveBraidMonoid.toBraidGroup n (PositiveBraidMonoid.σ j)) = σ :=
    funext PositiveBraidMonoid.toBraidGroup_σ
  rw [hσ, ← mk_mk_eq_val]
  obtain ⟨k, e⟩ := l
  have he : e = true := hn _ hl hli
  subst he
  refine mk_mk_ne_one_of_pos (i := k) ?_ hl ?_
  · intro l' hl'
    exact Fin.le_def.2 (by simpa [← hli] using hw l' hl')
  · intro hl'
    simpa using hn _ hl' hli

/-- **Property C in an arena.** The braid of a word that can be walked inside a finite arena of
the positive braid monoid is trivial, or it is the braid of a `σ_i`-positive word for some `i`,
or its inverse is. -/
theorem eq_one_or_exists_pos_of_walk {X : Set (PositiveBraidMonoid n)}
    (A : Arena PositiveBraidMonoid.σ X) (hX : X.Finite) {a b : PositiveBraidMonoid n}
    {w : List (Fin (n - 1) × Bool)} (hw : Walk PositiveBraidMonoid.σ X a w b) :
    mk n (FreeGroup.mk w) = 1 ∨
      (∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧
          mk n (FreeGroup.mk w') = mk n (FreeGroup.mk w)) ∨
      ∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧
          mk n (FreeGroup.mk w') = (mk n (FreeGroup.mk w))⁻¹ := by
  have hσ : (fun j => PositiveBraidMonoid.toBraidGroup n (PositiveBraidMonoid.σ j)) = σ :=
    funext PositiveBraidMonoid.toBraidGroup_σ
  obtain ⟨w', hw', h⟩ := exists_definite (PositiveBraidMonoid.toBraidGroup n) A
    (acyclic_toBraidGroup n) hX a b w hw
  have e : mk n (FreeGroup.mk w') = mk n (FreeGroup.mk w) := by
    rw [mk_mk_eq_val, mk_mk_eq_val, ← hσ]
    exact Walk.val_eq _ hw' hw
  obtain rfl | ⟨i, hi, ⟨⟨k, s⟩, hl, hli⟩, hpos | hneg⟩ := h
  · left
    rw [← e]
    exact map_one _
  · right
    left
    have hs : s = true := hpos _ hl hli
    subst hs
    refine ⟨k, w', hl, ?_, ?_, e⟩
    · intro hl'
      simpa using hpos _ hl' hli
    · intro p hp
      exact Fin.le_def.2 (by simpa [← hli] using hi p hp)
  · right
    right
    have hs : s = false := hneg _ hl hli
    subst hs
    refine ⟨k, FreeGroup.invRev w', ?_, ?_, ?_, ?_⟩
    · rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
      exact ⟨(k, false), hl, rfl⟩
    · intro hl'
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hl'
      obtain ⟨⟨j, t⟩, hj, h2⟩ := hl'
      simp only [Prod.mk.injEq, Bool.not_eq_eq_eq_not] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simpa using hneg _ hj hli
    · intro p hp
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact Fin.le_def.2 (by simpa [← hli] using hi p' hp')
    · rw [← FreeGroup.inv_mk, map_inv, e]

end BraidGroup

end Braid
