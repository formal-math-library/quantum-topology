/-
Rotation of a word of a closed braid by several letters.
-/
import Canon.Lemmas.Braid.ClosedBraid.WordMoves

/-!
# Rotation by several letters

The closed braids of `u ++ w` and `w ++ u` are isotopic.

## Main results

* `Braid.IsClosedBraidFrom.upright_isotopic`: the closed braid of a word is unique.
* `Braid.IsClosedBraidFrom.upright_isotopic_rotate`: the rotation.
-/

namespace Braid

open ClosedBraid
open scoped Manifold

variable {n m : ℕ} {f : Fin m → Fin n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The closed braid of a word with given base slots is unique. -/
theorem IsClosedBraidFrom.upright_isotopic {w : List (Fin (n - 1) × Bool)}
    (h : IsClosedBraidFrom w f L) (h' : IsClosedBraidFrom w f L') :
    (upright L (IsClosedBraid.isBraided ⟨f, h⟩)).IsotopicB
      (upright L' (IsClosedBraid.isBraided ⟨f, h'⟩)) :=
  upright_isotopic_of_confHomotopic (.refl (isConfLoop_strandPos w)) f h.1 L L' _ _ h.2 h'.2

/-- **Rotation by several letters.** -/
theorem IsClosedBraidFrom.upright_isotopic_rotate {w u : List (Fin (n - 1) × Bool)}
    (h : IsClosedBraidFrom (w ++ u) (fun c => strandPerm u (f c)) L)
    (h' : IsClosedBraidFrom (u ++ w) f L') :
    (upright L (IsClosedBraid.isBraided ⟨_, h⟩)).IsotopicB
      (upright L' (IsClosedBraid.isBraided ⟨f, h'⟩)) := by
  induction u using List.reverseRecOn generalizing w L with
  | nil =>
    rw [List.append_nil] at h
    exact h.upright_isotopic h'
  | append_singleton u x ih =>
    have h₁ := h
    rw [← List.append_assoc] at h₁
    obtain ⟨L₁, h₂, hi⟩ := h₁.exists_upright_isotopic_rotate
    have h₃ : IsClosedBraidFrom ((x :: w) ++ u) (fun c => strandPerm u (f c)) L₁ := by
      simp only [strandPerm_append_singleton, Equiv.Perm.mul_apply, adjSwap_adjSwap] at h₂
      exact h₂
    rw [List.append_assoc] at h'
    exact hi.symm.trans (ih h₃ h')

end Braid
