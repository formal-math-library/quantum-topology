/-
Flat words read from the top down.
-/
import Canon.Lemmas.Diagram.FlatDots

/-!
# Flat words read from the top down

Turning a flat word upside down exchanges maxima and minima and reverses their order; the lines
and their places stay.  So a dot system on the turned words is one on the words.  The transforms
of the kernels of Cautis and Kamnitzer carry objects from the top of a diagram to its bottom,
that is, they read the turned word.

## Main results

* `Diagram.FlatWord.IsDotSystem.mirror`
* `Diagram.FlatWord.dots_mirror`
-/

namespace Diagram.FlatWord

/-- The word turned upside down. -/
def mirror (w : List (Bool × ℕ)) : List (Bool × ℕ) :=
  (w.map fun s => (!s.1, s.2)).reverse

@[simp]
theorem mirror_append (A C : List (Bool × ℕ)) : mirror (A ++ C) = mirror C ++ mirror A := by
  simp [mirror]

@[simp]
theorem mirror_mirror (w : List (Bool × ℕ)) : mirror (mirror w) = w := by
  simp [mirror, Function.comp_def]

@[simp]
theorem length_mirror (w : List (Bool × ℕ)) : (mirror w).length = w.length := by
  simp [mirror]

theorem mirror_cons (b : Bool) (i : ℕ) (C : List (Bool × ℕ)) :
    mirror ((b, i) :: C) = mirror C ++ [(!b, i)] := by
  simp [mirror]

/-- The turned word leads back. -/
theorem IsPath.mirror : ∀ {w : List (Bool × ℕ)} {k k' : ℕ},
    IsPath k w k' → IsPath k' (FlatWord.mirror w) k
  | [], _, _, h => Eq.symm h
  | (true, i) :: w, k, _, ⟨hi, hw⟩ => by
    rw [mirror_cons]
    exact isPath_append.2 ⟨_, hw.mirror, ⟨(by omega : i ≤ k - 2), (by omega : k - 2 + 2 = k)⟩⟩
  | (false, i) :: w, k, _, ⟨hi, hw⟩ => by
    rw [mirror_cons]
    exact isPath_append.2 ⟨_, hw.mirror, ⟨(by omega : i + 2 ≤ k + 2), (by omega : k + 2 - 2 = k)⟩⟩

variable {w : List (Bool × ℕ)}

/-- A point of a word is one of the turned word, at as many steps from the other end. -/
theorem IsPoint.mirror (hw : IsPath 0 w 0) {t a : ℕ} (h : IsPoint w (t, a)) :
    IsPoint (FlatWord.mirror w) (w.length - t, a) := by
  obtain ⟨A, C, k, rfl, rfl, hC, ha⟩ := h
  obtain ⟨k', hA, hC'⟩ := isPath_append.1 hw
  obtain rfl := hC'.left_unique hC
  exact ⟨FlatWord.mirror C, FlatWord.mirror A, k', mirror_append A C, by simp, hA.mirror, ha⟩

variable {K : Type*} [Ring K] {V : List (Bool × ℕ) → Type*} [∀ w, AddCommGroup (V w)]
  [∀ w, Module K (V w)]

/-- The operators of the turned word at the points of a word. -/
def mirrorDot (y : ∀ w, ℕ × ℕ → Module.End K (V w)) (w : List (Bool × ℕ)) (p : ℕ × ℕ) :
    Module.End K (V (mirror w)) :=
  y (mirror w) (w.length - p.1, p.2)

variable {y : ∀ w, ℕ × ℕ → Module.End K (V w)}

/-- **A dot system on the turned words is one on the words.** -/
theorem IsDotSystem.mirror (hy : IsDotSystem y) :
    IsDotSystem (V := fun w => V (FlatWord.mirror w)) (mirrorDot y) where
  comm hw _ _ hp hq := hy.comm hw.mirror (hp.mirror hw) (hq.mirror hw)
  pair {w A C b i} hw he := by
    subst he
    have h := hy.pair hw.mirror (A := FlatWord.mirror C) (C := FlatWord.mirror A) (b := !b) (i := i)
      (by simp [mirror_cons])
    simp only [length_mirror] at h
    cases b
    · simpa [mirrorDot, show A.length + (C.length + 1) - C.length = A.length + 1 by omega] using h
    · simpa [mirrorDot] using h
  left {w A C b i a} hw he ha := by
    subst he
    have h := hy.left hw.mirror (A := FlatWord.mirror C) (C := FlatWord.mirror A) (b := !b) (i := i)
      (by simp [mirror_cons]) ha
    simp only [length_mirror] at h
    simpa [mirrorDot, show A.length + (C.length + 1) - C.length = A.length + 1 by omega] using h.symm
  right {w A C b i a} hw he ha hp := by
    subst he
    have hlen : (A ++ (b, i) :: C).length = A.length + C.length + 1 := by simp; omega
    cases b
    · simp only [Bool.false_eq_true, if_false] at hp ⊢
      have hp' := hp.mirror hw
      rw [hlen, show A.length + C.length + 1 - (C.length + 1) = A.length by omega] at hp'
      have h := hy.right hw.mirror (A := FlatWord.mirror C) (C := FlatWord.mirror A) (b := true)
        (i := i) (by simp [mirror_cons]) ha (by simpa using hp')
      simp only [if_true, length_mirror] at h
      simp only [mirrorDot, hlen, show A.length + C.length + 1 - (C.length + 1) = A.length by omega,
        show A.length + C.length + 1 - C.length = A.length + 1 by omega]
      exact h.symm
    · simp only [if_true] at hp ⊢
      have hp' := hp.mirror hw
      rw [hlen, show A.length + C.length + 1 - C.length = A.length + 1 by omega] at hp'
      have h := hy.right hw.mirror (A := FlatWord.mirror C) (C := FlatWord.mirror A) (b := false)
        (i := i) (by simp [mirror_cons]) ha (by simpa using hp')
      simp only [Bool.false_eq_true, if_false, length_mirror] at h
      simp only [mirrorDot, hlen, show A.length + C.length + 1 - (C.length + 1) = A.length by omega,
        show A.length + C.length + 1 - C.length = A.length + 1 by omega]
      exact h.symm
  neighbour hw hp := hy.neighbour hw.mirror (hp.mirror hw)

/-- The dots of a turned word are those of the word. -/
theorem dots_mirror (hw : IsPath 0 w 0) :
    dots (V := fun w => V (mirror w)) (mirrorDot y) w = dots y (mirror w) := by
  ext f
  constructor
  · rintro ⟨⟨t, a⟩, hp, rfl⟩
    exact ⟨_, hp.mirror hw, rfl⟩
  · rintro ⟨⟨t, a⟩, hp, rfl⟩
    have hp' := hp.mirror hw.mirror
    rw [mirror_mirror, length_mirror] at hp'
    refine ⟨_, hp', ?_⟩
    obtain ⟨A, B, k, he, rfl, -, -⟩ := hp
    have := congrArg List.length he
    simp only [length_mirror, List.length_append] at this
    simp [mirrorDot, show w.length - (w.length - B.length) = B.length by omega]

end Diagram.FlatWord
