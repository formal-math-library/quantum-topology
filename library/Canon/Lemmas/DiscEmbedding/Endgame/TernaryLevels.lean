import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Levels for nested holes

A word in two letters, the last letter written first, names an interval of the middle third
construction; `levelAt w t` is its point of parameter `t`. The special levels `11/36` and `25/36`
of the interval of a word are never special, and never inside the middle column, for a longer
word. The discs of the holes of the endgame are placed at them.
-/

open Set

namespace DiscEmbedding

/-- The point of parameter `t` of the interval of a word. -/
noncomputable def levelAt : List Bool → ℝ → ℝ
  | [], t => t
  | x :: w, t => levelAt w ((t + if x then 2 else 0) / 3)

/-- The middle column of an interval: the parameters between the two special ones. -/
def column : Set ℝ := Icc (11 / 36) (25 / 36)

theorem levelAt_eq : ∀ (w : List Bool) (t : ℝ),
    levelAt w t = levelAt w 0 + (1 / 3) ^ w.length * t
  | [], t => by simp [levelAt]
  | x :: w, t => by
    simp only [levelAt, List.length_cons]
    rw [levelAt_eq w, levelAt_eq w ((0 + _) / 3)]
    ring

theorem levelAt_strictMono (w : List Bool) : StrictMono (levelAt w) := fun s t h => by
  rw [levelAt_eq w s, levelAt_eq w t]
  have : (0 : ℝ) < (1 / 3) ^ w.length := by positivity
  nlinarith

theorem continuous_levelAt (w : List Bool) : Continuous (levelAt w) :=
  (continuous_const.add (continuous_const.mul continuous_id)).congr fun t => (levelAt_eq w t).symm

theorem dist_levelAt (w : List Bool) (s t : ℝ) :
    dist (levelAt w s) (levelAt w t) = (1 / 3) ^ w.length * dist s t := by
  rw [levelAt_eq w s, levelAt_eq w t, Real.dist_eq, Real.dist_eq]
  rw [show levelAt w 0 + (1 / 3) ^ w.length * s - (levelAt w 0 + (1 / 3) ^ w.length * t) =
    (1 / 3) ^ w.length * (s - t) by ring, abs_mul, abs_of_nonneg (by positivity)]

theorem levelAt_append : ∀ (y w : List Bool) (t : ℝ),
    levelAt (y ++ w) t = levelAt w (levelAt y t)
  | [], _, _ => rfl
  | _ :: y, w, _ => levelAt_append y w _

theorem levelAt_mem_Ioo : ∀ (w : List Bool) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
    levelAt w t ∈ Ioo (0 : ℝ) 1
  | [], _, h => h
  | b :: w, _, h => levelAt_mem_Ioo w (by cases b <;> constructor <;> simp <;> linarith [h.1, h.2])

theorem column_subset_Ioo : column ⊆ Ioo (0 : ℝ) 1 := fun _ h =>
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A longer word with first continuation `x` lies in the third of `x`, strictly. -/
theorem levelAt_mem_third (y : List Bool) (x : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    levelAt (y ++ [x]) t ∈ if x then Ioo (2 / 3 : ℝ) 1 else Ioo (0 : ℝ) (1 / 3) := by
  rw [levelAt_append]
  obtain ⟨h1, h2⟩ := levelAt_mem_Ioo y ht
  cases x <;> simp only [levelAt, if_true, if_false, Bool.false_eq_true] <;>
    constructor <;> linarith

/-- The parameters, in the interval of a longer word, of a special level lie among four values
or outside the unit interval. -/
theorem special_orbit : ∀ (y : List Bool), y ≠ [] → ∀ {t γ : ℝ}, (γ = 11 / 36 ∨ γ = 25 / 36) →
    levelAt y t = γ → (t = 1 / 12 ∨ t = 11 / 12 ∨ t = 1 / 4 ∨ t = 3 / 4) ∨ t < 0 ∨ 1 < t
  | [x], _, t, γ, hγ, h => by
    cases x <;> simp only [levelAt, if_true, if_false, Bool.false_eq_true] at h <;>
      rcases hγ with rfl | rfl <;>
      first
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (by linarith))
        | exact Or.inl (Or.inl (by linarith))
        | exact Or.inl (Or.inr (Or.inl (by linarith)))
  | x :: z :: y, _, t, γ, hγ, h => by
    have h' := special_orbit (z :: y) (List.cons_ne_nil _ _) hγ h
    cases x <;> simp only [if_true, if_false, Bool.false_eq_true] at h' <;>
      rcases h' with (h' | h' | h' | h') | h' | h' <;>
      first
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (by linarith))
        | exact Or.inl (Or.inr (Or.inr (Or.inl (by linarith))))
        | exact Or.inl (Or.inr (Or.inr (Or.inr (by linarith))))

/-- A special level of a word lies in the column of no longer word. -/
theorem levelAt_ne_special {y w : List Bool} (hy : y ≠ []) {t γ : ℝ} (ht : t ∈ column)
    (hγ : γ = 11 / 36 ∨ γ = 25 / 36) : levelAt (y ++ w) t ≠ levelAt w γ := by
  intro h
  rw [levelAt_append] at h
  obtain ⟨h1, h2⟩ := ht
  rcases special_orbit y hy hγ ((levelAt_strictMono w).injective h) with
    (h' | h' | h' | h') | h' | h' <;> linarith

/-- A point of the open middle third of a word lies in the column of no longer word. -/
theorem levelAt_ne_middle {y w : List Bool} (hy : y ≠ []) {t m : ℝ} (ht : t ∈ column)
    (hm : m ∈ Icc (1 / 3 : ℝ) (2 / 3)) : levelAt (y ++ w) t ≠ levelAt w m := by
  intro h
  rw [levelAt_append] at h
  obtain ⟨z, x, rfl⟩ : ∃ z x, y = z ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
  have h' := levelAt_mem_third z x (column_subset_Ioo ht)
  rw [(levelAt_strictMono w).injective h] at h'
  obtain ⟨hm1, hm2⟩ := hm
  cases x <;> simp only [if_true, if_false, Bool.false_eq_true] at h' <;>
    linarith [h'.1, h'.2]

/-- The four positions of two words. -/
theorem word_cases : ∀ (v w : List Bool), v = w ∨ (∃ y ≠ [], v = y ++ w) ∨
    (∃ y ≠ [], w = y ++ v) ∨
    ∃ u y z x, v = y ++ [x] ++ u ∧ w = z ++ [!x] ++ u := by
  suffices H : ∀ (v w : List Bool), v = w ∨ (∃ a ≠ [], v = w ++ a) ∨ (∃ a ≠ [], w = v ++ a) ∨
      ∃ u a b x, v = u ++ (x :: a) ∧ w = u ++ ((!x) :: b) by
    intro v w
    rcases H v.reverse w.reverse with h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨u, a, b, x, h, h'⟩
    · exact Or.inl (List.reverse_injective h)
    · exact Or.inr (Or.inl ⟨a.reverse, by simpa using ha,
        List.reverse_injective (by simpa using h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a.reverse, by simpa using ha,
        List.reverse_injective (by simpa using h)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u.reverse, a.reverse, b.reverse, x,
        List.reverse_injective (by simpa using h), List.reverse_injective (by simpa using h')⟩))
  intro v
  induction v with
  | nil =>
    intro w
    cases w with
    | nil => exact Or.inl rfl
    | cons c w => exact Or.inr (Or.inr (Or.inl ⟨c :: w, List.cons_ne_nil _ _, rfl⟩))
  | cons x v ih =>
    intro w
    cases w with
    | nil => exact Or.inr (Or.inl ⟨x :: v, List.cons_ne_nil _ _, rfl⟩)
    | cons c w =>
      by_cases hxc : x = c
      · subst hxc
        rcases ih w with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨u, a, b, y, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x :: u, a, b, y, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[], v, w, x, rfl, by
          cases x <;> cases c <;> simp_all⟩))

/-- The columns of two words neither of which continues the other are disjoint. -/
theorem levelAt_ne_of_branch {u y z : List Bool} {x : Bool} {s t : ℝ} (hs : s ∈ column)
    (ht : t ∈ column) : levelAt (y ++ [x] ++ u) s ≠ levelAt (z ++ [!x] ++ u) t := by
  intro h
  rw [levelAt_append (y ++ [x]) u, levelAt_append (z ++ [!x]) u] at h
  have h1 := levelAt_mem_third y x (column_subset_Ioo hs)
  have h2 := levelAt_mem_third z (!x) (column_subset_Ioo ht)
  rw [(levelAt_strictMono u).injective h] at h1
  cases x <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DiscEmbedding
