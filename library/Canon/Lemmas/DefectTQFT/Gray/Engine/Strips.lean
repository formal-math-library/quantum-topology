/-
Diagrams in a square that consist of strips.
-/
import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine

/-!
# Strip diagrams

The string diagram on a face of a decorated cube consists of strips: between two consecutive
levels there are the same markers in strictly increasing positions, and what is drawn depends
only on the position relative to them; at a level between two strips a line passes or the number of
markers changes.

## Main definitions

* `DefectTQFT.SamePosition`, `DefectTQFT.IsStrips`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The heights `x` and `x'` lie in the same way relative to corresponding positions. -/
def SamePosition {κ : Type*} (p p' : κ → ℝ) (x x' : ℝ) : Prop :=
  ∀ k, (x ≤ p k ↔ x' ≤ p' k) ∧ (p k ≤ x ↔ p' k ≤ x')

/-- The labels `d` of the unit square, continued to the plane, form `m` strips between the levels
`s`, the strip after the level `l` with the markers `p l 0, …, p l (N l)`, the first and the last
being the two ends of the interval. Outside the bulk are exactly the other markers, and finitely
many heights at each level; at each level between two strips there is a line or the number of
markers changes. -/
structure IsStrips {L : Fin 4 → Type u} (d : ℝ → ℝ → Σ i, L i) (m : ℕ) (s : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → ℝ → ℝ) : Prop where
  level_zero : s 0 = 0
  level_last : s m = 1
  level_lt : ∀ l < m, s l < s (l + 1)
  pa_marker : ∀ l < m, ∀ k ≤ N l, IsPiecewiseAffine (p l k)
  marker_zero : ∀ l < m, ∀ t, p l 0 t = 0
  marker_last : ∀ l < m, ∀ t, p l (N l) t = 1
  marker_le : ∀ l < m, ∀ t ∈ Icc (s l) (s (l + 1)), ∀ k < N l, p l k t ≤ p l (k + 1) t
  marker_lt : ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ k < N l, p l k t < p l (k + 1) t
  special_iff : ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ x,
    (d x t).1 ≠ 3 ↔ ∃ k, 0 < k ∧ k < N l ∧ x = p l k t
  no_line : ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ x, (d x t).1 ≠ 1
  eq_of_position : ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ t' ∈ Ioo (s l) (s (l + 1)), ∀ x x',
    SamePosition (fun k : Fin (N l + 1) => p l k t) (fun k => p l k t') x x' → d x t = d x' t'
  finite_special : ∀ l ≤ m, {x | (d x (s l)).1 ≠ 3}.Finite
  special_mem : ∀ l ≤ m, ∀ x, (d x (s l)).1 ≠ 3 → x ∈ Ioo (0 : ℝ) 1
  eq_of_position_level : ∀ l ≤ m, ∀ x x',
    SamePosition (fun y : {y | y = 0 ∨ y = 1 ∨ (d y (s l)).1 ≠ 3} => (y : ℝ)) (fun y => (y : ℝ))
      x x' → d x (s l) = d x' (s l)
  exists_jump : ∀ l, 0 < l → l < m → (∃ x, (d x (s l)).1 = 1) ∨ N (l - 1) ≠ N l

end DefectTQFT

end
