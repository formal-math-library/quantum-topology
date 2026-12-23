/-
The fans of the rectangle and of the hexagon of the standard pair.
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.Fan

/-!
# The rectangle and the hexagon

The section of the box of the standard handlebody of genus three, in the coordinates
`(3 xs, 3 (z + 1))` with `xs` twice the first coordinate, is a rectangle; it is matched with the
hexagon which has one long side facing each slot of the flat Y-clasper, in units of `1/80`, the
second coordinate divided by `-√3`.  The vertices are the corners, the ends of the feet of the
handles and two further points of the side away from slot `0`.

## Main definitions and results

* `FiniteTypeFoundations.rectFan`, `FiniteTypeFoundations.hexFan`.
* `FiniteTypeFoundations.hexBound_fanMap_iff`: the rectangle goes onto the hexagon.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ} [NeZero n]

/-- The cross product with integer entries. -/
def intCross (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- A sequence of integer vectors is a fan when its signs are right. -/
theorem isFan_of_int (u : Fin n → ℤ × ℤ)
    (h1 : ∀ j, intCross (u j) (u (j + 1)) < 0) (h2 : ∀ i, intCross (u (i - 1)) (u (i + 1)) ≤ 0)
    (h3 : ∀ i j, i ≠ j → i ≠ j + 1 →
      (0 ≤ intCross (u j) (u (i + 1)) ∧ 0 ≤ intCross (u (j + 1)) (u (i + 1))) ∨
        (0 ≤ intCross (u (i - 1)) (u j) ∧ 0 ≤ intCross (u (i - 1)) (u (j + 1))) ∨
        0 ≤ intCross (u j) (u (i + 1)) + intCross (u (i - 1)) (u j) ∧
          0 ≤ intCross (u (j + 1)) (u (i + 1)) + intCross (u (i - 1)) (u (j + 1)))
    (h4 : ∀ p, ∃ j, 0 ≤ planeCross ((u j).1, (u j).2) p) :
    IsFan fun i => (((u i).1 : ℝ), ((u i).2 : ℝ)) := by
  have key : ∀ i j, planeCross (((u i).1 : ℝ), ((u i).2 : ℝ)) (((u j).1 : ℝ), ((u j).2 : ℝ)) =
      (intCross (u i) (u j) : ℝ) := fun i j => by simp [planeCross, intCross]
  refine ⟨fun j => ?_, fun i => ?_, fun i j hi hj => ?_, h4⟩
  · rw [key]
    exact_mod_cast h1 j
  · rw [key]
    exact_mod_cast h2 i
  · simp only [key]
    exact_mod_cast h3 i j hi hj

/-- The corners and the ends of the feet on the rectangle. -/
def rectVertex : Fin 10 → ℤ × ℤ :=
  ![(-6, 3), (-4, 3), (-2, 3), (-1, 3), (1, 3), (2, 3), (4, 3), (6, 3), (6, -3), (-6, -3)]

/-- Their places on the hexagon. -/
def hexVertex : Fin 10 → ℤ × ℤ :=
  ![(-337, 94), (-337, 141), (-43, 239), (380, 98), (380, -98), (-43, -239), (-337, -141),
    (-337, -94), (-337, -47), (-337, 47)]

/-- The fan of the rectangle. -/
def rectFan (i : Fin 10) : ℝ × ℝ := ((rectVertex i).1, (rectVertex i).2)

/-- The fan of the hexagon. -/
def hexFan (i : Fin 10) : ℝ × ℝ := ((hexVertex i).1, (hexVertex i).2)

theorem isFan_rectFan : IsFan rectFan := by
  refine isFan_of_int rectVertex (by decide) (by decide) (by decide) fun p => ?_
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h7 := hcon 7
  have h9 := hcon 9
  simp [planeCross, rectVertex] at h7 h9
  linarith

theorem isFan_hexFan : IsFan hexFan := by
  refine isFan_of_int hexVertex (by decide) (by decide) (by decide) fun p => ?_
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h3 := hcon 3
  have h4 := hcon 4
  have h8 := hcon 8
  have h9 := hcon 9
  simp [planeCross, hexVertex] at h3 h4 h8 h9
  linarith

/-- A linear functional of the plane. -/
def planeFunctional (a b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

theorem planeFunctional_apply (a b : ℝ) (p : ℝ × ℝ) :
    planeFunctional a b p = a * p.1 + b * p.2 := rfl

/-- The sides of the rectangle. -/
def rectBound : Fin 4 → ℝ × ℝ →ₗ[ℝ] ℝ :=
  ![planeFunctional (1 / 6) 0, planeFunctional (-1 / 6) 0, planeFunctional 0 (1 / 3),
    planeFunctional 0 (-1 / 3)]

/-- The sides of the hexagon. -/
def hexBound : Fin 6 → ℝ × ℝ →ₗ[ℝ] ℝ :=
  ![planeFunctional (1 / 380) 0, planeFunctional (-1 / 760) (-3 / 760),
    planeFunctional (-1 / 760) (3 / 760), planeFunctional (1 / 674) (3 / 674),
    planeFunctional (1 / 674) (-3 / 674), planeFunctional (-1 / 337) 0]

theorem rectBound_le (k : Fin 4) (i : Fin 10) : rectBound k (rectFan i) ≤ 1 := by
  fin_cases k <;> fin_cases i <;>
    norm_num [rectBound, rectFan, rectVertex, planeFunctional_apply]

theorem hexBound_le (k : Fin 6) (i : Fin 10) : hexBound k (hexFan i) ≤ 1 := by
  fin_cases k <;> fin_cases i <;> norm_num [hexBound, hexFan, hexVertex, planeFunctional_apply]

/-- The side of the rectangle over each sector. -/
theorem exists_rectBound_eq (j : Fin 10) :
    ∃ k, rectBound k (rectFan j) = 1 ∧ rectBound k (rectFan (j + 1)) = 1 :=
  ⟨![2, 2, 2, 2, 2, 2, 2, 0, 3, 1] j, by
    fin_cases j <;> simp [rectBound, rectFan, rectVertex, planeFunctional_apply, Matrix.cons_val]⟩

/-- The side of the hexagon over each sector. -/
theorem exists_hexBound_eq (j : Fin 10) :
    ∃ k, hexBound k (hexFan j) = 1 ∧ hexBound k (hexFan (j + 1)) = 1 :=
  ⟨![5, 2, 3, 0, 4, 1, 5, 5, 5, 5] j, by
    fin_cases j <;> simp [hexBound, hexFan, hexVertex, planeFunctional_apply, Matrix.cons_val] <;>
      norm_num⟩

/-- The rectangle goes onto the hexagon, inside onto inside. -/
theorem hexBound_fanMap_iff (p : ℝ × ℝ) :
    ((∀ k, hexBound k (fanMap rectFan hexFan p) ≤ 1) ↔ ∀ k, rectBound k p ≤ 1) ∧
      ((∀ k, hexBound k (fanMap rectFan hexFan p) < 1) ↔ ∀ k, rectBound k p < 1) := by
  obtain ⟨j, α, β, hα, hβ, rfl⟩ := isFan_rectFan.exists_sector p
  rw [isFan_rectFan.fanMap_sector hα hβ]
  obtain ⟨h1, h2⟩ := fanPolygon_iff rectBound_le (exists_rectBound_eq j) hα hβ
  obtain ⟨h3, h4⟩ := fanPolygon_iff hexBound_le (exists_hexBound_eq j) hα hβ
  exact ⟨h3.trans h1.symm, h4.trans h2.symm⟩

end FiniteTypeFoundations

end
