import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic.FinCases

/-!
# The tetrahedral symmetry of the `6j`-symbols

The six spins of a `6j`-symbol sit on the edges of a tetrahedron.  The symbol does not change when
the vertices are permuted, neither the classical one nor the quantum one at a level.

## Main results

* `Checks.TetrahedralSymmetry.wignerSixJ_perm`
* `Checks.TetrahedralSymmetry.unitarySixJ_perm`
-/

open Finset QuantumGroup

noncomputable section

namespace Checks.TetrahedralSymmetry

variable (fact : ℕ → ℝ)

/-- The factor of a face. -/
def face (a b c : ℚ) : ℝ :=
  √(fact ⌊a + b - c⌋₊ * fact ⌊a - b + c⌋₊ * fact ⌊-a + b + c⌋₊ / fact (⌊a + b + c⌋₊ + 1))

/-- The factor of a face does not change when its first two spins are exchanged. -/
theorem face_swap (a b c : ℚ) : face fact b a c = face fact a b c := by
  rw [face, face, add_comm b a, show b - a + c = -a + b + c by ring,
    show -b + a + c = a - b + c by ring, mul_right_comm]

/-- The factor of a face does not change when its last two spins are exchanged. -/
theorem face_swap' (a b c : ℚ) : face fact a c b = face fact a b c := by
  rw [face, face, show a + c - b = a - b + c by ring, show a - c + b = a + b - c by ring,
    show -a + c + b = -a + b + c by ring, show a + c + b = a + b + c by ring,
    mul_comm (fact ⌊a - b + c⌋₊)]

/-- The factor of a face does not change when its first and its last spin are exchanged. -/
theorem face_rev (a b c : ℚ) : face fact c b a = face fact a b c := by
  rw [face_swap, face_swap', face_swap]

/-- The alternating sum of Racah's formula, from the largest sum over a face to the least sum over a
quadrilateral. -/
def raSum (t₀ t₁ t₂ t₃ q₀ q₁ q₂ : ℕ) : ℝ :=
  ∑ z ∈ Icc (max (max t₀ t₁) (max t₂ t₃)) (min q₀ (min q₁ q₂)),
    (-1) ^ z * fact (z + 1) / (fact (z - t₀) * fact (z - t₁) * fact (z - t₂) * fact (z - t₃) *
      (fact (q₀ - z) * fact (q₁ - z) * fact (q₂ - z)))

/-- Racah's formula is the product of the factors of the four faces and the alternating sum. -/
theorem racahFormula_eq (j : Fin 6 → ℚ) :
    racahFormula fact j = face fact (j 0) (j 1) (j 2) * face fact (j 0) (j 4) (j 5) *
      face fact (j 3) (j 1) (j 5) * face fact (j 3) (j 4) (j 2) *
      raSum fact ⌊j 0 + j 1 + j 2⌋₊ ⌊j 0 + j 4 + j 5⌋₊ ⌊j 3 + j 1 + j 5⌋₊ ⌊j 3 + j 4 + j 2⌋₊
        ⌊j 0 + j 1 + j 3 + j 4⌋₊ ⌊j 0 + j 2 + j 3 + j 5⌋₊ ⌊j 1 + j 2 + j 4 + j 5⌋₊ := by
  simp [racahFormula, face, raSum, Fin.prod_univ_four, Fin.prod_univ_three]

/-- The alternating sum does not change when the first two sums over faces and the first two sums
over quadrilaterals are exchanged. -/
theorem raSum_swap₁ (t₀ t₁ t₂ t₃ q₀ q₁ q₂ : ℕ) :
    raSum fact t₁ t₀ t₂ t₃ q₁ q₀ q₂ = raSum fact t₀ t₁ t₂ t₃ q₀ q₁ q₂ := by
  rw [raSum, raSum, max_comm t₁, min_left_comm]
  exact sum_congr rfl fun z _ => by ring

/-- The alternating sum does not change when the last two sums over faces are exchanged. -/
theorem raSum_swap₂ (t₀ t₁ t₂ t₃ q₀ q₁ q₂ : ℕ) :
    raSum fact t₀ t₁ t₃ t₂ q₁ q₀ q₂ = raSum fact t₀ t₁ t₂ t₃ q₀ q₁ q₂ := by
  rw [raSum, raSum, max_comm t₃, min_left_comm]
  exact sum_congr rfl fun z _ => by ring

/-- The alternating sum does not change when the second and the fourth sum over faces and the first
and the last sum over quadrilaterals are exchanged. -/
theorem raSum_swap₃ (t₀ t₁ t₂ t₃ q₀ q₁ q₂ : ℕ) :
    raSum fact t₀ t₃ t₂ t₁ q₂ q₁ q₀ = raSum fact t₀ t₁ t₂ t₃ q₀ q₁ q₂ := by
  rw [raSum, raSum, show max (max t₀ t₃) (max t₂ t₁) = max (max t₀ t₁) (max t₂ t₃) by omega,
    show min q₂ (min q₁ q₀) = min q₀ (min q₁ q₂) by omega]
  exact sum_congr rfl fun z _ => by ring

/-- Racah's formula does not change when the second and third, and the fifth and sixth spin are
exchanged. -/
theorem racahFormula_swap₁ (a b c d e f : ℚ) :
    racahFormula fact ![a, c, b, d, f, e] = racahFormula fact ![a, b, c, d, e, f] := by
  simp only [racahFormula_eq, Matrix.cons_val]
  rw [← raSum_swap₂, face_swap' fact a b c, face_swap' fact a e f, face_swap' fact d e c,
    face_swap' fact d b f]
  simp only [add_comm, add_left_comm]
  ring

/-- Racah's formula does not change when the first and third, and the fourth and sixth spin are
exchanged. -/
theorem racahFormula_swap₂ (a b c d e f : ℚ) :
    racahFormula fact ![c, b, a, f, e, d] = racahFormula fact ![a, b, c, d, e, f] := by
  simp only [racahFormula_eq, Matrix.cons_val]
  rw [← raSum_swap₃, face_rev fact a b c, face_rev fact d e c, face_rev fact d b f,
    face_rev fact a e f]
  simp only [add_comm, add_left_comm]
  ring

/-- Racah's formula does not change when the second and sixth, and the third and fifth spin are
exchanged. -/
theorem racahFormula_swap₃ (a b c d e f : ℚ) :
    racahFormula fact ![a, f, e, d, c, b] = racahFormula fact ![a, b, c, d, e, f] := by
  simp only [racahFormula_eq, Matrix.cons_val]
  rw [← raSum_swap₁, face_swap' fact a b c, face_swap' fact a e f, face_swap' fact d e c,
    face_swap' fact d b f]
  simp only [add_comm, add_left_comm]
  ring

/-- The spins on the edges of a tetrahedron, in the places of the symbol. -/
def edges (j : Fin 4 → Fin 4 → ℚ) : Fin 6 → ℚ :=
  ![j 0 1, j 1 2, j 0 2, j 2 3, j 0 3, j 1 3]

/-- Racah's formula does not change when the vertices of the tetrahedron are permuted. -/
theorem racahFormula_perm (σ : Equiv.Perm (Fin 4)) :
    ∀ j : Fin 4 → Fin 4 → ℚ, (∀ a b, j a b = j b a) →
      racahFormula fact (edges fun a b => j (σ a) (σ b)) = racahFormula fact (edges j) := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | one => exact fun _ _ => rfl
  | mul σ τ _ _ hσ hτ =>
    exact fun j hj => (hτ (fun a b => j (σ a) (σ b)) fun _ _ => hj _ _).trans (hσ j hj)
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    intro j hj
    fin_cases i
    · refine Eq.trans (congrArg _ ?_) (racahFormula_swap₁ fact _ _ _ _ _ _)
      show ![j 1 0, j 0 2, j 1 2, j 2 3, j 1 3, j 0 3] = _
      rw [hj 1 0]
    · refine Eq.trans (congrArg _ ?_) (racahFormula_swap₂ fact _ _ _ _ _ _)
      show ![j 0 2, j 2 1, j 0 1, j 1 3, j 0 3, j 2 3] = _
      rw [hj 2 1]
    · refine Eq.trans (congrArg _ ?_) (racahFormula_swap₃ fact _ _ _ _ _ _)
      show ![j 0 1, j 1 3, j 0 3, j 3 2, j 0 2, j 1 2] = _
      rw [hj 3 2]

/-- **The tetrahedral symmetry of the classical symbol.** -/
theorem wignerSixJ_perm {j : Fin 4 → Fin 4 → ℚ} (hj : ∀ a b, j a b = j b a)
    (σ : Equiv.Perm (Fin 4)) :
    wignerSixJ (edges fun a b => j (σ a) (σ b)) = wignerSixJ (edges j) :=
  racahFormula_perm _ σ j hj

/-- **The tetrahedral symmetry of the quantum symbol.** -/
theorem unitarySixJ_perm (r : ℕ) {j : Fin 4 → Fin 4 → ℚ} (hj : ∀ a b, j a b = j b a)
    (σ : Equiv.Perm (Fin 4)) :
    unitarySixJ r (edges fun a b => j (σ a) (σ b)) = unitarySixJ r (edges j) :=
  racahFormula_perm _ σ j hj

end Checks.TetrahedralSymmetry

end
