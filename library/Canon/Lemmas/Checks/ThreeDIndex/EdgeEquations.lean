/-
The rows of the Neumann–Zagier matrix as edge equations with one angle eliminated.
-/
import Canon.ThreeDIndex.Index
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The edge equations of an ideal triangulation

Angles of the three types in every tetrahedron with sum `π` satisfy the equation of an edge when
they add up to `2π` around it.  Eliminating the angle of the type `Q t` in every tetrahedron gives
a linear equation in the two others, and `edgeEquationRow Q e` is its row of coefficients: no other
integers serve for all angles.
-/

noncomputable section

open Finset Real

namespace Checks.ThreeDIndex

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A sum over the three types, that of `q` last. -/
theorem sum_types (q : Fin 3) (f : Fin 3 → ℝ) : ∑ j, f j = f (q + 2) + f (q + 1) + f q := by
  rw [Fin.sum_univ_three]
  fin_cases q
  · show _ = f 2 + f 1 + f 0
    ring
  · show _ = f 0 + f 2 + f 1
    ring
  · show _ = f 1 + f 0 + f 2
    ring

/-- The defect of the equation of an edge, with the angle of the type `Q t` eliminated: it is
`A Z + B Z'' - π ν` for the row `(A | B)` of `e`. -/
theorem angleSum_sub_eq (Q : T.Tet → Fin 3) (e : T.Edge) {α : T.Tet → Fin 3 → ℝ}
    (hα : ∀ t, ∑ j, α t j = π) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j - 2 * π =
      ∑ t, ((T.edgeEquationRow Q e t).1 * α t (Q t + 2) +
          (T.edgeEquationRow Q e t).2 * α t (Q t + 1)) -
        π * (2 - ∑ t, (T.edgeCount e t (Q t) : ℝ)) := by
  have key (t : T.Tet) : ∑ j, (T.edgeCount e t j : ℝ) * α t j =
      (T.edgeEquationRow Q e t).1 * α t (Q t + 2) +
        (T.edgeEquationRow Q e t).2 * α t (Q t + 1) + π * T.edgeCount e t (Q t) := by
    have h := hα t
    rw [sum_types (Q t)] at h ⊢
    rw [← h]
    simp only [edgeEquationRow]
    push_cast
    ring
  simp only [key, sum_add_distrib, ← mul_sum]
  ring

/-- **Only this row serves:** numbers `r` and `n` for which `r.1 Z + r.2 Z'' - π n` is the defect of
the edge equation at all angles are the row of the edge and its constant. -/
theorem eq_edgeEquationRow (Q : T.Tet → Fin 3) (e : T.Edge) {r : T.Tet → ℤ × ℤ} {n : ℤ}
    (h : ∀ α : T.Tet → Fin 3 → ℝ, (∀ t, ∑ j, α t j = π) →
      ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j - 2 * π =
        ∑ t, ((r t).1 * α t (Q t + 2) + (r t).2 * α t (Q t + 1)) - π * n) :
    r = T.edgeEquationRow Q e ∧ n = 2 - ∑ t, (T.edgeCount e t (Q t) : ℤ) := by
  classical
  have hne : ∀ q : Fin 3, q + 2 ≠ q + 1 ∧ q ≠ q + 1 ∧ q ≠ q + 2 := by decide
  -- the angles `x t` and `y t` at the two kept types
  let α (x y : T.Tet → ℝ) (t : T.Tet) (j : Fin 3) : ℝ :=
    if j = Q t + 2 then x t else if j = Q t + 1 then y t else π - x t - y t
  have h2 (x y : T.Tet → ℝ) (t : T.Tet) : α x y t (Q t + 2) = x t := if_pos rfl
  have h1 (x y : T.Tet → ℝ) (t : T.Tet) : α x y t (Q t + 1) = y t := by
    simp only [α, if_neg (hne (Q t)).1.symm, if_true]
  have h0 (x y : T.Tet → ℝ) (t : T.Tet) : α x y t (Q t) = π - x t - y t := by
    simp only [α, if_neg (hne (Q t)).2.2, if_neg (hne (Q t)).2.1]
  have hsum (x y : T.Tet → ℝ) (t : T.Tet) : ∑ j, α x y t j = π := by
    rw [sum_types (Q t), h2, h1, h0]
    ring
  have key (x y : T.Tet → ℝ) :
      ∑ t, ((r t).1 * x t + (r t).2 * y t) - π * n =
        ∑ t, ((T.edgeEquationRow Q e t).1 * x t + (T.edgeEquationRow Q e t).2 * y t) -
          π * (2 - ∑ t, (T.edgeCount e t (Q t) : ℝ)) := by
    have := (h _ (hsum x y)).symm.trans (angleSum_sub_eq T Q e (hsum x y))
    simpa only [h1, h2] using this
  have hn : (n : ℝ) = 2 - ∑ t, (T.edgeCount e t (Q t) : ℝ) := by
    have := key 0 0
    simp only [Pi.zero_apply, mul_zero, add_zero, sum_const_zero, zero_sub, neg_inj] at this
    exact mul_left_cancel₀ pi_ne_zero this
  refine ⟨funext fun t => Prod.ext ?_ ?_, by exact_mod_cast hn⟩
  · have := key (Pi.single t 1) 0
    rw [hn] at this
    simpa [Pi.single_apply] using this
  · have := key 0 (Pi.single t 1)
    rw [hn] at this
    simpa [Pi.single_apply] using this

end Checks.ThreeDIndex

end
