/-
A string link in the thickened torus that runs around the first circle, and the winding of loops
in the circle under homotopy.
-/
import Canon.Lemmas.Clasper.TurnBraid
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A string link running around the thickened torus

* `Clasper.torusTurn m`: the string link on one string over the point `(1, 1)` of the torus
  `Circle × Circle` whose arc, while it climbs from the bottom to the top of the thickened torus,
  runs `m` times around the first circle.
* `Clasper.eq_zero_of_circle_homotopy`: the loop `t ↦ exp (2π i m t)` of the circle is homotopic
  to the constant loop, with fixed end points, only for `m = 0`.  The proof lifts the homotopy
  through the covering of the circle by the line.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-- The string link on one string in the thickened torus over the point `(1, 1)` that runs `m`
times around the first circle: its arc is `t ↦ ((exp (2π i m t), 1), t)`. -/
def torusTurn (m : ℤ) :
    Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval)
      (fun e : Fin 1 × Bool => (((1 : Circle), (1 : Circle)),
        if e.2 then (1 : unitInterval) else 0)) 0 :=
  (ofPaths (I := (𝓡 1).prod (𝓡 1))
    (fun (_ : Fin 1) (t : unitInterval) => (Circle.exp (2 * Real.pi * m * (t : ℝ)), (1 : Circle)))
    (fun _ => (contMDiff_circleExp.comp
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc)).prodMk
        contMDiff_const)
    (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun _ => exists_boundary_function _ _)).withPattern _
    (fun _ => Prod.ext (Prod.ext (by
      show Circle.exp (2 * Real.pi * m * ((0 : unitInterval) : ℝ)) = 1
      simp) rfl) rfl)
    (fun _ => Prod.ext (Prod.ext (by
      show Circle.exp (2 * Real.pi * m * ((1 : unitInterval) : ℝ)) = 1
      rw [Set.Icc.coe_one, mul_one, mul_comm]
      exact Circle.exp_int_mul_two_pi m) rfl) rfl)

/-- The arc of the string link that runs `m` times around the thickened torus. -/
theorem torusTurn_arc (m : ℤ) (t : unitInterval) :
    (torusTurn m).arc 0 t = ((Circle.exp (2 * Real.pi * m * (t : ℝ)), (1 : Circle)), t) := rfl

/-- A loop of the circle that winds `m` times is homotopic to the constant loop, with fixed end
points, only if `m = 0`: the lift of the homotopy to the line joins the lifts `t ↦ 2π m t` and
`t ↦ 0` of the two loops, which start at `0`, and keeps their end points together. -/
theorem eq_zero_of_circle_homotopy {m : ℤ} {G : unitInterval × unitInterval → Circle}
    (hG : Continuous G) (h0 : ∀ t : unitInterval, G (0, t) = Circle.exp (2 * Real.pi * m * (t : ℝ)))
    (h1 : ∀ t, G (1, t) = 1) (hs : ∀ s, G (s, 0) = 1 ∧ G (s, 1) = 1) : m = 0 := by
  let γ₀ : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (2 * Real.pi * m * (t : ℝ)), by fun_prop⟩
  let γ₁ : C(unitInterval, Circle) := ContinuousMap.const _ 1
  have hrel : γ₀.HomotopicRel γ₁ {0, 1} := by
    refine ⟨⟨⟨⟨G, hG⟩, fun t => h0 t, fun t => h1 t⟩, ?_⟩⟩
    rintro s t (rfl | rfl)
    · show G (s, 0) = Circle.exp (2 * Real.pi * m * ((0 : unitInterval) : ℝ))
      rw [(hs s).1]
      simp
    · show G (s, 1) = Circle.exp (2 * Real.pi * m * ((1 : unitInterval) : ℝ))
      rw [(hs s).2, Set.Icc.coe_one, mul_one, mul_comm]
      exact (Circle.exp_int_mul_two_pi m).symm
  have hγ₀ : γ₀ 0 = Circle.exp 0 := by
    show Circle.exp (2 * Real.pi * m * ((0 : unitInterval) : ℝ)) = Circle.exp 0
    simp
  have hγ₁ : γ₁ 0 = Circle.exp 0 := by
    show (1 : Circle) = Circle.exp 0
    simp
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hrel 0 hγ₀ hγ₁
  let Γ₀ : C(unitInterval, ℝ) := ⟨fun t => 2 * Real.pi * m * (t : ℝ), by fun_prop⟩
  have hΓ₀ : Γ₀ = Circle.isCoveringMap_exp.liftPath γ₀ 0 hγ₀ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ₀).2 ⟨rfl, by simp [Γ₀]⟩
  have hΓ₁ : ContinuousMap.const unitInterval (0 : ℝ) =
      Circle.isCoveringMap_exp.liftPath γ₁ 0 hγ₁ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ₁).2 ⟨by ext t; simp [γ₁], rfl⟩
  rw [← hΓ₀, ← hΓ₁] at key
  have h2 : 2 * Real.pi * (m : ℝ) * ((1 : unitInterval) : ℝ) = 0 := key
  rw [Set.Icc.coe_one, mul_one] at h2
  have h3 : (m : ℝ) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by positivity)
    · exact h
  exact_mod_cast h3

end Clasper
