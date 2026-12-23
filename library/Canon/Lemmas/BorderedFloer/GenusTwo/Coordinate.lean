/-
A coordinate on a hyperelliptic curve of genus two that vanishes at a branch point.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticStar

/-!
# A coordinate on a curve of genus two

The hyperelliptic curve of genus two is `y² = v ∏ (1 - τ j v)`, up to a positive factor, where `v`
is a coordinate of the line and `τ j = c j - i` for five real numbers `c j ≥ 0`.  So one branch
point is zero and the others lie on the circle with diameter `[0, i]`.

## Main definitions

* `BorderedFloer.GenusTwo.pole`: the numbers `τ j`.
* `BorderedFloer.GenusTwo.pt`: the point over `v` with a given square root.

## Main results

* `BorderedFloer.GenusTwo.form_eq`: the equation.
-/

open Set FloerAnalysis.Diag.Hyperelliptic Complex
open scoped Manifold

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The five real numbers. -/
def mark : Fin 5 → ℝ := ![0, 1 / 25, 1 / 4, 4, 25]

theorem mark_eq : mark 0 = 0 ∧ mark 1 = 1 / 25 ∧ mark 2 = 1 / 4 ∧ mark 3 = 4 ∧ mark 4 = 25 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The inverses of the branch points. -/
def pole (j : Fin 5) : ℂ := mark j - I

/-- The surface. -/
abbrev Surf : Type := Curve 2

/-- The polynomial of the curve. -/
def poly (v : ℂ) : ℂ := (8 / 13) ^ 2 * (v * ∏ j, (1 - pole j * v))

/-- **The equation of the curve.** -/
theorem form_eq (v : ℂ) : form 2 (1 + (I - 1) * v) (1 + (I + 1) * v) = poly v := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := mark_eq
  simp only [form, Fintype.prod_prod_type, Fintype.prod_option, Fin.prod_univ_two, root, axisPoint,
    poly, Fin.prod_univ_five, pole, h0, h1, h2, h3, h4]
  norm_num
  ring

theorem det_ne : (1 : ℂ) * (I + 1) ≠ (I - 1) * 1 := fun h =>
  two_ne_zero (α := ℂ) (by linear_combination h)

/-- The point over `v` with the square root `Y` of the polynomial. -/
def pt (v Y : ℂ) : Surf := point 2 (1 + (I - 1) * v) (1 + (I + 1) * v) Y

theorem isWeighted {v Y : ℂ} (h : Y ^ 2 = poly v) :
    IsWeighted 2 (1 + (I - 1) * v) (1 + (I + 1) * v) Y :=
  ⟨ne_zero_or_ne_zero det_ne v, h.trans (form_eq v).symm⟩

/-- The point determines the coordinate and the square root. -/
theorem pt_eq_pt_iff {v Y v' Y' : ℂ} (h : Y ^ 2 = poly v) (h' : Y' ^ 2 = poly v') :
    pt v Y = pt v' Y' ↔ v = v' ∧ Y = Y' := by
  refine ⟨fun e => ?_, fun e => by rw [e.1, e.2]⟩
  obtain rfl : v = v' := by
    have := mul_eq_mul_of_point_eq (isWeighted h) (isWeighted h') e
    linear_combination (-1 / 2) * this
  exact ⟨rfl, eq_of_point_eq (isWeighted h) (isWeighted h') e⟩

/-- The point depends continuously on the coordinate and the square root. -/
theorem continuousOn_pt {X : Type*} [TopologicalSpace X] {s : Set X} {v Y : X → ℂ}
    (hv : ContinuousOn v s) (hY : ContinuousOn Y s) (h : ∀ x ∈ s, Y x ^ 2 = poly (v x)) :
    ContinuousOn (fun x => pt (v x) (Y x)) s :=
  continuousOn_point (by fun_prop) (by fun_prop) hY fun x hx => isWeighted (h x hx)

/-- The point depends holomorphically on the coordinate and the square root. -/
theorem mdifferentiableOn_pt {U : Set ℂ} (hU : IsOpen U) {v Y : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v U) (hY : DifferentiableOn ℂ Y U)
    (h : ∀ z ∈ U, Y z ^ 2 = poly (v z)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => pt (v z) (Y z)) U :=
  mdifferentiableOn_point hU (by fun_prop) (by fun_prop) hY fun x hx => isWeighted (h x hx)

end BorderedFloer.GenusTwo

end
