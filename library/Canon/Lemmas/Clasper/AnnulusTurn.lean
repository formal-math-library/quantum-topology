/-
Arcs in the annulus that are graphs of angle functions, as links with one arc, and the shears of
the annulus that fix its boundary.
-/
import Canon.Lemmas.Clasper.Annulus
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.Thickened

/-!
# Graph arcs in the annulus

The annulus is `Circle × [0, 1]`; its boundary consists of the circles at the heights `0` and
`1`.

* `Clasper.annulusGraph b`: the arc from `(1, 0)` to `(1, 1)` that passes at the height `s`
  through the point of angle `b s`.
* `Clasper.annulusTurn n`: the arc that turns `n` times around the annulus.
* `Clasper.annulusBend`: the arc through the points of angle `s * (1 - s)`, which leaves the
  radial segment and comes back to it.
* `Clasper.annulusShear_apply_of_mem_boundary`: a shear whose angle function vanishes at the
  heights `0` and `1` fixes every point of the boundary of the annulus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The arc in the annulus `Circle × [0, 1]` that is the graph of the angle function `b`: at the
height `s` it passes through the point of the circle of angle `b s`.  The angles `b 0` and `b 1`
are multiples of `2π`, so that the arc runs from the point `(1, 0)` of the lower boundary circle
to the point `(1, 1)` of the upper one. -/
def annulusGraph (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) :
    Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0 :=
  { Link.ofGraph (J := 𝓡 1) (fun (_ : Fin 1) (s : Set.Icc (0 : ℝ) 1) => Circle.exp (b s))
      (fun _ => contMDiff_circleExp.comp (hb.contMDiff.comp contMDiff_subtypeVal_Icc))
      (fun _ _ _ _ => Subsingleton.elim _ _) with
    arc_zero' := fun _ => Prod.ext h0 rfl
    arc_one' := fun _ => Prod.ext h1 rfl }

/-- The arc of the graph of an angle function. -/
theorem annulusGraph_arc (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) (s : Set.Icc (0 : ℝ) 1) :
    (annulusGraph b hb h0 h1).arc 0 s = (Circle.exp (b s), s) := rfl

/-- The arc of the annulus that turns `n` times around while it climbs from `(1, 0)` to
`(1, 1)`: at the height `s` it passes through the point of angle `2π n s`.  For `n = 0` it is
the radial segment. -/
def annulusTurn (n : ℤ) :
    Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0 :=
  annulusGraph (fun s => 2 * Real.pi * n * s) (contDiff_const.mul contDiff_id) (by simp)
    (by
      rw [mul_one, mul_comm]
      exact Circle.exp_int_mul_two_pi n)

/-- The arc that turns `n` times. -/
theorem annulusTurn_arc (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    (annulusTurn n).arc 0 s = (Circle.exp (2 * Real.pi * n * s), s) := rfl

/-- The arc of the annulus from `(1, 0)` to `(1, 1)` through the points of angle `s * (1 - s)`:
it leaves the radial segment and comes back to it. -/
def annulusBend :
    Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0 :=
  annulusGraph (fun s => s * (1 - s)) (contDiff_id.mul (contDiff_const.sub contDiff_id))
    (by simp) (by simp)

/-- The bent arc. -/
theorem annulusBend_arc (s : Set.Icc (0 : ℝ) 1) :
    annulusBend.arc 0 s = (Circle.exp ((s : ℝ) * (1 - s)), s) := rfl

/-- A shear of the annulus whose angle function vanishes at the heights `0` and `1` fixes every
point of the two boundary circles, at every time. -/
theorem annulusShear_apply_of_mem_boundary (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : b 0 = 0)
    (h1 : b 1 = 0) (t : ℝ) {q : Circle × Set.Icc (0 : ℝ) 1}
    (hq : q ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) :
    annulusShear b hb t q = q := by
  rw [annulusShear_apply]
  refine Prod.ext ?_ rfl
  rcases (mem_boundary_thickened_iff q).1 hq with h | h
  · show Circle.exp (t * b q.2) * q.1 = q.1
    rw [h, h0, mul_zero, Circle.exp_zero, one_mul]
  · show Circle.exp (t * b q.2) * q.1 = q.1
    rw [h, h1, mul_zero, Circle.exp_zero, one_mul]

end Clasper
