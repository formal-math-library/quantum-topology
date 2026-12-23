/-
Cutting a based bundle over the cylinder along the middle circle.
-/
import Canon.FiniteGauge.BasedBundle
import Canon.FiniteGauge.Pullback
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Cutting a based bundle over the cylinder along the middle circle

The cylinder `[0, 1] × S¹` has the two boundary circles `{0} × S¹` and `{1} × S¹`, marked by the
points `(0, 1)` and `(1, 1)`.  A based bundle over it is a principal bundle with a chosen point
over each of the two marked points.  Cutting the cylinder along the middle circle `{1/2} × S¹`
gives two cylinders, and a based bundle over the cylinder with a point chosen over the point
`(1/2, 1)` of the middle circle is cut into two based bundles over the cylinder.

## Main definitions

* `FiniteGauge.cylinderPoints`: the two marked points of the cylinder.
* `FiniteGauge.cylinderMid`: the base point of the middle circle.
* `FiniteGauge.cylinderHalf s`: the cylinder as the first (`s = 0`) or second (`s = 1`) half of
  itself.
* `FiniteGauge.BasedBundle.cylinderFirst`, `FiniteGauge.BasedBundle.cylinderSecond`: the two
  pieces of a based bundle over the cylinder which is cut along the middle circle.
-/

universe v

noncomputable section

namespace FiniteGauge

/-- The two marked points `(0, 1)` and `(1, 1)` of the cylinder `[0, 1] × S¹`: the base points
of its two boundary circles `{0} × S¹` and `{1} × S¹`, each parametrised by the circle. -/
def cylinderPoints : Fin 2 → unitInterval × Circle :=
  ![(0, 1), (1, 1)]

/-- The point `(1/2, 1)` of the cylinder: the base point of the middle circle `{1/2} × S¹`. -/
def cylinderMid : unitInterval × Circle :=
  (⟨1 / 2, by norm_num, by norm_num⟩, 1)

/-- The cylinder as a half of itself: `cylinderHalf 0` maps `(t, z)` to `(t / 2, z)`, onto the
half `[0, 1/2] × S¹`, and `cylinderHalf 1` maps `(t, z)` to `((1 + t) / 2, z)`, onto the half
`[1/2, 1] × S¹`. -/
def cylinderHalf (s : Fin 2) : C(unitInterval × Circle, unitInterval × Circle) where
  toFun q := (⟨((s : ℕ) + (q.1 : ℝ)) / 2, by
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    have hs0 : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := Nat.cast_nonneg _
    have hs1 : (((s : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.1 s.2
    exact ⟨by linarith, by linarith⟩⟩, q.2)
  continuous_toFun := by fun_prop

namespace BasedBundle

variable {Γ : Type v} [Group Γ]

/-- The first piece of a based bundle `Q` over the cylinder which is cut along the middle circle
at the point `p` of its fibre over `(1/2, 1)`: the restriction of `Q` to the half
`[0, 1/2] × S¹`, read as a bundle over the cylinder, with the chosen point of `Q` over `(0, 1)`
and with `p` as its chosen points. -/
def cylinderFirst (Q : BasedBundle Γ cylinderPoints) (p : Q.bundle.TotalSpace)
    (hp : Q.bundle.proj p = cylinderMid) : BasedBundle Γ cylinderPoints where
  bundle := Q.bundle.pullback (cylinderHalf 0)
  point := ![⟨(cylinderPoints 0, Q.point 0), by
      rw [Q.proj_point 0]
      exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderPoints])) rfl⟩,
    ⟨(cylinderPoints 1, p), by
      rw [hp]
      exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderPoints, cylinderMid])) rfl⟩]
  proj_point i := by
    fin_cases i <;> rfl

/-- The second piece of a based bundle `Q` over the cylinder which is cut along the middle
circle at the point `p` of its fibre over `(1/2, 1)`: the restriction of `Q` to the half
`[1/2, 1] × S¹`, read as a bundle over the cylinder, with `p` and with the chosen point of `Q`
over `(1, 1)` as its chosen points. -/
def cylinderSecond (Q : BasedBundle Γ cylinderPoints) (p : Q.bundle.TotalSpace)
    (hp : Q.bundle.proj p = cylinderMid) : BasedBundle Γ cylinderPoints where
  bundle := Q.bundle.pullback (cylinderHalf 1)
  point := ![⟨(cylinderPoints 0, p), by
      rw [hp]
      exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderPoints, cylinderMid])) rfl⟩,
    ⟨(cylinderPoints 1, Q.point 1), by
      rw [Q.proj_point 1]
      exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderPoints])) rfl⟩]
  proj_point i := by
    fin_cases i <;> rfl

end BasedBundle

end FiniteGauge
