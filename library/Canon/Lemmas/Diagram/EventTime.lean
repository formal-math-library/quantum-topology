/-
Event times of a one-parameter family of closed plane curves: cusps, tangencies, triple points.
-/
import Canon.Diagram.Projection
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Event times of a family of plane curves

Let `c u i t` be a one-parameter family (parameter `u`, the time) of `n` closed plane curves
(the `i`-th curve has parameter `t`, of period `2π`), for instance the vertical projections of the
links of an isotopy.  At most times the curves are in general position: immersed, with transversal
double points and no triple points.  In a generic family this fails at isolated times, where
exactly one of three things happens at one point of the plane:

* a *cusp*: the velocity of one curve vanishes at one parameter, in a nondegenerate way
  (`Diagram.IsCuspTime`); a small loop is born or dies;
* a *tangency*: two branches touch, with contact of order one and nonzero relative speed
  (`Diagram.IsTangencyTime`); two crossings are born or die;
* a *triple point*: three pairwise transversal branches pass through one point, one of them
  moving across the crossing of the other two (`Diagram.IsTripleTime`).

Each predicate records the event, its nondegeneracy, in the form in which parametric transversality
produces it, and the regularity of everything else at that time.  `Diagram.IsEventTimeAt` is their
disjunction, with the point of the plane at which the event takes place.

`Diagram.NoPositiveTriple` is the condition on an isotopy under which the third Reidemeister move
with three positive crossings is never needed.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- At the time `e` the family `c` of closed plane curves has a nondegenerate cusp at the parameter
`t₀` of the `i`-th curve, and is regular otherwise: the velocity of the `i`-th curve vanishes at
`t₀`; the derivative of the velocity in the time direction and the acceleration are linearly
independent there (so the zero of the velocity is isolated in time and parameter), and so are the
acceleration and the third derivative (the curve has an ordinary cusp); the velocity vanishes
nowhere else; all double points are transversal; and there is no triple point. -/
structure IsCuspTime (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i : Fin n)
    (t₀ : ℝ) : Prop where
  /-- The velocity vanishes at the cusp. -/
  deriv_eq_zero : deriv (c e i) t₀ = 0
  /-- The time derivative of the velocity and the acceleration are independent at the cusp. -/
  planeDet_time : planeDet (deriv (fun u => deriv (c u i) t₀) e) (iteratedDeriv 2 (c e i) t₀) ≠ 0
  /-- The acceleration and the third derivative are independent at the cusp. -/
  planeDet_cusp : planeDet (iteratedDeriv 2 (c e i) t₀) (iteratedDeriv 3 (c e i) t₀) ≠ 0
  /-- The velocity vanishes only at the cusp. -/
  sameParam_of_deriv_eq_zero : ∀ j t, deriv (c e j) t = 0 → SameParam i j t₀ t
  /-- All double points are transversal. -/
  transversal : ∀ j k s t, c e j s = c e k t → ¬ SameParam j k s t →
    planeDet (deriv (c e j) s) (deriv (c e k) t) ≠ 0
  /-- There is no triple point. -/
  no_triple : ∀ j k l s t r, c e j s = c e k t → c e k t = c e l r →
    SameParam j k s t ∨ SameParam k l t r ∨ SameParam j l s r

/-- At the time `e` the family `c` of closed plane curves has a nondegenerate tangency between the
branch through the parameter `s` of the `i`-th curve and the branch through the parameter `t` of
the `j`-th curve, and is regular otherwise: the two parameter points are different and have the
same image, with parallel velocities; the system "same image and parallel velocities" in the three
unknowns time, first parameter, second parameter has injective derivative there (the contact is of
first order and the branches pass through each other with nonzero speed); the velocities vanish
nowhere; every other double point is transversal; and there is no triple point. -/
structure IsTangencyTime (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i j : Fin n)
    (s t : ℝ) : Prop where
  /-- The two parameter points are different. -/
  not_sameParam : ¬ SameParam i j s t
  /-- The two branches meet. -/
  eq : c e i s = c e j t
  /-- The two branches are tangent. -/
  planeDet_eq_zero : planeDet (deriv (c e i) s) (deriv (c e j) t) = 0
  /-- The tangency is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
    (c x.1 i x.2.1 - c x.1 j x.2.2, planeDet (deriv (c x.1 i) x.2.1) (deriv (c x.1 j) x.2.2)))
    (e, s, t))
  /-- The curves are immersed. -/
  deriv_ne_zero : ∀ k r, deriv (c e k) r ≠ 0
  /-- Every double point with parallel velocities is the tangency. -/
  sameParam_of_planeDet_eq_zero : ∀ k l r r', c e k r = c e l r' → ¬ SameParam k l r r' →
    planeDet (deriv (c e k) r) (deriv (c e l) r') = 0 →
    SameParam i k s r ∧ SameParam j l t r' ∨ SameParam j k t r ∧ SameParam i l s r'
  /-- There is no triple point. -/
  no_triple : ∀ k l m r r' r'', c e k r = c e l r' → c e l r' = c e m r'' →
    SameParam k l r r' ∨ SameParam l m r' r'' ∨ SameParam k m r r''

/-- At the time `e` the family `c` of closed plane curves has a nondegenerate triple point, where
the branches through the parameter `s` of the `i`-th curve, the parameter `t` of the `j`-th curve
and the parameter `r` of the `k`-th curve meet, and is regular otherwise: the three parameter
points are different and have the same image, with pairwise independent velocities; the system
"the three images coincide" in the four unknowns time and three parameters has injective derivative
there (one branch moves across the crossing of the other two with nonzero speed); the velocities
vanish nowhere; all double points are transversal; and every point of the curves with the image of
the triple point is one of the three. -/
structure IsTripleTime (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i j k : Fin n)
    (s t r : ℝ) : Prop where
  /-- The first and the second parameter point are different. -/
  not_sameParam₁₂ : ¬ SameParam i j s t
  /-- The first and the third parameter point are different. -/
  not_sameParam₁₃ : ¬ SameParam i k s r
  /-- The second and the third parameter point are different. -/
  not_sameParam₂₃ : ¬ SameParam j k t r
  /-- The first and the second branch meet. -/
  eq₁₂ : c e i s = c e j t
  /-- The second and the third branch meet. -/
  eq₂₃ : c e j t = c e k r
  /-- The triple point is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
    (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2)) (e, s, t, r))
  /-- The curves are immersed. -/
  deriv_ne_zero : ∀ l q, deriv (c e l) q ≠ 0
  /-- All double points are transversal. -/
  transversal : ∀ l m q q', c e l q = c e m q' → ¬ SameParam l m q q' →
    planeDet (deriv (c e l) q) (deriv (c e m) q') ≠ 0
  /-- The three branches are the only ones through the triple point. -/
  sameParam_of_eq : ∀ l q, c e l q = c e i s →
    SameParam i l s q ∨ SameParam j l t q ∨ SameParam k l r q
  /-- There is no other triple point. -/
  eq_of_triple : ∀ l m o q q' q'', c e l q = c e m q' → c e m q' = c e o q'' →
    ¬ SameParam l m q q' → ¬ SameParam m o q' q'' → ¬ SameParam l o q q'' → c e l q = c e i s

/-- The time `e` is an event time of the family `c` of closed plane curves, with the event taking
place at the point `x` of the plane: at the time `e` the family has a nondegenerate cusp with image
`x`, or a nondegenerate tangency at `x`, or a nondegenerate triple point at `x`, and is regular
otherwise. -/
def IsEventTimeAt (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ i t₀, IsCuspTime c e i t₀ ∧ c e i t₀ = x) ∨
    (∃ i j s t, IsTangencyTime c e i j s t ∧ c e i s = x) ∨
      ∃ i j k s t r, IsTripleTime c e i j k s t r ∧ c e i s = x

/-- The function `χ` on the plane is a smooth bump at the point `x` of radius `ρ`: it is smooth
with values in `[0, 1]`, equal to `1` on the closed disc of radius `ρ / 2` round `x` and to `0`
outside the open disc of radius `ρ`. -/
structure IsBumpAt (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    Prop where
  /-- The bump is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The bump takes values between `0` and `1`. -/
  mem_Icc : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1
  /-- The bump is `1` near the centre. -/
  eq_one : ∀ y ∈ Metric.closedBall x (ρ / 2), χ y = 1
  /-- The bump vanishes away from the centre. -/
  eq_zero : ∀ y, y ∉ Metric.ball x ρ → χ y = 0

/-- The isotopy `Φ` of links in `ℝ³` never shows, between the times `0` and `1`, a triple point of
its vertical projection at which all three crossings are positive, not even in the limit: at these
times the projected curves are immersed, and whenever three different points of the circles lie
over one point of the plane, at heights in decreasing order, the planar determinants of the
velocities of the upper and the middle branch, of the upper and the lower branch, and of the
middle and the lower branch are not all nonnegative. -/
def NoPositiveTriple
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ v ∈ Set.Icc (0 : ℝ) 1,
    (∀ i t, deriv (fun t => vertProj (Φ v i t)) t ≠ 0) ∧
      ∀ i j k s t r, vertProj (Φ v i s) = vertProj (Φ v j t) →
        vertProj (Φ v j t) = vertProj (Φ v k r) →
        Φ v j t 2 < Φ v i s 2 → Φ v k r 2 < Φ v j t 2 →
        ¬ (0 ≤ planeDet (deriv (fun t => vertProj (Φ v i t)) s)
              (deriv (fun t => vertProj (Φ v j t)) t) ∧
            0 ≤ planeDet (deriv (fun t => vertProj (Φ v i t)) s)
              (deriv (fun t => vertProj (Φ v k t)) r) ∧
            0 ≤ planeDet (deriv (fun t => vertProj (Φ v j t)) t)
              (deriv (fun t => vertProj (Φ v k t)) r))

end Diagram
