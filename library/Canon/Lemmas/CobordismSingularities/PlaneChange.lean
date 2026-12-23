import Canon.CobordismSingularities.Bord

/-!
# Bordisms with singularities after a change of a radial coordinate and a time

A bordism with singularities may be moved in the plane of one radial coordinate and one time.  The
motion is given by the old values of the two coordinates as functions of the new ones and of the
parameter.  The points whose old values belong to the bordism form a bordism again, if the old
values are regular functions of the new ones and the new time is regular at the cuts
(`SingularityShape.Tuple.isTuple_planeGraph` in `PlaneTuple.lean`).

## Main definitions

* `CobordismSingularities.planeGraph c e g`: the triple with the old values.
* `CobordismSingularities.IsPlaneChange e g t₀ I J`: the conditions on the functions.
-/

open Bundle Function HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n l : ℕ} {K : Fin n → ℕ}

/-- The coordinate `c` of `ℝ^∞`, the time in the direction `e` and the parameter of a point. -/
def planePoint (c : ℕ) (e : Fin n) (x : TotalInf n l) : ℝ × ℝ × (Fin (l + 1) → ℝ) :=
  (x.1 c, x.2.1 e, x.2.2.1)

/-- The triple with the same value whose coordinate `c` and whose time in the direction `e` are the
values of `g`, and whose vector is moved by the derivative of `g`. -/
def planeGraph {F B : Type} {E : B → Type} (c : ℕ) (e : Fin n)
    (g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ) (z : GraphInf F E n l) : GraphInf F E n l :=
  (((update z.1.1.1 c (g (planePoint c e z.1.1)).1,
      (update z.1.1.2.1 e (g (planePoint c e z.1.1)).2, z.1.1.2.2)),
    (update z.1.2.1 c (fderiv ℝ g (planePoint c e z.1.1) (z.1.2.1 c, z.1.2.2 e, 0)).1,
      update z.1.2.2 e (fderiv ℝ g (planePoint c e z.1.1) (z.1.2.1 c, z.1.2.2 e, 0)).2)), z.2)

/-- The functions `g` give the old values of a radial coordinate and of the time in the direction
`e`, for bordisms over the intervals `I` at times from `t₀` on, in terms of the new values over the
intervals `J` and of the parameter.  They are symmetric in the radial coordinate, and near its zero
only the time changes. -/
structure IsPlaneChange (e : Fin n) (g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ) (t₀ : ℝ)
    (I J : ∀ d, IntSimplex (K d) l) : Prop where
  /-- The functions are smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- The functions are symmetric in the radial coordinate. -/
  symm (x t : ℝ) (s : Fin (l + 1) → ℝ) : g (-x, t, s) = (-(g (x, t, s)).1, (g (x, t, s)).2)
  /-- Near radial coordinate zero the time alone changes. -/
  near_zero : ∃ ε > 0, ∀ x t s, |x| < ε → g (x, t, s) = (x, (g (0, t, s)).2)
  /-- The intervals in the other directions are the same. -/
  eq_of_ne (d : Fin n) (hd : d ≠ e) : J d = I d
  /-- The old times lie between the ends of the old intervals. -/
  mapsTo (x t : ℝ) (s : ExtSimplex l) (h₀ : (J e).a 0 s < t) (h₁ : t < (J e).b (Fin.last _) s)
    (h : t₀ ≤ (g (x, t, s.1)).2) :
    (I e).a 0 s < (g (x, t, s.1)).2 ∧ (g (x, t, s.1)).2 < (I e).b (Fin.last _) s
  /-- The new radial coordinates are bounded. -/
  bounded : ∃ R, ∀ (x t : ℝ) (s : ExtSimplex l), (J e).a 0 s < t → t < (J e).b (Fin.last _) s →
    t₀ ≤ (g (x, t, s.1)).2 → |x| ≤ |(g (x, t, s.1)).1| + R
  /-- Where the old radial coordinate is not negative, the new one is not. -/
  nonneg (x t : ℝ) (s : ExtSimplex l) (h₀ : (J e).a 0 s < t) (h₁ : t < (J e).b (Fin.last _) s)
    (h : t₀ ≤ (g (x, t, s.1)).2) (hx : 0 ≤ (g (x, t, s.1)).1) : 0 ≤ x
  /-- The functions are regular. -/
  regular (x t : ℝ) (s : ExtSimplex l) (h₀ : (J e).a 0 s < t) (h₁ : t < (J e).b (Fin.last _) s)
    (h : t₀ ≤ (g (x, t, s.1)).2) (v w : ℝ) (hv : fderiv ℝ g (x, t, s.1) (v, w, 0) = 0) :
    v = 0 ∧ w = 0

end CobordismSingularities
