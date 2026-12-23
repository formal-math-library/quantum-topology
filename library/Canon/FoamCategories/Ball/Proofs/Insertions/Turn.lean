/-
Points turned about a centre, and twists of the legs of descending arcs next to their rim.
-/
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Polar
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs

/-!
# Turns about a centre

Turning a moving point about a centre through a varying angle keeps its distance from the centre
and its radial speed.  A twist of descending arcs turns their legs between two rims so that the
pictures stay in general position and that the legs pass a circle between in slots of a prescribed
order.

## Main definitions

* `Canon.turnAbout`: the turn;
* `Canon.Link.turnedShadow`: the shadow turned by an angle depending on the parameter;
* `Canon.Link.DescendingArcs.IsTwist`: a twist of the legs.

## Main results

* `Canon.turnAbout_circlePlanePoint`, `Canon.sqDist_turnAbout`, `Canon.radial_deriv_turnAbout`.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

variable {c : ℝ × ℝ}

/-- The point turned about `c` through the angle `t`. -/
def turnAbout (c : ℝ × ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + ((z.1 - c.1) * cos t - (z.2 - c.2) * sin t),
    c.2 + ((z.1 - c.1) * sin t + (z.2 - c.2) * cos t))

@[simp] theorem turnAbout_zero (c z : ℝ × ℝ) : turnAbout c 0 z = z := by simp [turnAbout]

/-- A turn adds to the angle. -/
theorem turnAbout_circlePlanePoint (c : ℝ × ℝ) (t R θ : ℝ) :
    turnAbout c t (circlePlanePoint c R θ) = circlePlanePoint c R (θ + t) := by
  simp only [turnAbout, circlePlanePoint, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> ring

/-- A turn keeps the distance from the centre. -/
theorem sqDist_turnAbout (c : ℝ × ℝ) (t : ℝ) (z : ℝ × ℝ) :
    ((turnAbout c t z).1 - c.1) ^ 2 + ((turnAbout c t z).2 - c.2) ^ 2 =
      (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 := by
  simp only [turnAbout, add_sub_cancel_left]
  linear_combination ((z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) * cos_sq_add_sin_sq t

/-- Turns are smooth. -/
theorem contDiff_turnAbout (c : ℝ × ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => turnAbout c x.1 x.2 := by
  unfold turnAbout
  fun_prop

/-- The velocity of a turned moving point. -/
theorem hasDerivAt_turnAbout {t : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {t' : ℝ} {z' : ℝ × ℝ} {s : ℝ}
    (ht : HasDerivAt t t' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun u => turnAbout c (t u) (z u))
      (z'.1 * cos (t s) - z'.2 * sin (t s) - t' * ((turnAbout c (t s) (z s)).2 - c.2),
        z'.1 * sin (t s) + z'.2 * cos (t s) + t' * ((turnAbout c (t s) (z s)).1 - c.1)) s := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hz
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hz
  refine ((((h1.sub_const c.1).mul ht.cos).sub ((h2.sub_const c.2).mul ht.sin)).const_add
    c.1).prodMk ((((h1.sub_const c.1).mul ht.sin).add
      ((h2.sub_const c.2).mul ht.cos)).const_add c.2) |>.congr_deriv ?_
  ext <;> simp [turnAbout] <;> ring

/-- A turn keeps the radial speed. -/
theorem radial_deriv_turnAbout {t : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {s : ℝ}
    (ht : DifferentiableAt ℝ t s) (hz : DifferentiableAt ℝ z s) :
    ((turnAbout c (t s) (z s)).1 - c.1) * (deriv (fun u => turnAbout c (t u) (z u)) s).1 +
        ((turnAbout c (t s) (z s)).2 - c.2) * (deriv (fun u => turnAbout c (t u) (z u)) s).2 =
      ((z s).1 - c.1) * (deriv z s).1 + ((z s).2 - c.2) * (deriv z s).2 := by
  rw [(hasDerivAt_turnAbout ht.hasDerivAt hz.hasDerivAt).deriv]
  simp only [turnAbout, add_sub_cancel_left]
  linear_combination (((z s).1 - c.1) * (deriv z s).1 + ((z s).2 - c.2) * (deriv z s).2) *
    cos_sq_add_sin_sq (t s)

namespace Link

variable (L : Link)

/-- The shadow turned about `c` through the angle `V` of each parameter. -/
def turnedShadow (c : ℝ × ℝ) (V : Fin L.numComponents → ℝ → ℝ) (i : Fin L.numComponents)
    (s : ℝ) : ℝ × ℝ :=
  turnAbout c (V i s) (L.shadow i s)

namespace DescendingArcs

variable {L} {r₂ : ℝ} {m : ℕ}

/-- The parameters of the leg at the end `x` of an arc: before `a` at the first end, after `b` at
the last. -/
def legParams (A : L.DescendingArcs c r₂ m) (a b : Fin m → ℝ) (x : Fin m × Bool) : Set ℝ :=
  if x.2 then Icc (b x.1) (A.hi x.1) else Icc (A.lo x.1) (a x.1)

/-- The turn `V` twists the legs between the radii `r` and `R` within the disc: the turned picture
has only transversal double points, and at the radius `r₁` between, the legs are in the slots `φ`,
which are in the order of `p`. -/
structure IsTwist (A : L.DescendingArcs c r₂ m) (a b : Fin m → ℝ) (r r₁ R : ℝ)
    (p : Fin m × Bool → ℕ) (V : Fin L.numComponents → ℝ → ℝ) (φ : Fin m × Bool → ℝ) : Prop where
  lt₁ : r < r₁
  lt : r₁ < R
  lt₂ : R < r₂
  contDiff : ∀ i, ContDiff ℝ ∞ (V i)
  periodic : ∀ i, Function.Periodic (V i) 1
  /-- Nothing turns outside the region between the radii. -/
  eq_zero : ∀ i s, L.sqDist c i s ∉ Ioo (r ^ 2) (R ^ 2) → V i s = 0
  /-- Double points of the turned picture are transversal. -/
  transverse : ∀ p q : Fin L.numComponents × ℝ, ¬ SameParam p q →
    L.turnedShadow c V p.1 p.2 = L.turnedShadow c V q.1 q.2 →
      planeCross (deriv (L.turnedShadow c V p.1) p.2) (deriv (L.turnedShadow c V q.1) q.2) ≠ 0
  /-- No point of the turned picture is triple. -/
  sameParam_or : ∀ p q x : Fin L.numComponents × ℝ,
    L.turnedShadow c V p.1 p.2 = L.turnedShadow c V q.1 q.2 →
    L.turnedShadow c V p.1 p.2 = L.turnedShadow c V x.1 x.2 →
      SameParam p q ∨ SameParam p x ∨ SameParam q x
  /-- At the radius between each leg is in its slot. -/
  slot : ∀ x : Fin m × Bool, ∀ s ∈ A.legParams a b x, L.sqDist c (A.comp x.1) s = r₁ ^ 2 →
    L.turnedShadow c V (A.comp x.1) s = circlePlanePoint c r₁ (φ x)
  span : ∀ x y, φ y < φ x + 2 * π
  slot_lt_iff : ∀ x y, φ x < φ y ↔ p x < p y

end DescendingArcs

end Link

end Canon

end
