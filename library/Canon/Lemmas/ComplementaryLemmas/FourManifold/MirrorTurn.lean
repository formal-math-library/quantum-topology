/-
The mirror image of the diffeomorphism of four-space that turns the spheres about a line.
-/
import Canon.Lemmas.Links3.FourManifold.RadialTurn

/-!
# The mirror image of the turn of the spheres about a line

Four-space has the coordinates `((t, u, v), r)`.  The diffeomorphism `radialTurn α δ` turns small
spheres about the points of the `t`-axis in the plane of `v` and `r`, and large ones in the plane of
`u` and `v`.  Its mirror image in `u = 0` turns the small spheres the other way and the large ones
the same way, once the angles change their sign.  So one after the other does nothing to the small
spheres and turns the large ones twice.

## Main definitions and results

* `ComplementaryLemmas.BoundaryTwist.mirrorTurn`: the mirror image.
* `ComplementaryLemmas.BoundaryTwist.doubleTurn`: the turn after its mirror image.
* `ComplementaryLemmas.BoundaryTwist.hasDerivAt_radialTurn`, `hasDerivAt_mirrorTurn`: the directions in
  which the half-plane `u = v = 0`, `r ≤ 0` leaves its edge after the turns.
-/

open Filter Real Published3.FourManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.BoundaryTwist

variable {α : ℝ → ℝ} {δ : ℝ}

/-! ### Maps near the edge -/

/-- A map that fixes the half-plane near a point of its edge, up to the coordinates along the
surface, does not turn it there. -/
theorem hasDerivAt_edge {T : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ} {t : ℝ}
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), (T ((t, 0, 0), r)).1.2.2 = 0 ∧ (T ((t, 0, 0), r)).2 = r) :
    HasDerivAt (fun r => (T ((t, 0, 0), r)).1.2.2) (-(1 * sin 0)) 0 ∧
      HasDerivAt (fun r => (T ((t, 0, 0), r)).2) (1 * cos 0) 0 := by
  rw [sin_zero, mul_zero, neg_zero, cos_zero, mul_one]
  exact ⟨(hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (h.mono fun _ => And.left),
    (hasDerivAt_id 0).congr_of_eventuallyEq (h.mono fun _ => And.right)⟩

/-- A map that does nothing near a point of the edge does not turn the half-plane there. -/
theorem hasDerivAt_edge_of_eq {T : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ} {t : ℝ}
    (h : ∀ᶠ z in 𝓝 ((t, 0, 0), 0), T z = z) :
    HasDerivAt (fun r => (T ((t, 0, 0), r)).1.2.2) (-(1 * sin 0)) 0 ∧
      HasDerivAt (fun r => (T ((t, 0, 0), r)).2) (1 * cos 0) 0 :=
  hasDerivAt_edge <| ((Continuous.tendsto' (f := fun r : ℝ => ((t, (0 : ℝ), (0 : ℝ)), r))
    (by fun_prop) 0 _ rfl).eventually h).mono fun r hr => by rw [hr]; exact ⟨rfl, rfl⟩

/-! ### The turn near the line -/

/-- Small spheres are turned in the plane of the last two axes. -/
theorem radialTurn_of_lt {z : (ℝ × ℝ × ℝ) × ℝ}
    (h : z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2) :
    radialTurn α δ z = ((z.1.1, z.1.2.1, (planeTurn (-α z.1.1) (z.2, z.1.2.2)).2),
      (planeTurn (-α z.1.1) (z.2, z.1.2.2)).1) := by
  have hδ : 0 < δ ^ 2 := by nlinarith [sq_nonneg z.2, sq_nonneg z.1.2.1, sq_nonneg z.1.2.2]
  have hφ : radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) = 0 := by
    rw [radialTilt, smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_one hδ]
    linarith
  simp only [radialTurn, hφ, axisTurn, neg_zero, planeTurn_zero]

/-- The points of the half-plane near its edge lie on small spheres. -/
theorem eventually_lt (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < δ ^ 2 / 2 :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hδ])

/-- **The turn at the edge**: the half-plane leaves its edge in a direction that is turned through
the angle `α t`. -/
theorem hasDerivAt_radialTurn (hδ : 0 < δ) (α : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun r => (radialTurn α δ ((t, 0, 0), r)).1.2.2) (-(1 * sin (α t))) 0 ∧
      HasDerivAt (fun r => (radialTurn α δ ((t, 0, 0), r)).2) (1 * cos (α t)) 0 := by
  have h (c : ℝ) : HasDerivAt (fun r : ℝ => c * r) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  refine ⟨(h _).congr_of_eventuallyEq ((eventually_lt hδ).mono fun r hr => ?_),
    (h _).congr_of_eventuallyEq ((eventually_lt hδ).mono fun r hr => ?_)⟩ <;>
  simp [radialTurn_of_lt (z := ((t, 0, 0), r)) hr, planeTurn]

/-! ### The mirror image -/

/-- The reflection in `u = 0`. -/
def reflect (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((z.1.1, -z.1.2.1, z.1.2.2), z.2)

/-- The reflection is an involution. -/
theorem reflect_reflect (z : (ℝ × ℝ × ℝ) × ℝ) : reflect (reflect z) = z := by simp [reflect]

/-- The reflection is smooth. -/
theorem contDiff_reflect : ContDiff ℝ ∞ reflect := by
  unfold reflect
  fun_prop

/-- **The mirror image** of the turn through the opposite angles. -/
def mirrorTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  reflect (radialTurn (fun t => -α t) δ (reflect z))

/-- The mirror image is a diffeomorphism. -/
def mirrorTurnDiffeomorph (hα : ContDiff ℝ ∞ α) (δ : ℝ) :
    ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := mirrorTurn α δ
  invFun := mirrorTurn (fun t => -α t) δ
  left_inv z := by
    simp only [mirrorTurn, reflect_reflect]
    rw [radialTurn_neg_radialTurn (fun t => -α t) δ (reflect z), reflect_reflect]
  right_inv z := by
    simp only [mirrorTurn, reflect_reflect, neg_neg]
    rw [radialTurn_neg_radialTurn α δ (reflect z), reflect_reflect]
  contMDiff_toFun :=
    (contDiff_reflect.comp ((contDiff_radialTurn hα.neg δ).comp contDiff_reflect)).contMDiff
  contMDiff_invFun :=
    (contDiff_reflect.comp ((contDiff_radialTurn hα.neg.neg δ).comp contDiff_reflect)).contMDiff

/-- If the angle is a whole number of turns, nothing happens. -/
theorem mirrorTurn_of_eq {z : (ℝ × ℝ × ℝ) × ℝ} {k : ℤ} (h : α z.1.1 = k * (2 * π)) :
    mirrorTurn α δ z = z := by
  rw [mirrorTurn, radialTurn_of_eq (k := -k), reflect_reflect]
  simp [reflect, h]

/-- Large spheres are turned in the same direction as by the turn itself. -/
theorem mirrorTurn_of_le {t u v r : ℝ} (hδ : 0 < δ) (hr : r ≤ -δ) :
    mirrorTurn α δ ((t, u, v), r) =
      ((t, cos (α t) * u - sin (α t) * v, sin (α t) * u + cos (α t) * v), r) := by
  have e : reflect ((t, u, v), r) = ((t, -u, v), r) := rfl
  rw [mirrorTurn, e, radialTurn_of_le hδ hr, reflect, cos_neg, sin_neg]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;> simp only <;> ring

/-- **The mirror image at the edge**: the half-plane is turned in the other direction. -/
theorem hasDerivAt_mirrorTurn (hδ : 0 < δ) (α : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun r => (mirrorTurn α δ ((t, 0, 0), r)).1.2.2) (-(1 * sin (-α t))) 0 ∧
      HasDerivAt (fun r => (mirrorTurn α δ ((t, 0, 0), r)).2) (1 * cos (-α t)) 0 := by
  have h := hasDerivAt_radialTurn hδ (fun t => -α t) t
  have e (r : ℝ) : reflect ((t, 0, 0), r) = ((t, 0, 0), r) := by simp [reflect]
  simp only [mirrorTurn, e]
  exact h

/-! ### Two turns of the large spheres -/

/-- **The turn after its mirror image.** -/
def doubleTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  radialTurn α δ (mirrorTurn α δ z)

/-- Nothing happens to the small spheres. -/
theorem doubleTurn_of_lt {z : (ℝ × ℝ × ℝ) × ℝ}
    (h : z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2) : doubleTurn α δ z = z := by
  have h1 : mirrorTurn α δ z = radialTurn (fun t => -α t) δ z := by
    rw [mirrorTurn, radialTurn_of_lt (by simpa [reflect] using h), radialTurn_of_lt h]
    simp [reflect]
  have h2 := radialTurn_neg_radialTurn (fun t => -α t) δ z
  simp only [neg_neg] at h2
  rw [doubleTurn, h1]
  exact h2

/-- Large spheres are turned twice. -/
theorem doubleTurn_of_le {t u v r : ℝ} (hδ : 0 < δ) (hr : r ≤ -δ) :
    doubleTurn α δ ((t, u, v), r) = ((t, cos (2 * α t) * u - sin (2 * α t) * v,
      sin (2 * α t) * u + cos (2 * α t) * v), r) := by
  rw [doubleTurn, mirrorTurn_of_le hδ hr, radialTurn_of_le hδ hr, two_mul, cos_add, sin_add]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;> simp only <;> ring

end ComplementaryLemmas.BoundaryTwist
