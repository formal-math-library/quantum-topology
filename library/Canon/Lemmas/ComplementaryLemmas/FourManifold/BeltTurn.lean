/-
Two maps of the Whitney model: one turns the disc round the surface, one only its normal planes.
-/
import Canon.Lemmas.Links3.FourManifold.RadialTurn

/-!
# Turns at the edge of a Whitney disc, and turns away from it

In the coordinates `((t, u, v), r)` of the Whitney model the surface is the plane `v = 0`, `r = 0`,
and the disc is the half-plane `u = v = 0`, `r ≤ 0`.  Near the edge the diffeomorphism
`radialTurn α δ` turns the normal planes of the surface through the angles `α`: it turns the disc
round the surface.  The diffeomorphism `beltTurn α δ` of this file leaves everything near the edge in
place, and still turns the normal planes of the disc through `2 α` at some distance from the edge,
which is an even number of turns.  This is the belt trick: a double turn can be undone.

So the turns of the normal planes at some depth say nothing of a turn at the edge.

## Main definitions and results

* `ComplementaryLemmas.FourManifold.radialTurn_of_lt`: near the edge `radialTurn` turns the normal planes
  of the surface.
* `ComplementaryLemmas.FourManifold.beltTurn α δ`, `ComplementaryLemmas.FourManifold.beltTurnDiffeomorph`.
* `ComplementaryLemmas.FourManifold.beltTurn_of_lt`: near the edge `beltTurn` is the identity.
* `ComplementaryLemmas.FourManifold.beltTurn_of_le`: at some depth it turns the normal planes of the disc
  through `2 α`.
-/

open Real Published3.FourManifold
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.FourManifold

variable {α : ℝ → ℝ} {δ : ℝ}

/-- Near the edge the map `radialTurn` turns the normal planes `(v, r)` of the surface through the
angles `α`, and keeps the points of the surface. -/
theorem radialTurn_of_lt {t u v r : ℝ} (h : r ^ 2 + u ^ 2 + v ^ 2 < δ ^ 2 / 2) :
    radialTurn α δ ((t, u, v), r) =
      ((t, u, cos (α t) * v - sin (α t) * r), sin (α t) * v + cos (α t) * r) := by
  have hδ : 0 < δ ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg u, sq_nonneg v]
  have hφ : radialTilt δ (r ^ 2 + u ^ 2 + v ^ 2) = 0 := by
    rw [radialTilt, smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_one hδ]
    linarith
  simp only [radialTurn, hφ, axisTurn, planeTurn, cos_neg, sin_neg, cos_zero, sin_zero]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_ <;> simp only <;> ring

/-- The turn of four-space about the `r`-axis through the angles `α`, after which the spheres about
the points of the `t`-axis are turned once more, the small ones back and the large ones on. -/
def beltTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let y := axisTurn (2 * radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) - π / 2) (α z.1.1)
    (axisTurn (π / 2) (α z.1.1) ((z.2, z.1.2.1), z.1.2.2))
  ((z.1.1, y.1.2, y.2), y.1.1)

/-- The inverse of `beltTurn`. -/
def beltTurnInv (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let y := axisTurn (π / 2) (-α z.1.1)
    (axisTurn (2 * radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) - π / 2) (-α z.1.1)
      ((z.2, z.1.2.1), z.1.2.2))
  ((z.1.1, y.1.2, y.2), y.1.1)

theorem beltTurnInv_beltTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) :
    beltTurnInv α δ (beltTurn α δ z) = z := by
  simp only [beltTurn, beltTurnInv, sq_axisTurn, Prod.mk.eta, axisTurn_neg_axisTurn]

theorem beltTurn_beltTurnInv (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) :
    beltTurn α δ (beltTurnInv α δ z) = z := by
  have h (φ β : ℝ) (y : (ℝ × ℝ) × ℝ) : axisTurn φ β (axisTurn φ (-β) y) = y := by
    simpa using axisTurn_neg_axisTurn φ (-β) y
  simp only [beltTurn, beltTurnInv, sq_axisTurn, Prod.mk.eta, h]

/-- The map is smooth. -/
theorem contDiff_beltTurn (hα : ContDiff ℝ ∞ α) (δ : ℝ) : ContDiff ℝ ∞ (beltTurn α δ) := by
  have h := smoothTransition.contDiff (n := ⊤)
  have hφ : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ =>
      radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) :=
    contDiff_const.mul (h.comp (by fun_prop))
  have hα' : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => α z.1.1 := hα.comp (by fun_prop)
  unfold beltTurn axisTurn planeTurn
  fun_prop

/-- Its inverse is smooth. -/
theorem contDiff_beltTurnInv (hα : ContDiff ℝ ∞ α) (δ : ℝ) : ContDiff ℝ ∞ (beltTurnInv α δ) := by
  have h := smoothTransition.contDiff (n := ⊤)
  have hφ : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ =>
      radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) :=
    contDiff_const.mul (h.comp (by fun_prop))
  have hα' : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => α z.1.1 := hα.comp (by fun_prop)
  unfold beltTurnInv axisTurn planeTurn
  fun_prop

/-- The map as a diffeomorphism. -/
def beltTurnDiffeomorph (hα : ContDiff ℝ ∞ α) (δ : ℝ) :
    ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := beltTurn α δ
  invFun := beltTurnInv α δ
  left_inv := beltTurnInv_beltTurn α δ
  right_inv := beltTurn_beltTurnInv α δ
  contMDiff_toFun := (contDiff_beltTurn hα δ).contMDiff
  contMDiff_invFun := (contDiff_beltTurnInv hα δ).contMDiff

/-- If the angle is a whole number of turns, nothing happens. -/
theorem beltTurn_of_eq {z : (ℝ × ℝ × ℝ) × ℝ} {k : ℤ} (h : α z.1.1 = k * (2 * π)) :
    beltTurn α δ z = z := by
  have h1 : ∀ p : ℝ × ℝ, planeTurn (-(k * (2 * π))) p = p := fun p => by
    simp [planeTurn, cos_int_mul_two_pi, show sin (k * (2 * π)) = 0 by
      simpa using sin_add_int_mul_two_pi 0 k]
  simp only [beltTurn, axisTurn, h, h1, planeTurn_planeTurn, neg_add_cancel, Prod.mk.eta,
    planeTurn_zero]

/-- **Near the edge nothing happens.** -/
theorem beltTurn_of_lt {z : (ℝ × ℝ × ℝ) × ℝ}
    (h : z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2) : beltTurn α δ z = z := by
  have hδ : 0 < δ ^ 2 := by nlinarith [sq_nonneg z.2, sq_nonneg z.1.2.1, sq_nonneg z.1.2.2]
  have hφ : radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) = 0 := by
    rw [radialTilt, smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_one hδ]
    linarith
  obtain ⟨⟨t, u, v⟩, r⟩ := z
  have hs := sin_sq_add_cos_sq (α t)
  simp only [beltTurn, hφ, axisTurn, planeTurn, mul_zero, zero_sub, neg_neg, cos_neg, sin_neg,
    cos_pi_div_two, sin_pi_div_two]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_ <;> simp only
  · linear_combination u * hs
  · linear_combination v * hs
  · ring

/-- **At some depth the normal planes of the disc are turned through twice the angle.** -/
theorem beltTurn_of_le {t u v r : ℝ} (hδ : 0 < δ) (hr : r ≤ -δ) :
    beltTurn α δ ((t, u, v), r) = ((t, cos (2 * α t) * u - sin (2 * α t) * v,
      sin (2 * α t) * u + cos (2 * α t) * v), r) := by
  have hφ : radialTilt δ (r ^ 2 + u ^ 2 + v ^ 2) = π / 2 := by
    rw [radialTilt, smoothTransition.one_of_one_le, mul_one]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hs := sin_sq_add_cos_sq (α t)
  simp only [beltTurn, hφ, axisTurn, planeTurn, show 2 * (π / 2) - π / 2 = π / 2 by ring, cos_neg,
    sin_neg, cos_pi_div_two, sin_pi_div_two, sin_two_mul, cos_two_mul]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_ <;> simp only
  · linear_combination -u * hs
  · linear_combination -v * hs
  · ring

end ComplementaryLemmas.FourManifold

end
