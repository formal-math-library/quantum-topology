/-
The surface of a pointed matched circle is a polygon with its sides glued in pairs.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The polygon of a pointed matched circle

Glue the sides of a polygon with `4k` sides in pairs by the matching of a pointed matched circle of
genus `k > 0`, with their directions reversed.  Surgery along the pairs gives one circle, so all the
vertices become one point, and the quotient is the surface of the pointed matched circle.

## Main results

* `BorderedFloer.PointedMatchedCircle.exists_homeomorph_quot_sides`: the surface as that quotient.
-/

open scoped Real
open Set Complex

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ}

/-- **The surface is the polygon with its sides glued in pairs.**  For genus `k > 0` the surface of
a pointed matched circle is the disc, a polygon with `4k` sides, with the points of a side glued to
those of its partner in the reversed direction; no further points are glued. -/
theorem exists_homeomorph_quot_sides (Z : PointedMatchedCircle k) (hk : k ≠ 0) :
    ∃ h : Z.Surface ≃ₜ Quot fun x y : Metric.closedBall (0 : ℂ) 1 => ∃ p : Fin (4 * k),
        ∃ u ∈ Icc (0 : ℝ) 1, (x : ℂ) = sidePoint p u ∧ (y : ℂ) = sidePoint (Z.partner p) (1 - u),
      ∀ x, h (Surface.mk x) = Quot.mk _ x := by
  set R : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 → Prop := fun x y =>
    ∃ p : Fin (4 * k), ∃ u ∈ Icc (0 : ℝ) 1,
      (x : ℂ) = sidePoint p u ∧ (y : ℂ) = sidePoint (Z.partner p) (1 - u)
  -- the vertices
  let v : Fin (4 * k) → Metric.closedBall (0 : ℂ) 1 := fun p =>
    ⟨sidePoint p 1, by simp [norm_sidePoint_eq]⟩
  have hv (p) : Quot.mk R (v p) = Quot.mk R (v (surgeryNext Z.matching p)) :=
    Quot.sound ⟨finRotate _ p, 0, by simp, by rw [sidePoint_finRotate, zero_add],
      by rw [sub_zero]; rfl⟩
  have hv' (p q) : Quot.mk R (v p) = Quot.mk R (v q) := by
    obtain ⟨j, rfl⟩ := Z.connected p q
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← hv, ih]
  have hx (x : Metric.closedBall (0 : ℂ) 1) (h : (x : ℂ) ^ (4 * k) = 1) : ∃ p, x = v p := by
    have h0 : 4 * k ≠ 0 := by omega
    have : NeZero (4 * k) := ⟨h0⟩
    obtain ⟨i, hi, hix⟩ := (isPrimitiveRoot_exp (4 * k) h0).eq_pow_of_pow_eq_one h
    refine ⟨(finRotate _).symm ⟨i, hi⟩, Subtype.ext ?_⟩
    have := sidePoint_finRotate ((finRotate _).symm ⟨i, hi⟩) 0
    rw [Equiv.apply_symm_apply, zero_add] at this
    show (x : ℂ) = sidePoint _ 1
    rw [← this, ← hix, sidePoint, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have key (x y) (h : Z.IsGlued x y) : Quot.mk R x = Quot.mk R y := by
    rcases h with h | ⟨-, h1, -, h2⟩
    · exact Quot.sound h
    · obtain ⟨p, rfl⟩ := hx x h1
      obtain ⟨q, rfl⟩ := hx y h2
      exact hv' p q
  exact ⟨{  toFun := Quot.lift (Quot.mk R) key
            invFun := Quot.lift Surface.mk fun x y h => Quot.sound (Or.inl h)
            left_inv := by rintro ⟨x⟩; rfl
            right_inv := by rintro ⟨x⟩; rfl
            continuous_toFun := continuous_quot_lift _ continuous_quot_mk
            continuous_invFun := continuous_quot_lift _ continuous_quot_mk }, fun x => rfl⟩

end BorderedFloer.PointedMatchedCircle
