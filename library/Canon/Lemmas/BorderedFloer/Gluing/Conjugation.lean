/-
Conjugation between the surfaces of a pointed matched circle and of its reverse.
-/
import Canon.BorderedFloer.BorderedManifold

/-!
# Conjugation of the parametrised surface

The map `Surface.conj` turns polar coordinates backwards and is a homeomorphism, its inverse
being conjugation of the disc again.

## Main results

* `BorderedFloer.Gluing.conj_polar`: polar coordinates.
* `BorderedFloer.Gluing.conj_homeomorph`: the homeomorphism.
-/

noncomputable section

open scoped Real
open Set Metric BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- In polar coordinates conjugation negates the turn. -/
theorem conj_polar (r t : ℝ) :
    Surface.conj Z (Surface.polar Z r t) = Surface.polar Z.reverse r (-t) := by
  unfold Surface.polar
  split_ifs
  · refine congrArg Surface.mk (Subtype.ext ?_)
    show (starRingEnd ℂ) _ = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  · exact congrArg Surface.mk (Subtype.ext (map_zero _))

/-- A whole turn brings the marked circle back to the basepoint. -/
theorem markedCircle_one : Surface.markedCircle Z 1 = Surface.markedCircle Z 0 := by
  have h : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [Surface.markedCircle, Surface.markedCircle, Surface.polar, Surface.polar, dif_pos h,
    dif_pos h]
  exact congrArg Surface.mk (Subtype.ext (by simp [Complex.exp_two_pi_mul_I]))

/-- Conjugation of a point of the closed disc. -/
private def conjDisc (x : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(starRingEnd ℂ) x, by
    rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.1 x.2⟩

private theorem conjDisc_conjDisc (x : closedBall (0 : ℂ) 1) : conjDisc (conjDisc x) = x :=
  Subtype.ext (Complex.conj_conj _)

private theorem continuous_conjDisc : Continuous conjDisc :=
  (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

/-- Conjugation is a homeomorphism of the two surfaces. -/
theorem conj_homeomorph : ∃ h : Z.Surface ≃ₜ Z.reverse.Surface, ⇑h = Surface.conj Z := by
  have hglue : ∀ x y, Z.reverse.IsGlued x y →
      (Surface.mk (conjDisc x) : Z.Surface) = Surface.mk (conjDisc y) := by
    rintro x y (⟨p, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩)
    · refine Quot.sound (Or.inl ⟨p.rev, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩)
      · show (starRingEnd ℂ) (x : ℂ) = _
        rw [hx, conj_sidePoint]
      · show (starRingEnd ℂ) (y : ℂ) = _
        have hp := partner_reverse Z p.rev
        rw [Fin.rev_rev] at hp
        rw [hy, conj_sidePoint, hp, Fin.rev_rev, sub_sub_cancel]
    · exact Quot.sound (Or.inr ⟨by simpa [conjDisc] using hx, by simp [conjDisc, ← map_pow, hx'],
        by simpa [conjDisc] using hy, by simp [conjDisc, ← map_pow, hy']⟩)
  exact ⟨
    { toFun := Surface.conj Z
      invFun := Quot.lift (fun x => Surface.mk (conjDisc x)) hglue
      left_inv := fun q => Quot.inductionOn q fun x => congrArg Surface.mk (conjDisc_conjDisc x)
      right_inv := fun q => Quot.inductionOn q fun x => congrArg Surface.mk (conjDisc_conjDisc x)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_conjDisc)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_conjDisc) },
    rfl⟩

end BorderedFloer.Gluing
