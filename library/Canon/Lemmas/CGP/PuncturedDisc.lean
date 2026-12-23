/-
Loops of the punctured disc: the value of a class depends only on the winding number.
-/
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.FundamentalGroup.CircleIndex

/-!
# Loops of the punctured disc

The closed unit disc without its centre retracts radially onto the unit circle, so a loop of the
punctured disc is freely homotopic to its direction, a loop of the circle, and two loops that
wind equally often around the centre are conjugate.  Hence the value of a class of degree one
on the image of a loop of the punctured disc, under any continuous map, depends only on the
winding number of the loop.

## Main definitions and results

* `CGP.toPlane`: the plane as the complex line.
* `CGP.puncturedDisc`: the closed unit disc of the complex line without its centre.
* `CGP.puncturedDisc.direction`: the direction `w / |w|` of a point, a map to the unit circle.
* `CGP.puncturedDisc.unitLoop`: the unit circle run once counterclockwise.
* `CGP.puncturedDisc.evalLoop_map_eq_of_winding_eq`: loops of the punctured disc with the same
  winding number have images with the same value.
-/

universe u v w

open AlgebraicTopology

noncomputable section

namespace CGP

/-- The plane as the complex line: `w` goes to `(re w, im w)`. -/
def toPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

theorem toPlane_apply (w : ℂ) : toPlane w = !₂[w.re, w.im] := rfl

theorem toPlane_symm_apply (v : EuclideanSpace ℝ (Fin 2)) : toPlane.symm v = ⟨v 0, v 1⟩ := by
  apply toPlane.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, toPlane_apply]
  ext i
  fin_cases i <;> rfl

theorem norm_toPlane (w : ℂ) : ‖toPlane w‖ = ‖w‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map w

theorem toPlane_exp (s : ℝ) :
    toPlane (Complex.exp (2 * Real.pi * s * Complex.I)) =
      !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] := by
  rw [toPlane_apply, show (2 * Real.pi * s * Complex.I : ℂ) =
    ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem toPlane_one : toPlane 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [toPlane_apply]

theorem toPlane_I : toPlane Complex.I = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [toPlane_apply]

theorem norm_exp_two_pi (s : ℝ) : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := by
  rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The closed unit disc of the complex line without its centre. -/
def puncturedDisc : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ ≤ 1}

namespace puncturedDisc

/-- The direction `w / |w|` of a point `w` of the punctured disc. -/
def direction : C(↥puncturedDisc, Circle) :=
  Circle.unitVectorMap (fun w : ↥puncturedDisc => (w : ℂ)) continuous_subtype_val (fun w => w.2.1)

/-- The unit circle, in the punctured disc. -/
def ofCircle : C(Circle, ↥puncturedDisc) where
  toFun z := ⟨z, Circle.coe_ne_zero z, (Circle.norm_coe z).le⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem radial_aux (r : unitInterval) (w : ↥puncturedDisc) :
    1 ≤ (1 - (r : ℝ)) + (r : ℝ) / ‖(w : ℂ)‖ := by
  have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 w.2.1
  have h1 : (r : ℝ) ≤ (r : ℝ) / ‖(w : ℂ)‖ := by
    rw [le_div_iff₀ hw0]
    nlinarith [r.2.1, w.2.2]
  linarith

/-- The radial homotopy of the punctured disc: at time `r` the point `w` has moved to
`((1 - r) + r / |w|) w`, from `w` at time `0` to its direction at time `1`. -/
def radial : C(unitInterval × ↥puncturedDisc, ↥puncturedDisc) where
  toFun p := ⟨(((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * (p.2 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (radial_aux p.1 p.2)).ne')
      p.2.2.1, by
    have hw0 : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (le_trans zero_le_one (radial_aux p.1 p.2)), add_mul, div_mul_cancel₀ _ hw0.ne']
    nlinarith [p.1.2.1, p.1.2.2, p.2.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp
      (Continuous.add (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (Continuous.div (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd).norm
          (fun p => norm_ne_zero_iff.2 p.2.2.1))))
      (continuous_subtype_val.comp continuous_snd)) _

theorem radial_zero (w : ↥puncturedDisc) : radial (0, w) = w := by
  apply Subtype.ext
  simp [radial]

theorem radial_one (w : ↥puncturedDisc) : radial (1, w) = ofCircle (direction w) := by
  apply Subtype.ext
  change (((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) / ‖(w : ℂ)‖ : ℝ) : ℂ) *
    (w : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ)
  have hw0 : (‖(w : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2.1)
  simp only [Set.Icc.coe_one, sub_self, zero_add]
  push_cast
  field_simp

/-- The point `e^{2πis}` of the unit circle, in the punctured disc. -/
def expPoint (s : ℝ) : ↥puncturedDisc :=
  ⟨Complex.exp (2 * Real.pi * s * Complex.I), Complex.exp_ne_zero _, (norm_exp_two_pi s).le⟩

/-- The unit circle run once counterclockwise, a loop of the punctured disc. -/
def unitLoop : Path (expPoint 0) (expPoint 0) where
  toFun s := expPoint s
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := rfl
  target' := Subtype.ext (by simp [expPoint, Complex.exp_two_pi_mul_I])

/-- The unit circle run once counterclockwise winds once around the centre. -/
theorem winding_unitLoop :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (unitLoop.map direction.continuous))) =
        Multiplicative.ofAdd 1 :=
  Circle.winding_rotation_pos one_ne_zero _ fun s =>
    ⟨‖Complex.exp (2 * Real.pi * s * Complex.I)‖, norm_pos_iff.2 (Complex.exp_ne_zero _), by
      rw [one_mul]
      exact Circle.norm_mul_unitVector _ (Complex.exp_ne_zero _)⟩

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] (T : Set X)

/-- Loops of the circle with the same winding number have images, under a continuous map, on
which every class takes the same value. -/
theorem evalLoop_map_circle_eq_of_winding_eq (f : C(Circle, X)) {z z' : Circle}
    (γ : Path z z) (γ' : Path z' z')
    (hw : Circle.fundamentalGroupEquiv z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv z'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')))
    (c : relativeCohomology R X A T 1) :
    relativeCohomology.evalLoop R A T (γ.map f.continuous) c =
      relativeCohomology.evalLoop R A T (γ'.map f.continuous) c := by
  let δ : Path z z' := PathConnectedSpace.somePath z z'
  have h1 : Circle.fundamentalGroupEquiv z' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      Circle.fundamentalGroupEquiv z'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := by
    rw [Circle.fundamentalGroupEquiv_transport, hw]
  have h2 := (Circle.fundamentalGroupEquiv z').injective h1
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk] at h2
  have hh : (δ.symm.trans (γ.trans δ)).Homotopic γ' := Path.Homotopic.Quotient.exact h2
  refine relativeCohomology.evalLoop_eq_of_conj T _ _ (δ.map f.continuous) ?_ c
  have h3 := hh.map f
  rw [Path.map_trans, Path.map_trans] at h3
  exact h3

/-- **Loops of the punctured disc with the same winding number have images with the same
value**: for a continuous map `f` of the punctured disc into a space `X` and two loops of the
punctured disc whose directions wind equally often around the circle, every class of degree one
of `X` takes the same value on the images of the two loops under `f`. -/
theorem evalLoop_map_eq_of_winding_eq (f : C(↥puncturedDisc, X)) {a a' : ↥puncturedDisc}
    (q : Path a a) (q' : Path a' a')
    (hw : Circle.fundamentalGroupEquiv _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map direction.continuous))) =
      Circle.fundamentalGroupEquiv _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q'.map direction.continuous))))
    (c : relativeCohomology R X A T 1) :
    relativeCohomology.evalLoop R A T (q.map f.continuous) c =
      relativeCohomology.evalLoop R A T (q'.map f.continuous) c := by
  have key : ∀ {b : ↥puncturedDisc} (p : Path b b),
      relativeCohomology.evalLoop R A T (p.map f.continuous) c =
        relativeCohomology.evalLoop R A T
          ((p.map direction.continuous).map (f.comp ofCircle).continuous) c := by
    intro b p
    refine relativeCohomology.evalLoop_eq_of_freeHomotopy T
      ⟨fun t => f (radial (t.1, p t.2)), by fun_prop⟩ (fun r => ?_) _ _ (fun s => ?_)
      (fun s => ?_) c
    · change f (radial (r, p 0)) = f (radial (r, p 1))
      rw [p.source, p.target]
    · change f (p s) = f (radial (0, p s))
      rw [radial_zero]
    · change f (ofCircle (direction (p s))) = f (radial (1, p s))
      rw [radial_one]
  rw [key q, key q']
  exact evalLoop_map_circle_eq_of_winding_eq T (f.comp ofCircle) _ _ hw c

end puncturedDisc

end CGP
