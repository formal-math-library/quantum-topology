/-
The thickenings `F × (0, 1)` and `F × ℝ` of an oriented surface.
-/
import Canon.Skein.Algebra
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.Skein.Stack
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Two thickenings of a surface

The surface is thickened by the whole line in `Skein.thickenedOrientation` and by the interval
`(0, 1)` in `Canon.Skein.thickeningOrientation`.  The change of height `s ↦ log (s / (1 - s))`
identifies the second with the first.  It turns the two halves `F × (1/2, 1)` and `F × (0, 1/2)`
into the positive and the negative heights.

## Main results

* `Skein.OtherBridge.fromThickening`, `Skein.OtherBridge.toThickening`: the identification and its
  inverse.
* `Skein.OtherBridge.isOrientationPreserving_fromThickening`: it preserves orientation.
* `Skein.OtherBridge.fromThickening_raise`, `Skein.OtherBridge.fromThickening_lower`: the halves
  become height changes with values of constant sign.
-/

open scoped Manifold ContDiff
open Module Real

noncomputable section

namespace Skein.OtherBridge

/-- The height change `t ↦ log (1 + 2 exp t)`: a copy of the line inside the positive heights. -/
def halfUp (t : ℝ) : ℝ := Real.log (1 + 2 * Real.exp t)

/-- The height change `t ↦ -log (1 + 2 exp (-t))`: a copy of the line inside the negative
heights. -/
def halfDown (t : ℝ) : ℝ := -halfUp (-t)

theorem halfUp_pos (t : ℝ) : 0 < halfUp t :=
  Real.log_pos (by linarith [Real.exp_pos t])

theorem halfDown_neg (t : ℝ) : halfDown t < 0 := neg_lt_zero.2 (halfUp_pos _)

theorem contDiff_halfUp : ContDiff ℝ ∞ halfUp :=
  (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log fun t => by positivity

theorem contDiff_halfDown : ContDiff ℝ ∞ halfDown := (contDiff_halfUp.comp contDiff_neg).neg

theorem deriv_halfUp_pos (t : ℝ) : 0 < deriv halfUp t := by
  have h : HasDerivAt halfUp (2 * Real.exp t / (1 + 2 * Real.exp t)) t :=
    (((Real.hasDerivAt_exp t).const_mul 2).const_add 1).log (by positivity)
  rw [h.deriv]
  positivity

theorem deriv_halfDown_pos (t : ℝ) : 0 < deriv halfDown t := by
  have h := ((contDiff_halfUp.differentiable (by simp) (-t)).hasDerivAt.comp t
    (hasDerivAt_neg t)).neg
  rw [show halfDown = -halfUp ∘ Neg.neg from rfl, h.deriv]
  linarith [deriv_halfUp_pos (-t)]

/-- The height of the line that corresponds to a height in the unit interval. -/
def lineHeight (s : Canon.openUnitInterval) : ℝ := Real.log (s / (1 - s))

/-- The height in the unit interval that corresponds to a height of the line. -/
def unitHeight (t : ℝ) : Canon.openUnitInterval :=
  ⟨Real.sigmoid t, Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

theorem lineHeight_unitHeight (t : ℝ) : lineHeight (unitHeight t) = t := by
  have h := Real.exp_pos (-t)
  have e : Real.sigmoid t / (1 - Real.sigmoid t) = Real.exp t := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [lineHeight]
  show Real.log (Real.sigmoid t / (1 - Real.sigmoid t)) = t
  rw [e, Real.log_exp]

theorem unitHeight_lineHeight (s : Canon.openUnitInterval) : unitHeight (lineHeight s) = s := by
  obtain ⟨x, h0, h1⟩ := s
  refine Subtype.ext ?_
  show Real.sigmoid (Real.log (x / (1 - x))) = x
  have h2 : 0 < 1 - x := sub_pos.2 h1
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h0 h2)]
  field_simp
  ring

theorem contMDiff_lineHeight : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ lineHeight := by
  intro s
  obtain ⟨h0, h1⟩ := s.2
  have h2 : 0 < 1 - (s : ℝ) := sub_pos.2 h1
  have hd : ContDiffAt ℝ ∞ (fun x : ℝ => Real.log (x / (1 - x))) (s : ℝ) :=
    (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h2.ne').log (div_pos h0 h2).ne'
  exact hd.contMDiffAt.comp s contMDiff_subtype_val.contMDiffAt

theorem contMDiff_unitHeight : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ unitHeight :=
  Canon.Skein.contMDiff_iff_val.2 (contDiff_sigmoid.of_le le_top).contMDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The identification of `F × (0, 1)` with `F × ℝ` by the change of height
`s ↦ log (s / (1 - s))`. -/
def fromThickening (p : F × Canon.openUnitInterval) : F × ℝ := (p.1, lineHeight p.2)

/-- The inverse identification of `F × ℝ` with `F × (0, 1)`. -/
def toThickening (p : F × ℝ) : F × Canon.openUnitInterval := (p.1, unitHeight p.2)

omit [TopologicalSpace F] in
@[simp] theorem fromThickening_toThickening (p : F × ℝ) :
    fromThickening (toThickening p) = p :=
  Prod.ext rfl (lineHeight_unitHeight p.2)

omit [TopologicalSpace F] in
@[simp] theorem toThickening_fromThickening (p : F × Canon.openUnitInterval) :
    toThickening (fromThickening p) = p :=
  Prod.ext rfl (unitHeight_lineHeight p.2)

omit [TopologicalSpace F] in
theorem fromThickening_injective :
    Function.Injective (fromThickening : F × Canon.openUnitInterval → F × ℝ) :=
  Function.LeftInverse.injective toThickening_fromThickening

theorem contMDiff_fromThickening :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fromThickening : F × Canon.openUnitInterval → F × ℝ) :=
  contMDiff_fst.prodMk (contMDiff_lineHeight.comp contMDiff_snd)

theorem contMDiff_toThickening :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (toThickening : F × ℝ → F × Canon.openUnitInterval) :=
  contMDiff_fst.prodMk (contMDiff_unitHeight.comp contMDiff_snd)

omit [TopologicalSpace F] in
/-- The upper half of the unit interval becomes the positive heights, through `halfUp`. -/
theorem fromThickening_raise (p : F × Canon.openUnitInterval) :
    fromThickening (Canon.Skein.raise p) = Prod.map id halfUp (fromThickening p) := by
  obtain ⟨x, s, h0, h1⟩ := p
  refine Prod.ext rfl ?_
  show Real.log ((1 + s) / 2 / (1 - (1 + s) / 2)) = Real.log (1 + 2 * Real.exp (Real.log _))
  have h2 : 0 < 1 - s := sub_pos.2 h1
  rw [Real.exp_log (div_pos h0 h2), show 1 - (1 + s) / 2 = (1 - s) / 2 by ring]
  congr 1
  field_simp
  ring

omit [TopologicalSpace F] in
/-- The lower half of the unit interval becomes the negative heights, through `halfDown`. -/
theorem fromThickening_lower (p : F × Canon.openUnitInterval) :
    fromThickening (Canon.Skein.lower p) = Prod.map id halfDown (fromThickening p) := by
  obtain ⟨x, s, h0, h1⟩ := p
  refine Prod.ext rfl ?_
  show Real.log (s / 2 / (1 - s / 2)) = -Real.log (1 + 2 * Real.exp (-Real.log _))
  have h2 : 0 < 1 - s := sub_pos.2 h1
  have h3 : 0 < 2 - s := by linarith
  rw [Real.exp_neg, Real.exp_log (div_pos h0 h2), ← Real.log_inv, inv_div,
    show 1 - s / 2 = (2 - s) / 2 by ring]
  congr 1
  field_simp
  ring

variable [IsManifold I ∞ F]

omit [IsManifold I ∞ F] in
theorem injective_mfderiv_fromThickening (p : F × Canon.openUnitInterval) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (fromThickening : F × Canon.openUnitInterval → F × ℝ) p) :=
  injective_mfderiv_of_leftInverse (g := toThickening)
    (contMDiff_fromThickening.mdifferentiableAt (by simp))
    (contMDiff_toThickening.mdifferentiableAt (by simp))
    toThickening_fromThickening

variable [FiniteDimensional ℝ E]

/-- The change of height from the unit interval to the line preserves orientation. -/
theorem isOrientationPreserving_lineHeight :
    Canon.IsOrientationPreserving Canon.Skein.heightOrientation Canon.ManifoldOrientation.real
      lineHeight := by
  intro s
  obtain ⟨h0, h1⟩ := s.2
  have h2 : 0 < 1 - (s : ℝ) := sub_pos.2 h1
  set g : ℝ → ℝ := fun x => Real.log (x / (1 - x))
  have hg : HasDerivAt g ((1 / (1 - (s : ℝ)) ^ 2) / ((s : ℝ) / (1 - s))) (s : ℝ) := by
    have hq : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - (s : ℝ)) ^ 2) (s : ℝ) := by
      have := (hasDerivAt_id (s : ℝ)).div ((hasDerivAt_id (s : ℝ)).const_sub 1) h2.ne'
      refine (this.congr_of_eventuallyEq (f₁ := fun x : ℝ => x / (1 - x))
        (Filter.Eventually.of_forall fun x => rfl)).congr_deriv ?_
      simp only [id]
      ring
    exact hq.log (div_pos h0 h2).ne'
  have hv := Canon.ManifoldOrientation.isOrientationPreserving_restrict
    Canon.ManifoldOrientation.real Canon.openUnitInterval s
  refine Canon.PreservesOrientationAt.comp (g := g) (f := Subtype.val) ?_ hv
    hg.differentiableAt.mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (by simp))
  have hD : Canon.differential 𝓘(ℝ) 𝓘(ℝ) g (s : ℝ) =
      ((1 / (1 - (s : ℝ)) ^ 2) / ((s : ℝ) / (1 - s))) • ContinuousLinearMap.id ℝ ℝ := by
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) g _ = _
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    ext
    simp
  show Canon.PreservesOrientation (Canon.differential 𝓘(ℝ) 𝓘(ℝ) g (s : ℝ)).toLinearMap
    (Canon.ManifoldOrientation.real.orient _) (Canon.ManifoldOrientation.real.orient _)
  rw [hD]
  exact (Canon.preservesOrientation_self_iff_det_pos _ _).2 (by simp; positivity)

/-- The standard orientation of the line in the two parts of the library. -/
theorem toOther_realLine :
    Manifold3.realLine.toOther = Canon.ManifoldOrientation.real :=
  rfl

/-- The identification of the thickenings preserves orientation. -/
theorem isOrientationPreserving_fromThickening (o : Manifold.Orientation I F) :
    Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation o.toOther)
      (thickenedOrientation o).toOther fromThickening := by
  rw [thickenedOrientation, Manifold.Orientation.toOther_prod, toOther_realLine]
  exact (Canon.isOrientationPreserving_id o.toOther).prodMap isOrientationPreserving_lineHeight
    mdifferentiable_id (contMDiff_lineHeight.mdifferentiable (by simp))

end Skein.OtherBridge
