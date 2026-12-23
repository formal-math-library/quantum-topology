/-
Definitions and first lemmas: frames in a contact tube.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.FrameAlgebra
import Canon.Lemmas.EmbeddedContact.Flat.Linearised.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Frames in a contact tube: definitions and first lemmas

## Main definitions

* `EmbeddedContact.Flat.tubeArea`: the derivative of the contact form.
* `EmbeddedContact.Flat.IsTubeFrame ρ H e v`: the frame `e` is orthonormal, and `v` are the
  components of the Reeb field.
-/

open Complex Matrix Topology
open scoped ContDiff RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact.Flat

/-! ### The Reeb field -/

/-- The gradient in the planes. -/
def fibreGradient : (ℝ × ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℂ))).smulRight 1 +
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), I)).smulRight I

/-! ### The area form -/

/-- The derivative of the contact form in a tube. -/
def tubeArea (l : ℝ × ℂ →L[ℝ] ℝ) : ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ :=
  let x := reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let y := imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight l - l.smulRight (ContinuousLinearMap.fst ℝ ℝ ℂ) +
    (x.smulRight y - y.smulRight x)

theorem tubeArea_apply (l : ℝ × ℂ →L[ℝ] ℝ) (u w : ℝ × ℂ) :
    tubeArea l u w = l w * u.1 - l u * w.1 + ⟪I * u.2, w.2⟫ := by
  refine Eq.trans (b := u.1 * l w - l u * w.1 + (u.2.re * w.2.im - u.2.im * w.2.re)) rfl ?_
  simp [Complex.inner]
  ring

/-! ### The structure of a frame -/

/-- In the tube of radius `ρ` the vectors `e` are an orthonormal frame of the contact form given by
the function `H`, and `v` are the components of the Reeb field. -/
structure IsTubeFrame (ρ : ℝ) (H : ℝ × ℂ → ℝ) (e : ℝ × ℂ → Fin 3 → ℝ × ℂ)
    (v : ℝ × ℂ → Fin 3 → ℝ) : Prop where
  contDiffAt (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : ContDiffAt ℝ ∞ e p ∧ ContDiffAt ℝ ∞ v p
  isInvertible (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : (frameSum (e p)).IsInvertible
  dotProduct_self (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : v p ⬝ᵥ v p = 1
  frameSum_eq (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : frameSum (e p) (v p) = reebField H p
  tubeArea_apply (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) (a b : Fin 3 → ℝ) :
    tubeArea (fderiv ℝ H p) (frameSum (e p) a) (frameSum (e p) b) = v p ⬝ᵥ (a ⨯₃ b)

end EmbeddedContact.Flat
