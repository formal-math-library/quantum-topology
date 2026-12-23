/-
The axes of a stack of links and the stack of their tangles.
-/
import Canon.Bridge.Proofs.Skein.Marked.HeightCurves
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Stacks

Two systems of framed curves pushed to the negative heights by `down` and to the positive ones by
`exp` become, after the lowering of heights into `(0, 1)`, the stack of their tangles: `exp` moves
straight to the change of height which becomes `x ↦ x / 2 + 1 / 2` there, and its mirror image to
the one which becomes `x ↦ x / 2`.

## Main results

* `Skein.MarkedBridge.mk_toTangle_stacked`: the tangle of stacked curves is the stack of tangles.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-! ### The changes of height -/

/-- The change of height which becomes `x ↦ x / 2 + 1 / 2` between `0` and `1`. -/
def highStack (h : ℝ) : ℝ := Real.log (2 * Real.exp h + 1)

/-- The path from `exp` to `highStack`. -/
def highMix (s h : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * Height.up h + Real.smoothTransition s * highStack h

/-- The mirror image of `highMix`, from `down` to the change which becomes `x ↦ x / 2`. -/
def lowMix (s h : ℝ) : ℝ := -highMix s (-h)

theorem contDiff_highStack : ContDiff ℝ ∞ highStack :=
  ((contDiff_const.mul Real.contDiff_exp).add contDiff_const).log
    fun h => by positivity

theorem hasDerivAt_highStack (h : ℝ) :
    HasDerivAt highStack (2 * Real.exp h / (2 * Real.exp h + 1)) h :=
  (((Real.hasDerivAt_exp h).const_mul 2).add_const 1).log (by positivity)

theorem contDiff_highMix : ContDiff ℝ ∞ fun q : ℝ × ℝ => highMix q.1 q.2 :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    (Height.contDiff_up.comp contDiff_snd)).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_highStack.comp contDiff_snd))

theorem contDiff_lowMix : ContDiff ℝ ∞ fun q : ℝ × ℝ => lowMix q.1 q.2 :=
  (contDiff_highMix.comp (contDiff_fst.prodMk contDiff_snd.neg)).neg

theorem hasDerivAt_highMix (s h : ℝ) : HasDerivAt (highMix s)
    ((1 - Real.smoothTransition s) * Real.exp h +
      Real.smoothTransition s * (2 * Real.exp h / (2 * Real.exp h + 1))) h :=
  ((Height.hasDerivAt_up h).const_mul _).add ((hasDerivAt_highStack h).const_mul _)

theorem deriv_highMix_pos (s h : ℝ) : 0 < deriv (highMix s) h := by
  rw [(hasDerivAt_highMix s h).deriv]
  rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | hpos
  · rw [← e]; simpa using Real.exp_pos h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.exp_pos h).le)
      (mul_pos hpos (div_pos (by positivity) (by positivity)))

theorem deriv_lowMix_pos (s h : ℝ) : 0 < deriv (lowMix s) h := by
  have hd : HasDerivAt (lowMix s) (deriv (highMix s) (-h)) h := by
    have h' := (((hasDerivAt_highMix s (-h)).differentiableAt.hasDerivAt).comp h
      (hasDerivAt_neg h)).neg
    rw [mul_neg_one, neg_neg] at h'
    exact h'
  rw [hd.deriv]
  exact deriv_highMix_pos s _

theorem highMix_pos (s h : ℝ) : 0 < highMix s h := by
  have h2 : 0 < highStack h := Real.log_pos (by linarith [Real.exp_pos h])
  rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | hpos
  · simp [highMix, ← e, Height.up, Real.exp_pos h]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.exp_pos h).le)
      (mul_pos hpos h2)

theorem highMix_zero : highMix 0 = Height.up := funext fun h => by simp [highMix]

theorem lowMix_zero : lowMix 0 = Height.down := funext fun h => by
  simp [lowMix, highMix_zero, Height.up, Height.down]

theorem sigmoid_highMix_one (h : ℝ) :
    Real.sigmoid (highMix 1 h) = 1 / 2 * Real.sigmoid h + 1 / 2 := by
  have e := Real.exp_pos h
  simp only [highMix, Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul,
    Real.sigmoid_def, Real.exp_neg, highStack]
  rw [Real.exp_log (by positivity)]
  field_simp
  ring

theorem sigmoid_lowMix_one (h : ℝ) : Real.sigmoid (lowMix 1 h) = 1 / 2 * Real.sigmoid h + 0 := by
  rw [lowMix, Real.sigmoid_neg, sigmoid_highMix_one, Real.sigmoid_neg]
  ring

theorem highMix_ne_lowMix (s x y : ℝ) : highMix s x ≠ lowMix s y := by
  have h1 := highMix_pos s x
  have h2 := highMix_pos s (-y)
  show highMix s x ≠ -highMix s (-y)
  linarith

section Tangle

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- Stacked curves depend only on the changes of height. -/
theorem stacked_congr (T U : MarkedCurves S.carrier B) {k k' l l' : ℝ → ℝ} (e : k = k')
    (e' : l = l') (hk : ContDiff ℝ ∞ k) (hk₁ : ∀ t, 0 < deriv k t) (hl : ContDiff ℝ ∞ l)
    (hl₁ : ∀ t, 0 < deriv l t) (hkl : ∀ s t, k s ≠ l t) (hk' : ContDiff ℝ ∞ k')
    (hk₁' : ∀ t, 0 < deriv k' t) (hl' : ContDiff ℝ ∞ l') (hl₁' : ∀ t, 0 < deriv l' t) :
    T.stacked U hk hk₁ hl hl₁ hkl =
      T.stacked U hk' hk₁' hl' hl₁' (by subst e e'; exact hkl) := by
  subst e e'
  rfl

/-- A change of height which is affine between `0` and `1`, on lowered framed points. -/
theorem openPoint_squash_height {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {α β : ℝ}
    (e : ∀ h, Real.sigmoid (k h) = α * Real.sigmoid h + β) (p : FramedPoint S.carrier)
    (hp : p.proj.1 ∉ (S.marked : Set S.carrier)) :
    openPoint (squashPoint (heightPoint k p)) hp =
      Canon.Skein.heightMap α β (openPoint (squashPoint p) hp) := by
  refine framedPoint_ext (Prod.ext rfl (e _)) (Prod.ext rfl ?_)
  have h1 : HasDerivAt (fun h => Real.sigmoid (k h))
      (squashSpeed (k p.proj.2) * deriv k p.proj.2) p.proj.2 :=
    ((Real.hasDerivAt_sigmoid _).comp p.proj.2
      (hk.differentiable (by simp) p.proj.2).hasDerivAt)
  have h2 : HasDerivAt (fun h => Real.sigmoid (k h)) (α * squashSpeed p.proj.2) p.proj.2 := by
    rw [funext e]
    exact ((Real.hasDerivAt_sigmoid _).const_mul α).add_const β
  show squashSpeed (k p.proj.2) * (deriv k p.proj.2 * p.vector.2) =
    α * (squashSpeed p.proj.2 * p.vector.2)
  rw [← mul_assoc, h1.unique h2, mul_assoc]

/-- **The tangle of stacked curves is the stack of the tangles**, `T` above `U`. -/
theorem mk_toTangle_stacked (hB : IsDual S B) (T U : MarkedCurves S.carrier B) :
    TangleClass.mk ((T.stacked U Height.contDiff_up Height.deriv_up_pos Height.contDiff_down
        Height.deriv_down_pos fun x y => ((Height.down_neg y).trans (Height.up_pos x)).ne').toTangle
          hB) =
      TangleClass.mk (T.toTangle hB) * TangleClass.mk (U.toTangle hB) := by
  have hstep := MarkedCurves.isStep_stacked T U (K := highMix) (L := lowMix) contDiff_highMix
    deriv_highMix_pos contDiff_lowMix deriv_lowMix_pos highMix_ne_lowMix
  rw [stacked_congr T U (k' := Height.up) (l' := Height.down) highMix_zero lowMix_zero _ _ _ _ _
    Height.contDiff_up Height.deriv_up_pos Height.contDiff_down Height.deriv_down_pos] at hstep
  refine (Quotient.sound (Relation.EqvGen.rel _ _ (hstep.toTangle hB))).trans ?_
  have hu : ContDiff ℝ ∞ (highMix 1) :=
    contDiff_highMix.comp (contDiff_const.prodMk contDiff_id)
  have hl : ContDiff ℝ ∞ (lowMix 1) :=
    contDiff_lowMix.comp (contDiff_const.prodMk contDiff_id)
  rw [TangleClass.mk_mul_mk]
  refine congrArg TangleClass.mk ?_
  unfold MarkedCurves.toTangle
  simp only [StatedTangle.mk.injEq, Tangle.mk.injEq]
  refine ⟨⟨trivial, trivial, heq_of_eq (funext fun i => funext fun t => ?_),
    heq_of_eq (funext fun j => funext fun t => ?_)⟩, heq_of_eq (funext fun p => ?_)⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [MarkedCurves.lowerLoop, Fin.append_left]
      exact openPoint_squash_height hu sigmoid_highMix_one _ _
    | right i =>
      simp only [MarkedCurves.lowerLoop, Fin.append_right]
      exact openPoint_squash_height hl sigmoid_lowMix_one _ _
  · induction j using Fin.addCases with
    | left j =>
      simp only [MarkedCurves.lowerArc, Fin.append_left]
      exact openPoint_squash_height hu sigmoid_highMix_one _ _
    | right j =>
      simp only [MarkedCurves.lowerArc, Fin.append_right]
      exact openPoint_squash_height hl sigmoid_lowMix_one _ _
  · obtain ⟨j, b⟩ := p
    induction j using Fin.addCases <;> simp

end Tangle

end Skein.MarkedBridge
