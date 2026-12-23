/-
The equation under the turn of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation.Basic

/-!
# Turned equations

The turn of the strip with one puncture has complex derivative `κ` in scaled jets.  For a
coefficient `a` squaring to `-1` it multiplies `v_s + a v_t + b` by `Re κ - Im κ a`, so an
equation becomes one with coefficient `a` at the turned point and term of order zero changed by
that endomorphism.  The two maps of sections then correspond by an equivalence of their targets,
and at a zero so do their linearisations: zeros, their kernels and regularity are transported.

## Main results

* `FloerAnalysis.Punctured.IsTurnedCoeff`: coefficients and their turn.
* `FloerAnalysis.Punctured.IsTurnedCoeff.inBall`: values stay in the ball.
* `FloerAnalysis.Punctured.IsTurnedCoeff.exists_target_equiv`: the equivalence of the targets.
* `FloerAnalysis.Punctured.IsTurnedCoeff.deriv_turn_iff`: zeros and regularity correspond.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ}

/-- At a zero a holomorphic change of variable multiplies the linearised expression by the
endomorphism, the derivatives of the new coefficients being determined on the ball. -/
theorem quasilinearDeriv_turn {a a' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b b' : (Fin d → ℂ) → Fin d → ℂ}
    {Da Da' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db Db' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {r : ℝ} (hr : 0 < r) {κ : ℂ}
    {v : Fin d → ℂ} (hv : v ∈ closedBall (0 : Fin d → ℂ) r)
    (he : ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
      a' z = a z ∧ b' z = cornerFactor (a z) κ (b z))
    (hq : ∀ z ∈ closedBall (0 : Fin d → ℂ) r, ∀ w, a z (a z w) = -w)
    (ha : HasFDerivWithinAt a (Da v) (closedBall 0 r) v)
    (hb : HasFDerivWithinAt b (Db v) (closedBall 0 r) v)
    (ha' : HasFDerivWithinAt a' (Da' v) (closedBall 0 r) v)
    (hb' : HasFDerivWithinAt b' (Db' v) (closedBall 0 r) v) {g h : Fin d → ℂ}
    (hz : g + a v h + b v = 0) (e eg eh : Fin d → ℂ) :
    GLUB.quasilinearDeriv a' Da' Db' v (-κ.im • g + κ.re • h) e
        (κ.re • eg + κ.im • eh) (-κ.im • eg + κ.re • eh) =
      cornerFactor (a v) κ (GLUB.quasilinearDeriv a Da Db v h e eg eh) := by
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : Fin d → ℂ) r) v :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 hr)⟩ v hv
  have ea : Da' v = Da v :=
    hu.eq (ha'.congr (fun z hz => ((he z hz).1).symm) (he v hv).1.symm) ha
  have eb := hu.eq (hb'.congr (fun z hz => by rw [(he z hz).2, cornerFactor_apply]; rfl)
    (by rw [(he v hv).2, cornerFactor_apply]; rfl))
    ((hb.const_smul κ.re).sub ((ha.clm_apply hb).const_smul κ.im))
  have h1 : Da v e (a v h) + a v (Da v e h) = 0 := by
    have hc := ha.clm_apply (ha.clm_apply (hasFDerivWithinAt_const h v _))
    have h2 : HasFDerivWithinAt (fun z => a z (a z h))
        (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (closedBall 0 r) v :=
      (hasFDerivWithinAt_const (-h) v _).congr (fun z hz => hq z hz h) (hq v hv h)
    have := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L e) (hu.eq hc h2)
    simpa [add_comm] using this
  have hg : b v = -g - a v h := by linear_combination (norm := module) hz
  simp only [GLUB.quasilinearDeriv, (he v hv).1, ea, eb, cornerFactor_apply, sub_apply,
    smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hg,
    map_add, map_sub, map_neg, map_smul, neg_smul, smul_add, smul_sub, smul_neg, hq v hv]
  rw [eq_neg_of_add_eq_zero_left h1]
  module

variable {p : ℝ≥0∞}

/-- The coefficients `c'` are the turn of the coefficients `c`: the same radius, on the ball the
coefficient of the derivative is that at the turned point, squaring to `-1`, and the term of order
zero is that there, changed by the endomorphism of the derivative of the turn. -/
structure IsTurnedCoeff (c c' : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p
    (Fin d → ℂ)) : Prop where
  radius : c'.radius = c.radius
  ae_sq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius,
    ∀ w, c.a x z (c.a x z w) = -w
  ae_eq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius,
    c'.a x z = c.a (holoMap (cornerMap 0) x) z ∧
      c'.b x z = cornerFactor (c.a (holoMap (cornerMap 0) x) z) (turnFactor x)
        (c.b (holoMap (cornerMap 0) x) z)

variable [Fact (1 ≤ p)]

variable
  {J : GLUB.Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
    (PuncturedSections d isSpaced_singleton p)}

/-- The values and scaled derivatives of a turned section. -/
theorem jets_turnSections
    (hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
        J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
        J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.2)
    (ξ : PuncturedSections d isSpaced_singleton p) :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      J.val (turnSections ξ) x = J.val ξ (holoMap (cornerMap 0) x) ∧
      J.ds (turnSections ξ) x = (turnFactor x).re • J.ds ξ (holoMap (cornerMap 0) x) +
        (turnFactor x).im • J.dt ξ (holoMap (cornerMap 0) x) ∧
      J.dt (turnSections ξ) x = -(turnFactor x).im • J.ds ξ (holoMap (cornerMap 0) x) +
        (turnFactor x).re • J.dt ξ (holoMap (cornerMap 0) x) := by
  filter_upwards [hJ (turnSections ξ), rep_ae_eq (turnSections ξ), ae_turn (hJ ξ),
    ae_turn (rep_ae_eq ξ), coeFn_turn (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (puncturedMeasure ({0} : Finset ℝ)))] with x h₁ h₂ h₃ h₄ h₅
  set v := (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
    (puncturedMeasure ({0} : Finset ℝ))) (holoMap (cornerMap 0) x)
  have hj := (congrArg (fun y => y x) (congrArg (fun η : Lp ((Fin d → ℂ) × (Fin d → ℂ) ×
    (Fin d → ℂ)) p (puncturedMeasure ({0} : Finset ℝ)) => (η : ℝ × ℝ → _))
    (coe_turnSections ξ))).trans h₅
  obtain ⟨a₁, a₂, a₃⟩ := h₁
  obtain ⟨b₁, b₂, b₃⟩ := h₃
  rw [b₁, b₂, b₃]
  refine ⟨a₁.trans (h₂.symm.trans ((congrArg Prod.fst hj).trans ?_)),
    a₂.trans ((congrArg (fun w => w.2.1) hj).trans ?_),
    a₃.trans ((congrArg (fun w => w.2.2) hj).trans ?_)⟩
  · exact (one_smul ℝ v.1).trans h₄
  all_goals simp [jetPull_apply]

namespace IsTurnedCoeff

variable {c c' : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}

/-- The values of a turned section stay in the ball. -/
theorem inBall (h : IsTurnedCoeff c c')
    (hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
        J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
        J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.2)
    {ξ : PuncturedSections d isSpaced_singleton p} (hξ : c.InBall J ξ) :
    c'.InBall J (turnSections ξ) := by
  filter_upwards [jets_turnSections hJ ξ, ae_turn hξ] with x hx hb
  rw [hx.1, h.radius]
  exact hb

/-- **The turn intertwines the equations.**  An equivalence of the targets carries the map of `c`
at a section to that of `c'` at the turned section and, at a zero, the linearisation to the
linearisation. -/
theorem exists_target_equiv (h : IsTurnedCoeff c c')
    (hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
        J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
        J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.2)
    {ξ : PuncturedSections d isSpaced_singleton p} (hξ : c.InBall J ξ) :
    ∃ Q : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      c'.op J (turnSections ξ) = Q (c.op J ξ) ∧
      (c.op J ξ = 0 → ∀ δ : PuncturedSections d isSpaced_singleton p,
        c'.deriv J (h.inBall hJ hξ) (turnSections δ) = Q (c.deriv J hξ δ)) := by
  have hsq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ w, c.a x (J.val ξ x) (c.a x (J.val ξ x) w) = -w := by
    filter_upwards [h.ae_sq, hξ] with x hx hb using hx _ hb
  obtain ⟨Q, coeQ⟩ := exists_turnTarget (p := p)
    (c.aestronglyMeasurable_comp _ (Lp.aestronglyMeasurable _) hξ).1 (K := c.bound)
    (by filter_upwards [c.ae_bound, hξ] with x hx hb using (hx _ hb).1) hsq
  refine ⟨Q, Lp.ext ?_, fun h0 δ => Lp.ext ?_⟩
  · filter_upwards [c'.coeFn_op J (h.inBall hJ hξ), coeQ (c.op J ξ), ae_turn (c.coeFn_op J hξ),
      h.ae_eq, ae_turn hξ, jets_turnSections hJ ξ, ae_turn hsq] with x h₁ h₂ h₃ he hb hj hq
    rw [h₁, h₂, h₃]
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, hj.1, hj.2.1, hj.2.2, (he _ hb).1,
      (he _ hb).2]
    exact quasilinear_turn hq _ _ _ _
  · have hzero : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), c.opFun J ξ x = 0 := by
      have := c.coeFn_op J hξ
      rw [h0] at this
      filter_upwards [this, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))]
        with x hx hx'
      rw [← hx, hx']
      rfl
    filter_upwards [c'.coeFn_deriv J (h.inBall hJ hξ) (turnSections δ), coeQ (c.deriv J hξ δ),
      ae_turn (c.coeFn_deriv J hξ δ), h.ae_eq, ae_turn h.ae_sq, ae_turn hξ, ae_turn hzero,
      jets_turnSections hJ ξ, jets_turnSections hJ δ, c'.ae_hasFDeriv_a, c'.ae_hasFDeriv_b,
      ae_turn c.ae_hasFDeriv_a, ae_turn c.ae_hasFDeriv_b]
      with x h₁ h₂ h₃ he hq hb hz hj hjδ ha' hb' ha hb₀
    rw [h₁, h₂, h₃]
    simp only [GLUB.Coefficients.derivFun, hj.1, hj.2.2, hjδ.1, hjδ.2.1, hjδ.2.2]
    refine quasilinearDeriv_turn c.radius_pos hb he hq (ha _ hb) (hb₀ _ hb)
      (h.radius ▸ ha' _ (h.radius.symm ▸ hb)) (h.radius ▸ hb' _ (h.radius.symm ▸ hb)) hz _ _ _

/-- **Zeros and regularity are transported.**  A turned zero is a zero, and its linearisation is
onto, or bijective, exactly when that of the zero is. -/
theorem deriv_turn_iff (h : IsTurnedCoeff c c')
    (hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
        J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
        J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) x).2.2)
    {ξ : PuncturedSections d isSpaced_singleton p} (hξ : c.InBall J ξ) :
    (c'.op J (turnSections ξ) = 0 ↔ c.op J ξ = 0) ∧
      (c.op J ξ = 0 →
        (Function.Surjective (c'.deriv J (h.inBall hJ hξ)) ↔
          Function.Surjective (c.deriv J hξ)) ∧
        (Function.Bijective (c'.deriv J (h.inBall hJ hξ)) ↔
          Function.Bijective (c.deriv J hξ))) := by
  obtain ⟨Q, hop, hder⟩ := h.exists_target_equiv hJ hξ
  refine ⟨by rw [hop, map_eq_zero_iff _ Q.injective], fun h0 => ?_⟩
  have e : (c'.deriv J (h.inBall hJ hξ) : _ → _) ∘ turnSections = Q ∘ c.deriv J hξ :=
    funext (hder h0)
  have hs := (turnSections (d := d) (p := p)).bijective
  exact ⟨by rw [← Function.Surjective.of_comp_iff _ hs.2, e,
      Function.Surjective.of_comp_iff' Q.bijective],
    by rw [← Function.Bijective.of_comp_iff _ hs, e, Function.Bijective.of_comp_iff' Q.bijective]⟩

end IsTurnedCoeff

end FloerAnalysis.Punctured
