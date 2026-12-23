/-
The tubes of a framed link turned over with reversed components.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeChange

/-!
# Tubes of a link with reversed components

When some components of a link are reversed, its tubes precomposed with `(t, z) ↦ (-t, z̄)` on
these components are tubes with the same framings.

## Main results

* `BordismPresentation.Signature.hasTubeFramings_comp_solidFlip`.
-/

open scoped ContDiff
open Set Function Canon

noncomputable section

namespace BordismPresentation.Signature

/-- **Turned over tubes keep the framings** when the components are reversed with them. -/
theorem hasTubeFramings_comp_solidFlip {L : Link}
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {f : Fin L.numComponents → ℤ}
    (hT : L.HasTubeFramings T f) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).HasTubeFramings
      (fun i : Fin L.numComponents => T i ∘ solidFlip (r i)) f := by
  refine ⟨⟨fun i => (hT.1.smooth i).comp (solidFlip (r i)).contDiff,
    fun i => periodic_comp_solidFlip (hT.1.periodic i) (r i), fun i p => ?_, fun i j p q h => ?_,
    fun (i : Fin L.numComponents) t => ?_⟩, fun (i : Fin L.numComponents) => ?_⟩
  · rw [fderiv_comp _ ((hT.1.smooth i).differentiable (by simp) _)
      (solidFlip (r i)).differentiableAt, ContinuousLinearEquiv.fderiv]
    exact (hT.1.deriv_bijective i _).comp (solidFlip (r i)).bijective
  · obtain ⟨rfl, hz, k, hk⟩ := hT.1.eq_imp i j _ _ h
    refine ⟨rfl, ?_⟩
    cases hr : r i <;> simp [solidFlip, hr] at hz hk
    exacts [⟨hz, k, hk⟩, ⟨(starRingEnd ℂ).injective hz, -k, by push_cast; linarith⟩]
  · show T i (solidFlip (r i) (t, 0)) = if r i then L.curve i (-t) else L.curve i t
    rw [solidFlip_zero, hT.1.core]
    cases r i <;> rfl
  · obtain ⟨hd, hl⟩ := hT.2 i
    show ∃ h : AreDisjointLoops (fun t => if r i then L.curve i (-t) else L.curve i t)
      (fun t => T i (solidFlip (r i) (t, 1))), Canon.linkingNumber h = f i
    cases hr : r i
    · exact ⟨hd, hl⟩
    · simp only [solidFlip, if_true, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.neg_apply, Complex.conjCLE_apply, map_one]
      exact ⟨(hd.comp_neg_right.symm.comp_neg_right).symm,
        hl ▸ congrArg round hd.gaussLinkingIntegral_comp_neg⟩

/-- In the sphere a turned over tube is the tube with both factors flipped. -/
theorem sphereTube_comp_solidFlip {L L' : Link}
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT : L.IsOpenTubeFamily T)
    {T' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT' : L'.IsOpenTubeFamily T')
    {i : Fin L.numComponents} {j : Fin L'.numComponents} {a : Bool}
    (h : T' j = T i ∘ solidFlip a) (q : Circle × ℂ) :
    Link.IsOpenTubeFamily.sphereTube T' j q =
      Link.IsOpenTubeFamily.sphereTube T i (if a then q.1⁻¹ else q.1, Link.discFlip a q.2) := by
  obtain ⟨⟨t, z⟩, rfl⟩ := Link.surjective_tubeCover q
  simp only [Link.IsOpenTubeFamily.sphereTube, comp_apply,
    Link.onSolidTorus_tubeCover (hT'.periodic j)]
  rw [h, comp_apply, show ((if a then (Link.tubeCover (t, z)).1⁻¹ else (Link.tubeCover (t, z)).1,
      Link.discFlip a (Link.tubeCover (t, z)).2) : Circle × ℂ) =
      Link.tubeCover (solidFlip a (t, z)) by
    cases a <;> simp [Link.tubeCover, solidFlip, Link.discFlip, ← Circle.exp_neg],
    Link.onSolidTorus_tubeCover (hT.periodic i)]

end BordismPresentation.Signature

end
