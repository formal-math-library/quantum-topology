import Canon.Lemmas.GukovManolescu.TorusPlumbing.MeridianSplit
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.SlamDunk.Squash

/-!
# The framings of a link with a meridian added

The tube of a link with a meridian of one component appended keeps the framings of the old
components, and the meridian has framing zero.

## Main results

* `Disproofs.GukovManolescu.framing_splitTube_castSucc`
* `Disproofs.GukovManolescu.framing_splitTube_last`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Disproofs.GukovManolescu

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
  (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j : Fin n)

/-- The old components keep their framings. -/
theorem framing_splitTube_castSucc (a : Fin n) :
    ((T.splitTube j 0 hT).corePair a.castSucc).sphereLinkingNumber 0 1 =
      (T.corePair a).sphereLinkingNumber 0 1 := by
  have e : (T.splitTube j 0 hT).corePair a.castSucc = (T.splitBase j 0).corePair a :=
    Link.ext fun x t => T.splitTube_castSucc j 0 hT a _
  rw [e, Tube.splitBase, Tube.sphereLinkingNumber_corePair_squash,
    Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, Pi.single_zero,
    Pi.zero_apply, add_zero]

/-- The meridian has framing zero: it bounds a disc across the solid torus, and its parallel lies
outside. -/
theorem framing_splitTube_last :
    ((T.splitTube j 0 hT).corePair (Fin.last n)).sphereLinkingNumber 0 1 = 0 := by
  have hpar : ∀ s : ℝ, ∃ a b : ℝ, (T.splitTube j 0 hT).corePair (Fin.last n) 1 s =
      T j (a, Complex.exp ((Complex.log (1 + quarterShrink 1)).re + (b : ℂ) * Complex.I)) :=
    fun s => ⟨_, _, ((T.splitTube j 0 hT).corePair_one _ s).trans
      ((T.splitTube_last j 0 hT (s, 1)).trans (by
        rw [Tube.meridianTubeMap, Tube.puncture_apply, map_one]))⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ quarterShrink (1 : ℂ) = c :=
    ⟨(√(1 + 16 * Complex.normSq 1))⁻¹, by rw [map_one]; positivity, by
      simp [quarterShrink, radialShrink, Complex.real_smul]⟩
  rw [Link.sphereLinkingNumber_symm]
  refine Link.sphereLinkingNumber_eq_zero_of_disc _ 1 0 (d := fun z => T j (0, z))
    ((T.contMDiff_self j).comp (contDiff_const.prodMk contDiff_id).contMDiff) (fun t => ?_)
    fun z hz ⟨s, hs⟩ => ?_
  · rw [Tube.corePair_zero, T.withMeridianLink_last]
  · obtain ⟨a, b, e⟩ := hpar s
    have h1 := congrArg norm (T.injective (e.symm.trans hs)).2.1
    rw [Complex.norm_exp, hc', ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.log_ofReal_re] at h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
    rw [Real.exp_log (by linarith)] at h1
    have := mem_closedBall_zero_iff.1 hz
    linarith

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
