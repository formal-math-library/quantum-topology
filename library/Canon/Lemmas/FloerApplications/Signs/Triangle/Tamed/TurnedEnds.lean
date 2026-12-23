/-
Ends of tamed fields and the operators of gauged fields at the middle corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Operator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrames

/-!
# Turned ends from tamed ends, and fields in a gauge

A smooth tamed field that tends with its derivative to a tamed end gives, scaled to `i`, a turned
end of a framed strip.  In a gauge the two fields of an operator on the triangle become a structure
and a term of order zero, and at the middle corner these are the fields of that end in the gauge
read there.

## Main definitions

* `FarFloer.Signs.triangleGaugedLead`, `FarFloer.Signs.triangleGaugedTerm`: fields in a gauge.

## Main results

* `FarFloer.Signs.isTurnedEnd_of_tendsto`: a turned end.
* `FarFloer.Signs.cornerField_triangleGauged`: the middle corner.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerDerivative scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The structure `G⁻¹ A G`. -/
def triangleGaugedLead (A G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G p) * A p * G p

/-- The term `G⁻¹ (∂G/∂s + A ∂G/∂t + B G)` of order zero in the gauge `G`. -/
def triangleGaugedTerm (A B G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
    A p * fderivWithin ℝ G strip p (0, 1) + B p * G p)

/-- **The middle corner.**  Read in the coordinates of the middle corner the gauged term is the
term of that end in the gauge read there. -/
theorem cornerField_triangleGauged {A B G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hq : q ∈ strip) (hq0 : q.2 < 0) (hG : DifferentiableWithinAt ℝ G strip (cornerPoint q))
    (hu : IsUnit (G (cornerPoint q))) (hA : A (cornerPoint q) * A (cornerPoint q) = -1) :
    cornerField (triangleGaugedLead A G) (triangleGaugedTerm A B G) q =
      Ring.inverse (G (cornerPoint q)) * (fderivWithin ℝ (G ∘ cornerPoint) strip q (1, 0) +
        A (cornerPoint q) * fderivWithin ℝ (G ∘ cornerPoint) strip q (0, 1) +
          cornerField A B q * G (cornerPoint q)) := by
  rw [fderivWithin_comp_cornerPoint hq hq0 hG, fderivWithin_comp_cornerPoint hq hq0 hG]
  set c := cornerDerivative q
  set a := A (cornerPoint q) with ha
  set g := G (cornerPoint q) with hg
  set P := fderivWithin ℝ G strip (cornerPoint q) (1, 0)
  set Q := fderivWithin ℝ G strip (cornerPoint q) (0, 1)
  set i := Ring.inverse g
  refine ContinuousLinearMap.ext fun v => ?_
  show scaleBy (starRingEnd ℂ c) (i * a * g) (i (P v + a (Q v) + B (cornerPoint q) (g v))) =
    i ((c.re * 1 - c.im * 0) • P v + (c.re * 0 + c.im * 1) • Q v +
      a ((c.re * 0 - c.im * 1) • P v + (c.re * 1 + c.im * 0) • Q v) +
      scaleBy (starRingEnd ℂ c) a (B (cornerPoint q) (g v)))
  have e1 : ∀ w, g (i w) = w := fun w => DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w
  have e2 : ∀ w, a (a w) = -w := fun w => DFunLike.congr_fun hA w
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp,
    map_add, map_smul, map_neg, e1, e2, Complex.conj_re,
    Complex.conj_im, mul_one, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
  module

/-- A function of the place and the time tends along them as it does along the filter of an
end. -/
theorem tendsto_prod_of_endFilter {E : Type*} [TopologicalSpace E] {f : ℝ × ℝ → E} {L : Filter ℝ}
    {s : ℝ} {x : E}
    (h : Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter 0 s L) (𝓝 x)) :
    Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ L) (𝓝 x) := by
  have h1 : Tendsto (fun b : ℝ × ℝ => ((0 : ℝ), b)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ L)
      (Gauge.endFilter 0 s L) :=
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds,
      Eventually.of_forall fun _ => left_mem_Icc.2 zero_le_one⟩).prodMk tendsto_id
  exact h.comp h1

/-- **A turned end.**  A smooth tamed field that tends with its derivative to a tamed end gives,
scaled to `i`, a turned end. -/
theorem isTurnedEnd_of_tendsto {L : Filter ℝ} {φ : Fin d → ℝ}
    {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Kl : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : ContDiffOn ℝ ∞ f strip) (hft : ∀ p ∈ strip, ∃ β, IsTamedBy β (f p))
    (hl : IsTamedEnd φ Kl) (hlc : ContDiffOn ℝ ∞ Kl (Icc 0 1))
    (hv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ s L) (𝓝 (Kl s)))
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f strip q.2) (Gauge.endFilter τ s L)
        (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin Kl (Icc 0 1) s))))
    {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {U : Set ℝ} (hUo : IsOpen U) (hU : U ∈ L)
    (hF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U, F q = Scaling.scaleToI q.1 (f q.2))
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto B ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ L)
      (𝓝 (CR.diagTerm (fun k _ => φ k) (0, 0)))) :
    Punctured.IsTurnedEnd L φ F B fun a => Scaling.scaleToI a.1 (Kl a.2) := by
  set Φ : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => Scaling.scaleToI a.1 a.2 with hΦdef
  have hΦl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, Kl s) :=
    fun τ hτ s hs => by
      obtain ⟨β, hβ, -⟩ := hl.tamed hs
      exact Scaling.contDiffAt_scaleToI (hβ.isUnit hτ).1 (hβ.isUnit hτ).2
  have hΦf : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, ContDiffAt ℝ ∞ Φ (τ, f p) := fun τ hτ p hp => by
    obtain ⟨β, hβ⟩ := hft p hp
    exact Scaling.contDiffAt_scaleToI (hβ.isUnit hτ).1 (hβ.isUnit hτ).2
  have hend := fun τ hτ s hs => tendsto_comp_end (Φ := Φ) hlc hf hΦf hΦl (L := L) (τ₀ := τ)
    (s₀ := s) hτ hs (hv τ hτ s hs) (hd τ hτ s hs)
  refine ⟨⟨fun τ hτ s hs t v => ?_, fun s hs t v => ?_, fun τ hτ s hs t => ?_⟩,
    fun q hq => ?_, fun τ hτ => ?_, fun τ hτ s hs => ?_, fun τ hτ s hs => ?_, hB⟩
  · obtain ⟨β, hβ, -⟩ := hl.tamed hs
    exact DFunLike.congr_fun (hβ.scale hτ).sq v
  · show Scaling.scaleToI 0 (Kl s) v = _
    rw [Scaling.scaleToI_zero]
    rfl
  · obtain ⟨β, hβ, he⟩ := hl.tamed hs
    exact ⟨β, fun v hv => ⟨hβ.form.pos v hv, (hβ.scale hτ).pos v hv⟩, he⟩
  · have h1 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => (a.1, Kl a.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
      contDiffWithinAt_fst.prodMk ((hlc q.2.1 hq.2.1).comp (f := fun a : ℝ × ℝ × ℝ => a.2.1) q
        (contDiff_fst.comp contDiff_snd).contDiffWithinAt fun a ha => ha.2.1)
    show ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => Φ (a.1, Kl a.2.1)) _ q
    exact ContDiffAt.comp_contDiffWithinAt (g := Φ) (f := fun a : ℝ × ℝ × ℝ => (a.1, Kl a.2.1)) q
      (hΦl q.1 hq.1 q.2.1 hq.2.1) h1
  · obtain ⟨β, hβ, h0, h1⟩ := hl.scale hτ
    refine ⟨β, (hβ 0 (left_mem_Icc.2 zero_le_one)).form.skew,
      fun v w hv hw => ⟨h0 v w hv hw, h1 v w hv hw⟩, fun s hs v hv => ?_⟩
    exact (hβ s hs).pos v hv
  · refine (hend τ hτ s hs).1.congr' ?_
    filter_upwards [Punctured.eventually_end hU] with q hq
    exact (hF q ⟨hq.1, hq.2.1, hq.2.2⟩).symm
  · refine (hend τ hτ s hs).2.congr' ?_
    filter_upwards [Punctured.eventually_end hU] with q hq
    refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ ⟨hq.1, hq.2.1, mem_univ _⟩
    filter_upwards [nhdsWithin_le_nhds ((hUo.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      hq.2.2), self_mem_nhdsWithin] with a ha haQ
    exact (hF a ⟨haQ.1, haQ.2.1, ha⟩).symm

end FarFloer.Signs
