/-
The representative of two sections glued in charts joined at the first vertex.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GlueAgree
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart

/-!
# Sections glued at the first vertex

In chart families joined at the first vertex the representative of a section of a disc and one of
a triangle that both vanish at the common end, the first moved back and added, is on the triangle
the representative of the first followed by that of the second.

## Main results

* `FarFloer.Signs.agreeAt_glueBottom_triangleRep`: the agreement.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x x' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ T₀ T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f₁ f₂ g : ℝ × ℝ → Fin d → ℂ} {r₁ : StripRep d X} {p : ℝ × ℝ}

/-- **The glued representative.**  On the triangle the representative of the glued section is
that of the first followed by that of the second. -/
theorem agreeAt_glueBottom_triangleRep
    (hJ : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hTR : R < T) (hTR₀ : R₀ < T) (hTT₀ : T₀ ≤ T)
    (hs₁ : ∀ q ∈ HeegaardFloer.strip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ q.2 → f₁ q = 0)
    (hf₂ : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 ≤ -R₀ → f₂ q = 0)
    (hg : ∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ (q + (0, 2 * T)) + f₂ q)
    (hr₁ : ∀ q ∈ HeegaardFloer.strip,
      AgreeAt r₁ (Continuation.memberRep Φ₁ (fun _ => Jab) f₁) q q)
    (hp : p ∈ FloerAnalysis.triangleStrip) :
    AgreeAt (triangleRep (glueBottom T Φ₁ Φ₂) K g) (glueIncoming r₁ (triangleRep Φ₂ K f₂) T)
      p p := by
  have hR := hJ.fst.time_nonneg
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, 2 * T) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hball : ∀ {w : Fin d → ℂ}, ‖w‖ < ρ → ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := fun hw =>
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  by_cases hle : p.2 ≤ -T
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := hr₁ _ (hsh p hp)
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 < -max R R₀ →
        g q = f₁ (q + (0, 2 * T)) := fun q hq h => by
      rw [hg q hq, hf₂ q hq (by linarith [le_max_right R R₀]), add_zero]
    have hlt : p.2 < -max R R₀ := by
      rcases max_cases R R₀ with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    have hgp : g p = f₁ (p + (0, 2 * T)) := hnear p hp hlt
    have hw : ‖f₁ (p + (0, 2 * T))‖ < ρ := hs₁ _ (hsh p hp)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p + (0, 2 * T), w) ∈ V₁ := fun w hw =>
      hJ.fst.subset_source ⟨hsh p hp, hw⟩
    have hev := glueBottom_eventuallyEq_left (T := T) hJ.agree hJ.fst.isOpen_source
      (q := (p, f₁ (p + (0, 2 * T)))) (show p.2 < -R by linarith)
      (hmem _ (mem_ball_zero_iff.2 hw))
    have hfib : GLUB.fibreDeriv (glueBottom T Φ₁ Φ₂) (p, f₁ (p + (0, 2 * T))) =
        GLUB.fibreDeriv Φ₁ (p + (0, 2 * T), f₁ (p + (0, 2 * T))) :=
      ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
        ((hJ.fst.contMDiffOn.contMDiffAt (hJ.fst.isOpen_source.mem_nhds
          (hmem _ (mem_ball_zero_iff.2 hw)))).mdifferentiableAt (by simp)) hev _
    have hco : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA (glueBottom T Φ₁ Φ₂) (fun s => K (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartA Φ₁ Jab (p + (0, 2 * T), w) ∧
          GLUB.chartB (glueBottom T Φ₁ Φ₂) (fun s => K (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartB Φ₁ Jab (p + (0, 2 * T), w) := fun w hw => by
      have hJab : (fun s => K (trianglePoint (s, p.2))) (p + (0, 2 * T) : ℝ × ℝ).1 =
          Jab (p + (0, 2 * T) : ℝ × ℝ).1 := by
        simp only [Prod.fst_add, add_zero, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
        exact hKab p hp.1 (by linarith)
      obtain ⟨a₁, a₂⟩ := chartA_chartB_congr_path (Φ := Φ₁)
        (J := fun s => K (trianglePoint (s, p.2))) (J' := Jab) (q := (p + (0, 2 * T), w)) hJab
      obtain ⟨b₁, b₂⟩ := hJ.coefficients_left (T := T) (fun s => K (trianglePoint (s, p.2)))
        (q := (p, w)) (show p.2 < -R by linarith) (hmem w hw)
      exact ⟨b₁.trans a₁, b₂.trans a₂⟩
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] fun a => f₁ (a + (0, 2 * T)) := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd
        continuous_const).mem_nhds (show p.2 < -max R R₀ from hlt))]
        with a ha hlt using hnear a ha hlt
    have hd : fderivWithin ℝ g HeegaardFloer.strip p =
        fderivWithin ℝ f₁ HeegaardFloer.strip (p + (0, 2 * T)) := by
      rw [hgev.fderivWithin_eq hgp, fderivWithin_comp_shift]
    have e : ((p.1, p.2 + 2 * T) : ℝ × ℝ) = p + (0, 2 * T) := by ext <;> simp
    have hframe : (triangleRep (glueBottom T Φ₁ Φ₂) K g).frame p =
        (Continuation.memberRep Φ₁ (fun _ => Jab) f₁).frame (p + (0, 2 * T)) := by
      rw [frame_triangleRep, Continuation.frame_memberRep, hgp, hfib]
    have keyX : ∀ φ ψ : ℝ × ℝ → X,
        (if p.2 ≤ -T then φ (p.1, p.2 + 2 * T) else ψ p) = φ (p + (0, 2 * T)) := fun φ ψ => by
      rw [if_pos hle, e]
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if p.2 ≤ -T then φ (p.1, p.2 + 2 * T) else ψ p) = φ (p + (0, 2 * T)) := fun φ ψ => by
      rw [if_pos hle, e]
    refine ⟨?_, (hframe.trans k₂.symm).trans (key r₁.frame (triangleRep Φ₂ K f₂).frame).symm,
      ((congrArg ContinuousLinearMap.inverse hframe).trans k₃.symm).trans
        (key r₁.coframe (triangleRep Φ₂ K f₂).coframe).symm, ?_⟩
    · refine Eq.trans ?_ (keyX r₁.map (triangleRep Φ₂ K f₂).map).symm
      rw [k₁, Continuation.map_memberRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · refine Eq.trans ?_ (key r₁.potential (triangleRep Φ₂ K f₂).potential).symm
      rw [k₄, show (triangleRep (glueBottom T Φ₁ Φ₂) K g).potential p = _ from
          Continuation.potential_memberRep p, Continuation.potential_memberRep, hgp, hd]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).2)]
  · rw [not_le] at hle
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, R₀ - 2 * T < q.2 → g q = f₂ q :=
      fun q hq h => by
        rw [hg q hq, hf₁ _ (hsh q hq) (by simp only [Prod.snd_add]; linarith), zero_add]
    have hgp : g p = f₂ p := hnear p hp (by linarith)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V₂ := fun w hw =>
      hJ.snd.subset_source ⟨hp, hw⟩
    have hev := glueBottom_eventuallyEq_right (T := T) hJ.agree hJ.snd.isOpen_source
      (q := (p, f₂ p)) (show R - 2 * T < p.2 by linarith)
      (hmem _ (mem_ball_zero_iff.2 (hs₂ p hp)))
    have hfib : GLUB.fibreDeriv (glueBottom T Φ₁ Φ₂) (p, f₂ p) = GLUB.fibreDeriv Φ₂ (p, f₂ p) := by
      simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
      rw [hev.mfderiv_eq]
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] f₂ := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        continuous_snd).mem_nhds (show R₀ - 2 * T < p.2 by linarith))]
        with a ha hlt using hnear a ha hlt
    have hco := fun (w : Fin d → ℂ) (hw : w ∈ ball (0 : Fin d → ℂ) ρ) =>
      hJ.coefficients_right (T := T) (fun s => K (trianglePoint (s, p.2))) (q := (p, w))
        (show R - 2 * T < p.2 by linarith) (hmem w hw)
    have keyX : ∀ φ ψ : ℝ × ℝ → X, (if p.2 ≤ -T then φ (p.1, p.2 + 2 * T) else ψ p) = ψ p :=
      fun φ ψ => if_neg (not_le.2 hle)
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if p.2 ≤ -T then φ (p.1, p.2 + 2 * T) else ψ p) = ψ p := fun φ ψ => if_neg (not_le.2 hle)
    refine ⟨Eq.trans ?_ (keyX r₁.map (triangleRep Φ₂ K f₂).map).symm,
      Eq.trans ?_ (key r₁.frame (triangleRep Φ₂ K f₂).frame).symm,
      Eq.trans ?_ (key r₁.coframe (triangleRep Φ₂ K f₂).coframe).symm,
      Eq.trans ?_ (key r₁.potential (triangleRep Φ₂ K f₂).potential).symm⟩
    · rw [map_triangleRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · show (triangleRep (glueBottom T Φ₁ Φ₂) K g).frame p = (triangleRep Φ₂ K f₂).frame p
      rw [frame_triangleRep, frame_triangleRep, hgp, hfib]
    · show ContinuousLinearMap.inverse (GLUB.fibreDeriv (glueBottom T Φ₁ Φ₂) (p, g p)) =
        ContinuousLinearMap.inverse (GLUB.fibreDeriv Φ₂ (p, f₂ p))
      rw [hgp, hfib]
    · show (triangleRep (glueBottom T Φ₁ Φ₂) K g).potential p = (triangleRep Φ₂ K f₂).potential p
      rw [show (triangleRep (glueBottom T Φ₁ Φ₂) K g).potential p = _ from
          Continuation.potential_memberRep p,
        show (triangleRep Φ₂ K f₂).potential p = _ from Continuation.potential_memberRep p, hgp,
        hgev.fderivWithin_eq hgp]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₂ p hp))
          fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₂ p hp))
          fun w hw => (hco w hw).2)]

end FarFloer.Signs

end
