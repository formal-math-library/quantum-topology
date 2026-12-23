/-
The representative of two sections glued in charts joined at the top vertex.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart

/-!
# Sections glued at the top vertex

In chart families joined at the top vertex the representative of a section of a triangle and one
of a disc that both vanish at the common end, the second moved on and added, is on the triangle
the representative of the first followed by that of the second.

## Main results

* `FarFloer.Signs.agreeAt_glueTop_triangleRep`: the agreement.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence.TriangleOrientation (glueOutgoing)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ T₀ T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f₁ f₂ g : ℝ × ℝ → Fin d → ℂ} {r₂ : StripRep d X} {p : ℝ × ℝ}

/-- A path read at one abscissa decides the coefficients there. -/
theorem chartA_chartB_congr_path {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (h : J q.1.1 = J' q.1.1) :
    GLUB.chartA Φ J q = GLUB.chartA Φ J' q ∧ GLUB.chartB Φ J q = GLUB.chartB Φ J' q := by
  simp [GLUB.chartA, GLUB.chartB, GLUB.flatPath, h]

/-- **The glued representative.**  On the triangle the representative of the glued section is
that of the first followed by that of the second. -/
theorem agreeAt_glueTop_triangleRep (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hTR : R < T) (hTR₀ : R₀ < T) (hTT₀ : T₀ ≤ T)
    (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ HeegaardFloer.strip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, R₀ ≤ q.2 → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R₀ → f₂ q = 0)
    (hg : ∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ q + f₂ (q + (0, -(2 * T))))
    (hr₂ : ∀ q ∈ HeegaardFloer.strip,
      AgreeAt r₂ (Continuation.memberRep Φ₂ (fun _ => Jac) f₂) q q)
    (hp : p ∈ FloerAnalysis.triangleStrip) :
    AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) K g) (glueOutgoing (triangleRep Φ₁ K f₁) r₂ T) p p := by
  have hR := hJ.fst.time_nonneg
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, -(2 * T)) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hball : ∀ {w : Fin d → ℂ}, ‖w‖ < ρ → ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := fun hw =>
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  by_cases hle : T ≤ p.2
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := hr₂ _ (hsh p hp)
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, max R R₀ < q.2 →
        g q = f₂ (q + (0, -(2 * T))) := fun q hq h => by
      rw [hg q hq, hf₁ q hq ((le_max_right _ _).trans h.le), zero_add]
    have hgp : g p = f₂ (p + (0, -(2 * T))) := hnear p hp (max_lt (by linarith) (by linarith))
    have hw : ‖f₂ (p + (0, -(2 * T)))‖ < ρ := hs₂ _ (hsh p hp)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p + (0, -(2 * T)), w) ∈ V₂ := fun w hw =>
      hJ.snd.subset_source ⟨hsh p hp, hw⟩
    have hev := glueTop_eventuallyEq_right (T := T) hJ.agree hJ.snd.isOpen_source
      (q := (p, f₂ (p + (0, -(2 * T))))) (show R < p.2 by linarith)
      (hmem _ (mem_ball_zero_iff.2 hw))
    have hfib : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, f₂ (p + (0, -(2 * T)))) =
        GLUB.fibreDeriv Φ₂ (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) :=
      ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
        ((hJ.snd.contMDiffOn.contMDiffAt (hJ.snd.isOpen_source.mem_nhds
          (hmem _ (mem_ball_zero_iff.2 hw)))).mdifferentiableAt (by simp)) hev _
    have hco : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA (glueTop T Φ₁ Φ₂) (fun s => K (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartA Φ₂ Jac (p + (0, -(2 * T)), w) ∧
          GLUB.chartB (glueTop T Φ₁ Φ₂) (fun s => K (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartB Φ₂ Jac (p + (0, -(2 * T)), w) := fun w hw => by
      have hJac : (fun s => K (trianglePoint (s, p.2))) (p + (0, -(2 * T)) : ℝ × ℝ).1 =
          Jac (p + (0, -(2 * T)) : ℝ × ℝ).1 := by
        simp only [Prod.fst_add, add_zero, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
        exact hKac p hp.1 (by linarith)
      obtain ⟨a₁, a₂⟩ := chartA_chartB_congr_path (Φ := Φ₂)
        (J := fun s => K (trianglePoint (s, p.2))) (J' := Jac) (q := (p + (0, -(2 * T)), w)) hJac
      obtain ⟨b₁, b₂⟩ := hJ.coefficients_right (T := T) (fun s => K (trianglePoint (s, p.2)))
        (q := (p, w)) (show R < p.2 by linarith) (hmem w hw)
      exact ⟨b₁.trans a₁, b₂.trans a₂⟩
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] fun a => f₂ (a + (0, -(2 * T))) := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        continuous_snd).mem_nhds (show max R R₀ < p.2 from max_lt (by linarith) (by linarith)))]
        with a ha hlt using hnear a ha hlt
    have hd : fderivWithin ℝ g HeegaardFloer.strip p =
        fderivWithin ℝ f₂ HeegaardFloer.strip (p + (0, -(2 * T))) := by
      rw [hgev.fderivWithin_eq hgp, fderivWithin_comp_shift]
    have e : ((p.1, p.2 - 2 * T) : ℝ × ℝ) = p + (0, -(2 * T)) := by
      ext <;> simp [sub_eq_add_neg]
    have hframe : (triangleRep (glueTop T Φ₁ Φ₂) K g).frame p =
        (Continuation.memberRep Φ₂ (fun _ => Jac) f₂).frame (p + (0, -(2 * T))) := by
      rw [frame_triangleRep, Continuation.frame_memberRep, hgp, hfib]
    have keyX : ∀ φ ψ : ℝ × ℝ → X,
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = φ (p + (0, -(2 * T))) := fun φ ψ => by
      rw [if_pos hle, e]
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = φ (p + (0, -(2 * T))) := fun φ ψ => by
      rw [if_pos hle, e]
    refine ⟨?_, (hframe.trans k₂.symm).trans (key r₂.frame (triangleRep Φ₁ K f₁).frame).symm,
      ((congrArg ContinuousLinearMap.inverse hframe).trans k₃.symm).trans
        (key r₂.coframe (triangleRep Φ₁ K f₁).coframe).symm, ?_⟩
    · refine Eq.trans ?_ (keyX r₂.map (triangleRep Φ₁ K f₁).map).symm
      rw [k₁, Continuation.map_memberRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · refine Eq.trans ?_ (key r₂.potential (triangleRep Φ₁ K f₁).potential).symm
      rw [k₄, show (triangleRep (glueTop T Φ₁ Φ₂) K g).potential p = _ from
          Continuation.potential_memberRep p, Continuation.potential_memberRep, hgp, hd]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).2)]
  · rw [not_le] at hle
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 < 2 * T - R₀ → g q = f₁ q :=
      fun q hq h => by
        rw [hg q hq, hf₂ _ (hsh q hq) (by simp only [Prod.snd_add]; linarith), add_zero]
    have hgp : g p = f₁ p := hnear p hp (by linarith)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V₁ := fun w hw =>
      hJ.fst.subset_source ⟨hp, hw⟩
    have hev := glueTop_eventuallyEq_left (T := T) hJ.agree hJ.fst.isOpen_source (q := (p, f₁ p))
      (show p.2 < 2 * T - R by linarith) (hmem _ (mem_ball_zero_iff.2 (hs₁ p hp)))
    have hfib : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, f₁ p) = GLUB.fibreDeriv Φ₁ (p, f₁ p) := by
      simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
      rw [hev.mfderiv_eq]
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] f₁ := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd
        continuous_const).mem_nhds (show p.2 < 2 * T - R₀ by linarith))]
        with a ha hlt using hnear a ha hlt
    have hco := fun (w : Fin d → ℂ) (hw : w ∈ ball (0 : Fin d → ℂ) ρ) =>
      hJ.coefficients_left (T := T) (fun s => K (trianglePoint (s, p.2))) (q := (p, w))
        (show p.2 < 2 * T - R by linarith) (hmem w hw)
    have keyX : ∀ φ ψ : ℝ × ℝ → X, (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = ψ p :=
      fun φ ψ => if_neg (not_le.2 hle)
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = ψ p := fun φ ψ => if_neg (not_le.2 hle)
    refine ⟨Eq.trans ?_ (keyX r₂.map (triangleRep Φ₁ K f₁).map).symm,
      Eq.trans ?_ (key r₂.frame (triangleRep Φ₁ K f₁).frame).symm,
      Eq.trans ?_ (key r₂.coframe (triangleRep Φ₁ K f₁).coframe).symm,
      Eq.trans ?_ (key r₂.potential (triangleRep Φ₁ K f₁).potential).symm⟩
    · rw [map_triangleRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · show (triangleRep (glueTop T Φ₁ Φ₂) K g).frame p = (triangleRep Φ₁ K f₁).frame p
      rw [frame_triangleRep, frame_triangleRep, hgp, hfib]
    · show ContinuousLinearMap.inverse (GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, g p)) =
        ContinuousLinearMap.inverse (GLUB.fibreDeriv Φ₁ (p, f₁ p))
      rw [hgp, hfib]
    · show (triangleRep (glueTop T Φ₁ Φ₂) K g).potential p = (triangleRep Φ₁ K f₁).potential p
      rw [show (triangleRep (glueTop T Φ₁ Φ₂) K g).potential p = _ from
          Continuation.potential_memberRep p,
        show (triangleRep Φ₁ K f₁).potential p = _ from Continuation.potential_memberRep p, hgp,
        hgev.fderivWithin_eq hgp]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₁ p hp))
          fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₁ p hp))
          fun w hw => (hco w hw).2)]

end FarFloer.Signs

end
