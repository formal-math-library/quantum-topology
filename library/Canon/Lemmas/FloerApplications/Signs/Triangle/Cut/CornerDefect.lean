/-
The change of potential on the window of a disc glued at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerWindow
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceEquation

/-!
# The defect at the middle vertex

On the window the potential of a glued section differs from that of the disc, rewritten in the
coordinates of the triangle, by the derivative of the leading coefficient in the direction of the
equation of the disc section, times the imaginary part of the derivative of the coordinates.  That
difference, continued by zero, is smooth on the triangle and vanishes where the disc section does
for static reasons.

## Main definitions

* `FarFloer.Signs.discEquation`: the equation of a section of a disc family at a point.
* `FarFloer.Signs.cornerDefect`: the difference of the potentials.

## Main results

* `FarFloer.Signs.cornerDefect_eq_zero_of_deep`: it vanishes deep at the three ends.
* `FarFloer.Signs.contDiffOn_cornerDefect`: it is smooth.
* `FarFloer.Signs.potential_glue_window_add`: with it the potential on the window is that of the
  disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The value at `q` of the equation of the path `J` at the section `f` in the family `Φ`. -/
def discEquation (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ) : Fin d → ℂ :=
  fderivWithin ℝ f strip q (1, 0) +
    GLUB.chartA Φ J (q, f q) (fderivWithin ℝ f strip q (0, 1)) + GLUB.chartB Φ J (q, f q)

/-- On the levels within `N` of the disc moved down by `2 T`, the derivative of the leading
coefficient in the direction of the equation of the section `f` at the moved point, times the
imaginary part of the derivative of the coordinates there; zero elsewhere. -/
def cornerDefect (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) (N T : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if |(stripPointAtCorner T p).2| < N then
    (cornerDerivative (cornerCoordinate p))⁻¹.im •
      (fderiv ℝ (fun a => GLUB.chartA Φ J (stripPointAtCorner T p, a))
        (f (stripPointAtCorner T p))).flip (discEquation Φ J f (stripPointAtCorner T p))
  else 0

/-- The defect off the window. -/
theorem cornerDefect_of_le {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ} {N T : ℝ} {p : ℝ × ℝ}
    (h : N ≤ |(stripPointAtCorner T p).2|) : cornerDefect Φ J f N T p = 0 :=
  if_neg h.not_gt

/-- Where the moved time is within `N` of zero the point is deep at the middle vertex. -/
theorem deep_of_abs_stripPointAtCorner_lt {N T : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ FloerAnalysis.triangleStrip) (hT : N + 4 ≤ 2 * T)
    (h : |(stripPointAtCorner T p).2| < N) :
    stripPointAtCorner T p ∈ strip ∧ (cornerCoord p).2 < -3 ∧
      -(2 * T + N) < (cornerCoord p).2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  simp only [stripPointAtCorner] at h₁ h₂
  obtain ⟨-, hq, -, -, -, hle, hge, -⟩ := deep_facts hp (.inr (by linarith))
  exact ⟨⟨hq.1, mem_univ _⟩, by linarith, by linarith⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tβ Tγ : Set X} {y' y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R N T : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Beyond the time of the family the equation vanishes at a section that vanishes nearby. -/
theorem discEquation_eq_zero (h : TR.IsDiscChart Tβ Tγ y' y Φ Ψ V W ρ R) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hR : R < |q.2|) (hf : f =ᶠ[𝓝[strip] q] fun _ => 0) :
    discEquation Φ J f q = 0 := by
  have h0 : f q = 0 := hf.self_of_nhdsWithin hq
  simp [discEquation, hf.fderivWithin_eq h0, h0, Persistence.chartB_zero_of_large h J hq hR]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The defect vanishes beyond the level `N - 1` of the disc. -/
theorem cornerDefect_eq_zero (h : TR.IsDiscChart Tβ Tγ y' y Φ Ψ V W ρ R)
    (hRN : R ≤ N - 1) (hT : N + 4 ≤ 2 * T)
    (hf : ∀ q ∈ strip, N - 1 ≤ |q.2| → f q = 0) (hp : p ∈ FloerAnalysis.triangleStrip)
    (hlt : N - 1 < |(stripPointAtCorner T p).2|) : cornerDefect Φ J f N T p = 0 := by
  by_cases hN : |(stripPointAtCorner T p).2| < N
  swap; · exact if_neg hN
  obtain ⟨hq, -⟩ := deep_of_abs_stripPointAtCorner_lt hp hT hN
  have hev : f =ᶠ[𝓝[strip] (stripPointAtCorner T p)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds hlt)] with a ha ha'
    exact hf a ha (le_of_lt ha')
  rw [cornerDefect, if_pos hN, discEquation_eq_zero h hq (hRN.trans_lt hlt) hev]
  exact ContinuousLinearMap.ext fun w => by simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The defect vanishes deep at the three ends. -/
theorem cornerDefect_eq_zero_of_deep (hT : N + 4 ≤ 2 * T)
    (hp : p ∈ FloerAnalysis.triangleStrip)
    (h : 1 ≤ |p.2| ∨ (cornerCoord p).2 ≤ -(2 * T + N)) :
    cornerDefect Φ J f N T p = 0 := by
  refine if_neg fun hlt => ?_
  obtain ⟨-, h₁, h₂⟩ := deep_of_abs_stripPointAtCorner_lt hp hT hlt
  rcases h with h | h
  · linarith [(cornerZone_subset (N := 1) le_rfl ⟨hp, by linarith⟩).2]
  · linarith

/-- **The defect is smooth** on the triangle. -/
theorem contDiffOn_cornerDefect (h : TR.IsDiscChart Tβ Tγ y' y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hRN : R ≤ N - 1) (hT : N + 4 ≤ 2 * T)
    (hf : ∀ q ∈ strip, N - 1 ≤ |q.2| → f q = 0) (hfs : ContDiffOn ℝ ∞ f strip)
    (hsmall : ∀ q ∈ strip, ‖f q‖ < ρ) :
    ContDiffOn ℝ ∞ (cornerDefect Φ J f N T) FloerAnalysis.triangleStrip := by
  intro p hp
  have hmove : ∀ a : ℝ × ℝ, stripPointAtCorner T a = cornerCoordinate a + (0, 2 * T) := fun a => by
    ext <;> simp [stripPointAtCorner]
  by_cases hc : (cornerCoord p).2 < -1
  · -- deep the coordinates are smooth
    obtain ⟨-, hq, hq0, -, hs, -⟩ := deep_facts hp (.inl hc)
    have hZ : FloerAnalysis.triangleStrip ∩ {a | a.1 < 1 / 2} ∈
        𝓝[FloerAnalysis.triangleStrip] p :=
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hs))
    have hcc : ContDiffWithinAt ℝ ∞ cornerCoordinate FloerAnalysis.triangleStrip p :=
      (contDiffOn_cornerCoordinate p ⟨hp, hs⟩).mono_of_mem_nhdsWithin hZ
    have hS : ContDiffWithinAt ℝ ∞ (stripPointAtCorner T) FloerAnalysis.triangleStrip p := by
      rw [funext hmove]
      exact hcc.add contDiffWithinAt_const
    have hcont : ContinuousWithinAt (fun a => |(stripPointAtCorner T a).2|)
        FloerAnalysis.triangleStrip p := hS.continuousWithinAt.snd.abs
    rcases lt_or_ge |(stripPointAtCorner T p).2| N with hN | hN
    · have hq' : stripPointAtCorner T p ∈ strip := ⟨hq.1, mem_univ _⟩
      have hud : UniqueDiffOn ℝ strip := Orientation.uniqueDiffOn_strip
      obtain ⟨hA, hB⟩ := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn
        h.isInvertible hJ
      have hsub : strip ×ˢ ball (0 : Fin d → ℂ) ρ ⊆ V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} :=
        fun a ha => ⟨h.subset_source ha, ha.1.1⟩
      have hpair : ContDiffOn ℝ ∞ (fun q => (q, f q)) strip := contDiffOn_id.prodMk hfs
      have hmem : MapsTo (fun q => (q, f q)) strip (strip ×ˢ ball (0 : Fin d → ℂ) ρ) :=
        fun q hq => ⟨hq, mem_ball_zero_iff.2 (hsmall q hq)⟩
      have hD : ∀ e : ℝ × ℝ, ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ f strip q e) strip :=
        fun e => (hfs.fderivWithin hud le_rfl).clm_apply contDiffOn_const
      have hF : ContDiffOn ℝ ∞ (discEquation Φ J f) strip :=
        ((hD (1, 0)).add (((hA.mono hsub).comp hpair hmem).clm_apply (hD (0, 1)))).add
          ((hB.mono hsub).comp hpair hmem)
      have hG : ContDiffOn ℝ ∞
          (fun q => (fderiv ℝ (fun a => GLUB.chartA Φ J (q, a)) (f q)).flip
            (discEquation Φ J f q)) strip := by
        refine contDiffOn_clm_apply.2 fun w => ?_
        exact ((contDiffOn_fderiv_along hud hfs hsmall (hA.mono hsub)).clm_apply
          contDiffOn_const).clm_apply hF
      have hk : ContDiffWithinAt ℝ ∞ (fun a => (cornerDerivative (cornerCoordinate a))⁻¹.im)
          FloerAnalysis.triangleStrip p :=
        Complex.imCLM.contDiff.comp_contDiffWithinAt (((contDiffOn_cornerDerivative.contDiffAt
          ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)).comp_contDiffWithinAt p
            hcc).inv (cornerDerivative_ne_zero hq0))
      have hmaps : MapsTo (stripPointAtCorner T)
          (FloerAnalysis.triangleStrip ∩ {a | a.1 < 1 / 2}) strip := fun a ha =>
        ⟨(cornerCoordinate_mem ha.1 ha.2).1.1, mem_univ _⟩
      refine (hk.smul (((hG _ hq').comp p (hS.mono inter_subset_left) hmaps
        ).mono_of_mem_nhdsWithin hZ)).congr_of_eventuallyEq ?_ (if_pos hN)
      filter_upwards [hcont.eventually_lt continuousWithinAt_const hN] with a ha using if_pos ha
    · refine (contDiffWithinAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
        ).congr_of_eventuallyEq ?_
          (cornerDefect_eq_zero h hRN hT hf hp (by linarith))
      filter_upwards [self_mem_nhdsWithin, continuousWithinAt_const.eventually_lt hcont
        (show N - 1 < _ by linarith)] with a ha ha'
      exact cornerDefect_eq_zero h hRN hT hf ha ha'
  · have hz : ∀ a ∈ FloerAnalysis.triangleStrip, -2 < (cornerCoord a).2 →
        cornerDefect Φ J f N T a = 0 := fun a ha hlev => if_neg fun hlt => by
      linarith [(deep_of_abs_stripPointAtCorner_lt ha hT hlt).2.1]
    rw [not_lt] at hc
    refine (contDiffWithinAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
      ).congr_of_eventuallyEq ?_ (hz p hp (by linarith))
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_const.eventually_lt
      (contDiffOn_cornerCoord.continuousOn.snd p hp) (show (-2 : ℝ) < _ by linarith)] with a ha ha'
    exact hz a ha ha'

variable {Tα : Set X} {x v : X} {Φ₁ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ξ : ℝ × ℝ → Fin d → ℂ}

/-- **With the defect the potential on the window is that of the disc**, rewritten in the
coordinates of the triangle. -/
theorem potential_glue_window_add
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ Ψ₁ Ψ V₁ V W₁ W O g ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hRN : R < N) (hT : N + 2 + R ≤ 2 * T)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hlo : -(2 * T + N + 3) < (cornerCoord p).2)
    (hhi : (cornerCoord p).2 < -(N + 2)) (hwin : |(stripPointAtCorner T p).2| < N)
    (hK : K (stripPoint p) = J (cornerCoordinate p).1)
    (hξ : ξ =ᶠ[𝓝[strip] p] f ∘ stripPointAtCorner T)
    (hf : DifferentiableWithinAt ℝ f strip (stripPointAtCorner T p))
    (hsmall : ‖f (stripPointAtCorner T p)‖ < ρ) :
    (triangleRep (glueCornerChart N T g Φ₁ Φ) K ξ).potential p + cornerDefect Φ J f N T p =
      (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          (GLUB.chartA Φ J (stripPointAtCorner T p, f (stripPointAtCorner T p)))).comp
        ((Continuation.memberRep Φ (fun _ => J) f).potential (stripPointAtCorner T p)) := by
  obtain ⟨-, -, hpot⟩ := triangleRep_glue_window h hJ hRN hT hp hlo hhi hK hξ hf hsmall
  refine ContinuousLinearMap.ext fun w => ?_
  rw [add_apply, hpot w, cornerDefect, if_pos hwin, smul_apply, ContinuousLinearMap.flip_apply,
    discEquation, sub_add_cancel]
  rfl

end FarFloer.Signs

end
