/-
The glued section at the middle vertex and the two representatives spliced there.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerDefect
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerFlat
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GlueAgree

/-!
# Agreement or flatness at the middle vertex

Let a section of a triangle vanish deep at the ends and one of a disc vanish late.  Above the disc
the representative of their sum in the glued chart family is that of the first; on the levels of
the disc, with the defect added to its potential, that of the second rewritten in the coordinates
of the triangle; between and below it is flat at a vertex, as is the representative spliced from
the two standing still.

## Main results

* `FarFloer.Signs.IsJoinedCorner.glueCornerChart_vertex`: the zero section between and below.
* `FarFloer.Signs.cornerStill_eq_late`: the fields at the splicing time.
* `FarFloer.Signs.agree_or_flat_glueCorner`: agreement or flatness on the triangle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative cornerRep scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)
open FloerAnalysis.Continuation (memberRep)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R N T : ℝ} {p : ℝ × ℝ}

/-- The deep point of a deep point of the triangle has the moved time and lies in the strip. -/
theorem IsJoinedCorner.deepPoint_spec
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hdeep : (cornerCoord p).2 < -1) :
    deepPoint N T g p ∈ strip ∧
      (deepPoint N T g p).2 = (stripPointAtCorner T p).2 := by
  obtain ⟨-, hq, -, -, -, -, -, e⟩ := deep_facts hp (.inl hdeep)
  have e1 : (cornerCoordinate p).1 = (cornerCoord p).1 + (cornerShift p).1 := by rw [e]; rfl
  have e2 : (cornerCoordinate p).2 = (cornerCoord p).2 + (cornerShift p).2 := by rw [e]; rfl
  have h1 := cornerCoord_fst_mem hp
  have h2 := hq.1
  simp only [deepPoint, stripPointAtCorner, h.eq_coordinate hp]
  refine ⟨⟨?_, mem_univ _⟩, by rw [e2]⟩
  have a0 := Real.smoothTransition.nonneg (-(cornerCoord p).2 - N - 1)
  have a1 := Real.smoothTransition.le_one (-(cornerCoord p).2 - N - 1)
  have b0 := Real.smoothTransition.nonneg ((cornerCoord p).2 + 2 * T + N + 4)
  have b1 := Real.smoothTransition.le_one ((cornerCoord p).2 + 2 * T + N + 4)
  have c0 := mul_nonneg a0 b0
  have c1 := mul_le_one₀ a1 b0 b1
  simp only [deepWeight]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **The zero section between and below the disc** is a vertex of the disc. -/
theorem IsJoinedCorner.glueCornerChart_vertex
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) (hp : p ∈ FloerAnalysis.triangleStrip)
    (hdeep : (cornerCoord p).2 < -1) (hR : (cornerCoord p).2 < -R) :
    (R < (stripPointAtCorner T p).2 → glueCornerChart N T g Φ₁ Φ₂ (p, 0) = y) ∧
      ((stripPointAtCorner T p).2 < -R → glueCornerChart N T g Φ₁ Φ₂ (p, 0) = y') := by
  obtain ⟨hd, ht⟩ := h.deepPoint_spec (N := N) (T := T) hp hdeep
  obtain ⟨vd, -⟩ := h.glue_spec (N := N) (T := T) hRN hT h.agree
  have hm : (deepPoint N T g p, (0 : Fin d → ℂ)) ∈ V₂ :=
    h.snd.subset_source ⟨hd, mem_ball_self h.fst.radius_pos⟩
  rw [vd (p, 0) (h.subset_extension hp) (show (g p).2 < -R by rwa [h.eq_coordinate hp]) hm]
  exact ⟨fun hlt => h.snd.zero_pos _ hm (by rw [ht]; exact hlt),
    fun hlt => h.snd.zero_neg _ hm (by rw [ht]; exact hlt)⟩

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Near a point deep at the middle vertex the moved time is continuous. -/
theorem continuousWithinAt_stripPointAtCorner_snd (hp : p ∈ FloerAnalysis.triangleStrip)
    (hdeep : (cornerCoord p).2 < -1) (T : ℝ) :
    ContinuousWithinAt (fun a => (cornerCoordinate a).2) strip p ∧
      ContinuousWithinAt (fun a => (stripPointAtCorner T a).2) strip p ∧
      ContinuousWithinAt (fun a => (cornerCoord a).2) strip p := by
  obtain ⟨-, -, -, -, hs, -⟩ := deep_facts hp (.inl hdeep)
  have hZ : FloerAnalysis.triangleStrip ∩ {a | a.1 < 1 / 2} ∈ 𝓝[strip] p :=
    inter_mem (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hs))
  have h1 : ContinuousWithinAt (fun a => (cornerCoordinate a).2) strip p :=
    ((contDiffOn_cornerCoordinate.continuousOn p ⟨hp, hs⟩).mono_of_mem_nhdsWithin hZ).snd
  exact ⟨h1, h1.add continuousWithinAt_const,
    (contDiffOn_cornerCoord.continuousOn.snd p hp).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))⟩

/-- The spliced representative below the seam. -/
theorem glueCorner_apply_of_le {r r' : StripRep d X} (hle : (cornerCoordinate p).2 ≤ -T) :
    (glueCorner r r' Jbc T).map p = r'.map (stripPointAtCorner T p) ∧
      (glueCorner r r' Jbc T).frame p = r'.frame (stripPointAtCorner T p) ∧
      (glueCorner r r' Jbc T).coframe p = r'.coframe (stripPointAtCorner T p) ∧
      (glueCorner r r' Jbc T).potential p =
        (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          ((r'.coframe (stripPointAtCorner T p)).comp
            ((Jbc (stripPointAtCorner T p).1 (r'.map (stripPointAtCorner T p)) :
              (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r'.frame (stripPointAtCorner T p))))).comp
          (r'.potential (stripPointAtCorner T p)) :=
  ⟨if_pos hle, if_pos hle, if_pos hle, if_pos hle⟩

/-- The spliced representative above the seam. -/
theorem glueCorner_apply_of_not_le {r r' : StripRep d X}
    (hle : ¬ (cornerCoordinate p).2 ≤ -T) : AgreeAt (glueCorner r r' Jbc T) r p p :=
  ⟨if_neg hle, if_neg hle, if_neg hle, if_neg hle⟩

/-- Charts which agree near a point have the same coefficients there. -/
private theorem chart_congr {q : (ℝ × ℝ) × (Fin d → ℂ)} (h : Φ₁ =ᶠ[𝓝 q] Φ₂)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    GLUB.fibreDeriv Φ₁ q = GLUB.fibreDeriv Φ₂ q ∧ GLUB.chartA Φ₁ J q = GLUB.chartA Φ₂ J q ∧
      GLUB.chartB Φ₁ J q = GLUB.chartB Φ₂ J q := by
  have h₁ : GLUB.flatDeriv Φ₁ q = GLUB.flatDeriv Φ₂ q :=
    h.mfderiv_eq (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I' := 𝓘(ℝ, Fin d → ℂ))
  have h₂ : GLUB.fibreDeriv Φ₁ q = GLUB.fibreDeriv Φ₂ q := by
    simp only [GLUB.fibreDeriv, h₁]
  have h₃ : GLUB.baseDeriv Φ₁ q = GLUB.baseDeriv Φ₂ q := by
    simp only [GLUB.baseDeriv, h₁]
  exact ⟨h₂, by simp only [GLUB.chartA, h₂, h.eq_of_nhds],
    by simp only [GLUB.chartB, h₂, h₃, h.eq_of_nhds]⟩

section Potential

variable {r q P : StripRep d X} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Agreement with a representative whose potential is changed. -/
private theorem agreeAt_of_potential (hP : P = (q.map, q.frame, q.coframe, F))
    (h₁ : r.map p = q.map p) (h₂ : r.frame p = q.frame p) (h₃ : r.coframe p = q.coframe p)
    (h₄ : r.potential p = F p) : AgreeAt r P p p :=
  hP ▸ ⟨h₁, h₂, h₃, h₄⟩

/-- Flatness of a representative whose potential is changed elsewhere. -/
private theorem isFlatAt_of_potential {z : X} (hP : P = (q.map, q.frame, q.coframe, F))
    (h : IsFlatAt q K z p) (hF : F p = q.potential p) : IsFlatAt P K z p :=
  hP ▸ ⟨h.1, h.2.1, fun w => (congrArg (fun A => q.frame p (A w)) hF).trans (h.2.2 w)⟩

end Potential

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {R' R'' S T₀ : ℝ} {f₁ f₂ ξ : ℝ × ℝ → Fin d → ℂ}
  {r₂ P : StripRep d X}
  (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
    (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K))
  (habG : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R''
    (triangleLead (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K))
  (hKbc : ∀ q ∈ strip, q.2 ≤ -T₀ →
    K (stripPoint (FarFloer.ContactIndependence.cornerPoint q)) = Jbc q.1)
  (hN : 1 ≤ N) (hRN : R + 1 ≤ N) (hTN : 2 * N + R + 6 ≤ T) (hTT : T₀ + N ≤ T)
  (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ) (hs₂ : ∀ q ∈ strip, ‖f₂ q‖ < ρ)
  (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₁ q = 0)
  (hf₂ : ∀ q ∈ strip, N - 1 ≤ |q.2| → f₂ q = 0) (hfs : ContDiffOn ℝ ∞ f₂ strip)
  (hξd : ∀ a ∈ FloerAnalysis.triangleStrip, (cornerCoord a).2 < -1 →
    ξ a = f₁ a + f₂ (stripPointAtCorner T a))
  (hξ0 : ∀ a ∈ FloerAnalysis.triangleStrip, -1 ≤ (cornerCoord a).2 → ξ a = f₁ a)
  (hr₂ : ∀ q ∈ strip, AgreeAt r₂ (memberRep Φ₂ (fun _ => Jbc) f₂) q q)
  (hS : r₂.IsStaticBeyond S) (hNS : N + 4 ≤ S) (hST : S + 1 ≤ T)
  (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r₂.frame (s, S) =
    (cornerRep (cornerStill (triangleRep Φ₁ K f₁) K N) K).frame (s, -S))
  (hr₁ : IsFramedOn (triangleRep Φ₁ K f₁) FarFloer.ContactIndependence.triangleStrip)
  (hP : P = ((triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).map,
    (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).frame,
    (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).coframe,
    fun q => (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).potential q +
      cornerDefect Φ₂ Jbc f₂ N T q))

include h hab hN hRN hTN hs₁ hf₁ hf₂ hξd hξ0 hr₁ hP in
/-- Above the level `-N - 1` the two are the representative of the first section. -/
theorem agreeAt_glueCorner_outer
    (hp : p ∈ FloerAnalysis.triangleStrip) (hlev : -(N + 1) < (cornerCoord p).2) :
    AgreeAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) P p p := by
  have hR := h.fst.time_nonneg
  have hflat := isCornerFlat_triangleRep h.fst hab hN (show R < N by linarith)
    fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  have hle : ¬ (cornerCoordinate p).2 ≤ -T := fun hle => by
    obtain ⟨-, -, -, -, -, -, hge, -⟩ := deep_facts hp (.inr (by linarith))
    linarith
  obtain ⟨a₁, a₂, a₃, a₄⟩ := glueCorner_apply_of_not_le
    (r := cornerStill (triangleRep Φ₁ K f₁) K N) (r' := r₂) (Jbc := Jbc) hle
  obtain ⟨b₁, b₂, b₃, b₄⟩ := cornerStill_of_gt hflat hr₁ hp hlev
  have hξeq : ∀ a ∈ FloerAnalysis.triangleStrip, -(N + 1) < (cornerCoord a).2 → ξ a = f₁ a := by
    intro a ha hla
    by_cases hd : (cornerCoord a).2 < -1
    · obtain ⟨-, hq, -, -, -, -, hge, -⟩ := deep_facts ha (.inl hd)
      have hτ : N - 1 ≤ |(stripPointAtCorner T a).2| := by
        refine le_trans ?_ (le_abs_self _)
        simp only [stripPointAtCorner]
        linarith
      rw [hξd a ha hd, hf₂ (stripPointAtCorner T a) ⟨hq.1, mem_univ _⟩ hτ, add_zero]
    · exact hξ0 a ha (not_lt.1 hd)
  have hT' : FloerAnalysis.triangleStrip ∈ 𝓝[strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  have hξev : ξ =ᶠ[𝓝[strip] p] f₁ := by
    filter_upwards [hT', ((contDiffOn_cornerCoord.continuousOn.snd p hp).mono_of_mem_nhdsWithin
      hT').preimage_mem_nhdsWithin (Ioi_mem_nhds hlev)] with a ha hla using hξeq a ha hla
  have hξp := hξeq p hp hlev
  obtain ⟨-, -, vu⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
    h.snd.isOpen_source (show R < N by linarith) (by linarith) h.agree
  have hev : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      glueCornerChart N T g Φ₁ Φ₂ =ᶠ[𝓝 (p, w)] Φ₁ := fun w hw =>
    vu (p, w) (h.fst.subset_source ⟨hp, hw⟩)
      (Or.inr ⟨h.subset_extension hp, by rw [h.eq_coordinate hp]; exact hlev⟩)
  have hw₁ : f₁ p ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hs₁ p hp)
  have hfib := (chart_congr (hev _ hw₁) fun _ => K (stripPoint p)).1
  have hpot : (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).potential p =
      (triangleRep Φ₁ K f₁).potential p := by
    have eA : (fun w => GLUB.chartA (glueCornerChart N T g Φ₁ Φ₂)
        (fun _ => K (stripPoint p)) (p, w)) =ᶠ[𝓝 (f₁ p)]
          fun w => GLUB.chartA Φ₁ (fun _ => K (stripPoint p)) (p, w) :=
      mem_of_superset (isOpen_ball.mem_nhds hw₁) fun w hw => (chart_congr (hev w hw) _).2.1
    have eB : (fun w => GLUB.chartB (glueCornerChart N T g Φ₁ Φ₂)
        (fun _ => K (stripPoint p)) (p, w)) =ᶠ[𝓝 (f₁ p)]
          fun w => GLUB.chartB Φ₁ (fun _ => K (stripPoint p)) (p, w) :=
      mem_of_superset (isOpen_ball.mem_nhds hw₁) fun w hw => (chart_congr (hev w hw) _).2.2
    rw [potential_triangleRep, potential_triangleRep]
    simp only [Transverse.chartPotential, hξp, hξev.fderivWithin_eq hξp, eA.fderiv_eq,
      eB.fderiv_eq]
  have hΔ : cornerDefect Φ₂ Jbc f₂ N T p = 0 := by
    refine cornerDefect_of_le (le_of_not_gt fun hlt => ?_)
    obtain ⟨-, hdeep, -⟩ := deep_of_abs_stripPointAtCorner_lt hp (by linarith) hlt
    obtain ⟨-, -, -, -, -, -, hge, -⟩ := deep_facts hp (.inl (by linarith))
    have := (abs_lt.1 hlt).2
    simp only [stripPointAtCorner] at this
    linarith
  refine agreeAt_of_potential hP ((a₁.trans b₁).trans ?_) ((a₂.trans b₂).trans ?_)
    ((a₃.trans b₃).trans ?_) ((a₄.trans b₄).trans ?_)
  · show (triangleRep Φ₁ K f₁).map p = glueCornerChart N T g Φ₁ Φ₂ (p, ξ p)
    rw [hξp, (hev _ hw₁).eq_of_nhds]
    rfl
  · show (triangleRep Φ₁ K f₁).frame p = GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) (p, ξ p)
    rw [hξp, hfib]
    rfl
  · show (triangleRep Φ₁ K f₁).coframe p =
      (GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) (p, ξ p)).inverse
    rw [hξp, hfib]
    rfl
  · rw [hΔ, add_zero, hpot]

include h hJ hKbc hN hRN hTN hTT hs₂ hf₁ hfs hξd hr₂ hP in
/-- On the levels of the disc the two are the representative of the second section, read in the
coordinates of the triangle. -/
theorem agreeAt_glueCorner_window (hp : p ∈ FloerAnalysis.triangleStrip)
    (hwin : |(stripPointAtCorner T p).2| < N) :
    AgreeAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) P p p := by
  have hR := h.fst.time_nonneg
  obtain ⟨hq', hc3, hclo⟩ := deep_of_abs_stripPointAtCorner_lt hp (by linarith) hwin
  obtain ⟨-, hq, -, hpq, -, hle₁, hge₁, -⟩ := deep_facts hp (.inl (by linarith))
  have hτ := (abs_lt.1 hwin).2
  simp only [stripPointAtCorner] at hτ
  have hle : (cornerCoordinate p).2 ≤ -T := by linarith
  obtain ⟨a₁, a₂, a₃, a₄⟩ := glueCorner_apply_of_le
    (r := cornerStill (triangleRep Φ₁ K f₁) K N) (r' := r₂) (Jbc := Jbc) hle
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hr₂ _ hq'
  have hK : K (stripPoint p) = Jbc (cornerCoordinate p).1 := by
    conv_lhs => rw [← hpq]
    exact hKbc _ hq (by linarith)
  have hξev : ξ =ᶠ[𝓝[strip] p] f₂ ∘ stripPointAtCorner T := by
    filter_upwards [inter_mem_nhdsWithin strip (isOpen_compl_singleton.mem_nhds hp.2),
      (continuousWithinAt_stripPointAtCorner_snd hp (by linarith) T).2.2.preimage_mem_nhdsWithin
        (Iio_mem_nhds (show (cornerCoord p).2 < -(N + 2) by linarith))] with a ha hla
    have hla' : (cornerCoord a).2 < -(N + 2) := hla
    rw [hξd a ha (by linarith), hf₁ a ha (.inr (by linarith)), zero_add, Function.comp_apply]
  have hf : DifferentiableWithinAt ℝ f₂ strip (stripPointAtCorner T p) :=
    (hfs _ hq').differentiableWithinAt (by simp)
  obtain ⟨hm, hfr, -⟩ := triangleRep_glue_window h hJ (show R < N by linarith) (by linarith) hp
    (by linarith) (by linarith) hK hξev hf (hs₂ _ hq')
  have hpot := potential_glue_window_add h hJ (show R < N by linarith) (by linarith) hp
    (by linarith) (by linarith) hwin hK hξev hf (hs₂ _ hq')
  refine agreeAt_of_potential hP ((a₁.trans b₁).trans hm.symm) ((a₂.trans b₂).trans hfr.symm)
    ((a₃.trans b₃).trans (congrArg ContinuousLinearMap.inverse hfr).symm)
    (a₄.trans (Eq.trans ?_ hpot.symm))
  rw [b₁, b₂, b₃, b₄]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include hf₂ hr₂ in
/-- Late in the disc the second representative is that of the zero section. -/
theorem map_frame_late {b : ℝ × ℝ} (hb : b ∈ strip) (hbN : N - 1 ≤ |b.2|) :
    r₂.map b = Φ₂ (b, 0) ∧ r₂.frame b = GLUB.fibreDeriv Φ₂ (b, 0) := by
  obtain ⟨b₁, b₂, -⟩ := hr₂ b hb
  rw [Continuation.map_memberRep, hf₂ b hb hbN] at b₁
  rw [Continuation.frame_memberRep, hf₂ b hb hbN] at b₂
  exact ⟨b₁, b₂⟩

include h hJ hKbc hf₂ hr₂ in
/-- A representative that has the fields of the disc late, read in the coordinates of the
triangle, is flat there. -/
theorem isFlatAt_late {z : X} {r : StripRep d X} (hp : p ∈ FloerAnalysis.triangleStrip)
    (hdeep : (cornerCoord p).2 < -1) (hT₀ : (cornerCoordinate p).2 ≤ -T₀)
    (hτ : N - 1 < |(stripPointAtCorner T p).2|)
    (hzb : ∀ᶠ b in 𝓝[strip] (stripPointAtCorner T p), Φ₂ (b, 0) = z)
    (hmap : r.map p = Φ₂ (stripPointAtCorner T p, 0))
    (hfr : r.frame =ᶠ[𝓝[strip] p]
      (fun b => GLUB.fibreDeriv Φ₂ (b, (0 : Fin d → ℂ))) ∘ stripPointAtCorner T)
    (hpot : r.potential p =
      (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
        ((r₂.coframe (stripPointAtCorner T p)).comp
          ((Jbc (stripPointAtCorner T p).1 (r₂.map (stripPointAtCorner T p)) :
            (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r₂.frame (stripPointAtCorner T p))))).comp
        (r₂.potential (stripPointAtCorner T p))) : IsFlatAt r K z p := by
  obtain ⟨-, hq, -, hpq, -⟩ := deep_facts hp (.inl hdeep)
  set q' := stripPointAtCorner T p with hq'def
  have hq' : q' ∈ strip := ⟨hq.1, mem_univ _⟩
  have hf0 : f₂ =ᶠ[𝓝[strip] q'] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds hτ)] with b hb hb'
    exact hf₂ b hb (le_of_lt hb')
  have hV₂ : (q', (0 : Fin d → ℂ)) ∈ V₂ :=
    h.snd.subset_source ⟨hq', mem_ball_self h.fst.radius_pos⟩
  have hi := h.snd.isInvertible _ hV₂
  have hJs : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => Jbc q'.1 :=
    ⟨fun _ _ a w => hJ.1 q'.1 hq'.1 a w, hJ.2.comp ((contMDiff_const (c := q'.1)).prodMk
      contMDiff_snd).contMDiffOn fun a _ => ⟨hq'.1, mem_univ _⟩⟩
  have hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ₂ (fun _ => Jbc q'.1) (q', w))
      (0 : Fin d → ℂ) :=
    ((((GLUB.contDiffOn_chartA_and_chartB h.snd.isOpen_source h.snd.contMDiffOn
      h.snd.isInvertible hJs).1).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w (hw : w ∈ ball (0 : Fin d → ℂ) ρ) =>
        ⟨h.snd.subset_source ⟨hq', hw⟩, hq'.1⟩).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self h.fst.radius_pos))).differentiableAt (by simp)
  have hK : K (stripPoint p) = Jbc q'.1 := by
    conv_lhs => rw [← hpq]
    exact hKbc _ hq hT₀
  have hzq := hzb.self_of_nhdsWithin hq'
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hr₂ _ hq'
  have hf20 : f₂ q' = 0 := hf0.self_of_nhdsWithin hq'
  refine isFlatAt_of_stripPointAtCorner (F := fun b => GLUB.fibreDeriv Φ₂ (b, (0 : Fin d → ℂ)))
    (J := (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from Jbc q'.1 z))
    (A := GLUB.chartA Φ₂ Jbc (q', 0))
    (B := (memberRep Φ₂ (fun _ => Jbc) f₂).potential q') hp hdeep (hmap.trans hzq) hfr
    (differentiableWithinAt_fibreDeriv_of_const h.snd.isOpen_source h.snd.contMDiffOn hq' hV₂
      hzb) (hpot.trans ?_) (fun v => ?_) (fun w => ?_) (fun v => hJ.1 q'.1 hq'.1 z v) (by rw [hK])
  · rw [b₁, b₂, b₃, b₄, show GLUB.chartA Φ₂ Jbc (q', 0) =
      GLUB.chartA Φ₂ Jbc (q', f₂ q') by rw [hf20]]
    rfl
  · refine (hi.self_apply_inverse _).trans ?_
    rw [← hzq]
    rfl
  · exact chartPotential_of_const (P := Jbc q'.1) h.snd.isOpen_source h.snd.contMDiffOn
      h.snd.isInvertible hq' hV₂ hzb hA hf0 w

include h hab hN hRN hf₁ hf₂ hr₂ hS hNS hseam hr₁ in
/-- Deep enough, where the moved time is late, the frame standing still is that of the disc. -/
theorem frame_cornerStill_eq_late (hp : p ∈ FloerAnalysis.triangleStrip)
    (hcc : (cornerCoordinate p).2 ≤ -(N + 4)) (hτ : S ≤ (stripPointAtCorner T p).2) :
    (cornerStill (triangleRep Φ₁ K f₁) K N).frame p =
      GLUB.fibreDeriv Φ₂ (stripPointAtCorner T p, 0) := by
  have hflat := isCornerFlat_triangleRep h.fst hab hN (show R < N by linarith)
    fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  obtain ⟨-, hq, -, hpq, -⟩ := deep_facts hp (.inr (by linarith))
  have e1 := (cornerStill_static hflat hr₁ hq hcc).2.1
  have e2 := (cornerStill_static hflat hr₁ (q := ((cornerCoordinate p).1, -S))
    ⟨hq.1, mem_univ _⟩ (show -S ≤ -(N + 4) by linarith)).2.1
  have e3 : (cornerStill (triangleRep Φ₁ K f₁) K N).frame p =
      (cornerRep (cornerStill (triangleRep Φ₁ K f₁) K N) K).frame (cornerCoordinate p) :=
    (congrArg _ hpq).symm
  have hτ' : S ≤ |(stripPointAtCorner T p).2| := hτ.trans (le_abs_self _)
  rw [e3, e1, ← e2, ← hseam _ hq.1, (hS (cornerCoordinate p).1 S (stripPointAtCorner T p).2
    (mul_nonneg (by linarith) (by linarith)) (le_abs_self S) hτ').2.1]
  exact (map_frame_late hf₂ hr₂ (b := stripPointAtCorner T p) ⟨hq.1, mem_univ _⟩
    (show N - 1 ≤ |(stripPointAtCorner T p).2| by linarith)).2

include h hJ hab habG hKbc hN hRN hTN hTT hf₁ hf₂ hξd hr₂ hS hNS hST hseam hr₁ hP in
/-- Between and below the levels of the disc both are flat at a vertex. -/
theorem isFlatAt_glueCorner_vertex (hp : p ∈ FloerAnalysis.triangleStrip)
    (hlev : (cornerCoord p).2 ≤ -(N + 1)) (hout : N ≤ |(stripPointAtCorner T p).2|) :
    ∃ z, IsFlatAt P K z p ∧
      IsFlatAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) K z p := by
  have hR := h.fst.time_nonneg
  have hdeep : (cornerCoord p).2 < -1 := by linarith
  obtain ⟨-, hq, hq0, hpq, hs, hle₁, hge₁, -⟩ := deep_facts hp (.inl hdeep)
  have hq' : stripPointAtCorner T p ∈ strip := ⟨hq.1, mem_univ _⟩
  obtain ⟨hcc, hcτ, hcl⟩ := continuousWithinAt_stripPointAtCorner_snd hp hdeep T
  -- the vertex
  obtain ⟨z, hz, hzy⟩ : ∃ z, (∀ᶠ a in 𝓝[strip] p, a ∈ FloerAnalysis.triangleStrip ∧
      (cornerCoord a).2 < -N ∧ N - 1 < |(stripPointAtCorner T a).2| ∧
      glueCornerChart N T g Φ₁ Φ₂ (a, 0) = z ∧
      ∀ w : ℝ × ℝ, w ∈ strip → w.2 = (stripPointAtCorner T a).2 → Φ₂ (w, 0) = z) ∧
      (N ≤ (stripPointAtCorner T p).2 → z = y) := by
    have hev₀ : ∀ᶠ a in 𝓝[strip] p, a ∈ FloerAnalysis.triangleStrip ∧ (cornerCoord a).2 < -N :=
      Eventually.and (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))
        (hcl.preimage_mem_nhdsWithin (Iio_mem_nhds (show (cornerCoord p).2 < -N by linarith)))
    have hgl : ∀ a ∈ FloerAnalysis.triangleStrip, (cornerCoord a).2 < -N → _ := fun a ha hla =>
      h.glueCornerChart_vertex (N := N) (T := T) (show R < N by linarith) (by linarith) ha
        (by linarith) (by linarith)
    rcases le_abs.1 hout with hpos | hneg
    · refine ⟨y, ?_, fun _ => rfl⟩
      filter_upwards [hev₀, hcτ.preimage_mem_nhdsWithin
        (Ioi_mem_nhds (show N - 1 < (stripPointAtCorner T p).2 by linarith))] with a ha hta
      have hta' : N - 1 < (stripPointAtCorner T a).2 := hta
      exact ⟨ha.1, ha.2, hta'.trans_le (le_abs_self _), (hgl a ha.1 ha.2).1 (by linarith),
        fun w hw e => h.snd.zero_pos w
          (h.snd.subset_source ⟨hw, mem_ball_self h.fst.radius_pos⟩) (by linarith)⟩
    · refine ⟨y', ?_, fun hpos => absurd hpos (by linarith)⟩
      filter_upwards [hev₀, hcτ.preimage_mem_nhdsWithin
        (Iio_mem_nhds (show (stripPointAtCorner T p).2 < -(N - 1) by linarith))] with a ha hta
      have hta' : (stripPointAtCorner T a).2 < -(N - 1) := hta
      exact ⟨ha.1, ha.2, by linarith [neg_le_abs (stripPointAtCorner T a).2],
        (hgl a ha.1 ha.2).2 (by linarith), fun w hw e => h.snd.zero_neg w
          (h.snd.subset_source ⟨hw, mem_ball_self h.fst.radius_pos⟩) (by linarith)⟩
  have hmove : ∀ a ∈ FloerAnalysis.triangleStrip, (cornerCoord a).2 < -N →
      stripPointAtCorner T a ∈ strip := fun a ha hla => by
    obtain ⟨-, hqa, -⟩ := deep_facts ha (.inl (by linarith))
    exact ⟨hqa.1, mem_univ _⟩
  have hξ0' : ∀ᶠ a in 𝓝[strip] p, glueCornerChart N T g Φ₁ Φ₂ (a, 0) = z ∧ ξ a = 0 :=
    hz.mono fun a ⟨ha, hla, hta, hg, _⟩ => ⟨hg, by
      rw [hξd a ha (by linarith), hf₁ a ha (.inr hla.le), hf₂ _ (hmove a ha hla) hta.le, add_zero]⟩
  refine ⟨z, ?_, ?_⟩
  -- the glued section
  · have hchart := h.isTriangleChart_glue (N := N) (T := T) (by linarith) (by linarith)
    have hV : (p, (0 : Fin d → ℂ)) ∈ glueCornerSet O R N T g V₁ V₂ :=
      hchart.subset_source ⟨hp, mem_ball_self h.fst.radius_pos⟩
    obtain ⟨hgp, hξp⟩ := hξ0'.self_of_nhdsWithin hp.1
    refine isFlatAt_of_potential hP ⟨?_, ?_, frame_potential_of_const hchart.isOpen_source
      hchart.contMDiffOn hchart.isInvertible habG hp hV hξ0'⟩ ?_
    · show glueCornerChart N T g Φ₁ Φ₂ (p, ξ p) = z
      rw [hξp, hgp]
    · refine (differentiableWithinAt_fibreDeriv_of_const hchart.isOpen_source hchart.contMDiffOn
        hp.1 hV (hξ0'.mono fun a ha => ha.1)).congr_of_eventuallyEq
          (hξ0'.mono fun a ha => ?_) ?_
      · show GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) (a, ξ a) = _
        rw [ha.2]
      · show GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) (p, ξ p) = _
        rw [hξp]
    · exact (congrArg (_ + ·) (cornerDefect_of_le hout)).trans (add_zero _)
  -- the spliced one
  by_cases hle : (cornerCoordinate p).2 ≤ -T
  · obtain ⟨-, -, htp, -, hzp⟩ := hz.self_of_nhdsWithin hp.1
    set q' := stripPointAtCorner T p with hq'def
    have hzb : ∀ᶠ b in 𝓝[strip] q', Φ₂ (b, 0) = z := by
      rcases lt_abs.1 (show R < |q'.2| by linarith) with hpos | hneg
      · have hzy' : z = y := (hzp q' hq' rfl).symm.trans
          (h.snd.zero_pos q' (h.snd.subset_source ⟨hq', mem_ball_self h.fst.radius_pos⟩) hpos)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hpos)] with b hb hb'
        exact hzy' ▸ h.snd.zero_pos b
          (h.snd.subset_source ⟨hb, mem_ball_self h.fst.radius_pos⟩) hb'
      · have hzy' : z = y' := (hzp q' hq' rfl).symm.trans
          (h.snd.zero_neg q' (h.snd.subset_source ⟨hq', mem_ball_self h.fst.radius_pos⟩)
            (by linarith))
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds
            (show q'.2 < -R by linarith))] with b hb hb'
        exact hzy' ▸ h.snd.zero_neg b
          (h.snd.subset_source ⟨hb, mem_ball_self h.fst.radius_pos⟩) hb'
    obtain ⟨g₁, -, -, g₄⟩ := glueCorner_apply_of_le
      (r := cornerStill (triangleRep Φ₁ K f₁) K N) (r' := r₂) (Jbc := Jbc) hle
    refine isFlatAt_late h hJ hKbc hf₂ hr₂ hp hdeep (by linarith) htp hzb
      (g₁.trans (map_frame_late hf₂ hr₂ hq' htp.le).1) ?_ g₄
    filter_upwards [hz, hcc.preimage_mem_nhdsWithin (Iio_mem_nhds
      (show (cornerCoordinate p).2 < -(N + 4) by linarith))] with a ⟨ha, hla, hta, _, _⟩ hca
    have hca' : (cornerCoordinate a).2 < -(N + 4) := hca
    by_cases hle' : (cornerCoordinate a).2 ≤ -T
    · exact (glueCorner_apply_of_le hle').2.1.trans
        (map_frame_late hf₂ hr₂ (hmove a ha hla) hta.le).2
    · exact (glueCorner_apply_of_not_le hle').2.1.trans (frame_cornerStill_eq_late h hab hN hRN
        hf₁ hf₂ hr₂ hS hNS hseam hr₁ ha hca'.le
        (by simp only [stripPointAtCorner]; linarith))
  · have hflat := isCornerFlat_triangleRep h.fst hab hN (show R < N by linarith)
      fun q hq => hf₁ q hq.1 (.inr hq.2.le)
    have hzone : p ∈ cornerZone N := ⟨hp, by linarith⟩
    obtain ⟨g₁, g₂, -, g₄⟩ := glueCorner_apply_of_not_le
      (r := cornerStill (triangleRep Φ₁ K f₁) K N) (r' := r₂) (Jbc := Jbc) hle
    have hev : (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T).frame
        =ᶠ[𝓝[strip] p] (cornerStill (triangleRep Φ₁ K f₁) K N).frame :=
      mem_of_superset (hcc.preimage_mem_nhdsWithin (Ioi_mem_nhds (not_le.1 hle))) fun a ha =>
        (glueCorner_apply_of_not_le (not_le.2 ha)).2.1
    have hzy'' : z = y := hzy (by
      have := not_le.1 hle
      simp only [stripPointAtCorner]
      linarith)
    subst hzy''
    refine ⟨g₁.trans (hflat.map_eq p hzone), ?_, fun w => ?_⟩
    · exact (((((contDiffOn_frame_mixed hflat hr₁ p hzone).differentiableWithinAt (by simp))
        ).mono_of_mem_nhdsWithin (cornerZone_mem_nhdsWithin hzone)).congr_of_eventuallyEq
          (frame_cornerStill_eventually hzone) (frame_cornerStill hzone)).congr_of_eventuallyEq
            hev g₂
    · rw [g₂, g₄, hev.fderivWithin_eq g₂]
      exact frame_potential_cornerStill hflat (fun q hq v => hr₁.frame_coframe hq v) hzone w

include h hJ hab hKbc hN hRN hTN hTT hf₁ hf₂ hr₂ hS hNS hST hseam hr₁ in
/-- **At the splicing time** the representative standing still has the fields of the disc read in
the coordinates of the triangle. -/
theorem cornerStill_eq_late (hp : p ∈ FloerAnalysis.triangleStrip)
    (hlo : -T < (cornerCoordinate p).2) (hhi : (cornerCoordinate p).2 < -T + 1) :
    (cornerStill (triangleRep Φ₁ K f₁) K N).map p = r₂.map (stripPointAtCorner T p) ∧
      (cornerStill (triangleRep Φ₁ K f₁) K N).frame p = r₂.frame (stripPointAtCorner T p) ∧
      (cornerStill (triangleRep Φ₁ K f₁) K N).potential p =
        (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          ((r₂.coframe (stripPointAtCorner T p)).comp
            ((Jbc (stripPointAtCorner T p).1 (r₂.map (stripPointAtCorner T p)) :
              (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r₂.frame (stripPointAtCorner T p))))).comp
          (r₂.potential (stripPointAtCorner T p)) := by
  have hR := h.fst.time_nonneg
  obtain ⟨hdeep, hq, -, -, -, hle₁, hge₁, -⟩ := deep_facts hp (.inr (by linarith))
  have hq' : stripPointAtCorner T p ∈ strip := ⟨hq.1, mem_univ _⟩
  have hτ : T < (stripPointAtCorner T p).2 := by simp only [stripPointAtCorner]; linarith
  have hflat := isCornerFlat_triangleRep h.fst hab hN (show R < N by linarith)
    fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  have hzone : p ∈ cornerZone N := ⟨hp, by linarith⟩
  obtain ⟨hm₂, hf₂'⟩ := map_frame_late hf₂ hr₂ hq'
    (show N - 1 ≤ |(stripPointAtCorner T p).2| by linarith [le_abs_self (stripPointAtCorner T p).2])
  have hzy : ∀ b ∈ strip, R < b.2 → Φ₂ (b, 0) = y := fun b hb hbR => h.snd.zero_pos b
    (h.snd.subset_source ⟨hb, mem_ball_self h.fst.radius_pos⟩) hbR
  have hm : (cornerStill (triangleRep Φ₁ K f₁) K N).map p = Φ₂ (stripPointAtCorner T p, 0) :=
    (hflat.map_eq p hzone).trans (hzy _ hq' (by linarith)).symm
  obtain ⟨hcc, hcτ, -⟩ := continuousWithinAt_stripPointAtCorner_snd hp hdeep T
  have hev : (cornerStill (triangleRep Φ₁ K f₁) K N).frame =ᶠ[𝓝[strip] p]
      (fun b => GLUB.fibreDeriv Φ₂ (b, (0 : Fin d → ℂ))) ∘ stripPointAtCorner T := by
    filter_upwards [inter_mem_nhdsWithin strip (isOpen_compl_singleton.mem_nhds hp.2),
      hcc.preimage_mem_nhdsWithin (Iio_mem_nhds
        (show (cornerCoordinate p).2 < -(N + 4) by linarith)),
      hcτ.preimage_mem_nhdsWithin (Ioi_mem_nhds
        (show S < (stripPointAtCorner T p).2 by linarith))] with a ha hca hta
    exact frame_cornerStill_eq_late h hab hN hRN hf₁ hf₂ hr₂ hS hNS hseam hr₁ ha (le_of_lt hca)
      (le_of_lt hta)
  refine ⟨hm.trans hm₂.symm, hev.self_of_nhdsWithin hp.1 |>.trans hf₂'.symm, ?_⟩
  set B := (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          ((r₂.coframe (stripPointAtCorner T p)).comp
            ((Jbc (stripPointAtCorner T p).1 (r₂.map (stripPointAtCorner T p)) :
              (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r₂.frame (stripPointAtCorner T p))))).comp
          (r₂.potential (stripPointAtCorner T p)) with hB
  have hzb : ∀ᶠ b in 𝓝[strip] (stripPointAtCorner T p), Φ₂ (b, 0) = y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_snd).mem_nhds
        (show R < (stripPointAtCorner T p).2 by linarith))] with b hb hbR using hzy b hb hbR
  obtain ⟨-, -, hflat₂⟩ := isFlatAt_late h hJ hKbc hf₂ hr₂
    (r := ((cornerStill (triangleRep Φ₁ K f₁) K N).map,
      (cornerStill (triangleRep Φ₁ K f₁) K N).frame,
      (cornerStill (triangleRep Φ₁ K f₁) K N).coframe, fun _ => B))
    hp hdeep (by linarith)
    (show N - 1 < |(stripPointAtCorner T p).2| by linarith [le_abs_self (stripPointAtCorner T p).2])
    hzb
    hm hev rfl
  refine ContinuousLinearMap.ext fun w => ?_
  have e : (cornerStill (triangleRep Φ₁ K f₁) K N).frame p
      ((cornerStill (triangleRep Φ₁ K f₁) K N).potential p w) =
        (cornerStill (triangleRep Φ₁ K f₁) K N).frame p (B w) :=
    (frame_potential_cornerStill hflat (fun q hq v => hr₁.frame_coframe hq v) hzone w).trans
      (hflat₂ w).symm
  have hinj := congrArg ((cornerStill (triangleRep Φ₁ K f₁) K N).coframe p) e
  have hcf : ∀ v, (cornerStill (triangleRep Φ₁ K f₁) K N).coframe p
      ((cornerStill (triangleRep Φ₁ K f₁) K N).frame p v) = v :=
    DFunLike.congr_fun (frame_coframe_cornerStill (K := K) hflat hr₁ hp).2
  rwa [hcf, hcf] at hinj

include h hJ hab habG hKbc hN hRN hTN hTT hs₁ hs₂ hf₁ hf₂ hfs hξd hξ0 hr₂ hS hNS hST hseam hr₁
  hP in
/-- **Agreement or flatness.**  On the triangle the two have one map, at the levels of the disc
one frame, and near each point they agree or both are flat at one vertex. -/
theorem agree_or_flat_glueCorner :
    ∀ q ∈ FarFloer.ContactIndependence.triangleStrip,
      (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T).map q = P.map q ∧
      (|(stripPointAtCorner T q).2| < N →
        (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T).frame q = P.frame q) ∧
      ((∀ᶠ a in 𝓝[strip] q,
          AgreeAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) P a a) ∨
        ∃ z, IsFlatAt P K z q ∧
          IsFlatAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) K z q) := by
  intro q hq
  have hT' : FloerAnalysis.triangleStrip ∈ 𝓝[strip] q :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hq.2)
  have houter : ∀ a ∈ FloerAnalysis.triangleStrip, -(N + 1) < (cornerCoord a).2 →
      AgreeAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) P a a :=
    fun a ha hla => agreeAt_glueCorner_outer h hab hN hRN hTN hs₁ hf₁ hf₂ hξd hξ0 hr₁ hP ha hla
  have hwindow : ∀ a ∈ FloerAnalysis.triangleStrip, |(stripPointAtCorner T a).2| < N →
      AgreeAt (glueCorner (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ Jbc T) P a a :=
    fun a ha hta => agreeAt_glueCorner_window h hJ hKbc hN hRN hTN hTT hs₂ hf₁ hfs hξd hr₂ hP
      ha hta
  refine ⟨?_, fun hw => (hwindow q hq hw).2.1, ?_⟩
  all_goals by_cases hlev : -(N + 1) < (cornerCoord q).2
  · exact (houter q hq hlev).1
  · by_cases hw : |(stripPointAtCorner T q).2| < N
    · exact (hwindow q hq hw).1
    · obtain ⟨z, ⟨h₁, -⟩, h₂, -⟩ := isFlatAt_glueCorner_vertex h hJ hab habG hKbc hN hRN hTN hTT
        hf₁ hf₂ hξd hr₂ hS hNS hST hseam hr₁ hP hq (not_lt.1 hlev) (not_lt.1 hw)
      exact h₂.trans h₁.symm
  · refine .inl ?_
    filter_upwards [hT', ((contDiffOn_cornerCoord.continuousOn.snd q hq).mono_of_mem_nhdsWithin
      hT').preimage_mem_nhdsWithin (Ioi_mem_nhds hlev)] with a ha hla using houter a ha hla
  · by_cases hw : |(stripPointAtCorner T q).2| < N
    · refine .inl ?_
      filter_upwards [hT', (continuousWithinAt_stripPointAtCorner_snd hq
        (by linarith [not_lt.1 hlev]) T).2.1.abs.preimage_mem_nhdsWithin (Iio_mem_nhds hw)]
        with a ha hta using hwindow a ha hta
    · exact .inr (isFlatAt_glueCorner_vertex h hJ hab habG hKbc hN hRN hTN hTT hf₁ hf₂ hξd
        hr₂ hS hNS hST hseam hr₁ hP hq (not_lt.1 hlev) (not_lt.1 hw))

end FarFloer.Signs

end
