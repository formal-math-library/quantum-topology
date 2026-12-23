/-
Existence of glued discs near a broken pair, centred at the two pieces.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.GLUB.GluedClass
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.GLUB.RepLimits
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedChartCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep

/-!
# Gluing: existence

Two discs are sections of joined chart families and give two pieces.  For every long neck the zero
near their spliced section with both normalisations is the section of a holomorphic disc in the
glued chart family.  It lies near the splice of the two discs, it represents the juxtaposition
of their classes, and it is centred at the two pieces by its normalisations.

## Main result

* `FloerAnalysis.GLUA.exists_glued_disc`.
-/

open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open HeegaardFloer (IsWhitneyDisk IsAlmostComplexPath WhitneyClass moduliSpace)

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB (stripCurve IsSplicedAt IsJoinedChart IsClampedChart IsBallSection glueTime)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The measure of the strip is a product. -/
theorem restrict_strip_eq_prod :
    (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The representative of a section with values in the ball is a ball section. -/
theorem isBallSection_rep (hp : 2 < p) (hp' : p ≠ ⊤) {ρ : ℝ} (ξ : TR.StripSections d p)
    (h : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep ξ q‖ < ρ) : IsBallSection ρ (CR.rep ξ) :=
  ⟨CR.continuousOn_rep ξ, fun q hq => mem_ball_zero_iff.2 (h q hq), CR.rep_mem_left ξ,
    CR.rep_mem_right ξ, (GLUB.tendsto_rep_zero hp hp' ξ).1, (GLUB.tendsto_rep_zero hp hp' ξ).2⟩

variable {K : ℝ} {hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K}
  {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y z : X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r R' T : ℝ}
  {P₁ P₂ : Piece hW}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
  {φ : WhitneyClass Tα Tβ x z}

/-- A zero of the spliced equation with values in the ball of the coefficients is the section in
the glued chart of a holomorphic disc in the class of the juxtaposition. -/
theorem exists_disc_of_glue_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r) (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
    (hb₁ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₁.sol q‖ < ρ)
    (hb₂ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₂.sol q‖ < ρ)
    (hφ : φ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂)) (hTR : R < T)
    {ζ : TR.StripSections d p} (hζ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep ζ q‖ ≤ r)
    (hop : (spliceCoefficients isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets ζ = 0) :
    ∃ u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      ∀ q ∈ HeegaardFloer.strip, stripForm u.1 q = glueTime T Φ₁ Φ₂ (q, CR.rep ζ q) := by
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hrad : (spliceCoefficients isTimeInvariant_strip P₁.coeff P₂.coeff T).radius = r := by
    show min P₁.coeff.radius P₂.coeff.radius = r
    rw [hc₁.radius_eq, hc₂.radius_eq, min_self]
  obtain ⟨u, hu, hhol, -, hform⟩ := GLUB.exists_disc_of_zero (hW := hW) hp hp' hJ
    (h.isDiscChart_glue hTR)
    (GLUB.isChartCoefficients_spliceCoefficients h hr hc₁ hc₂ hTR) hx hz (ξ := ζ)
    (fun q => by
      rw [hrad]
      by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
      · exact hζ q hq
      · rw [CR.rep_of_notMem ζ hq, norm_zero]
        exact hr0.le) hop
  exact ⟨⟨u, hJ, hu, hφ ▸ h.mk_eq_juxtapose hTR hx hy hz (isBallSection_rep hp hp' _ hb₁)
    (isBallSection_rep hp hp' _ hb₂)
    (isBallSection_rep hp hp' _ fun q hq => (hζ q hq).trans_lt hr) hf₁ hf₂ hform, hhol⟩, hform⟩

/-- For every long neck the zero near the spliced section with both normalisations is the section
of a holomorphic disc in the class of the juxtaposition, uniformly near the splice. -/
theorem exists_disc_of_spliced_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r) (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hjoin : IsJoined P₁ P₂ R')
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
    (hφ : φ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T > T₀, ∃ (u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ)
        (η : TR.StripSections d p),
      P₁.functional (hW.shift (-T) η) = 0 ∧ P₂.functional (hW.shift T η) = 0 ∧
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep (splicedSection P₁ P₂ T + η) q‖ < ρ) ∧
      (∀ q ∈ HeegaardFloer.strip,
        stripForm u.1 q = glueTime T Φ₁ Φ₂ (q, CR.rep (splicedSection P₁ P₂ T + η) q)) ∧
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (stripForm u.1 ((s : ℝ), t))
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε := by
  obtain ⟨m₀, -, η, hη, hev⟩ :=
    exists_spliced_zero_of_pieces restrict_strip_eq_prod hp' hjoin
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hbd : ∀ {P : Piece hW}, P.coeff.radius = r → ∀ q ∈ HeegaardFloer.strip,
      ‖CR.rep P.sol q‖ ≤ r / 2 := fun {P} hP q hq =>
    GLUB.norm_rep_le_of_ae P.sol isOpen_univ
      (P.ae_norm_sol_le.mono fun q hq _ => hP ▸ hq) q hq (mem_univ _)
  have hb₁ := hbd hc₁.radius_eq
  have hb₂ := hbd hc₂.radius_eq
  have hball : ∀ {ξ : TR.StripSections d p}, (∀ q ∈ HeegaardFloer.strip, ‖CR.rep ξ q‖ ≤ r) →
      ∀ q ∈ HeegaardFloer.strip, ‖CR.rep ξ q‖ < ρ := fun hξ q hq => (hξ q hq).trans_lt hr
  obtain ⟨m, hm, T₁, hclose⟩ := exists_dist_glue_splice_le h (r := r / 2) (by linarith)
    (f₁ := stripCurve id u₁.1) (f₂ := stripCurve id u₂.1) hb₁ hb₂
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₁.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (hqT.trans (le_abs_self _)))
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₂.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (by linarith [neg_le_abs q.2]))
    (fun s t => (GLUB.apply_stripPointIn u₁.1 s t).trans (hf₁ _ ⟨s.2, mem_univ _⟩))
    (fun s t => (GLUB.apply_stripPointIn u₂.1 s t).trans (hf₂ _ ⟨s.2, mem_univ _⟩)) hε
  obtain ⟨C, -, hC⟩ := TR.exists_norm_rep_le (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp hp'
  have hsmall : ∀ᶠ T in atTop, C * ‖η T‖ ≤ min m (r / 2) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hη).const_mul C
    rw [mul_zero] at this
    exact this.eventually_le_const (lt_min hm (half_pos hr0))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hev.and hsmall)
  refine ⟨max (max T₁ T₂) R, fun T hT => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₁, hT₂'⟩, hTR⟩ := hT
  obtain ⟨⟨⟨hop, hl₁, hl₂, -⟩, -⟩, hηs⟩ := hT₂ T hT₂'.le
  set ζ := splicedSection P₁ P₂ T + η T with hζ
  have hηb : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep (η T) q‖ ≤ min m (r / 2) :=
    fun q hq => (hC (η T) q hq).trans hηs
  have hrep : ∀ q ∈ HeegaardFloer.strip, CR.rep ζ q =
      preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q + CR.rep (η T) q := fun q hq => by
    rw [hζ, map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq]
  have hζb : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep ζ q‖ ≤ r := fun q hq => by
    have hpre : ‖preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q‖ ≤ r / 2 := by
      have hmem : ∀ c : ℝ, q + (0, c) ∈ HeegaardFloer.strip := fun c =>
        ⟨by simpa using hq.1, mem_univ _⟩
      rcases le_total q.2 0 with h0 | h0
      · exact ((norm_preSection_sub_le T q).1 h0).1.trans (hb₁ _ (hmem T))
      · exact ((norm_preSection_sub_le T q).2 h0).1.trans (hb₂ _ (hmem (-T)))
    rw [hrep q hq]
    exact (norm_add_le _ _).trans (by linarith [(hηb q hq).trans (min_le_right m (r / 2))])
  obtain ⟨u, hform⟩ := exists_disc_of_glue_zero hp hp' hJ h hr hx hy hz hc₁ hc₂ hf₁ hf₂
    (hball fun q hq => (hb₁ q hq).trans (by linarith))
    (hball fun q hq => (hb₂ q hq).trans (by linarith)) hφ hTR hζb hop
  -- it is near the splice
  have hd : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      dist (stripForm u.1 ((s : ℝ), t))
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε := fun s t => by
    have := (hclose T hT₁ (CR.rep (η T)) (fun q hq => (hηb q hq).trans (min_le_left _ _)) s t).2
    rwa [← hrep _ ⟨s.2, mem_univ _⟩, ← hform _ ⟨s.2, mem_univ _⟩] at this
  exact ⟨u, η T, hl₁, hl₂, hball hζb, hform, hd⟩

/-- **Gluing: existence.**  For two discs that are the zeros of joined pieces in joined chart
families and two functions that near the splice vanish exactly with the normalisations, there is
for every long neck `2T` a disc in the class of the juxtaposition that is uniformly near the splice
at `-T` and `T` and at which both functions vanish. -/
theorem exists_glued_disc (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r) (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hjoin : IsJoined P₁ P₂ R')
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
    (hφ : φ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    {C₁ C₂ : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ → ℝ → ℝ}
    (hC₁ : ∃ ε₁ > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ)
      (η : TR.StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, CR.rep (splicedSection P₁ P₂ T + η) q =
        glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) →
      (∀ s t, dist (stripCurve id v.1 s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε₁) →
      P₁.functional (hW.shift (-T) η) = 0 → C₁ v (-T) = 0)
    (hC₂ : ∃ ε₂ > 0, ∃ T₂ : ℝ, ∀ T > T₂, ∀ (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ)
      (η : TR.StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, CR.rep (splicedSection P₁ P₂ T + η) q =
        glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) →
      (∀ s t, dist (stripCurve id v.1 s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε₂) →
      P₂.functional (hW.shift T η) = 0 → C₂ v T = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) T (stripCurve id u.1) ∧
        C₁ u (-T) = 0 ∧ C₂ u T = 0 := by
  obtain ⟨ε₁, hε₁, T₁, hC₁⟩ := hC₁
  obtain ⟨ε₂, hε₂, T₂, hC₂⟩ := hC₂
  obtain ⟨T₃, hT₃⟩ := exists_disc_of_spliced_zero hp hp' hJ h hr hx hy hz hc₁ hc₂ hjoin hf₁ hf₂ hφ
    (lt_min hε (lt_min hε₁ hε₂))
  refine ⟨max (max T₃ ε⁻¹) (max (max T₁ T₂) R), fun T hT => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₃', hTε⟩, ⟨hT₁, hT₂⟩, hTR⟩ := hT
  obtain ⟨u, η, hl₁, hl₂, hζ, hform, hd⟩ := hT₃ T hT₃'
  have hrep : ∀ q ∈ HeegaardFloer.strip, CR.rep (splicedSection P₁ P₂ T + η) q =
      glueTime T Ψ₁ Ψ₂ (q, stripForm u.1 q) := fun q hq => by
    have hD := h.isDiscChart_glue hTR
    rw [hform q hq]
    exact ((hD.left_inv (q, _) (hD.subset_source ⟨hq, mem_ball_zero_iff.2 (hζ q hq)⟩)).2).symm
  have hd' : ∀ s t, dist (stripCurve id u.1 s t)
      (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤
        min ε (min ε₁ ε₂) := fun s t => by
    rw [show stripCurve id u.1 s t = stripForm u.1 ((s : ℝ), t) from
      GLUB.apply_stripPointIn u.1 s t]
    exact hd s t
  exact ⟨u, ⟨by linarith [inv_pos.2 hε], fun s t => (hd' s t).trans (min_le_left _ _)⟩,
    hC₁ T hT₁ u η hrep
      (fun s t => (hd' s t).trans ((min_le_right _ _).trans (min_le_left _ _))) hl₁,
    hC₂ T hT₂ u η hrep
      (fun s t => (hd' s t).trans ((min_le_right _ _).trans (min_le_right _ _))) hl₂⟩

end FloerAnalysis.GLUA
