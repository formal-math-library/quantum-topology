/-
A disc near a spliced pair with both centres zero is the spliced zero.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedChartCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip

/-!
# Uniqueness of gluing

In joined chart families two pieces are the sections of two discs.  A holomorphic disc uniformly
near their splice at a long neck is then a zero of the spliced equation near the spliced section,
and when its two centres vanish the increment satisfies the two normalisations.  There is one such
increment, so there is at most one such disc.

## Main results

* `FloerAnalysis.GLUA.exists_increment_of_disc`: the increment of a disc near the splice.
* `FloerAnalysis.GLUA.exists_forall_eq_of_spliced`: uniqueness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsWhitneyDisk IsHolomorphicDisk IsAlmostComplexPath)

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
  {hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K}

section Section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- A holomorphic disc with exponential ends inside a chart family, with coordinates in the ball
of the coefficients of the family, is the section of a zero of the equation. -/
theorem exists_op_eq_zero_of_disc (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
    (hc : IsChartCoefficients Φ J ρ c) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (hn : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ c.radius) :
    ∃ ξ : TR.StripSections d p, c.op hW.jets ξ = 0 ∧
      EqOn (CR.rep ξ) (fun q => Ψ (q, stripForm u q)) strip := by
  have hsol := isStripSolution_stripForm hJ.1 hu hhol hsm
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := hsol.contMDiffOn.mono fun q hq => ⟨mem_univ _, hq⟩
  have hg := hasDecayingJet_chart_section hD hf (fun q hq => (hn q hq).1) hends.1 hends.2
  have hreal : ∀ t : ℝ, Ψ ((0, t), stripForm u (0, t)) ∈ CR.realSubspace d ∧
      Ψ ((1, t), stripForm u (1, t)) ∈ CR.realSubspace d := fun t => by
    obtain ⟨hW₀, hb₀⟩ := hn (0, t) ⟨by norm_num, mem_univ _⟩
    obtain ⟨hW₁, hb₁⟩ := hn (1, t) ⟨by norm_num, mem_univ _⟩
    exact ⟨(hD.edge_zero t _ (mem_ball_zero_iff.2 (hb₀.trans_lt hc.radius_lt))).1
        (by rw [(hD.right_inv _ hW₀).2]; exact hsol.edge_zero t (mem_univ _)),
      (hD.edge_one t _ (mem_ball_zero_iff.2 (hb₁.trans_lt hc.radius_lt))).1
        (by rw [(hD.right_inv _ hW₁).2]; exact hsol.edge_one t (mem_univ _))⟩
  obtain ⟨ξ, hξ⟩ := exists_section_of_hasDecayingJet (p := p) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hg hreal
  refine ⟨ξ, op_eq_zero_of_disc hJ hD hc hhol (fun q hq => (hn q hq).2) (fun q hq => ?_)
    (fun q hq => ?_) hξ, CR.rep_eqOn ξ hg.1.continuousOn (hξ.mono fun q hq => ?_)⟩
  · rw [← StripDisc.stripForm_eq, (hD.right_inv _ (hn q hq).1).2]
  · exact ((hg.1.contDiffAt (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self subset_rfl))).differentiableAt one_ne_zero)
  · exact congrArg Prod.fst hq

end Section

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Tα Tβ : Set X} {x y z : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ} {P₁ P₂ : Piece hW}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}

/-- The increment over the spliced section of a holomorphic disc near the splice of two pieces
solves the spliced equation and has small values, and the glued chart gives back the disc. -/
theorem exists_increment_of_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJc : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r < ρ)
    (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r) (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁ q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁ q)‖ ≤ r / 2)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂ q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂ q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁ q)) strip)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂ q)) strip)
    {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ v : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x z v →
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J v → IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v →
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x z →
      (∀ s t, dist (stripCurve id v s t)
        (GLUB.splice (stripCurve id u₁) (stripCurve id u₂) (-T) T s t) ≤ ε) →
      (∀ q ∈ strip, glueTime T Φ₁ Φ₂ (q, glueTime T Ψ₁ Ψ₂ (q, stripForm v q)) = stripForm v q) ∧
      ∃ ζ : TR.StripSections d p,
        (spliceCoefficients isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets
          (splicedSection P₁ P₂ T + ζ) = 0 ∧
        (∀ᵐ q ∂volume.restrict strip, ‖hW.jets.val ζ q‖ ≤ m) ∧
        EqOn (CR.rep (splicedSection P₁ P₂ T + ζ))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm v q)) strip := by
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hlarge : ∀ (P : Piece hW), ∀ δ > 0,
      ∃ R', ∀ q ∈ strip, R' ≤ |q.2| → ‖CR.rep P.sol q‖ ≤ δ :=
    fun P δ hδ => TR.exists_norm_rep_le_of_large hp hp' P.sol hδ
  have hb₁ : ∀ q ∈ strip, ‖CR.rep P₁.sol q‖ ≤ r / 2 := fun q hq => hsol₁ hq ▸ (hn₁ q hq).2
  have hb₂ : ∀ q ∈ strip, ‖CR.rep P₂.sol q‖ ≤ r / 2 := fun q hq => hsol₂ hq ▸ (hn₂ q hq).2
  obtain ⟨ε, hε, T₀, hT₀⟩ := exists_dist_preSection_le hJc (f₁ := stripCurve id u₁)
    (f₂ := stripCurve id u₂) (show r / 2 < ρ by linarith) hb₁ hb₂
    (fun δ hδ => (hlarge P₁ δ hδ).imp fun R' h q hq hqR => h q hq (hqR.trans (le_abs_self _)))
    (fun δ hδ => (hlarge P₂ δ hδ).imp fun R' h q hq hqR =>
      h q hq (by linarith [neg_le_abs q.2]))
    (fun s t => by
      have hq : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
      rw [hsol₁ hq, (hJc.fst.right_inv _ (hn₁ _ hq).1).2]
      exact apply_stripPointIn u₁ s t)
    (fun s t => by
      have hq : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
      rw [hsol₂ hq, (hJc.snd.right_inv _ (hn₂ _ hq).1).2]
      exact apply_stripPointIn u₂ s t)
    (lt_min hm (half_pos hr0))
  refine ⟨ε, hε, max T₀ R, fun T hT v hv hhol hsm hends hclose => ?_⟩
  obtain ⟨hT₀', hTR⟩ := max_lt_iff.1 hT
  have key : ∀ q ∈ strip, (q, stripForm v q) ∈ glueSet T R W₁ W₂ ∧
      glueTime T Φ₁ Φ₂ (q, glueTime T Ψ₁ Ψ₂ (q, stripForm v q)) = stripForm v q ∧
      ‖glueTime T Ψ₁ Ψ₂ (q, stripForm v q) - CR.rep (splicedSection P₁ P₂ T) q‖ ≤
        min m (r / 2) := fun q hq => by
    have h := hT₀ T hT₀' (stripCurve id v) hclose ⟨q.1, hq.1⟩ q.2
    rw [rep_splicedSection P₁ P₂ T hq]
    simpa only [stripCurve, id_eq, apply_stripPointIn, Prod.mk.eta] using h
  have hpre : ∀ q ∈ strip, ‖CR.rep (splicedSection P₁ P₂ T) q‖ ≤ r / 2 := fun q hq => by
    rw [rep_splicedSection P₁ P₂ T hq]
    rcases le_total q.2 0 with h | h
    · exact ((norm_preSection_sub_le T q).1 h).1.trans
        (hb₁ _ ⟨by simpa using hq.1, mem_univ _⟩)
    · exact ((norm_preSection_sub_le T q).2 h).1.trans
        (hb₂ _ ⟨by simpa using hq.1, mem_univ _⟩)
  have hc := isChartCoefficients_spliceCoefficients (p := p) hJc hr hc₁ hc₂ hTR
  have hrad : (spliceCoefficients isTimeInvariant_strip P₁.coeff P₂.coeff T).radius = r := by
    show min P₁.coeff.radius P₂.coeff.radius = r
    rw [hc₁.radius_eq, hc₂.radius_eq, min_self]
  obtain ⟨ξ, hop, hξ⟩ := exists_op_eq_zero_of_disc (hW := hW) (hJc.isDiscChart_glue hTR) hJ hc hv
    hhol hsm hends fun q hq => ⟨(key q hq).1, by
      rw [hrad]
      linarith [norm_le_norm_add_norm_sub' (glueTime T Ψ₁ Ψ₂ (q, stripForm v q))
        (CR.rep (splicedSection P₁ P₂ T) q), hpre q hq, (key q hq).2.2, min_le_right m (r / 2)]⟩
  have hadd : splicedSection P₁ P₂ T + (ξ - splicedSection P₁ P₂ T) = ξ := add_sub_cancel _ _
  refine ⟨fun q hq => (key q hq).2.1, ξ - splicedSection P₁ P₂ T, hadd.symm ▸ hop, ?_,
    hadd.symm ▸ hξ⟩
  filter_upwards [hW.coeFn_jets (ξ - splicedSection P₁ P₂ T),
    CR.rep_ae_eq (ξ - splicedSection P₁ P₂ T), ae_restrict_mem CR.measurableSet_strip]
    with q hj h hq
  have h' : hW.jets.val (ξ - splicedSection P₁ P₂ T) q = CR.rep (ξ - splicedSection P₁ P₂ T) q :=
    hj.1.trans h
  rw [h', map_sub, Pi.sub_apply, hξ hq]
  exact (key q hq).2.2.trans (min_le_left _ _)

/-- **Uniqueness of gluing.**  At a long neck, the holomorphic discs of a class near the splice
of the two pieces with both centres zero form at most one orbit, when near the splice the zeros of
the centres are the increments that satisfy the normalisations of the pieces. -/
theorem exists_forall_eq_of_spliced (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJc : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r) (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hjoin : IsJoined P₁ P₂ (R + 1))
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁ q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁ q)‖ ≤ r / 2)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂ q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂ q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁ q)) strip)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂ q)) strip)
    {φ : HeegaardFloer.WhitneyClass Tα Tβ x z}
    (hreg : ∀ v ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x z)
    {Φc₁ Φc₂ : HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ → ℝ → ℝ}
    (hcen₁ : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ (v : HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ)
        (ζ : TR.StripSections d p),
        EqOn (CR.rep (splicedSection P₁ P₂ T + ζ))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) strip →
        (∀ s t, dist (stripCurve id v.1 s t)
          (GLUB.splice (stripCurve id u₁) (stripCurve id u₂) (-T) T s t) ≤ ε) →
        (Φc₁ v (-T) = 0 ↔ P₁.functional (hW.shift (-T) ζ) = 0))
    (hcen₂ : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ (v : HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ)
        (ζ : TR.StripSections d p),
        EqOn (CR.rep (splicedSection P₁ P₂ T + ζ))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) strip →
        (∀ s t, dist (stripCurve id v.1 s t)
          (GLUB.splice (stripCurve id u₁) (stripCurve id u₂) (-T) T s t) ≤ ε) →
        (Φc₂ v T = 0 ↔ P₂.functional (hW.shift T ζ) = 0)) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ v v' : HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      IsSplicedAt (stripCurve id u₁) (stripCurve id u₂) ε (-T) T (stripCurve id v.1) →
        Φc₁ v (-T) = 0 → Φc₂ v T = 0 →
      IsSplicedAt (stripCurve id u₁) (stripCurve id u₂) ε (-T) T (stripCurve id v'.1) →
        Φc₁ v' (-T) = 0 → Φc₂ v' T = 0 →
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ v =
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ v' := by
  obtain ⟨m, hm, η, -, hη⟩ := exists_spliced_zero_of_pieces (hμ := isTimeInvariant_strip)
    (p := p) (V := Fin d → ℂ) (ν := volume.restrict (Icc (0 : ℝ) 1))
    (by rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]) hp' hjoin
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hη
  obtain ⟨ε, hε, T₁, hT₁⟩ := exists_increment_of_disc hp hp' hJc hJ hr hc₁ hc₂ hn₁ hn₂ hsol₁
    hsol₂ hm
  obtain ⟨ε₁, hε₁, T₃, hT₃⟩ := hcen₁
  obtain ⟨ε₂, hε₂, T₄, hT₄⟩ := hcen₂
  set δ := min ε (min ε₁ ε₂)
  refine ⟨δ, by positivity, max (max T₁ T₂) (max T₃ T₄),
    fun T hT v v' hv hv₁ hv₂ hv' hv₁' hv₂' => ?_⟩
  simp only [max_lt_iff, gt_iff_lt] at hT
  obtain ⟨⟨hTT₁, hTT₂⟩, hTT₃, hTT₄⟩ := hT
  obtain ⟨-, huniq⟩ := hT₂ T hTT₂.le
  have key : ∀ w : HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      IsSplicedAt (stripCurve id u₁) (stripCurve id u₂) δ (-T) T (stripCurve id w.1) →
      Φc₁ w (-T) = 0 → Φc₂ w T = 0 →
      ∀ q ∈ strip, glueTime T Φ₁ Φ₂ (q, CR.rep (splicedSection P₁ P₂ T + η T) q) =
        stripForm w.1 q := by
    intro w hw hw₁ hw₂ q hq
    obtain ⟨hsm, hends⟩ := hreg w.1 w.2
    obtain ⟨-, hW', -, hhol⟩ := w.2
    have hd : ∀ {e}, δ ≤ e → ∀ s t, dist (stripCurve id w.1 s t)
        (GLUB.splice (stripCurve id u₁) (stripCurve id u₂) (-T) T s t) ≤ e :=
      fun he s t => (hw.2 s t).trans he
    obtain ⟨hback, ζ, h0, hsmall, hrep⟩ := hT₁ T hTT₁ w.1 hW' hhol hsm hends
      (hd (min_le_left _ _))
    rw [← huniq ζ h0
      ((hT₃ T hTT₃ w ζ hrep (hd ((min_le_right _ _).trans (min_le_left _ _)))).1 hw₁)
      ((hT₄ T hTT₄ w ζ hrep (hd ((min_le_right _ _).trans (min_le_right _ _)))).1 hw₂) hsmall,
      hrep hq]
    exact hback q hq
  refine congrArg _ (Subtype.ext (eq_of_forall_stripPointIn fun s t => ?_))
  rw [apply_stripPointIn, apply_stripPointIn, ← key v hv hv₁ hv₂ _ ⟨s.2, mem_univ _⟩,
    key v' hv' hv₁' hv₂' _ ⟨s.2, mem_univ _⟩]

end FloerAnalysis.GLUA
