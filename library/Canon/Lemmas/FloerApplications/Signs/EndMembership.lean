/-
The section of a solution near two spliced pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FloerApplications.Signs.SplicedSign
import Canon.Lemmas.FloerAnalysis.GLUA.GluedExistence
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# Solutions near two spliced pieces

For long necks a solution of the glued joining that is uniformly near the splice of two pieces is,
in the glued chart, a zero of the spliced equation in the controlled ball around the spliced
section.

## Main results

* `FarFloer.Signs.exists_section_near_splicedSection`: the section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (glueJoining)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {a a' a'' : X}
  {L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S₁ S₂ : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}

/-- The representative of the zero of a piece is at most half the radius. -/
theorem norm_rep_sol_le (P : GLUA.Piece hW) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    ‖CR.rep P.sol q‖ ≤ P.coeff.radius / 2 :=
  GLUB.norm_rep_le_of_ae P.sol isOpen_univ (P.ae_norm_sol_le.mono fun _ h _ => h) q hq (mem_univ q)

/-- **The section of a solution near the splice.** -/
theorem exists_section_near_splicedSection (hp' : p ≠ ⊤)
    (hL₁ : IsStraightJoining Tα Tβ L₁ S₁) (hL₂ : IsStraightJoining Tα Tβ L₂ S₂)
    (hLL : L₁ S₁ = L₂ (-S₂))
    (h : GLUB.IsJoinedChart Tα Tβ a a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    {P₁ P₂ : GLUA.Piece hW} (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ L₁ r)
    (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ L₂ r) (hJ : GLUA.IsJoined P₁ P₂ R')
    (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁ q = Φ₁ (q, CR.rep P₁.sol q))
    (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂ q = Φ₂ (q, CR.rep P₂.sol q))
    {δ m M C : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hball : ∀ᶠ T in atTop, GLUA.IsControlledBall hW.jets
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
      (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M)
    (hfun : ∀ (T m' : ℝ) (w : TR.StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional P₁ P₂ T w‖ ≤ C * m') :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ {φ : WhitneyClass Tα Tβ a a''} (v : C(closedBall (0 : ℂ) 1, X)),
      v ∈ discs (glueJoining L₁ L₂ T) Tα Tβ a a'' φ →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v →
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v a a'' →
      (∀ s t, dist (GLUB.stripCurve id v s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
      ∃ η ∈ ball (GLUA.splicedSection P₁ P₂ T) δ,
        TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η v := by
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hb₁ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₁.sol q‖ ≤ r / 2 := fun q hq =>
    hc₁.radius_eq ▸ norm_rep_sol_le P₁ hq
  have hb₂ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₂.sol q‖ ≤ r / 2 := fun q hq =>
    hc₂.radius_eq ▸ norm_rep_sol_le P₂ hq
  obtain ⟨m', hm', hm'm, hm'r, hm'C⟩ : ∃ m' > 0,
      m' ≤ m ∧ m' ≤ r / 2 ∧ 2 * |M| * (|C| * m') < δ / 2 :=
    ⟨min (min m (r / 2)) (δ / 2 / (2 * |M| * |C| + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
      have h1 : min (min m (r / 2)) (δ / 2 / (2 * |M| * |C| + 1)) *
          (2 * |M| * |C| + 1) ≤ δ / 2 := by
        rw [← le_div_iff₀ (by positivity)]
        exact min_le_right _ _
      have h2 : 0 < min (min m (r / 2)) (δ / 2 / (2 * |M| * |C| + 1)) := by positivity
      nlinarith⟩
  obtain ⟨ε, hε, T₀, hT₀⟩ := GLUA.exists_dist_preSection_le
    (f₁ := GLUB.stripCurve id u₁) (f₂ := GLUB.stripCurve id u₂) h (show r / 2 < ρ by linarith)
    hb₁ hb₂
    (fun e he => (hf₁.exists_norm_le he).imp fun R₁ hR₁ q hq hqR =>
      (hR₁ q hq (hqR.trans (le_abs_self _))).1)
    (fun e he => (hf₂.exists_norm_le he).imp fun R₂ hR₂ q hq hqR =>
      (hR₂ q hq (by linarith [neg_le_abs q.2])).1)
    (fun s t => by
      show u₁ (GLUB.stripPointIn s t) = _
      rw [GLUB.apply_stripPointIn]
      exact hu₁ _ ⟨s.2, mem_univ _⟩)
    (fun s t => by
      show u₂ (GLUB.stripPointIn s t) = _
      rw [GLUB.apply_stripPointIn]
      exact hu₂ _ ⟨s.2, mem_univ _⟩) hm'
  have hlim : Tendsto (fun T => 2 * |M| * ‖(GLUA.spliceCoefficients GLUA.isTimeInvariant_strip
      P₁.coeff P₂.coeff T).op hW.jets (GLUA.splicedSection P₁ P₂ T)‖) atTop (𝓝 0) := by
    simpa using ((GLUA.tendsto_op_splicedSection GLUA.restrict_strip_eq_prod hp' hJ).norm.const_mul
      (2 * |M|))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hball, eventually_gt_atTop T₀, eventually_gt_atTop R,
    eventually_gt_atTop (|S₁| + |S₂|), hlim.eventually_lt_const (half_pos hδ)]
    with T hb hT hTR hTS hop φ v hv hsm hends hnear
  have hLT := isStraightJoining_glue hL₁ hL₂ hLL hTS
  have hpt : ∀ q ∈ HeegaardFloer.strip, (q, stripForm v q) ∈ GLUB.glueSet T R W₁ W₂ ∧
      GLUB.glueTime T Φ₁ Φ₂ (q, GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm v q)) = stripForm v q ∧
      ‖GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm v q) -
        GLUA.preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q‖ ≤ m' := fun q hq => by
    simpa [GLUB.stripCurve, GLUB.apply_stripPointIn] using
      hT₀ T hT (GLUB.stripCurve id v) hnear ⟨q.1, hq.1⟩ q.2
  have hval : ∀ q ∈ HeegaardFloer.strip, ‖GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm v q)‖ ≤ r := by
    intro q hq
    have hpre : ‖GLUA.preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q‖ ≤ r / 2 := by
      have hsh : ∀ c : ℝ, q + (0, c) ∈ HeegaardFloer.strip := fun c =>
        ⟨by simpa using hq.1, mem_univ _⟩
      rcases le_total q.2 0 with h0 | h0
      · exact ((GLUA.norm_preSection_sub_le T q).1 h0).1.trans (hb₁ _ (hsh T))
      · exact ((GLUA.norm_preSection_sub_le T q).2 h0).1.trans (hb₂ _ (hsh (-T)))
    exact (norm_le_norm_add_norm_sub' _ _).trans
      ((add_le_add hpre ((hpt q hq).2.2.trans hm'r)).trans_eq (by ring))
  obtain ⟨η, hη, hzero⟩ := exists_spliced_zero_of_disc (hW := hW) (τ := 0)
    (isPathJoining_of_isStraightJoining hLT) h hTR hr hc₁ hc₂
    (fun t ht => by simp [glueJoining, ht]) (fun t ht => by simp [glueJoining, not_le.2 ht])
    (by simpa using hv) (TR.contMDiffOn_stripForm_of_smooth hsm) hends
    fun q hq => ⟨(hpt q hq).1, hval q hq⟩
  have hrep : ∀ q ∈ HeegaardFloer.strip,
      ‖CR.rep (η - GLUA.splicedSection P₁ P₂ T) q‖ ≤ m' := fun q hq => by
    simp only [map_sub, Pi.sub_apply]
    rw [hη q hq, GLUB.rep_splicedSection P₁ P₂ T hq]
    exact (hpt q hq).2.2
  have hae : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      ‖hW.jets.val (η - GLUA.splicedSection P₁ P₂ T) q‖ ≤ m := by
    filter_upwards [hW.coeFn_jets (η - GLUA.splicedSection P₁ P₂ T),
      CR.rep_ae_eq (η - GLUA.splicedSection P₁ P₂ T), ae_restrict_mem CR.measurableSet_strip]
      with q hj hq hqS
    exact ((congrArg norm (hj.1.trans hq)).trans_le (hrep q hqS)).trans hm'm
  have hdist := hb.norm_sub_le_of_op_eq_zero η hae hzero
  have hlt : ‖η - GLUA.splicedSection P₁ P₂ T‖ < δ := by
    refine hdist.trans_lt (lt_of_le_of_lt (b := 2 * |M| * ‖(GLUA.spliceCoefficients
      GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets
        (GLUA.splicedSection P₁ P₂ T)‖ + 2 * |M| * (|C| * m')) ?_ (by linarith))
    rw [← mul_add]
    exact mul_le_mul (by linarith [le_abs_self M]) (add_le_add le_rfl ((hfun T m' _ hrep).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) hm'.le))) (by positivity) (by positivity)
  refine ⟨η, mem_ball_iff_norm.2 hlt, ⟨r, hr, fun q => ?_⟩, fun q hq => ?_⟩
  · by_cases hq : q ∈ HeegaardFloer.strip
    · rw [hη q hq]
      exact hval q hq
    · rw [CR.rep_of_notMem η hq, norm_zero]
      exact hr0.le
  · rw [hη q hq]
    exact (hpt q hq).2.1.symm

end FarFloer.Signs
