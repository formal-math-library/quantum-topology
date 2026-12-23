/-
The glued zeros of a triangle and a disc in joined charts.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleCoeff
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces
import Canon.Lemmas.FloerAnalysis.TRI.StripCoeffAlong
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedZeros

/-!
# Glued zeros in joined charts

A triangle and a disc in joined charts, for a family over the triangle that beyond a time is the
path of the disc, give joined pieces.  If the family is beyond the time the path read at a
parameter that only tends to that of the disc, as the turns of a family are, its coefficients in
the glued chart tend to the moved coefficients of the pieces as the neck grows.  So generic gluing
gives glued zeros.

## Main results

* `FloerAnalysis.IsJoinedTop.isJoinedPieces`: the pieces are joined.
* `FloerAnalysis.IsJoinedTop.eventually_glued_coefficients`: the glued coefficients.
* `FloerAnalysis.IsJoinedTop.hasGluedZeros`: the glued zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace Punctured

/-- Coefficients within a distance of the moved ones are within every larger distance. -/
theorem IsGluedCoefficients.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ}
    {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)] {P : ∀ k, PuncturedPiece R (hC k) p (G k)} {T : ℝ}
    {c : GLUB.Coefficients (puncturedMeasure (gluePunctures C T)) p V} {R₀ B δ δ' : ℝ}
    (h : IsGluedCoefficients P c R₀ B δ) (hle : δ ≤ δ') : IsGluedCoefficients P c R₀ B δ' :=
  ⟨h.radius_eq, h.bound_le, fun k => (h.near k).mono fun _ hx hk z hz => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx hk z hz
    exact ⟨h₁.trans hle, h₂.trans hle, h₃.trans hle,
      h₄.trans (mul_le_mul_of_nonneg_right hle (add_nonneg (norm_nonneg z)
      (indicator_nonneg (fun _ _ => zero_le_one) _)))⟩⟩

end Punctured

namespace IsJoinedTop

open Punctured
open GLUB (Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v z : X} {ρ R r R₀ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hR₀ : R < R₀)
  (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
  (hb₁ : ∀ q w, (P false).coeff.b q w =
    scaledZero (C false) (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))

include h hR₀ hC₁ hrad hb₁ in
/-- **The triangle and the disc are joined pieces.** -/
theorem isJoinedPieces (hp : 2 < p) (hp' : p ≠ ⊤) : IsJoinedPieces P R₀ where
  radius_eq := by rw [hrad, hrad]
  zero_end := by
    filter_upwards [ae_mem_puncturedStrip (C false)] with q hq ht
    rw [hC₁, puncturedStrip_zero] at hq
    have hV := h.fst.zero_mem hq
    rw [hb₁, scaledZero, triangleZero, GLUB.chartB_eq_zero (y := v)
      ((h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hV)).mdifferentiableAt
        (by simp)), smul_zero]
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (h.fst.isOpen_source.mem_nhds hV),
      (isOpen_lt continuous_const continuous_snd).mem_nhds (hR₀.trans_le ht)] with q' h₁ h₂
    exact h.fst.zero_pos q' h₁ h₂
  small k ε hε := by
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hε
    refine ⟨T, ?_⟩
    filter_upwards [ae_mem_puncturedStrip (C k), (P k).isStoredJets (P k).sol,
      rep_ae_eq (P k).sol] with q hq hs hr' ht
    rw [hs.1, hr']
    refine hT q hq (Or.inl (ht.trans ?_))
    cases k <;> simp [endHeight, le_abs_self, neg_le_abs]

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {S : Set U}
  {R' : ℝ} {Jc : U → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {σ₀ : ℝ → U} {τ : ℝ × ℝ → U}
  (hr : r < ρ)
  (hpar : TR.IsStripCoeff (univ : Set U) ρ R' (TR.chartLead Φ₂ Jc) (TR.chartZero Φ₂ Jc))
  (hS : IsCompact S) (hSc : Convex ℝ S) (hσ₀ : Continuous σ₀) (hσ₀S : ∀ s, σ₀ s ∈ S)
  (hσ₀K : ∀ s ∈ Icc (0 : ℝ) 1, Jc (σ₀ s) s = K s)
  (hτc : ContinuousOn τ (triangleStrip ∩ {q | R < q.2}))
  (hτS : ∀ q ∈ triangleStrip, R < q.2 → τ q ∈ S)
  (hτJ : ∀ q ∈ triangleStrip, R < q.2 → J (trianglePoint q) = Jc (τ q) q.1)
  (hτlim : ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → ‖τ q - σ₀ q.1‖ ≤ ε)
  (ha₁ : ∀ q w, (P false).coeff.a q w =
    triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
  (ha₂ : ∀ q w, (P true).coeff.a q w =
    TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
  (hb₂ : ∀ q w, (P true).coeff.b q w =
    scaledZero (C true) (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))

include h hR₀ hC₁ hC₂ hrad hb₁ hr hpar hS hSc hσ₀ hσ₀S hσ₀K hτc hτS hτJ hτlim ha₁ ha₂ hb₂

/-- **The glued coefficients** of the family in the glued chart tend to those of the pieces as the
neck grows, within one bound. -/
theorem eventually_glued_coefficients (hR' : max R' 0 ≤ R₀) :
    ∃ B, ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w) := by
  have hr0 : 0 < r := hrad true ▸ (P true).coeff.radius_pos
  obtain ⟨B, hB, hmk, hdist⟩ :=
    exists_coefficients_along p hpar hS hSc (subset_univ S) hr0 hr
  refine ⟨max (P false).coeff.bound B, fun δ hδ => ?_⟩
  obtain ⟨M, hM⟩ := hτlim (δ / (B + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * R₀), eventually_gt_atTop (2 * M)] with T hT hTM hN
  have hR := h.fst.time_nonneg
  -- the parameter along the disc moved back
  set κ : ℝ × ℝ → ℝ × ℝ := fun x =>
    ((projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ), max (x.2 + 2 * T) (T / 2)) with hκ
  have hκc : Continuous κ :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      ((continuous_snd.add continuous_const).max continuous_const)
  have hκm : ∀ x, κ x ∈ triangleStrip ∧ R < (κ x).2 ∧ M < (κ x).2 := fun x => by
    have : T / 2 ≤ (κ x).2 := le_max_right _ _
    exact ⟨⟨⟨(projIcc (0 : ℝ) 1 zero_le_one x.1).2, mem_univ _⟩, fun e => by
      rw [mem_singleton_iff.1 e] at this; simp only [Prod.snd_zero] at this; linarith⟩,
      by linarith, by linarith⟩
  have hσc : Continuous (τ ∘ κ) :=
    hτc.comp_continuous hκc fun x => ⟨(hκm x).1, (hκm x).2.1⟩
  have hproj : ∀ s ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s := fun s hs => by
    rw [projIcc_of_mem _ hs]
  obtain ⟨K₁, hK₁r, hK₁B, hK₁a, hK₁b, hK₁Da, hK₁Db⟩ :=
    hmk (τ ∘ κ) hσc fun x => hτS _ (hκm x).1 (hκm x).2.1
  obtain ⟨K₀, hK₀r, -, hK₀a, hK₀b, hK₀Da, hK₀Db⟩ :=
    hmk (fun x => σ₀ x.1) (hσ₀.comp continuous_fst) fun x => hσ₀S _
  have hsc : ∀ x, scale (∅ : Finset ℝ) x = 1 := fun x => by
    simp [scale, unscale, puncturedDensity]
  -- the moved coefficients of the family are near those of the disc
  obtain ⟨Q₁, hQ₁r, hQ₁B, hQ₁a, hQ₁b, hQ₁c⟩ : ∃ Q : Coefficients (puncturedMeasure (C true)) p
      (Fin d → ℂ), Q.radius = r ∧ Q.bound = B ∧
      (∀ x v, Q.a x v = TR.chartLead Φ₂ Jc x (τ (κ x), v)) ∧
      (∀ x v, Q.b x v = scaledZero (C true) (TR.chartZero Φ₂ Jc) x (τ (κ x), v)) ∧
      ∀ᵐ x ∂puncturedMeasure (C true), ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
        ‖Q.a x z - (P true).coeff.a x z‖ ≤ δ ∧ ‖Q.Da x z - (P true).coeff.Da x z‖ ≤ δ ∧
          ‖Q.Db x z - (P true).coeff.Db x z‖ ≤ δ ∧
          ‖Q.b x z - (P true).coeff.b x z‖ ≤
            δ * (‖z‖ + (core (C true) R₀).indicator 1 x) := by
    suffices key : ∀ (C' : Finset ℝ), C' = ∅ → ∀ c : Coefficients (puncturedMeasure C') p
        (Fin d → ℂ), c.radius = r →
        (∀ q w, c.a q w = TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) →
        (∀ q w, c.b q w =
          scaledZero C' (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) →
        ∃ Q : Coefficients (puncturedMeasure C') p (Fin d → ℂ), Q.radius = r ∧ Q.bound = B ∧
          (∀ x v, Q.a x v = TR.chartLead Φ₂ Jc x (τ (κ x), v)) ∧
          (∀ x v, Q.b x v = scaledZero C' (TR.chartZero Φ₂ Jc) x (τ (κ x), v)) ∧
          ∀ᵐ x ∂puncturedMeasure C', ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
            ‖Q.a x z - c.a x z‖ ≤ δ ∧ ‖Q.Da x z - c.Da x z‖ ≤ δ ∧ ‖Q.Db x z - c.Db x z‖ ≤ δ ∧
              ‖Q.b x z - c.b x z‖ ≤ δ * (‖z‖ + (core C' R₀).indicator 1 x) from
      key (C true) hC₂ (P true).coeff (hrad true) ha₂ hb₂
    rintro C' rfl c hcr hca hcb
    refine ⟨K₁, hK₁r, hK₁B, hK₁a, hK₁b, ?_⟩
    filter_upwards [ae_mem_puncturedStrip ∅, c.ae_hasFDeriv_a, c.ae_hasFDeriv_b, K₀.ae_hasFDeriv_a,
      K₀.ae_hasFDeriv_b] with x hx da db da₀ db₀ z hz
    have hxs : x ∈ strip := puncturedStrip_subset hx
    have hJK : Jc (σ₀ x.1) x.1 = K x.1 := hσ₀K _ hxs.1
    have ea : ∀ v, c.a x v = K₀.a x v := fun v => by
      rw [hca, hK₀a]
      simp [TR.chartLead, GLUB.chartA, GLUB.flatPath, hJK]
    have eb : ∀ v, c.b x v = K₀.b x v := fun v => by
      rw [hcb, hK₀b]
      simp [scaledZero, TR.chartZero, GLUB.chartB, GLUB.flatPath, hJK]
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : Fin d → ℂ) r) z :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        ((nonempty_ball.2 hr0).mono ball_subset_interior_closedBall) z hz
    have eDa : c.Da x z = K₀.Da x z := by
      have d₀ := da₀ z (hK₀r.symm ▸ hz)
      have d₁ := da z (hcr.symm ▸ hz)
      rw [hK₀r] at d₀
      rw [hcr] at d₁
      exact hu.eq d₁ (d₀.congr (fun w _ => ea w) (ea z))
    have eDb : c.Db x z = K₀.Db x z := by
      have d₀ := db₀ z (hK₀r.symm ▸ hz)
      have d₁ := db z (hcr.symm ▸ hz)
      rw [hK₀r] at d₀
      rw [hcr] at d₁
      exact hu.eq d₁ (d₀.congr (fun w _ => eb w) (eb z))
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdist x hxs _ (hτS _ (hκm x).1 (hκm x).2.1) _ (hσ₀S x.1) z hz
    have hle : B * ‖τ (κ x) - σ₀ x.1‖ ≤ δ := by
      have := hM _ (hκm x).1 (hκm x).2.2
      rw [show (κ x).1 = x.1 from hproj _ hxs.1] at this
      refine (mul_le_mul_of_nonneg_left this hB).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [ea, eDa, eDb, eb, hK₁a, hK₁b, hK₁Da, hK₁Db, hK₀a, hK₀b, hK₀Da, hK₀Db]
    simp only [scaledZero, hsc, one_smul]
    refine ⟨h₁.trans hle, h₂.trans hle, h₃.trans hle,
      (h₄.trans (mul_le_mul hle ?_ (add_nonneg (norm_nonneg z)
        (indicator_nonneg (fun _ _ => zero_le_one) _)) hδ.le))⟩
    refine add_le_add le_rfl ?_
    refine indicator_le_indicator_of_subset (f := (1 : ℝ × ℝ → ℝ)) (fun y hy => ?_)
      (fun _ => zero_le_one) x
    exact ⟨⟨hy.1.1, abs_le.1 ((abs_le.2 hy.1.2).trans hR')⟩, by simp⟩
  set C' := gluePunctures C T
  have hs : ∀ k t q, scaleRatio (C k) C' t q * scale (C k) (moveTime t q) = scale C' q :=
    fun k t q => by
      rw [scaleRatio, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one]
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients_near P hN R₀ δ
    (fun k => match k with | false => (P false).coeff | true => Q₁)
    (fun k => by cases k; exacts [rfl, hQ₁r.trans (hrad true).symm]) (by rw [hrad, hrad])
    (fun q w => triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
    (fun q w => scaledZero C'
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
    (fun k => by
      filter_upwards [ae_mem_puncturedStrip C'] with q hq hside w hw
      rw [puncturedStrip_glue hC₁ hC₂ T] at hq
      rw [hrad] at hw
      have hball : w ∈ ball (0 : Fin d → ℂ) ρ :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr)
      cases k
      · have ht : q.2 < 2 * T - R := by
          simp only [neckSide, cond_false, mem_Iic] at hside
          linarith
        obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_left
          (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hq ht (a := (0, w)) hball
        have hm : moveTime (glueShift T false) q = q := by simp [moveTime, glueShift]
        simp only [scaledZero]
        rw [ha₁, hb₁, hm, e₁, e₂, scaledZero, smul_smul, ← hs false (glueShift T false) q, hm]
        exact ⟨rfl, rfl⟩
      · simp only [neckSide, cond_true, mem_Ici] at hside
        have ht : R < q.2 := by linarith
        have hm : moveTime (glueShift T true) q = q + (0, -(2 * T)) := by
          ext <;> simp [moveTime, glueShift, sub_eq_add_neg]
        have hκq : κ (q + (0, -(2 * T))) = q := by
          rw [hκ]
          ext
          · simpa using hproj _ hq.1.1
          · simp only [Prod.snd_add, neg_add_cancel_right]
            exact max_eq_left (by linarith)
        have hmV : (q + (0, -(2 * T)), w) ∈ V₂ :=
          h.snd.subset_source ⟨⟨by simpa using hq.1.1, mem_univ _⟩, hball⟩
        obtain ⟨e₁, e₂⟩ := h.coefficients_right (T := T) (fun _ => J (trianglePoint q))
          (q := (q, w)) ht hmV
        simp only [scaledZero, triangleLead, triangleZero]
        rw [hQ₁a, hQ₁b, hm, hκq, e₁, e₂, scaledZero, smul_smul,
          ← hs true (glueShift T true) q, hm]
        constructor <;>
          simp [TR.chartLead, TR.chartZero, GLUB.chartA, GLUB.chartB, GLUB.flatPath,
            hτJ q hq ht, C'])
    (fun k => by
      cases k
      · refine Eventually.of_forall fun x z _ => ?_
        simp only [sub_self]
        have h0 : 0 ≤ δ * (‖z‖ + (core (C false) R₀).indicator 1 x) :=
          mul_nonneg hδ.le (add_nonneg (norm_nonneg z)
            (indicator_nonneg (fun _ _ => zero_le_one) _))
        exact ⟨norm_zero.trans_le hδ.le,
          (norm_zero (E := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).trans_le hδ.le,
          norm_zero.trans_le hδ.le, norm_zero.trans_le h0⟩
      · exact hQ₁c.mono fun x hx z hz => hx z (hrad true ▸ hz))
  refine ⟨c, ⟨hc.radius_eq, hc.bound_le.trans ?_, hc.near⟩, fun q w => by rw [hca],
    fun q w => by rw [hcb]⟩
  exact max_le_max le_rfl hQ₁B.le

/-- **Glued zeros.**  A triangle and a disc that are pieces in joined charts have glued zeros for
the family. -/
theorem hasGluedZeros [∀ k, CompleteSpace (G k)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : ∀ k, (P k).IsNondegenerate) (hR' : max R' 0 ≤ R₀) :
    HasGluedZeros P Φ₁ Φ₂ J := by
  obtain ⟨B, hB⟩ := h.eventually_glued_coefficients hR₀ hC₁ hC₂ hrad hb₁ hr hpar hS hSc hσ₀ hσ₀S
    hσ₀K hτc hτS hτJ hτlim ha₁ ha₂ hb₂ hR'
  exact hasGluedZeros_of_coefficients hp hp' hrad
    (exists_glued_zero P hp'
      (isClosed_stripBoundarySpace hp hp' (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
        fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      (h.isJoinedPieces hR₀ hC₁ hrad hb₁ hp hp') hreg B)
    hB hC₁ hC₂

end IsJoinedTop

end FloerAnalysis
