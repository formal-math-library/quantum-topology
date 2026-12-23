/-
Zeros of the band equation as rectangles of nearby heights.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWeak
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts
import Canon.Lemmas.FloerAnalysis.TRI.VerticalChange

/-!
# Zeros of the band equation

The inverse of the translation in the band carries the band equation `λ ξ_s + a ξ_t + b = 0` into
`v_s + a v_t + b / λ = 0`, a quasilinear Cauchy-Riemann equation, so a zero is smooth inside.
Moved by the translation, a small zero is read from a rectangle of height `h + δ` with the four
vertices of the chart family, which is holomorphic inside.

## Main results

* `FloerAnalysis.exists_bandInverse`: the inverse of the translation.
* `FloerAnalysis.contDiffOn_rep_of_band_zero`: a zero is smooth inside and solves the equation.
* `FloerAnalysis.IsRectangleChart.exists_rectangle_of_band_zero`: it is a rectangle.
* `FloerAnalysis.IsRectangleChart.exists_smoothRectangle_of_band_zero`: a holomorphic one, given
  regularity at the edges.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections IsPuncturedCoeff rep scale unscale)

variable {h δ : ℝ}

/-- **The inverse of the translation**, smooth and of derivative bounded below. -/
theorem exists_bandInverse (hh : 0 < h) (hδ : |δ| < bandRadius h) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ StrictMono ψ ∧ Tendsto ψ atTop atTop ∧ Tendsto ψ atBot atBot ∧
      (∀ t, ψ (t + δ * rectangleBandWeight h t) = t) ∧ (∀ t, ψ t + δ * rectangleBandWeight h (ψ t) = t) ∧
      (∀ t, deriv ψ t = (bandSpeed h δ (ψ t))⁻¹) ∧ ∃ m > 0, ∀ t, m ≤ deriv ψ t := by
  set φ : ℝ → ℝ := fun t => t + δ * rectangleBandWeight h t with hφ
  have hs : ContDiff ℝ ∞ φ := contDiff_id.add (contDiff_const.mul contDiff_bandWeight)
  have hd : ∀ t, HasDerivAt φ (bandSpeed h δ t) t := fun t =>
    (hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
      t).hasDerivAt.const_mul δ)
  have hne : ∀ t, bandSpeed h δ t ≠ 0 := fun t =>
    (lt_of_lt_of_le one_half_pos (half_le_bandSpeed hh hδ t)).ne'
  have hm := strictMono_bandPoint_snd hh hδ
  have hfix : ∀ t, t ≤ h / 4 ∨ 3 * h ≤ t → φ t = t := fun t ht => by
    simp [hφ, bandWeight_eq_zero hh ht]
  have htop : Tendsto φ atTop atTop := tendsto_id.congr'
    ((eventually_ge_atTop (3 * h)).mono fun t ht => (hfix t (Or.inr ht)).symm)
  have hbot : Tendsto φ atBot atBot := tendsto_id.congr'
    ((eventually_le_atBot (h / 4)).mono fun t ht => (hfix t (Or.inl ht)).symm)
  let e := hm.orderIsoOfSurjective φ (hs.continuous.surjective htop hbot)
  let E := e.toHomeomorph
  have hψ : ∀ t, HasDerivAt E.symm (bandSpeed h δ (E.symm t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (hd _) (hne _)
      (Eventually.of_forall E.apply_symm_apply)
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_bandWeight hh
  refine ⟨E.symm, E.contDiff_symm_deriv hne hd hs, e.symm.strictMono, e.symm.tendsto_atTop,
    e.symm.tendsto_atBot, E.symm_apply_apply, E.apply_symm_apply, fun t => (hψ t).deriv,
    (1 + |δ| * B)⁻¹, by positivity, fun t => ?_⟩
  rw [(hψ t).deriv]
  refine inv_anti₀ (lt_of_lt_of_le one_half_pos (half_le_bandSpeed hh hδ _)) ?_
  have hle : |δ * deriv (rectangleBandWeight h) (E.symm t)| ≤ |δ| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg δ)
  rw [bandSpeed]
  linarith [le_abs_self (δ * deriv (rectangleBandWeight h) (E.symm t))]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}
  {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {U : Set (P × ℝ)} {ρ R₀ : ℝ} {c : P} {ξ : PuncturedSections d hC p}

/-- **Interior regularity of a zero with a stretched time.**  A section with values in a smaller
ball that solves `φ' ξ_s + a ξ_t + b = 0` almost everywhere is smooth in the open strip and solves
it there in classical derivatives. -/
theorem contDiffOn_rep_of_stretched_zero {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {a : TR.LeadCoeff d Q} {b : TR.ZeroCoeff d Q} (hp : 2 < p) (hp' : p ≠ ⊤)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ t, 0 < deriv φ t)
    (hψφ : ∀ t, ψ (φ t) = t) (hφψ : ∀ t, φ (ψ t) = t) {m : ℝ} (hm : 0 < m)
    (hψm : ∀ t, m ≤ deriv ψ t) (hab : IsPuncturedCoeff C U ρ R₀ a b) {c : Q} (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r)
    (h0 : ∀ᵐ x ∂puncturedMeasure C,
      deriv φ x.2 • (unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1) +
        a x (c, rep ξ x) (unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2) +
        b x (c, rep ξ x) = 0) :
    ContDiffOn ℝ ∞ (rep ξ) openStrip ∧ ∀ x ∈ openStrip,
      deriv φ x.2 • fderiv ℝ (rep ξ) x (1, 0) + a x (c, rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) +
        b x (c, rep ξ x) = 0 := by
  obtain ⟨r, hrρ, hr⟩ := hξ
  have key : ∀ x ∈ openStrip, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ (rep ξ) O ∧
      deriv φ x.2 • fderiv ℝ (rep ξ) x (1, 0) + a x (c, rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) +
        b x (c, rep ξ x) = 0 := by
    intro x hx
    obtain ⟨O, hO, hxO, hOs, ⟨hws, hms⟩, hwt, hmt⟩ := Punctured.exists_hasWeakPartial_rep ξ hx
    have hOS : O ⊆ Punctured.puncturedStrip C :=
      hOs.trans Punctured.openStrip_subset_puncturedStrip
    have hmap : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2))
        (O ×ˢ ball (0 : Fin d → ℂ) ρ) (Punctured.puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
      fun q hq => ⟨hOS hq.1, hc, hq.2⟩
    have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    obtain ⟨hsm, heq⟩ := contDiffOn_of_weak_stretched (a := fun q => a q.1 (c, q.2))
      (b := fun q => b q.1 (c, q.2)) hp hp' hφ hψ hpos hψφ hφψ hm hψm hO isOpen_ball
      (hab.contDiffOn_lead.comp hι.contDiffOn hmap) (hab.contDiffOn_zero.comp hι.contDiffOn hmap)
      (fun q hq w => hab.sq_lead q.1 (hOS hq.1) (c, q.2) ⟨hc, hq.2⟩ w)
      ((Punctured.continuousOn_rep ξ).mono hOS)
      (fun z _ => mem_ball_zero_iff.2 ((hr z).trans_lt hrρ)) hms hmt hws hwt
      (ae_restrict_of_ae_restrict_of_subset (hOS.trans Punctured.puncturedStrip_subset)
        ((Punctured.restrict_strip_absolutelyContinuous C).ae_le h0))
    exact ⟨O, hO, hxO, hsm, heq x hxO⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨O, hO, hxO, hsm, -⟩ := key x hx
    exact (hsm.contDiffAt (hO.mem_nhds hxO)).contDiffWithinAt
  · obtain ⟨O, -, -, -, heq⟩ := key x hx
    exact heq

/-- **Interior regularity of a zero of the band equation.**  It is smooth in the open strip and
solves the equation there in classical derivatives. -/
theorem contDiffOn_rep_of_band_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hh : 0 < h)
    (hδ : |δ| < bandRadius h)
    (hab : IsPuncturedCoeff C U ρ R₀ (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hc : (c, δ) ∈ U) (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r)
    (h0 : rectangleEquation h Φ J ((c, δ), ξ) = 0) :
    ContDiffOn ℝ ∞ (rep ξ) openStrip ∧ ∀ x ∈ openStrip,
      bandSpeed h δ x.2 • fderiv ℝ (rep ξ) x (1, 0) +
        rectangleLead h Φ J x ((c, δ), rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) +
        rectangleZero h Φ J x ((c, δ), rep ξ x) = 0 := by
  obtain ⟨ψ, hψ, -, -, -, hψφ, hφψ, -, m, hm, hmψ⟩ := exists_bandInverse hh hδ
  obtain ⟨r, hrρ, hr⟩ := hξ
  set φ : ℝ → ℝ := fun t => t + δ * rectangleBandWeight h t
  have hφs : ContDiff ℝ ∞ φ := contDiff_id.add (contDiff_const.mul contDiff_bandWeight)
  have hφd : ∀ t, deriv φ t = bandSpeed h δ t := fun t =>
    ((hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
      t).hasDerivAt.const_mul δ)).deriv
  have hpos : ∀ t, 0 < deriv φ t := fun t => by
    rw [hφd]; exact lt_of_lt_of_le one_half_pos (half_le_bandSpeed hh hδ t)
  have hval := (fderiv_rectangleEquation_ae hp hp' hh hab hc ⟨r, hrρ, hr⟩).1
  rw [h0] at hval
  have hae : ∀ᵐ x ∂puncturedMeasure C,
      deriv φ x.2 • (unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1) +
        rectangleLead h Φ J x ((c, δ), rep ξ x)
          (unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2) +
        rectangleZero h Φ J x ((c, δ), rep ξ x) = 0 := by
    filter_upwards [hval, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C),
      Punctured.rep_ae_eq ξ] with x h₁ h₂ h₃
    have h₄ := congrArg (fun w => unscale C x • w) (h₁.symm.trans h₂)
    have hσ : unscale C x * scale C x = 1 := by
      rw [mul_comm]; exact (Punctured.scale_spec C x).2.2
    simp only [bandExpr, TR.jetExpr, Punctured.scaledZero, Pi.zero_apply, smul_zero, smul_add,
      smul_smul, hσ, one_smul, h₃] at h₄
    simp only [hφd, bandSpeed, map_smul]
    linear_combination (norm := module) h₄
  obtain ⟨hsm, heq⟩ :=
    contDiffOn_rep_of_stretched_zero hp hp' hφs hψ hpos hψφ hφψ hm hmψ hab hc ⟨r, hrρ, hr⟩ hae
  exact ⟨hsm, fun x hx => hφd x.2 ▸ heq x hx⟩

namespace IsRectangleChart

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X}
  {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {R : ℝ}
  (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : PuncturedSections d hC p}
  {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

include H

/-- The four vertices lie in the two subsets meeting there. -/
theorem vertices_mem : x ∈ Ta ∩ Tb ∧ y ∈ Tb ∩ Tc ∧ z ∈ Tc ∩ Td ∧ v ∈ Ta ∩ Td := by
  have hh := H.height_pos
  have hR := H.time_nonneg
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self H.radius_pos
  have hreal : (0 : Fin d → ℂ) ∈ realVectors d := fun k => by simp
  obtain ⟨ε, hε, hdeep⟩ := exists_deep_at (h := h) R
  set τ := min (ε / 2) (h / 2)
  have hτ : 0 < τ := lt_min (half_pos hε) (half_pos hh)
  have hτε : τ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hτh : τ < h := (min_le_right _ _).trans_lt (half_lt_self hh)
  set t := max R h + 1
  have ht : R < t ∧ h < t := by constructor <;> linarith [le_max_left R h, le_max_right R h]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, r ≠ 0 → r ≠ h → ((s, r) : ℝ × ℝ) ∈ rectangleStrip h :=
    fun s hs r e e' => mem_rectangleStrip.2 ⟨hs, fun _ => ⟨e, e'⟩⟩
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have horig : ∀ r : ℝ, |r| = τ → r ≠ h → Φ ((0, r), 0) = y := fun r hr hr' => by
    have hm := hS 0 z01 r (fun e => by simp [e] at hr; linarith) hr'
    refine H.zero_origin _ hm ?_
    rw [← cornerCoordAt_eq, cornerCoordAt_zero]
    exact (hdeep _ hm).1 (by simpa [Prod.norm_def, hr] using ⟨hε, hτε⟩)
  have hheight : ∀ r : ℝ, |r - h| = τ → r ≠ 0 → Φ ((0, r), 0) = z := fun r hr hr' => by
    have hm := hS 0 z01 r hr' (fun e => by simp [e] at hr; linarith)
    refine H.zero_height _ hm ?_
    rw [← cornerCoordAt_eq]
    exact (hdeep _ hm).2 (by simpa [Prod.norm_def, ← sub_eq_add_neg, hr] using ⟨hε, hτε⟩)
  have hm₁ : ∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, -t), 0) = x := fun s hs =>
    H.zero_neg _ (H.zero_mem (hS s hs _ (by linarith) (by linarith))) (neg_lt_neg ht.1)
  have hm₂ : ∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t), 0) = v := fun s hs =>
    H.zero_pos _ (H.zero_mem (hS s hs _ (by linarith) (by linarith))) ht.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hm₁ 1 o01 ▸ (H.edge_one _ _ h0).2 hreal
  · exact hm₁ 0 z01 ▸ (H.edge_lower _ (by linarith) _ h0).2 hreal
  · exact horig (-τ) (by rw [abs_neg, abs_of_pos hτ]) (by linarith) ▸
      (H.edge_lower _ (by linarith) _ h0).2 hreal
  · exact horig τ (abs_of_pos hτ) hτh.ne ▸ (H.edge_middle _ hτ hτh _ h0).2 hreal
  · exact hheight (h - τ) (by simp [abs_of_pos hτ]) (by linarith) ▸
      (H.edge_middle _ (by linarith) (by linarith) _ h0).2 hreal
  · exact hheight (h + τ) (by simp [abs_of_pos hτ]) (by linarith) ▸
      (H.edge_upper _ (by linarith) _ h0).2 hreal
  · exact hm₂ 1 o01 ▸ (H.edge_one _ _ h0).2 hreal
  · exact hm₂ 0 z01 ▸ (H.edge_upper _ ht.2 _ h0).2 hreal

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- **The rectangle of a band section.**  A small section, moved by the translation, is read from
a rectangle of the nearby height with the four vertices of the family. -/
theorem exists_rectangle_of_bandSection (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : |δ| < bandRadius h)
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) :
    ∃ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) Ta Tb Tc Td x y z v) u ∧
        IsBandSection h Φ ρ δ (rep ξ) u := by
  have hh := H.height_pos
  have hk : 0 < h + δ := by linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1]
  obtain ⟨r, hrρ, hr⟩ := hξ
  obtain ⟨ψ, hψ, hψm, hψt, hψb, hψφ, hφψ, -, -⟩ := exists_bandInverse hh hδ
  set Q : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ψ q.2)
  have hQc : Continuous Q := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  have hψ0 : ψ 0 = 0 := by
    simpa [bandWeight_eq_zero hh (t := 0) (Or.inl (by linarith))] using hψφ 0
  have hψh : ψ (h + δ) = h := by
    simpa [bandWeight_eq_one hh (t := h) ⟨by linarith, by linarith⟩] using hψφ h
  set S : Set (ℝ × ℝ) := {q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h + δ)}
  have hSQ : MapsTo Q S (rectangleStrip h) := fun ⟨s, t⟩ hq =>
    mem_rectangleStrip.2 ⟨hq.1.1, fun hs => ⟨fun e => hq.2.1 (Prod.ext hs (hψm.injective
      (e.trans hψ0.symm))), fun e => hq.2.2 (Prod.ext hs (hψm.injective (e.trans hψh.symm)))⟩⟩
  set F : ℝ × ℝ → X := fun q => Φ (q, rep ξ q)
  have hball : ∀ q, rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)
  have hF : ContinuousOn F (rectangleStrip h) :=
    H.contMDiffOn.continuousOn.comp (continuousOn_id.prodMk
      (rectangleStrip_eq h ▸ Punctured.continuousOn_rep ξ)) fun q hq =>
        H.subset_source ⟨hq, hball q⟩
  have hlim : ∀ (l : Filter (ℝ × ℝ)) (w : X), (∀ᶠ q in l, q ∈ rectangleStrip h ∧ Φ (q, 0) = w) →
      (∀ K : ℝ, ∀ᶠ q in l, K ≤ |q.2| ∨ ∃ a ∈ ({0, h} : Finset ℝ),
        cornerSize a (Complex.equivRealProdCLM.symm q) ≤ Real.exp (-(2 * π * K))) →
      Tendsto F l (𝓝 w) := fun l w hl hend => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η, hη, hd⟩ := H.exists_dist_chart_le (half_lt_self H.radius_pos) (half_pos hε)
    have hm : 0 < min η (ρ / 2) := lt_min hη (half_pos H.radius_pos)
    obtain ⟨K, hK⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ (half_pos hm)
    filter_upwards [hl, hend K] with q hq hq'
    have hle := hK q (rectangleStrip_eq h ▸ hq.1) hq'
    rw [← hq.2]
    refine (hd q hq.1 _ (mem_closedBall_zero_iff.2 ?_) 0
      (mem_closedBall_self (half_pos H.radius_pos).le) ?_).trans_lt (half_lt_self hε)
    · linarith [min_le_right η (ρ / 2)]
    · rw [dist_zero_right]
      linarith [min_le_left η (ρ / 2)]
  obtain ⟨ε, hε, hdeep⟩ := exists_deep_at (h := h) R
  have hpunct : ∀ a ∈ ({0, h} : Finset ℝ), ∀ w : X,
      (∀ q ∈ rectangleStrip h, ‖q + (0, -a)‖ < ε → Φ (q, 0) = w) →
      Tendsto F (𝓝[rectangleStrip h] (0, a)) (𝓝 w) := fun a ha w hw => by
    refine hlim _ w ?_ fun K => ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds ((0 : ℝ), a) hε)] with q hq hq'
      refine ⟨hq, hw q hq ?_⟩
      rwa [show q + (0, -a) = q - (0, a) by ext <;> simp [sub_eq_add_neg], ← dist_eq_norm]
    · have h0 : cornerSize a (Complex.equivRealProdCLM.symm ((0 : ℝ), a)) = 0 := by
        rw [cornerSize_eq_zero_iff (by simp [Complex.equivRealProdCLM_symm_apply])]
        simp [Complex.equivRealProdCLM_symm_apply]
      exact eventually_nhdsWithin_of_eventually_nhds
        ((((contDiff_cornerSize a).continuous.tendsto _).eventually
          (eventually_le_nhds (by rw [h0]; exact Real.exp_pos _))).mono
            fun q hq => Or.inr ⟨a, ha, hq⟩)
  have hwin : ∀ c' c : ℝ, ψ c' = c →
      Tendsto Q (𝓝[S] (0, c')) (𝓝[rectangleStrip h] (0, c)) := fun c' c e =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hQc.tendsto' _ _ (by simp [Q, e])).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hSQ)
  obtain ⟨hvx, hvy, hvz, hvv⟩ := H.vertices_mem
  have hreal : ∀ q : ℝ × ℝ, q.1 = 0 ∨ q.1 = 1 → rep ξ q ∈ realVectors d := fun q hq =>
    Punctured.rep_mem_edge ξ hq
  have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) GLUB.stripTop atTop :=
    tendsto_comap.mono_left inf_le_left
  have hsnd' : Tendsto (fun q : ℝ × ℝ => q.2) GLUB.stripBot atBot :=
    tendsto_comap.mono_left inf_le_left
  have hstrip : ∀ᶠ q : ℝ × ℝ in GLUB.stripTop, q ∈ strip := mem_inf_of_right (mem_principal_self _)
  have hstrip' : ∀ᶠ q : ℝ × ℝ in GLUB.stripBot, q ∈ strip :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨u, hu, hform⟩ := exists_rectangle_of_strip hk (f := fun q => F (Q q))
    (hF.comp hQc.continuousOn hSQ)
    (hlim (map Q GLUB.stripBot) x (eventually_map.2 (by
      filter_upwards [hstrip', (hψb.comp hsnd').eventually (eventually_lt_atBot (-(R + h)))]
        with q hq hlt
      have hlt' : ψ q.2 < -(R + h) := hlt
      have hm : Q q ∈ rectangleStrip h := mem_rectangleStrip.2
        ⟨hq.1, fun _ => by constructor <;> linarith [H.time_nonneg]⟩
      exact ⟨hm, H.zero_neg _ (H.zero_mem hm) (show ψ q.2 < -R by linarith)⟩))
      fun K => eventually_map.2 ((((tendsto_abs_atBot_atTop.comp hψb).comp hsnd').eventually
        (eventually_ge_atTop K)).mono fun q hq => Or.inl hq))
    (hlim (map Q GLUB.stripTop) v (eventually_map.2 (by
      filter_upwards [hstrip, (hψt.comp hsnd).eventually (eventually_gt_atTop (R + h))]
        with q hq hlt
      have hlt' : R + h < ψ q.2 := hlt
      have hm : Q q ∈ rectangleStrip h := mem_rectangleStrip.2
        ⟨hq.1, fun _ => by constructor <;> linarith [H.time_nonneg]⟩
      exact ⟨hm, H.zero_pos _ (H.zero_mem hm) (show R < ψ q.2 by linarith)⟩))
      fun K => eventually_map.2 ((((tendsto_abs_atTop_atTop.comp hψt).comp hsnd).eventually
        (eventually_ge_atTop K)).mono fun q hq => Or.inl hq))
    ((hpunct 0 (by simp) y fun q hq hd => H.zero_origin q hq (by
        rw [← cornerCoordAt_eq, cornerCoordAt_zero]
        exact (hdeep q hq).1 (by simpa [Prod.mk_zero_zero] using hd))).comp (hwin 0 0 hψ0))
    ((hpunct h (by simp) z fun q hq hd => H.zero_height q hq (by
        rw [← cornerCoordAt_eq]
        exact (hdeep q hq).2 hd)).comp (hwin _ _ hψh))
    (fun t => (H.edge_one _ _ (hball _)).2 (hreal _ (Or.inr rfl)))
    (fun t ht => (H.edge_lower _ (hψ0 ▸ hψm ht) _ (hball _)).2 (hreal _ (Or.inl rfl)))
    (fun t ht ht' => (H.edge_middle _ (hψ0 ▸ hψm ht) (hψh ▸ hψm ht') _ (hball _)).2
      (hreal _ (Or.inl rfl)))
    (fun t ht => (H.edge_upper _ (hψh ▸ hψm ht) _ (hball _)).2 (hreal _ (Or.inl rfl)))
    hvx hvy hvz hvv
  refine ⟨u, hu, ⟨r, hrρ, fun q _ => hr q⟩, fun q hq => ?_⟩
  have hm := bandPoint_mem_rectangleStrip hh hδ hq
  have hQP : Q (bandPoint h δ q) = q := Prod.ext rfl (hψφ q.2)
  rw [hform _ ⟨hm.1, fun e => hm.2 (Or.inl e), fun e => hm.2 (Or.inr (mem_singleton_iff.2 e))⟩]
  show F (Q (bandPoint h δ q)) = Φ (q, rep ξ q)
  rw [hQP]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {U : Set (P × ℝ)} {R₀ : ℝ} {c : P}

/-- **A zero of the band equation is a rectangle of the nearby height**, smooth and holomorphic
inside. -/
theorem exists_rectangle_of_band_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : |δ| < bandRadius h)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R₀ (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hc : (c, δ) ∈ U)
    (hsq : ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X) (ζ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c (h + δ, w) q (J c (h + δ, w) q ζ) = -ζ)
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) (h0 : rectangleEquation h Φ J ((c, δ), ξ) = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) Ta Tb Tc Td x y z v) u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w Complex.I =
          J c (h + δ, w) (diskExtension u w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w (1 : ℂ))) ∧
      IsBandSection h Φ ρ δ (rep ξ) u := by
  have hh := H.height_pos
  obtain ⟨hsm, heq⟩ := contDiffOn_rep_of_band_zero hp hp' hh hδ hab hc hξ h0
  obtain ⟨u, hu, hband⟩ := H.exists_rectangle_of_bandSection hp hp' hδ hξ
  obtain ⟨ψ, hψ, -, -, -, -, hφψ, hψd, -⟩ := exists_bandInverse hh hδ
  obtain ⟨r, hrρ, hr⟩ := hξ
  set Q : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ψ q.2)
  have hPQ : ∀ q, bandPoint h δ (Q q) = q := fun q => Prod.ext rfl (hφψ q.2)
  have hQo : MapsTo Q openStrip openStrip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hV : ∀ q ∈ openStrip, (q, rep ξ q) ∈ V := fun q hq =>
    H.subset_source ⟨openStrip_subset_rectangleStrip h hq,
      mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)⟩
  have hFd : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a => Φ (a, rep ξ a)) q := fun q hq =>
    (H.contMDiffOn.contMDiffAt (H.isOpen_source.mem_nhds (hV q hq))).comp q
      (contMDiffAt_id.prodMk_space (hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).contMDiffAt)
  have hform : ∀ q ∈ openStrip, stripForm u q = Φ (Q q, rep ξ (Q q)) := fun q hq => by
    have hband' := hband.2 (Q q) (openStrip_subset_rectangleStrip h (hQo hq))
    rwa [hPQ] at hband'
  have hev : ∀ q ∈ openStrip, stripForm u =ᶠ[𝓝 q] fun a => Φ (Q a, rep ξ (Q a)) :=
    fun q hq => eventually_of_mem (isOpen_openStrip.mem_nhds hq) hform
  have hS : openStrip ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) = openStrip :=
    inter_eq_left.2 (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hsol : IsStripSolution Tb Ta
      (fun q : ℝ × ℝ => J c (h + δ, discChart 1 (q.1 + q.2 * Complex.I)))
      openStrip (cornerForm 1 (diskExtension u)) := by
    rw [← stripForm_eq_cornerForm]
    refine ⟨isOpen_openStrip, ?_, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hS]
      intro q hq
      exact (((hFd (Q q) (hQo hq)).comp q
        (contDiff_fst.prodMk (hψ.comp contDiff_snd)).contMDiff.contMDiffAt).congr_of_eventuallyEq
          (hev q hq)).contMDiffWithinAt
    · have hq' : q ∈ openStrip := hq.1
      set a := Q q with ha
      have hao : a ∈ openStrip := hQo hq'
      have hhd := (hsm.contDiffAt (isOpen_openStrip.mem_nhds hao)).differentiableAt (by simp)
      have hΦ := (H.contMDiffOn.contMDiffAt
        (H.isOpen_source.mem_nhds (hV a hao))).mdifferentiableAt (by simp)
      have hinv := H.isInvertible _ (hV a hao)
      set L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) := GLUB.flatDeriv (fun b => Φ (b, rep ξ b)) a with hL
      have hs : L (1, 0) = _ := GLUB.mfderiv_chart_section hΦ hhd (1, 0)
      have ht : L (0, 1) = _ := GLUB.mfderiv_chart_section hΦ hhd (0, 1)
      set Jq : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
        GLUB.flatPath (fun _ : ℝ => J c (rectanglePoint h δ a)) a.1 (Φ (a, rep ξ a)) with hJq
      have hzero : GLUB.flatPath (fun _ : ℝ => fun w : X =>
          (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) w →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) w))
          a.1 (Φ (a, rep ξ a)) = 0 := rfl
      have he := congrArg (GLUB.fibreDeriv Φ (a, rep ξ a)) (heq a hao)
      simp only [rectangleLead, rectangleZero, GLUB.chartA, GLUB.chartB, hzero, ← hJq,
        ContinuousLinearMap.comp_apply, map_add, map_smul, hinv.self_apply_inverse,
        zero_apply, add_zero, map_zero] at he
      have hmain : L (1, 0) + Jq ((deriv ψ q.2) • L (0, 1)) = 0 := by
        rw [hs, ht, map_smul, map_add, hψd q.2, show ψ q.2 = a.2 from rfl]
        have hne : bandSpeed h δ a.2 ≠ 0 :=
          (lt_of_lt_of_le one_half_pos (half_le_bandSpeed hh hδ a.2)).ne'
        simp only [bandSpeed] at he hne ⊢
        generalize δ * deriv (rectangleBandWeight h) a.2 = k at he hne ⊢
        refine smul_right_injective (Fin d → ℂ) hne ?_
        simp only [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul, smul_zero]
        linear_combination (norm := module) he
      have hchain : ∀ e : ℝ × ℝ, (GLUB.flatDeriv (stripForm u) q e : Fin d → ℂ) =
          L (e.1, deriv ψ q.2 • e.2) := fun e => by
        show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) q e = _
        rw [(hev q hq').mfderiv_eq]
        have hv := hasFDerivAt_vertical hψ q
        have hcp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) q
          ((hFd a hao).mdifferentiableAt (by simp)) hv.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, hv.fderiv] at hcp
        exact ContinuousLinearMap.ext_iff.1 hcp e
      have h₁ : GLUB.flatDeriv (stripForm u) q (1, 0) = L (1, 0) := by
        rw [hchain]; simp
      have h₂ : GLUB.flatDeriv (stripForm u) q (0, 1) = deriv ψ q.2 • L (0, 1) := by
        rw [hchain, ← map_smul]; simp
      rw [← h₁, ← h₂, hJq, ← hform q hq', rectanglePoint, ha, hPQ] at hmain
      simp only [discChart, one_mul]
      exact hmain
    · exact absurd ht.1.1 (lt_irrefl _)
    · exact absurd ht.1.2 (lt_irrefl _)
  have hin : ∀ w ∈ ball (0 : ℂ) 1, ((stripInv w).re, (stripInv w).im) ∈ openStrip := fun w hw =>
    ⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hw), re_stripInv_lt_one (mem_ball_zero_iff.1 hw)⟩,
      mem_univ _⟩
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ {-Complex.I, Complex.I} := fun w hw =>
    ⟨ball_subset_closedBall hw, fun h' => by rcases h' with rfl | rfl <;> simp at hw⟩
  exact ⟨u, hu, fun w hw =>
    (contMDiffWithinAt_of_cornerForm hsol (hsub hw) (hin w hw)).mono hsub,
    fun w hw => mfderiv_I_eq_of_isStripSolution hsq hsol hw (hin w hw), hband⟩

/-- **A zero of the band equation is a holomorphic rectangle of the nearby height**, given that
rectangles that are holomorphic inside are smooth up to the edges. -/
theorem exists_smoothRectangle_of_band_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : |δ| < bandRadius h)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R₀ (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hc : (c, δ) ∈ U)
    (hsq : ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X) (ζ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c (h + δ, w) q (J c (h + δ, w) q ζ) = -ζ)
    (hreg : ∀ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) Ta Tb Tc Td x y z v) u →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ w ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w Complex.I =
          J c (h + δ, w) (diskExtension u w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w (1 : ℂ))) →
      IsHolomorphicRectangle Ta Tb Tc Td (h + δ) (fun w => J c (h + δ, w)) (diskExtension u))
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) (h0 : rectangleEquation h Φ J ((c, δ), ξ) = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsSmoothRectangle Ta Tb Tc Td (J c) x y z v (h + δ) u ∧
      IsBandSection h Φ ρ δ (rep ξ) u := by
  obtain ⟨u, hu, hsm, heq, hband⟩ :=
    H.exists_rectangle_of_band_zero hp hp' hδ hab hc hsq hξ h0
  exact ⟨u, ⟨by linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1, H.height_pos], hu,
    hreg u hu hsm heq⟩, hband⟩

end IsRectangleChart

end FloerAnalysis
