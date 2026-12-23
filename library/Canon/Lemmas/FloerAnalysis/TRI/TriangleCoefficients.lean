/-
Coefficients of the families over the triangle in chart families along triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCloseness
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting

/-!
# Coefficients in a chart family along a triangle

A smooth family of families over the triangle that in the ends repeats its values on a compact
set, as it does when it has fixed paths at the vertices, gives coefficients of the equation on the
punctured strip.  Beyond some time they do not depend on the time.  Deep in
the end at the puncture the transformed term of order zero depends only on the abscissa there and
the leading term only on this abscissa and the strip coordinate of the rotated disc, so all the
bounds come from compact sets of points.

## Main results

* `FloerAnalysis.IsEndReduction`, `FloerAnalysis.IsTriangleChart.exists_isEndReduction`: the
  reduction to compact sets.
* `FloerAnalysis.IsEndReduction.isPuncturedCoeff_of_compact`,
  `FloerAnalysis.IsEndReduction.isPuncturedCoeff`: the coefficients of a smooth family.
* `FloerAnalysis.MultiAnalyticData.hasTriangleCoefficients`: the property for a multi-diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)
open Complex (equivRealProdCLM)

noncomputable section

namespace FloerAnalysis

/-- The size at the puncture is the exponential of the height there. -/
theorem cornerSize_eq_exp {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    cornerSize 0 (equivRealProdCLM.symm p) = Real.exp (2 * Real.pi * (cornerCoord p).2) :=
  Punctured.cornerSize_eq_exp (Finset.mem_singleton_self 0) (puncturedStrip_zero ▸ hp)

/-- The point of the disc is smooth in the point of the strip. -/
theorem contDiffOn_trianglePoint : ContDiffOn ℝ ∞ trianglePoint strip := fun p hp => by
  have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact ((StripDisc.contDiffAt_stripMap
    (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)).comp p hf.contDiffAt).contDiffWithinAt

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- Reduction of a chart family along a triangle, for corner size `T`, to compact sets.  Deep in
the end at the puncture it depends only on the abscissa there, through the curve `γ`, and the
transformed term of order zero on no structure.  Elsewhere the coefficients at a point are those
at the point with clamped time, which lies in the compact set `Z`, and so are families that are
paths on the ends.  The threshold exceeds the corner size. -/
structure IsEndReduction (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ R T M : ℝ) (γ : ℝ → ℝ × ℝ)
    (Z : Set (ℝ × ℝ)) : Prop where
  /-- The threshold is at least one. -/
  one_le : 1 ≤ M
  /-- The threshold is beyond the ends of the chart family. -/
  le_threshold : R ≤ M
  /-- The threshold is beyond the corner size. -/
  abs_le_threshold : |T| ≤ M
  /-- The part without deep points is carried to a compact set. -/
  isCompact : IsCompact Z
  /-- The compact set avoids the puncture. -/
  subset : Z ⊆ triangleStrip
  /-- The curve is smooth. -/
  contDiff_curve : ContDiff ℝ ∞ γ
  /-- The curve runs across the end at the puncture. -/
  curve_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ triangleStrip ∧ cornerCoord (γ s) = (s, -(M + 1))
  /-- Deep points lie in the end of the disc. -/
  deep : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M →
    Complex.I * trianglePoint p ∈ incomingEnd T ∧ punctureCut Punctured.hole 0 p = 1 ∧
      stripCoordinate (Complex.I * trianglePoint p) ∈ Icc (0 : ℝ) 1
  /-- Deep in the end the chart family depends only on the abscissa. -/
  slice : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
    Φ (p, w) = Φ (γ (cornerCoord p).1, w) ∧
      GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (γ (cornerCoord p).1, w)
  /-- Deep in the end the transformed term of order zero is that of the chart family alone. -/
  corner : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
    ∀ J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q,
      (∀ u, J (Φ (p, w)) (J (Φ (p, w)) u) = -u) →
      Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J) (p, w))
          (cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹ (GLUB.chartB Φ (fun _ => J) (p, w)) =
        (GLUB.fibreDeriv Φ (γ (cornerCoord p).1, w)).inverse
          (GLUB.baseDeriv Φ (γ (cornerCoord p).1, w) (deriv γ (cornerCoord p).1))
  /-- Clamping carries the other points to the compact set. -/
  clamp_mem : ∀ p ∈ triangleStrip, -M ≤ (cornerCoord p).2 → GLUB.clampTime (M + 1) p ∈ Z
  /-- The coefficients of one structure are those at the clamped point. -/
  clamp : ∀ p ∈ triangleStrip, -M ≤ (cornerCoord p).2 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
    ∀ J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q,
      GLUB.chartA Φ (fun _ => J) (p, w) =
          GLUB.chartA Φ (fun _ => J) (GLUB.clampTime (M + 1) p, w) ∧
        GLUB.chartB Φ (fun _ => J) (p, w) =
          GLUB.chartB Φ (fun _ => J) (GLUB.clampTime (M + 1) p, w)
  /-- Clamping moves only points where the cutoff at the puncture is zero. -/
  cut : ∀ p ∈ triangleStrip, -M ≤ (cornerCoord p).2 →
    GLUB.clampTime (M + 1) p = p ∨ punctureCut Punctured.hole 0 p = 0 ∧
      punctureCut Punctured.hole 0 (GLUB.clampTime (M + 1) p) = 0
  /-- A family that is paths on the two outer ends is the same at the clamped point. -/
  family : ∀ p ∈ triangleStrip, -M ≤ (cornerCoord p).2 →
    ∀ (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
      (Jab Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X),
      (∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J z = Jab (stripCoordinate z)) →
      (∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J z = Jac (stripCoordinate z)) →
      J (trianglePoint p) = J (trianglePoint (GLUB.clampTime (M + 1) p))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Reduction to compact sets.** -/
theorem IsTriangleChart.exists_isEndReduction (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (T : ℝ) : ∃ M γ Z, IsEndReduction Φ ρ R T M γ Z := by
  have hV : ∀ {p : ℝ × ℝ} {w : Fin d → ℂ}, p ∈ triangleStrip → w ∈ ball (0 : Fin d → ℂ) ρ →
      (p, w) ∈ V := fun hp hw => h.subset_source ⟨hp, hw⟩
  have hmd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
    fun q hq => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  obtain ⟨δ₀, hδ₀, hend⟩ : ∃ δ > 0, ∀ p : ℝ × ℝ, ‖p‖ < δ →
      Complex.I * trianglePoint p ∈ incomingEnd T := by
    have hmem : Complex.I * trianglePoint 0 ∈ incomingEnd T := by
      show _ * ‖_‖ < ‖_‖
      norm_num [trianglePoint, stripMap_zero_eq, Complex.I_mul_I]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (((continuousAt_trianglePoint (q := 0) (by simp)).const_mul Complex.I).preimage_mem_nhds
        ((isOpen_incomingEnd T).mem_nhds hmem))
    exact ⟨δ, hδ, fun p hp => hball (mem_ball_zero_iff.2 hp)⟩
  obtain ⟨R₀, hR₀, hsmall⟩ := exists_corner_small (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 2))
  set M := max (max R R₀) (max |T| 1) with hM
  have hRM : R ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hR₀M : R₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hTM : |T| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h1M : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -(M + 1)) with hγ
  have hγd : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_cornerInv (w := (s, -(M + 1))) (by simp only; linarith)).comp s
      (f := fun s : ℝ => ((s, -(M + 1)) : ℝ × ℝ)) (contDiffAt_id.prodMk contDiffAt_const)
  have hγp : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ triangleStrip ∧ cornerCoord (γ s) = (s, -(M + 1)) :=
    fun s hs => by
    obtain ⟨h₁, h₂, -⟩ := cornerInv_point (w := (s, -(M + 1))) hs (by simp only; linarith)
    exact ⟨h₁, h₂⟩
  have hdeep : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M →
      Complex.I * trianglePoint p ∈ incomingEnd T ∧
      cornerSize 0 (equivRealProdCLM.symm p) ≤ 1 / 128 := fun p hp hlt => by
    have hn : ‖p‖ < min δ₀ (1 / 2) := hsmall p hp (by linarith)
    refine ⟨hend p (hn.trans_le (min_le_left _ _)), ?_⟩
    rw [cornerSize_eq_exp hp]
    calc Real.exp (2 * Real.pi * (cornerCoord p).2) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by
          nlinarith [Real.pi_gt_three])
      _ ≤ _ := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact le_trans (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
            (27 / 10 : ℝ) ≤ Real.exp 1) 5)
  have hslice : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, w) = Φ (γ (cornerCoord p).1, w) ∧
        GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (γ (cornerCoord p).1, w) := by
    intro p hp hlt w hw
    obtain ⟨hγm, hγc⟩ := hγp _ (cornerCoord_fst_mem hp)
    have heq : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, u) = Φ (γ (cornerCoord p).1, u) := fun u hu =>
      (h.static_corner (p, u) _ (hV hp hu) hp hγm (by simp only; linarith)
        (by rw [hγc]; simp only; linarith) (by rw [hγc])).2
    exact ⟨heq w hw, fibreDeriv_eq_of_eventuallyEq (hmd _ (hV hp hw)) (hmd _ (hV hγm hw))
      (eventually_of_mem (isOpen_ball.mem_nhds hw) heq)⟩
  obtain ⟨O, κ, hO, hOs, hκ, hκd⟩ := exists_extension_abscissa
  have hbase : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      ∀ u, GLUB.baseDeriv Φ (p, w) u = fderiv ℝ κ p u •
        GLUB.baseDeriv Φ (γ (cornerCoord p).1, w) (deriv γ (cornerCoord p).1) := by
    intro p hp hlt w hw u
    have hev : ∀ᶠ q in 𝓝[triangleStrip] p, q ∈ triangleStrip ∧ (cornerCoord q).2 < -M :=
      eventually_mem_nhdsWithin.and
        (((contDiffOn_cornerCoord p hp).continuousWithinAt.snd).eventually (gt_mem_nhds hlt))
    rw [← (hκd p hp).1]
    refine baseDeriv_eq_of_eventuallyEq (uniqueDiffOn_triangleStrip p hp) hp ((hκ.contDiffAt (hO.mem_nhds (hOs hp))).differentiableAt
      (by simp)) (hγd.contDiffAt.differentiableAt (by simp)) (hmd _ (hV hp hw)) ?_ ?_ u
    · rw [(hκd p hp).1]; exact hmd _ (hV (hγp _ (cornerCoord_fst_mem hp)).1 hw)
    · exact hev.mono fun q hq => by
        show Φ (q, w) = Φ (γ (κ q), w)
        rw [(hκd q hq.1).1]
        exact (hslice q hq.1 hq.2 w hw).1
  obtain ⟨δ, hδ, hδd⟩ := exists_corner_deep M
  set δ' := min δ 1
  set Z₁ : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(M + 1)) (M + 1)) \ ball 0 δ' with hZ₁
  have hZ₁c : IsCompact Z₁ := (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hZ₁s : Z₁ ⊆ triangleStrip := fun q hq => ⟨⟨hq.1.1, trivial⟩, fun h0 => hq.2 (by
    rw [mem_singleton_iff.1 h0]; exact mem_ball_self hδ')⟩
  obtain ⟨hcid, hcp, hcm⟩ : (∀ p : ℝ × ℝ, |p.2| ≤ M + 1 → GLUB.clampTime (M + 1) p = p) ∧
      (∀ p : ℝ × ℝ, M + 1 < p.2 → GLUB.clampTime (M + 1) p = (p.1, M + 1)) ∧
      ∀ p : ℝ × ℝ, p.2 < -(M + 1) → GLUB.clampTime (M + 1) p = (p.1, -(M + 1)) := by
    refine ⟨fun p hp => Prod.ext rfl ?_, fun p hp => Prod.ext rfl ?_, fun p hp => Prod.ext rfl ?_⟩
      <;> show max (-(M + 1)) (min (M + 1) p.2) = _
    · rw [min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1]
    · rw [min_eq_left hp.le, max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left hp.le]
  have hclamp : ∀ p ∈ triangleStrip, -M ≤ (cornerCoord p).2 →
      GLUB.clampTime (M + 1) p ∈ Z₁ := fun p hp hge => by
    refine ⟨GLUB.clampTime_mem (by linarith) hp.1.1, fun hb => ?_⟩
    rw [mem_ball_zero_iff] at hb
    by_cases hin : |p.2| ≤ M + 1
    · rw [hcid p hin] at hb
      linarith [hδd p hp (hb.trans_le (min_le_left _ _))]
    · have : M + 1 ≤ |(GLUB.clampTime (M + 1) p).2| := by
        rcases lt_abs.1 (not_le.1 hin) with h' | h'
        · rw [hcp p h']; exact le_abs_self _
        · rw [hcm p (by linarith)]; exact le_trans (by simp) (neg_le_abs _)
      linarith [this.trans (norm_snd_le (GLUB.clampTime (M + 1) p)), min_le_right δ 1]
  refine ⟨M, γ, Z₁, h1M, hRM, hTM, hZ₁c, hZ₁s, hγd, hγp, fun p hp hlt => ?_, hslice,
    fun p hp hlt w hw J hJ => ?_, hclamp, fun p hp hge w hw J => ?_, fun p hp hge => ?_,
    fun p hp hge J Jab Jac hab hac => ?_⟩
  · obtain ⟨hi, hsz⟩ := hdeep p hp hlt
    have hz := trianglePoint_mem hp
    refine ⟨hi, profile_of_le (by norm_num) hsz, stripCoordinate_mem_Icc_of_norm_le
      (by simpa using hz.1) (fun e => hz.2 ?_) fun e => ?_⟩
    · exact Or.inr (Or.inl (by
        linear_combination -Complex.I * e + (trianglePoint p + 1) * Complex.I_mul_I))
    · have hmem : Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * trianglePoint p)‖ <
          ‖1 + Complex.I * (Complex.I * trianglePoint p)‖ := hi
      rw [e] at hmem
      norm_num [Complex.I_mul_I] at hmem
      linarith [Real.exp_pos (Real.pi * T)]
  · set k : ℂ := (cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹ with hk
    have hne : cornerDeriv 0 (equivRealProdCLM.symm p) ≠ 0 :=
      div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e =>
        (equivRealProd_symm_mem hp).2 (by simp [cornerSize, ← e]))
    have hZ : ∀ s t : ℝ, equivRealProdCLM.symm ((s, t) : ℝ × ℝ) = (s : ℂ) + t * Complex.I :=
      fun s t => by simp [Complex.equivRealProdCLM_symm_apply]
    have hk0 : fderiv ℝ κ p (-k.im, k.re) = 0 := by
      rw [(hκd p hp).2, show equivRealProdCLM.symm ((-k.im, k.re) : ℝ × ℝ) = k * Complex.I by
        rw [hZ]; apply Complex.ext <;> simp, ← mul_assoc, hk, mul_inv_cancel₀ hne, one_mul,
        Complex.I_re]
    have hk1 : fderiv ℝ κ p (k.re, k.im) = 1 := by
      rw [(hκd p hp).2, show equivRealProdCLM.symm ((k.re, k.im) : ℝ × ℝ) = k by
        rw [hZ, Complex.re_add_im], hk, mul_inv_cancel₀ hne, Complex.one_re]
    rw [Punctured.cornerFactor_chartB (J := fun _ => J) (h.isInvertible _ (hV hp hw))
      (fun u => hJ u) (by rw [hbase p hp hlt w hw, hk0, zero_smul]),
      hbase p hp hlt w hw, hk1, one_smul, (hslice p hp hlt w hw).2]
  · exact GLUB.chart_coefficients_eq_clamp_of_ends (J := fun _ => J) (by linarith) h.isOpen_source
      h.contMDiffOn
      (fun e t he h₁ h₂ => h.static_pos e t he (hRM.trans_lt h₁) (hRM.trans_lt h₂))
      (fun e t he h₁ h₂ => h.static_neg e t he (h₁.trans_le (neg_le_neg hRM))
        (h₂.trans_le (neg_le_neg hRM))) (hV hp hw)
  · by_cases hin : |p.2| ≤ M + 1
    · exact Or.inl (hcid p hin)
    rw [not_le] at hin
    have hzero : ∀ w : ℝ × ℝ, 1 < |w.2| → punctureCut Punctured.hole 0 w = 0 := fun w hw => by
      refine profile_of_ge (by norm_num) ?_
      by_contra hs
      have := abs_sub_lt_of_cornerSize_lt (c := 0) (z := equivRealProdCLM.symm w)
        (lt_trans (not_le.1 hs) (by norm_num))
      rw [StripDisc.im_equivRealProdCLM_symm, sub_zero] at this
      linarith
    refine Or.inr ⟨hzero p (by linarith), hzero _ ?_⟩
    rcases lt_abs.1 hin with h' | h'
    · rw [hcp p h']; exact lt_abs.2 (Or.inl (by simp only; linarith))
    · rw [hcm p (by linarith)]; exact lt_abs.2 (Or.inr (by simp only; linarith))
  · by_cases hin : |p.2| ≤ M + 1
    · rw [hcid p hin]
    rw [not_le] at hin
    set q := GLUB.clampTime (M + 1) p with hq
    have hqs : q ∈ triangleStrip := hZ₁s (hclamp p hp hge)
    have hre : ∀ w ∈ triangleStrip, ((w.1 : ℂ) + w.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 :=
      fun w hw => by simpa using hw.1.1
    have hsc : ∀ w ∈ triangleStrip, stripCoordinate (trianglePoint w) = w.1 := fun w hw => by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre w hw)
    have := le_abs_self T
    have := neg_abs_le T
    rcases lt_abs.1 hin with h' | h'
    · have hq2 : q.2 = M + 1 := by rw [hq, hcp p h']
      rw [hac _ (trianglePoint_mem hp)
          (stripMap_mem_outgoingEnd (hre p hp) (by simp; linarith)),
        hac _ (trianglePoint_mem hqs)
          (stripMap_mem_outgoingEnd (hre q hqs) (by simp; linarith)),
        hsc p hp, hsc q hqs]
      rfl
    · have hq2 : q.2 = -(M + 1) := by rw [hq, hcm p (by linarith)]
      rw [hab _ (trianglePoint_mem hp)
          (stripMap_mem_incomingEnd (hre p hp) (by simp; linarith)),
        hab _ (trianglePoint_mem hqs)
          (stripMap_mem_incomingEnd (hre q hqs) (by simp; linarith)),
        hsc p hp, hsc q hqs]
      rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Beyond the threshold families that on the three ends are given paths take their values at a
compact set. -/
theorem IsEndReduction.exists_compact_ends {T M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (hE : IsEndReduction Φ ρ R T M γ Z) {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hab : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J c z = Jab (stripCoordinate z))
    (hbc : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J c z = Jbc (stripCoordinate (Complex.I * z)))
    (hac : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J c z = Jac (stripCoordinate z)) :
    ∃ K₀ : Set ℂ, IsCompact K₀ ∧ K₀ ⊆ puncturedTriangle ∧ ∀ p ∈ triangleStrip,
      (cornerCoord p).2 < -M ∨ M + 1 < |p.2| →
        ∃ z ∈ K₀, ∀ c ∈ U, J c (trianglePoint p) = J c z := by
  set L := |T| + 1 with hL
  have hL0 : 0 < L := by positivity
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) + (-L : ℝ) * Complex.I).re ∈ Icc (0 : ℝ) 1 :=
    fun s hs => by simpa using hs
  have hts : ∀ s ∈ Icc (0 : ℝ) 1, (s, -L) ∈ triangleStrip := fun s hs =>
    ⟨⟨hs, trivial⟩, fun e => hL0.ne' (neg_eq_zero.1 (congrArg Prod.snd (mem_singleton_iff.1 e)))⟩
  have harc : ∀ s ∈ Icc (0 : ℝ) 1, -Complex.I * trianglePoint (s, -L) ∈ puncturedTriangle := by
    intro s hs
    have hm := trianglePoint_mem (hts s hs)
    have hi : trianglePoint (s, -L) ∈ incomingEnd 0 :=
      stripMap_mem_incomingEnd (hre s hs) (by simpa using hL0)
    generalize trianglePoint (s, -L) = m at hm hi
    refine ⟨by simpa using hm.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun e => ?_, fun e => hm.2 (Or.inl ?_), fun e => hm.2 (Or.inr (Or.inl ?_))⟩
    · obtain rfl : m = 1 := by linear_combination Complex.I * e + (m - 1) * Complex.I_mul_I
      simp [incomingEnd, Complex.norm_def, Complex.normSq_apply] at hi
    · linear_combination Complex.I * e + m * Complex.I_mul_I
    · linear_combination Complex.I * e + (m + 1) * Complex.I_mul_I
  have hc := contDiffOn_trianglePoint.continuousOn
  refine ⟨trianglePoint '' Z ∪ (fun s => -Complex.I * trianglePoint (s, -L)) '' Icc 0 1,
    (hE.isCompact.image_of_continuousOn (hc.mono (hE.subset.trans sdiff_subset))).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_const.mul
        (hc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => (hts s hs).1))),
    union_subset (image_subset_iff.2 fun q hq => trianglePoint_mem (hE.subset hq))
      (image_subset_iff.2 harc), fun p hp hcase => ?_⟩
  rcases lt_or_ge (cornerCoord p).2 (-M) with hlt | hge
  · obtain ⟨hi, -, hs⟩ := hE.deep p hp hlt
    refine ⟨_, Or.inr (mem_image_of_mem _ hs), fun c hc => ?_⟩
    set σ := stripCoordinate (Complex.I * trianglePoint p)
    have hrot : Complex.I * (-Complex.I * trianglePoint (σ, -L)) = trianglePoint (σ, -L) := by
      linear_combination -trianglePoint (σ, -L) * Complex.I_mul_I
    have hin : trianglePoint (σ, -L) ∈ incomingEnd T :=
      stripMap_mem_incomingEnd (hre σ hs) (by simp [hL]; linarith [le_abs_self T])
    have hsc : stripCoordinate (trianglePoint (σ, -L)) = σ := by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre σ hs)
    rw [hbc c hc _ (trianglePoint_mem hp) hi, hbc c hc _ (harc σ hs) (by rwa [hrot]), hrot, hsc]
  · exact ⟨_, Or.inl (mem_image_of_mem _ (hE.clamp_mem p hp hge)), fun c hc =>
      hE.family p hp hge (J c) Jab Jac (hab c hc) (hac c hc)⟩

/-- **The coefficients of a smooth family of families.**  In a chart family along a triangle a
smooth family of families of almost complex structures, totally real along the three edges, whose
values beyond the threshold of the reduction are values at a compact set, gives coefficients of
the equation on the punctured strip, with ends that the reduction alone decides. -/
theorem IsEndReduction.isPuncturedCoeff_of_compact {T M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (hE : IsEndReduction Φ ρ R T M γ Z) (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hsq : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c z q (J c z q w) = -w)
    {K₀ : Set ℂ} (hK₀ : IsCompact K₀) (hK₀s : K₀ ⊆ puncturedTriangle)
    (hend : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M ∨ M + 1 < |p.2| →
      ∃ z ∈ K₀, ∀ c ∈ U, J c (trianglePoint p) = J c z)
    (hstr : ∀ Tk ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ q ∈ Tk,
      ∃ G, TorusChart.IsStraightening (fun _ => J c z) q Tk (TorusChart.coordIm d) G) :
    Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ (M + 1) (triangleLead Φ J)
      (triangleZero Φ J) := by
  classical
  set a := triangleLead Φ J with ha
  set b := triangleZero Φ J with hb
  have hV : ∀ {p : ℝ × ℝ} {w : Fin d → ℂ}, p ∈ triangleStrip → w ∈ ball (0 : Fin d → ℂ) ρ →
      (p, w) ∈ V := fun hp hw => h.subset_source ⟨hp, hw⟩
  have hmd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
    fun q hq => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  -- smoothness
  obtain ⟨hAs, hBs⟩ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2)
      (triangleStrip ×ˢ U ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2)
      (triangleStrip ×ˢ U ×ˢ ball 0 ρ) := by
    refine contDiffOn_chartA_chartB_family (π := fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, q.2.2))
      h.isOpen_source h.contMDiffOn h.isInvertible
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => hV hq.1 hq.2.2) (fun q => J q.2.1 (trianglePoint q.1)) fun x₀ => ?_
    have hpt : ContDiffOn ℝ ∞ (fun e : ((ℝ × ℝ) × P × (Fin d → ℂ)) × (Fin d → ℂ) =>
        trianglePoint e.1.1)
        ((triangleStrip ×ˢ U ×ˢ ball 0 ρ) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
      (contDiffOn_trianglePoint.mono sdiff_subset).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn fun e he => he.1.1
    exact (hsm x₀).comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn.prodMk
      (hpt.prodMk contDiff_snd.contDiffOn)) fun e he => ⟨he.1.2.1, trianglePoint_mem he.1.1, he.2⟩
  have hcorS : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) =>
      Punctured.cornerZero a b 0 q.1 q.2) (triangleStrip ×ˢ U ×ˢ ball 0 ρ) :=
    Punctured.contDiffOn_cornerZero hAs hBs 0
  have hcut : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) =>
      punctureCut Punctured.hole 0 q.1 :=
    (contDiff_punctureCut (contDiff_profile _ _) 0).comp contDiff_fst
  have hγp := hE.curve_mem
  have hslice := hE.slice
  have h1M := hE.one_le
  have hRM := hE.le_threshold
  have hcorner : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M → ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      Punctured.cornerZero a b 0 p z = (GLUB.fibreDeriv Φ (γ (cornerCoord p).1, z.2)).inverse
        (GLUB.baseDeriv Φ (γ (cornerCoord p).1, z.2) (deriv γ (cornerCoord p).1)) :=
    fun p hp hlt z hz =>
      hE.corner p hp hlt z.2 hz.2 _ fun w => hsq z.1 hz.1 _ (trianglePoint_mem hp) _ w
  have hcornerγ : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M →
      ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ, Punctured.cornerZero a b 0 p z =
        Punctured.cornerZero a b 0 (γ (cornerCoord p).1) z := fun p hp hlt z hz => by
    obtain ⟨hγm, hγc⟩ := hγp _ (cornerCoord_fst_mem hp)
    rw [hcorner p hp hlt z hz, hcorner _ hγm (by rw [hγc]; simp only; linarith) z hz, hγc]
  -- beyond the threshold
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ × ℝ → ℂ, ∀ p ∈ triangleStrip,
      (cornerCoord p).2 < -M ∨ M + 1 < |p.2| →
        ζ p ∈ K₀ ∧ ∀ c ∈ U, J c (trianglePoint p) = J c (ζ p) := by
    choose! ζ hζ using hend
    exact ⟨ζ, hζ⟩
  set Z' := Z ∪ γ '' Icc (0 : ℝ) 1 with hZ'
  have hZ'c : IsCompact Z' := hE.isCompact.union (isCompact_Icc.image hE.contDiff_curve.continuous)
  have hZ's : Z' ⊆ triangleStrip := union_subset hE.subset (image_subset_iff.2 fun s hs =>
    (hγp s hs).1)
  obtain ⟨hgA, hgB⟩ :
      ContDiffOn ℝ ∞ (fun q : (ℂ × (ℝ × ℝ)) × (P × (Fin d → ℂ)) =>
        GLUB.chartA Φ (fun _ => J q.2.1 q.1.1) (q.1.2, q.2.2))
        ((puncturedTriangle ×ˢ triangleStrip) ×ˢ (U ×ˢ ball 0 ρ)) ∧
      ContDiffOn ℝ ∞ (fun q : (ℂ × (ℝ × ℝ)) × (P × (Fin d → ℂ)) =>
        GLUB.chartB Φ (fun _ => J q.2.1 q.1.1) (q.1.2, q.2.2))
        ((puncturedTriangle ×ˢ triangleStrip) ×ˢ (U ×ˢ ball 0 ρ)) := by
    refine contDiffOn_chartA_chartB_family
      (π := fun q : (ℂ × (ℝ × ℝ)) × (P × (Fin d → ℂ)) => (q.1.2, q.2.2))
      h.isOpen_source h.contMDiffOn h.isInvertible
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => hV hq.1.2 hq.2.2) (fun q => J q.2.1 q.1.1) fun x₀ => ?_
    exact (hsm x₀).comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)).contDiffOn
      fun e he => ⟨he.1.2.1, he.1.1.1, he.2⟩
  have hcpt : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {g : ℂ × (ℝ × ℝ) → P × (Fin d → ℂ) → G} {f : ℝ × ℝ → P × (Fin d → ℂ) → G}
      {A : Set (ℝ × ℝ)} {θ : ℝ × ℝ → ℂ × (ℝ × ℝ)},
      ContDiffOn ℝ ∞ (fun q : (ℂ × (ℝ × ℝ)) × (P × (Fin d → ℂ)) => g q.1 q.2)
        ((puncturedTriangle ×ˢ triangleStrip) ×ˢ (U ×ˢ ball 0 ρ)) →
      MapsTo θ A (K₀ ×ˢ Z') → (∀ p ∈ A, EqOn (f p) (g (θ p)) (U ×ˢ ball 0 ρ)) →
      ∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B, ∀ p ∈ A,
        ∀ z ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B := by
    intro G _ _ g f A θ hg hθ heq K hKU hK r hr n
    exact Punctured.exists_fibre_bound_of_compact (hK₀.prod hZ'c) hU hθ
      (fun m => (continuousOn_iteratedFDeriv_section
        (uniqueDiffOn_puncturedTriangle.prod uniqueDiffOn_triangleStrip)
        (hU.prod isOpen_ball) hg m).mono (prod_mono (prod_mono hK₀s hZ's) subset_rfl))
      heq hKU hK hr n
  set A₁ : Set (ℝ × ℝ) := {p | p ∈ triangleStrip ∧ (cornerCoord p).2 < -M} with hA₁
  set A₂ : Set (ℝ × ℝ) :=
    {p | p ∈ triangleStrip ∧ -M ≤ (cornerCoord p).2 ∧ M + 1 < |p.2|} with hA₂
  have hcut₂ : ∀ p ∈ A₂, punctureCut Punctured.hole 0 p = 0 := fun p hp => by
    refine ((hE.cut p hp.1 hp.2.1).resolve_left fun he => hp.2.2.not_ge ?_).1
    have hm := GLUB.clampTime_mem (R := M + 1) (by linarith) hp.1.1.1
    rw [he] at hm
    exact abs_le.2 hm.2
  have hfar : ∀ p ∈ A₂, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a p z = GLUB.chartA Φ (fun _ => J z.1 (ζ p)) (GLUB.clampTime (M + 1) p, z.2) ∧
      b p z = GLUB.chartB Φ (fun _ => J z.1 (ζ p)) (GLUB.clampTime (M + 1) p, z.2) :=
    fun p hp z hz => by
    rw [← (hζ p hp.1 (Or.inr hp.2.2)).2 z.1 hz.1]
    exact hE.clamp p hp.1 hp.2.1 z.2 hz.2 (J z.1 (trianglePoint p))
  have hθ₂ : MapsTo (fun p => (ζ p, GLUB.clampTime (M + 1) p)) A₂ (K₀ ×ˢ Z') := fun p hp =>
    ⟨(hζ p hp.1 (Or.inr hp.2.2)).1, Or.inl (hE.clamp_mem p hp.1 hp.2.1)⟩
  -- bounds from the three parts
  have hpart : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℝ × ℝ → P × (Fin d → ℂ) → G},
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => f q.1 q.2)
        (triangleStrip ×ˢ U ×ˢ ball 0 ρ) →
      (∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B, ∀ p ∈ A₁,
        ∀ z ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B) →
      (∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B, ∀ p ∈ A₂,
        ∀ z ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B) →
      Punctured.HasFibreBounds ({0} : Finset ℝ) U ρ f := by
    intro G _ _ f hf h₁ h₂ K hKU hK r hr n
    obtain ⟨B₁, hB₁⟩ := h₁ K hKU hK r hr n
    obtain ⟨B₂, hB₂⟩ := h₂ K hKU hK r hr n
    obtain ⟨B₃, hB₃⟩ := Punctured.exists_fibre_bound_of_compact (g := f) (f := f) (A := Z)
      hE.isCompact hU (θ := id) (mapsTo_id Z) (fun m => (continuousOn_iteratedFDeriv_section
        uniqueDiffOn_triangleStrip (hU.prod isOpen_ball) hf m).mono
          (prod_mono hE.subset subset_rfl)) (fun p _ z _ => rfl) hKU hK hr n
    refine ⟨max B₁ (max B₂ B₃), fun p hp z hz => ?_⟩
    rw [puncturedStrip_zero] at hp
    rcases lt_or_ge (cornerCoord p).2 (-M) with hlt | hge
    · exact (hB₁ p ⟨hp, hlt⟩ z hz).trans (le_max_left _ _)
    rcases lt_or_ge (M + 1) |p.2| with hout | hin
    · exact (hB₂ p ⟨hp, hge, hout⟩ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have he : GLUB.clampTime (M + 1) p = p := Prod.ext rfl (by
        show max (-(M + 1)) (min (M + 1) p.2) = _
        rw [min_eq_right (abs_le.1 hin).2, max_eq_right (abs_le.1 hin).1])
      exact (hB₃ p (he ▸ hE.clamp_mem p hp hge) z hz).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hone : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -M →
      punctureCut Punctured.hole 0 p = 1 := fun p hp hlt =>
    (hE.deep p hp hlt).2.1
  have hzero : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℝ × ℝ → P × (Fin d → ℂ) → G} {A : Set (ℝ × ℝ)}, (∀ p ∈ A, ∀ z, f p z = 0) →
      ∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B, ∀ p ∈ A,
        ∀ z ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B :=
    fun {G} _ _ f A h0 K _ _ r _ n => ⟨0, fun p hp z _ => by
      rw [show f p = fun _ => 0 from funext (h0 p hp), iteratedFDeriv_fun_zero]
      simp⟩
  refine ⟨hU, h.radius_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [puncturedStrip_zero]; exact hAs
  · rw [puncturedStrip_zero]; exact hBs
  · refine hpart hAs (hcpt (g := fun e z => GLUB.chartA Φ (fun _ => J z.1 e.1) (e.2, z.2))
        (θ := fun p => (ζ p, γ (cornerCoord p).1)) hgA
        (fun p hp => ⟨(hζ p hp.1 (Or.inl hp.2)).1,
          Or.inr (mem_image_of_mem γ (cornerCoord_fst_mem hp.1))⟩) ?_)
      (hcpt (g := fun e z => GLUB.chartA Φ (fun _ => J z.1 e.1) (e.2, z.2)) hgA hθ₂
        fun p hp z hz => (hfar p hp z hz).1)
    intro p hp z hz
    show GLUB.chartA Φ (fun _ => J z.1 (trianglePoint p)) (p, z.2) = _
    rw [(hζ p hp.1 (Or.inl hp.2)).2 z.1 hz.1]
    simp only [GLUB.chartA, (hslice p hp.1 hp.2 z.2 hz.2).2, (hslice p hp.1 hp.2 z.2 hz.2).1]
    rfl
  · refine hpart ?_ (hzero fun p hp z => ?_)
      (hcpt (g := fun e z => GLUB.chartB Φ (fun _ => J z.1 e.1) (e.2, z.2)) hgB hθ₂
        fun p hp z hz => ?_)
    · simp only [mainCut, Finset.sum_singleton]
      exact (contDiff_const.sub hcut).contDiffOn.smul hBs
    · simp [mainCut, hone p hp.1 hp.2]
    · simp [mainCut, hcut₂ p hp, (hfar p hp z hz).2]
  · intro c hc
    obtain rfl := Finset.mem_singleton.1 hc
    refine hpart (hcut.contDiffOn.smul hcorS) (fun K hKU hK r hr n => ?_)
      (hzero fun p hp z => by simp [hcut₂ p hp])
    refine Punctured.exists_fibre_bound_of_compact
      (g := fun s => Punctured.cornerZero a b 0 (γ s)) (θ := fun p => (cornerCoord p).1)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hU (fun p hp => cornerCoord_fst_mem hp.1)
      (fun m => ?_) ?_ hKU hK hr n
    · refine continuousOn_iteratedFDeriv_section (uniqueDiffOn_Icc zero_lt_one)
        (hU.prod isOpen_ball) (F := fun q : ℝ × (P × (Fin d → ℂ)) =>
          Punctured.cornerZero a b 0 (γ q.1) q.2) ?_ m
      refine hcorS.comp (f := fun q : ℝ × (P × (Fin d → ℂ)) => (γ q.1, q.2)) (fun q hq => ?_)
        fun q hq => ⟨(hγp _ hq.1).1, hq.2⟩
      exact ((hE.contDiff_curve.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd).contDiffWithinAt
    · rintro p ⟨hp, hlt⟩ z hz
      show punctureCut Punctured.hole 0 p • Punctured.cornerZero a b 0 p z = _
      rw [hone p hp hlt, one_smul, hcornerγ p hp hlt z hz]
  · intro p hp ht c _
    rw [puncturedStrip_zero] at hp
    have hp0 : (p, (0 : Fin d → ℂ)) ∈ V := h.zero_mem hp
    have hnear : ∀ᶠ p' in 𝓝 p, (p', (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (h.isOpen_source.mem_nhds hp0)
    rcases lt_or_ge R p.2 with hlt | hge
    · refine GLUB.chartB_eq_zero (y := v) (hmd _ hp0) ?_
      filter_upwards [hnear, (isOpen_lt continuous_const continuous_snd).mem_nhds hlt]
        with p' h₁ h₂ using h.zero_pos p' h₁ h₂
    · have hlt : p.2 < -R := by
        by_contra hn
        have := abs_le.2 ⟨not_lt.1 hn, hge⟩
        linarith
      refine GLUB.chartB_eq_zero (y := x) (hmd _ hp0) ?_
      filter_upwards [hnear, (isOpen_lt continuous_snd continuous_const).mem_nhds hlt]
        with p' h₁ h₂ using h.zero_neg p' h₁ h₂
  · intro c hc p hp hs q _
    obtain rfl := Finset.mem_singleton.1 hc
    rw [puncturedStrip_zero] at hp
    rw [cornerSize_eq_exp hp, Real.exp_le_exp] at hs
    have hlt : (cornerCoord p).2 < -R := by nlinarith [Real.pi_pos]
    have hev : (fun e => Φ (e, (0 : Fin d → ℂ))) =ᶠ[𝓝[triangleStrip] p] fun _ => Φ (p, 0) := by
      filter_upwards [eventually_mem_nhdsWithin,
        ((contDiffOn_cornerCoord p hp).continuousWithinAt.snd).eventually (gt_mem_nhds hlt)]
        with e he₁ he₂
      rw [h.zero_corner e he₁ he₂, h.zero_corner p hp hlt]
    have hz : ∀ u, GLUB.baseDeriv Φ (p, (0 : Fin d → ℂ)) u = 0 := fun u => by
      rw [baseDeriv_eq_of_eventuallyEq (κ := fun _ => (0 : ℝ)) (γ := fun _ => p)
        (uniqueDiffOn_triangleStrip p hp) hp
        (differentiableAt_const _) (differentiableAt_const _) (hmd _ (h.zero_mem hp))
        (hmd _ (h.zero_mem hp)) hev u]
      simp
    simp [hb, triangleZero, GLUB.chartB, hz]
  · intro p hp z hz w
    rw [puncturedStrip_zero] at hp
    have hinv := h.isInvertible _ (hV hp hz.2)
    show GLUB.chartA Φ (fun _ => J z.1 (trianglePoint p)) (p, z.2)
      (GLUB.chartA Φ (fun _ => J z.1 (trianglePoint p)) (p, z.2) w) = -w
    simp only [GLUB.chartA, ContinuousLinearMap.comp_apply, hinv.self_apply_inverse]
    rw [show GLUB.flatPath (fun _ => J z.1 (trianglePoint p)) p.1 (Φ (p, z.2))
        (GLUB.flatPath (fun _ => J z.1 (trianglePoint p)) p.1 (Φ (p, z.2))
          (GLUB.fibreDeriv Φ (p, z.2) w)) = -GLUB.fibreDeriv Φ (p, z.2) w from
      hsq z.1 hz.1 _ (trianglePoint_mem hp) _ _, map_neg, hinv.inverse_apply_self]
  · intro p hp he z hz hzr w hw haw
    rw [puncturedStrip_zero] at hp
    obtain ⟨s, t⟩ := p
    have key : ∀ Tk ∈ ({Tα, Tβ, Tγ} : Set (Set X)),
        (∀ u ∈ ball (0 : Fin d → ℂ) ρ, Φ ((s, t), u) ∈ Tk ↔ u ∈ realVectors d) → w = 0 :=
      fun Tk hTk hedge => by
        obtain ⟨G, hG⟩ := hstr Tk hTk z.1 hz.1 _ (trianglePoint_mem hp) _
          ((hedge z.2 hz.2).2 hzr)
        exact TR.eq_zero_of_chartA_real hp.1.1 (hmd _ (hV hp hz.2))
          (h.isInvertible _ (hV hp hz.2)) hz.2 hzr (fun u hu hur => (hedge u hu).2 hur) hG hw haw
    rcases he with he | he <;> obtain rfl : s = _ := he
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact key Tβ (by simp) (h.edge_lower t ht)
      · exact absurd (by simp [ht]) hp.2
      · exact key Tγ (by simp) (h.edge_upper t ht)
    · exact key Tα (by simp) (h.edge_one t)

/-- The coefficients of a smooth family of families that on the three ends are given paths. -/
theorem IsEndReduction.isPuncturedCoeff {T M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (hE : IsEndReduction Φ ρ R T M γ Z) (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hsq : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c z q (J c z q w) = -w)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hab : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J c z = Jab (stripCoordinate z))
    (hbc : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J c z = Jbc (stripCoordinate (Complex.I * z)))
    (hac : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J c z = Jac (stripCoordinate z))
    (hstr : ∀ Tk ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ q ∈ Tk,
      ∃ G, TorusChart.IsStraightening (fun _ => J c z) q Tk (TorusChart.coordIm d) G) :
    Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ (M + 1) (triangleLead Φ J)
      (triangleZero Φ J) := by
  obtain ⟨K₀, hK₀, hK₀s, hend⟩ := hE.exists_compact_ends hab hbc hac
  exact hE.isPuncturedCoeff_of_compact h hU hsm hsq hK₀ hK₀s hend hstr

end Chart

/-- A nearly symmetric structure of a multi-diagram has straightening maps along three of its
tori, of which neighbours differ. -/
theorem MultiAnalyticData.exists_straightening {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    {Tk : Set (SymmetricProductSpace D.Surface D.d)}
    (hTk : Tk ∈ ({torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l)} : Set (Set (SymmetricProductSpace D.Surface D.d))))
    {q : SymmetricProductSpace D.Surface D.d} (hq : q ∈ Tk) :
    ∃ G, TorusChart.IsStraightening J q Tk (TorusChart.coordIm D.d) G := by
  rcases hTk with rfl | rfl | rfl
  · exact TorusChart.exists_straightening_lower (Δ.pairData i j hij).toNearlySymmetricData hJ hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData i j hij).toNearlySymmetricData hJ hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData j l hjl).toNearlySymmetricData hJ hq

/-- **Coefficients in the chart families of a multi-diagram.** -/
theorem MultiAnalyticData.hasTriangleCoefficients {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (T : ℝ) :
    HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T := by
  intro x y v Φ Ψ V₀ W₀ ρ R h m U F hU hsm
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  refine ⟨M + 1, hE.isPuncturedCoeff h (J := fun c => (F c).1) hU hsm
    (fun c _ z hz q w => ((F c).2.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1) (fun c _ => (F c).2.2.2.2.2) ?_⟩
  exact fun Tk hTk c _ z hz q hq => Δ.exists_straightening hij hjl ((F c).2.2.1 z hz).1.2 hTk hq

end FloerAnalysis
