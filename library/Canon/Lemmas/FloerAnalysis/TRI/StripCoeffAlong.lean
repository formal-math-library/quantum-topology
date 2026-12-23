/-
Coefficients of the strip equation along a parameter that varies with the point.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear

/-!
# Coefficients along a varying parameter

Coefficients of the strip equation with parameters, read at a parameter that varies continuously
with the point in a compact convex set, are coefficients of a quasilinear map on the strip with
one bound for all such parameters.  Two choices of the parameter give coefficients whose distance
is at most a multiple of that of the parameters, and beyond the time of the ends the term of order
zero of both vanishes at the zero section.  A family of structures that tends to a path at an end,
seen from a disc glued there, gives such coefficients.

## Main results

* `FloerAnalysis.Punctured.exists_coefficients_along`: the coefficients and their distances.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Without punctures the punctured strip is the strip. -/
theorem puncturedStrip_empty : puncturedStrip (∅ : Finset ℝ) = strip := by
  simp [puncturedStrip]

/-- A smooth function of the point, the parameter and the value that is constant in time at both
ends is, over a compact convex set of parameters and a closed ball of values, bounded and
Lipschitz in parameter and value, uniformly in the point, together with its derivative in the
value. -/
theorem exists_bounds_of_static [FiniteDimensional ℝ P] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U S : Set P} {ρ R r : ℝ} {f : ℝ × ℝ → P × (Fin d → ℂ) → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => f q.1 q.2)
      (strip ×ˢ U ×ˢ ball 0 ρ))
    (hU : IsOpen U) (hS : IsCompact S) (hSc : Convex ℝ S) (hSU : S ⊆ U) (hr : r < ρ)
    (hR : 0 ≤ R)
    (hend : ∀ x ∈ strip, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ, f x z = f (GLUB.clampTime R x) z) :
    (∀ x ∈ strip, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      HasFDerivAt (fun v => f x (z.1, v)) (fderiv ℝ (fun v => f x (z.1, v)) z.2) z.2) ∧
    ContinuousOn (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => fderiv ℝ (fun v => f q.1 (q.2.1, v)) q.2.2)
      (strip ×ˢ U ×ˢ ball 0 ρ) ∧
    ∃ B, 0 ≤ B ∧ ∀ x ∈ strip, ∀ z ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r,
      ‖f x z‖ ≤ B ∧ ‖fderiv ℝ (fun v => f x (z.1, v)) z.2‖ ≤ B ∧
        ∀ z' ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r, ‖f x z - f x z'‖ ≤ B * ‖z - z'‖ ∧
          ‖fderiv ℝ (fun v => f x (z.1, v)) z.2 - fderiv ℝ (fun v => f x (z'.1, v)) z'.2‖ ≤
            B * ‖z - z'‖ := by
  set W : Set ((ℝ × ℝ) × P × (Fin d → ℂ)) := strip ×ˢ U ×ˢ ball 0 ρ with hW
  set F : (ℝ × ℝ) × P × (Fin d → ℂ) → G := fun q => f q.1 q.2
  set D : (ℝ × ℝ) × P × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] G := fun q => fderiv ℝ (fun v => f q.1 (q.2.1, v)) q.2.2
  have hWu : UniqueDiffOn ℝ W := by
    refine UniqueDiffOn.prod ?_ (hU.uniqueDiffOn.prod isOpen_ball.uniqueDiffOn)
    rw [← puncturedStrip_empty]
    exact uniqueDiffOn_puncturedStrip ∅
  have hsec : ∀ q ∈ W, HasFDerivAt (fun v => f q.1 (q.2.1, v))
      ((fderivWithin ℝ F W q).comp ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)))) q.2.2 := fun q hq => by
    have hι : HasFDerivAt (fun v : (Fin d → ℂ) => (q.1, q.2.1, v))
        ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)))
        q.2.2 := by
      have h₁ : HasFDerivAt (fun v : (Fin d → ℂ) => (q.2.1, v)) (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)) q.2.2 :=
        hasFDerivAt_prodMk_right q.2.1 q.2.2
      exact (hasFDerivAt_prodMk_right q.1 q.2).comp q.2.2 h₁
    exact (((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp q.2.2
      hι.hasFDerivWithinAt (t := W) (s := ball (0 : (Fin d → ℂ)) ρ)
      fun w hw => ⟨hq.1, hq.2.1, hw⟩).hasFDerivAt (isOpen_ball.mem_nhds hq.2.2)
  have hD : ContDiffOn ℝ ∞ D W :=
    ((hf.fderivWithin hWu le_rfl).clm_comp contDiffOn_const).congr fun q hq => (hsec q hq).fderiv
  set K : Set ((ℝ × ℝ) × P × (Fin d → ℂ)) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ×ˢ S ×ˢ closedBall 0 r
  have hKW : K ⊆ W := fun q hq =>
    ⟨⟨hq.1.1, trivial⟩, hSU hq.2.1, closedBall_subset_ball hr hq.2.2⟩
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (hS.prod (isCompact_closedBall _ _))
  have hKc : Convex ℝ K :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (hSc.prod (convex_closedBall _ _))
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKW)
  obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin hWu (by simp)).mono hKW)
  obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn (hD.continuousOn.mono hKW)
  obtain ⟨A₃, hA₃⟩ := hK.exists_bound_of_continuousOn
    ((hD.continuousOn_fderivWithin hWu (by simp)).mono hKW)
  refine ⟨fun x hx z hz => (hsec (x, z) ⟨hx, hz⟩).differentiableAt.hasFDerivAt, hD.continuousOn,
    max (max A₀ A₁) (max A₂ (max A₃ 0)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun x hx z hz => ?_⟩
  have hc : GLUB.clampTime R x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R := GLUB.clampTime_mem hR hx.1
  have hcs : GLUB.clampTime R x ∈ strip := ⟨hc.1, trivial⟩
  have hK' : ∀ {w}, w ∈ S ×ˢ closedBall (0 : (Fin d → ℂ)) r → ((GLUB.clampTime R x, w) : _ × P × (Fin d → ℂ)) ∈ K :=
    fun hw => ⟨hc, hw⟩
  have hU' : ∀ {w : P × (Fin d → ℂ)}, w ∈ S ×ˢ closedBall (0 : (Fin d → ℂ)) r → w ∈ U ×ˢ ball (0 : (Fin d → ℂ)) ρ :=
    fun hw => ⟨hSU hw.1, closedBall_subset_ball hr hw.2⟩
  have hDe : ∀ w ∈ S ×ˢ closedBall (0 : (Fin d → ℂ)) r,
      fderiv ℝ (fun v => f x (w.1, v)) w.2 = D (GLUB.clampTime R x, w) := fun w hw =>
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds (hU' hw).2)
      fun v hv => hend x hx (w.1, v) ⟨(hU' hw).1, hv⟩)
  have hslice : ∀ {H : Type _} [NormedAddCommGroup H] [NormedSpace ℝ H]
      {g : (ℝ × ℝ) × P × (Fin d → ℂ) → H}, ContDiffOn ℝ ∞ g W → ∀ {A : ℝ},
      (∀ q ∈ K, ‖fderivWithin ℝ g W q‖ ≤ A) → ∀ w ∈ S ×ˢ closedBall (0 : (Fin d → ℂ)) r,
      ∀ w' ∈ S ×ˢ closedBall (0 : (Fin d → ℂ)) r,
        ‖g (GLUB.clampTime R x, w) - g (GLUB.clampTime R x, w')‖ ≤ A * ‖w - w'‖ := by
    intro H _ _ g hg A hA w hw w' hw'
    refine (hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderivWithin ℝ g W)
      (fun q hq => (((hg q (hKW hq)).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono hKW)
      hA (hK' hw') (hK' hw)).trans_eq ?_
    simp [Prod.norm_def]
  refine ⟨?_, ?_, fun z' hz' => ⟨?_, ?_⟩⟩
  · rw [hend x hx z (hU' hz)]
    exact (hA₀ _ (hK' hz)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [hDe z hz]
    exact (hA₂ _ (hK' hz)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hend x hx z (hU' hz), hend x hx z' (hU' hz')]
    exact (hslice hf hA₁ z hz z' hz').trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · rw [hDe z hz, hDe z' hz']
    exact (hslice hD hA₃ z hz z' hz').trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))

variable {U S : Set P} {ρ R r : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- **Coefficients along a varying parameter.**  There is one bound `B` such that along every
continuous parameter with values in a compact convex set the coefficients are those of a
quasilinear map with bound `B`, at two parameters they differ by at most `B` times their
distance, and the term of order zero at the zero section vanishes beyond `R`. -/
theorem exists_coefficients_along [FiniteDimensional ℝ P] (p : ℝ≥0∞)
    (h : TR.IsStripCoeff U ρ R a b) (hS : IsCompact S) (hSc : Convex ℝ S) (hSU : S ⊆ U)
    (hr : 0 < r) (hrρ : r < ρ) :
    ∃ B, 0 ≤ B ∧
      (∀ σ : ℝ × ℝ → P, Continuous σ → (∀ x, σ x ∈ S) →
        ∃ K : GLUB.Coefficients (puncturedMeasure (∅ : Finset ℝ)) p (Fin d → ℂ),
          K.radius = r ∧ K.bound = B ∧ (∀ x v, K.a x v = a x (σ x, v)) ∧
            (∀ x v, K.b x v = scaledZero ∅ b x (σ x, v)) ∧
            (∀ x v, K.Da x v = fderiv ℝ (fun v => a x (σ x, v)) v) ∧
            ∀ x v, K.Db x v = fderiv ℝ (fun v => b x (σ x, v)) v) ∧
      ∀ x ∈ strip, ∀ c ∈ S, ∀ c' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖a x (c, v) - a x (c', v)‖ ≤ B * ‖c - c'‖ ∧
        ‖fderiv ℝ (fun v => a x (c, v)) v - fderiv ℝ (fun v => a x (c', v)) v‖ ≤ B * ‖c - c'‖ ∧
        ‖fderiv ℝ (fun v => b x (c, v)) v - fderiv ℝ (fun v => b x (c', v)) v‖ ≤ B * ‖c - c'‖ ∧
        ‖b x (c, v) - b x (c', v)‖ ≤ B * ‖c - c'‖ * (‖v‖ + (core ∅ (max R 0)).indicator 1 x) := by
  set E := Fin d → ℂ
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hend : ∀ x ∈ strip, ∀ z ∈ U ×ˢ ball (0 : E) ρ,
      a x z = a (GLUB.clampTime R' x) z ∧ b x z = b (GLUB.clampTime R' x) z := by
    rintro ⟨s, t⟩ hs z hz
    rcases le_total R' t with ht | ht
    · have hcl : GLUB.clampTime R' (s, t) = (s, R') := by
        simp only [GLUB.clampTime, min_eq_left ht]
        rw [max_eq_right (by linarith)]
      have h₁ := h.static_pos s hs.1 t ((le_max_left _ _).trans ht) z hz
      have h₂ := h.static_pos s hs.1 R' (le_max_left _ _) z hz
      rw [hcl]
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
    rcases le_total t (-R') with ht' | ht'
    · have hcl : GLUB.clampTime R' (s, t) = (s, -R') := by
        simp only [GLUB.clampTime, min_eq_right ht]
        rw [max_eq_left ht']
      have h₁ := h.static_neg s hs.1 t (ht'.trans (neg_le_neg (le_max_left _ _))) z hz
      have h₂ := h.static_neg s hs.1 (-R') (neg_le_neg (le_max_left _ _)) z hz
      rw [hcl]
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
    · simp only [GLUB.clampTime, min_eq_right ht, max_eq_right ht', and_self]
  obtain ⟨hda, hfa, Ba, hBa, hla⟩ := exists_bounds_of_static h.contDiffOn_lead h.isOpen hS hSc hSU
    hrρ hR' fun x hx z hz => (hend x hx z hz).1
  obtain ⟨hdb, hfb, Bb, hBb, hlb⟩ := exists_bounds_of_static h.contDiffOn_zero h.isOpen hS hSc hSU
    hrρ hR' fun x hx z hz => (hend x hx z hz).2
  have hball : closedBall (0 : E) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hmax : Ba ≤ max Ba Bb ∧ Bb ≤ max Ba Bb := ⟨le_max_left _ _, le_max_right _ _⟩
  have hnorm : ∀ (c c' : P) (v : E), ‖((c, v) : P × E) - (c', v)‖ = ‖c - c'‖ := fun c c' v => by
    simp [Prod.norm_def]
  have hnorm' : ∀ (c : P) (v w : E), ‖((c, v) : P × E) - (c, w)‖ = ‖v - w‖ := fun c v w => by
    simp [Prod.norm_def]
  have hsc : ∀ x, scale (∅ : Finset ℝ) x = 1 := fun x => by
    simp [scale, unscale, puncturedDensity]
  have hzero : ∀ x ∈ strip, x ∉ core ∅ R' → ∀ c ∈ S, b x (c, 0) = 0 := fun x hx hxK c hc => by
    refine h.end_zero x hx ?_ c (hSU hc)
    by_contra hlt
    exact hxK ⟨⟨hx.1, abs_le.1 ((not_le.1 hlt).le.trans (le_max_left _ _))⟩, by simp⟩
  refine ⟨max Ba Bb, hBa.trans hmax.1, fun σ hσ hσS => ?_, fun x hx c hc c' hc' v hv => ?_⟩
  · have hS' : ∀ᵐ x ∂puncturedMeasure (∅ : Finset ℝ), x ∈ strip :=
      (ae_mem_puncturedStrip ∅).mono fun x hx => puncturedStrip_subset hx
    have hcomp : ∀ {H : Type _} [NormedAddCommGroup H] {g : (ℝ × ℝ) × P × E → H},
        ContinuousOn g (strip ×ˢ U ×ˢ ball 0 ρ) →
        ContinuousOn (fun q : (ℝ × ℝ) × E => g (q.1, σ q.1, q.2))
          (puncturedStrip ∅ ×ˢ closedBall 0 r) := fun hg =>
      hg.comp (continuous_fst.prodMk ((hσ.comp continuous_fst).prodMk continuous_snd)).continuousOn
        fun q hq => ⟨puncturedStrip_subset hq.1, hSU (hσS _), hball hq.2⟩
    refine ⟨{
      a := fun x v => a x (σ x, v)
      b := fun x v => scaledZero ∅ b x (σ x, v)
      Da := fun x v => fderiv ℝ (fun v => a x (σ x, v)) v
      Db := fun x v => fderiv ℝ (fun v => b x (σ x, v)) v
      radius := r
      bound := max Ba Bb
      radius_pos := hr
      bound_nonneg := hBa.trans hmax.1
      ae_hasFDeriv_a := hS'.mono fun x hx v hv =>
        (hda x hx (σ x, v) ⟨hSU (hσS _), hball hv⟩).hasFDerivWithinAt
      ae_hasFDeriv_b := ?_
      ae_bound := ?_
      ae_lipschitz := ?_
      aestronglyMeasurable_comp := fun u hu hmem => ?_
      memLp_b_zero := ?_ }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl⟩
    · filter_upwards [hS'] with x hx v hv
      simp only [scaledZero, hsc, one_smul]
      exact (hdb x hx (σ x, v) ⟨hSU (hσS _), hball hv⟩).hasFDerivWithinAt
    · filter_upwards [hS'] with x hx v hv
      exact ⟨(hla x hx (σ x, v) ⟨hσS _, hv⟩).1.trans hmax.1,
        (hla x hx (σ x, v) ⟨hσS _, hv⟩).2.1.trans hmax.1,
        (hlb x hx (σ x, v) ⟨hσS _, hv⟩).2.1.trans hmax.2⟩
    · filter_upwards [hS'] with x hx v hv w hw
      have h₁ := ((hla x hx (σ x, v) ⟨hσS _, hv⟩).2.2 (σ x, w) ⟨hσS _, hw⟩).2
      have h₂ := ((hlb x hx (σ x, v) ⟨hσS _, hv⟩).2.2 (σ x, w) ⟨hσS _, hw⟩).2
      rw [hnorm'] at h₁ h₂
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hmax.1 (norm_nonneg _)),
        h₂.trans (mul_le_mul_of_nonneg_right hmax.2 (norm_nonneg _))⟩
    · exact ⟨aestronglyMeasurable_comp (hcomp h.contDiffOn_lead.continuousOn) hu hmem,
        (aestronglyMeasurable_comp (hcomp h.contDiffOn_zero.continuousOn) hu hmem).congr
          (Eventually.of_forall fun x => by simp [scaledZero, hsc]),
        aestronglyMeasurable_comp (hcomp hfa) hu hmem,
        aestronglyMeasurable_comp (hcomp hfb) hu hmem⟩
    · have hm := aestronglyMeasurable_comp (u := fun _ => (0 : E))
        (hcomp h.contDiffOn_zero.continuousOn) aestronglyMeasurable_const
        (Eventually.of_forall fun _ => mem_closedBall_self hr.le)
      refine MemLp.of_le (memLp_indicator_const p (isCompact_core ∅ R').measurableSet Bb
        (Or.inr (measure_core_lt_top ∅ R').ne))
        (hm.congr (Eventually.of_forall fun x => by simp [scaledZero, hsc])) ?_
      filter_upwards [hS'] with x hx
      simp only [scaledZero, hsc, one_smul]
      by_cases hxK : x ∈ core ∅ R'
      · rw [indicator_of_mem hxK, Real.norm_of_nonneg hBb]
        exact (hlb x hx (σ x, 0) ⟨hσS _, mem_closedBall_self hr.le⟩).1
      · simp [hzero x hx hxK _ (hσS x), indicator_of_notMem hxK]
  obtain ⟨h₁, h₂⟩ := (hla x hx (c, v) ⟨hc, hv⟩).2.2 (c', v) ⟨hc', hv⟩
  obtain ⟨h₃, h₄⟩ := (hlb x hx (c, v) ⟨hc, hv⟩).2.2 (c', v) ⟨hc', hv⟩
  rw [hnorm] at h₁ h₂ h₃ h₄
  have hB := fun {t : ℝ} (ht : 0 ≤ t) => And.intro (mul_le_mul_of_nonneg_right hmax.1 ht)
    (mul_le_mul_of_nonneg_right hmax.2 ht)
  refine ⟨h₁.trans (hB (norm_nonneg _)).1, h₂.trans (hB (norm_nonneg _)).1,
    h₄.trans (hB (norm_nonneg _)).2, ?_⟩
  have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr.le
  have hmvt : ‖(b x (c, v) - b x (c', v)) - (b x (c, 0) - b x (c', 0))‖ ≤
      max Ba Bb * ‖c - c'‖ * ‖v - 0‖ := by
    refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => b x (c, v) - b x (c', v)) (fun w hw =>
        ((hdb x hx (c, w) ⟨hSU hc, hball hw⟩).sub
          (hdb x hx (c', w) ⟨hSU hc', hball hw⟩)).hasFDerivWithinAt) (fun w hw => ?_) h0 hv
    have := ((hlb x hx (c, w) ⟨hc, hw⟩).2.2 (c', w) ⟨hc', hw⟩).2
    rw [hnorm] at this
    exact this.trans (hB (norm_nonneg _)).2
  have hzb : ‖b x (c, 0) - b x (c', 0)‖ ≤
      max Ba Bb * ‖c - c'‖ * (core ∅ R').indicator 1 x := by
    by_cases hxK : x ∈ core ∅ R'
    · have := ((hlb x hx (c, 0) ⟨hc, h0⟩).2.2 (c', 0) ⟨hc', h0⟩).1
      rw [hnorm] at this
      simpa [indicator_of_mem hxK] using this.trans (hB (norm_nonneg _)).2
    · simp [hzero x hx hxK c hc, hzero x hx hxK c' hc', indicator_of_notMem hxK]
  rw [sub_zero] at hmvt
  linarith [norm_le_norm_add_norm_sub' (b x (c, v) - b x (c', v)) (b x (c, 0) - b x (c', 0)),
    mul_add (max Ba Bb * ‖c - c'‖) ‖v‖ ((core ∅ R').indicator 1 x)]

end FloerAnalysis.Punctured
