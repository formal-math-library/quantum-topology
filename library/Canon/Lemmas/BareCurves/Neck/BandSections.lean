/-
Solutions over the band of a curve as sections over two half discs.
-/
import Canon.Lemmas.BareCurves.Neck.BandDiscs
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.BareCurves.Neck.MapInverse
import Canon.Lemmas.BareCurves.Neck.PolarSections
import Canon.Lemmas.BareCurves.Neck.ThinSolutions

/-!
# Solutions over a band as sections over the half discs

The solutions over the band of a curve are functions of the coordinate of the first half disc.  They
are carried to the limit curve, where they are near sections over both half discs.

## Main definitions

* `BareCurves.Band.thinField B r w`: the field `w` in the coordinate of the first half disc.
* `BareCurves.Band.Turns.carriedField T ε w`: the field `w`, carried to the limit curve.

## Main results

* `BareCurves.Band.Turns.eventually_thinField`: solutions over the band solve the equation of the
  model.
* `BareCurves.Band.Turns.exists_forall_near`: **they are near sections over both half discs**.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {B : Band J' i t₀ u}

/-- The imaginary part of the point that is glued to a given one. -/
theorem neg_div_im (r : ℝ) (a : ℂ) : (-(r : ℂ) / a).im = r * a.im / Complex.normSq a := by
  rw [Complex.div_im]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, zero_div, Complex.neg_re,
    Complex.ofReal_re, zero_sub, neg_mul, neg_div, neg_neg]

/-- The point that is glued to a point of a half disc. -/
theorem neg_div_mem_halfDisc {r s : ℝ} {a : ℂ} (hr : 0 ≤ r) (ha : 0 ≤ a.im) (h : r < s * ‖a‖) :
    -(r : ℂ) / a ∈ halfDisc s := by
  have h0 : 0 < ‖a‖ := (norm_nonneg a).lt_of_ne fun h0 => by
    rw [← h0, mul_zero] at h
    exact h.not_ge hr
  refine ⟨?_, ?_⟩
  · rw [neg_div_im]
    exact div_nonneg (mul_nonneg hr ha) (Complex.normSq_nonneg a)
  · rwa [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr, div_lt_iff₀ h0]

/-- There are interior points near every point of a half disc. -/
theorem IsEdgeDisc.frequently_im_pos {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ : ℝ} {α : ℂ → S} (hα : IsEdgeDisc ρ α) {a : ℂ}
    (ha : a ∈ halfDisc ρ) {O : Set ℂ} (hO : IsOpen O) (haO : a ∈ O) :
    ∃ᶠ q in 𝓝 (α a), ∃ b ∈ halfDisc ρ ∩ O, 0 < b.im ∧ α b = q := by
  have h1 : Tendsto (fun s : ℝ => a + s * Complex.I) (𝓝[>] 0) (𝓝 a) := by
    have h2 : Continuous fun s : ℝ => a + s * Complex.I := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, a + s * Complex.I ∈ halfDisc ρ ∩ O ∧
      0 < (a + s * Complex.I).im := by
    filter_upwards [self_mem_nhdsWithin, h1.eventually (hO.mem_nhds haO),
      h1.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds ha.2)] with s hs h3 h4
    have h5 : 0 < (a + s * Complex.I).im := by
      simpa using add_pos_of_nonneg_of_pos ha.1 hs
    exact ⟨⟨⟨h5.le, h4⟩, h3⟩, h5⟩
  exact ((hα.contMDiffOn.continuousOn a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨h1, h2.mono fun s hs => hs.1.1⟩)).frequently
      (h2.mono fun s hs => ⟨_, hs.1, hs.2, rfl⟩).frequently

/-- Normal fields that are holomorphic up to tangent vectors are holomorphic. -/
theorem antiDeriv_eq_zero {z : ℂ → Fin 3 → ℂ} {a : ℂ} (hz : DifferentiableAt ℝ z a)
    (h0 : ∀ᶠ b in 𝓝 a, z b 0 + z b 1 = 0) {c s : ℂ} (hs : ‖s‖ ≠ 1)
    (hc : antiDeriv z a = c • bandTangent s) : antiDeriv z a = 0 := by
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := .proj 0 + .proj 1
  have h1 (v : ℂ) : l (fderiv ℝ z a v) = 0 := by
    have h2 : HasFDerivAt (fun b => l (z b)) ((l.restrictScalars ℝ).comp (fderiv ℝ z a)) a :=
      (l.restrictScalars ℝ).hasFDerivAt.comp a hz.hasFDerivAt
    have h3 : HasFDerivAt (fun b => l (z b)) (0 : ℂ →L[ℝ] ℂ) a :=
      (hasFDerivAt_const 0 a).congr_of_eventuallyEq h0
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2.unique h3)
  have h2 : l (antiDeriv z a) = 0 := by
    rw [antiDeriv, map_add, map_smul, h1, h1, smul_zero, add_zero]
  have h3 : c * (1 + (s ^ 2)⁻¹) = 0 := by
    rw [hc, map_smul] at h2
    exact h2
  rcases mul_eq_zero.1 h3 with rfl | h4
  · rw [hc, zero_smul]
  · refine absurd ?_ hs
    have h5 : s ^ 2 = -1 := by
      rw [← inv_inv (s ^ 2), eq_neg_of_add_eq_zero_right h4]
      norm_num
    have h6 := congrArg norm h5
    rw [norm_pow, norm_neg, norm_one] at h6
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 h6

private theorem im_eq_zero_of_eq_add {ε : ℝ} (hε : ε ≠ 0) {a c : ℂ} (ha0 : a ≠ 0) (ha : a.im = 0)
    {z x : Fin 3 → ℂ} (hx : ∀ k, (x k).im = 0) (hz : z = x + c • bandTangent (a / ε)) :
    (a * z 1 - (ε ^ 2 : ℝ) / a * z 0).im = 0 ∧ (z 2).im = 0 := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have h0 : z 0 = x 0 + c * 1 := congrFun hz 0
  have h1 : z 1 = x 1 + c * ((a / ε) ^ 2)⁻¹ := congrFun hz 1
  have h2 : z 2 = x 2 + c * 0 := congrFun hz 2
  constructor
  · have h3 : a * z 1 - (ε ^ 2 : ℝ) / a * z 0 = a * x 1 - (ε ^ 2 : ℝ) / a * x 0 := by
      rw [h0, h1]
      push_cast
      field_simp
      ring
    have ha' : a = a.re := Complex.ext rfl ha
    have hx' (k) : x k = (x k).re := Complex.ext rfl (hx k)
    rw [h3, ha', hx' 0, hx' 1, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.ofReal_im]
  · rw [h2, mul_zero, add_zero, hx]

private theorem eq_smul_bandTangent {ε : ℝ} (hε : ε ≠ 0) {a : ℂ} (ha0 : a ≠ 0) {z : Fin 3 → ℂ}
    (h : a * z 1 - (ε ^ 2 : ℝ) / a * z 0 = 0) (h' : z 2 = 0) :
    z = z 0 • bandTangent (a / ε) := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  funext k
  fin_cases k
  · exact (mul_one _).symm
  · change z 1 = z 0 * ((a / ε) ^ 2)⁻¹
    refine mul_left_cancel₀ ha0 ((sub_eq_zero.1 h).trans ?_)
    push_cast
    field_simp
  · exact h'.trans (mul_zero _).symm

private theorem norm_sub_le_of_mul {s φ ζ y : ℂ} {κ P Q : ℝ} (hφ : (1 + s) * ζ = φ) (hs : ‖s‖ ≤ κ)
    (hκ : κ ≤ 1 / 2) (h1 : ‖φ - y‖ ≤ P) (h2 : ‖φ‖ ≤ Q) : ‖ζ - y‖ ≤ P + 2 * κ * Q := by
  have h3 : ‖s * ζ‖ ≤ κ * ‖ζ‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg ζ)
  have h4 : ‖ζ‖ ≤ 2 * Q := by
    have h5 : ζ = φ - s * ζ := by rw [← hφ]; ring
    have h6 : ‖ζ‖ ≤ ‖φ‖ + ‖s * ζ‖ := by
      conv_lhs => rw [h5]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg ζ]
  have h5 : ζ - y = φ - y - s * ζ := by rw [← hφ]; ring
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  have h6 : 0 ≤ κ := (norm_nonneg s).trans hs
  nlinarith

namespace Band

/-- Points with `a * b = -r` are glued. -/
theorem map_left_eq {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a b : ℂ}
    (ha : a ∈ halfDisc B.radius) (hb : b ∈ halfDisc B.radius) (hab : a * b = -r) :
    B.map r (B.left a) = B.map r (B.right b) := by
  have h1 : ‖a‖ * ‖b‖ = r := by
    rw [← norm_mul, hab, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  refine (B.map_eq_map_iff r hr _ ?_ _ ?_).2 (.inr ⟨a, ha, b, hb, hab, rfl⟩)
  · refine (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2 ?_
    have h2 : 0 < ‖a‖ := pos_of_mul_pos_left (h1 ▸ hr.1) (norm_nonneg b)
    nlinarith [hb.2]
  · rw [offDiscs_swap]
    refine (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 ?_
    have h2 : 0 < ‖b‖ := pos_of_mul_pos_right (h1 ▸ hr.1) (norm_nonneg a)
    nlinarith [ha.2]

/-- The points of the band. -/
theorem map_left_notMem {r ρ : ℝ} (hr : r ∈ Ioo 0 (ρ ^ 2)) (hρ : ρ ∈ Ioc 0 B.radius) {a : ℂ}
    (ha : a ∈ halfDisc ρ) (har : r < ρ * ‖a‖) :
    B.map r (B.left a) ∉ B.map r '' (B.parts (ball 0 ρ))ᶜ := by
  have haB : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans_le hρ.2⟩
  rintro ⟨q, hq, hqa⟩
  have hq' := (B.notMem_parts_iff hρ.2).1 hq
  have hqo : q ∈ offDiscs B.radius r B.left B.right := fun b hb hbr => hq' b ⟨hb.1, by
    nlinarith [hr.2, hρ.2, hρ.1, norm_nonneg b]⟩
  have hao := (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint haB).2
    (har.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a)))
  rcases (B.map_eq_map_iff r ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ.1.le hρ.2 2)⟩ q hqo _
    hao).1 hqa with h1 | ⟨c, hc, b, hb, hcb, h1⟩
  · exact (hq' a ha).1 h1
  · rcases Sym2.eq_iff.1 h1 with ⟨-, h2⟩ | ⟨h2, h3⟩
    · exact disjoint_left.1 B.disjoint ⟨a, haB, rfl⟩ ⟨b, hb, h2.symm⟩
    · obtain rfl := B.isEdgeDisc_left.injOn haB hc h3
      have h4 : ‖a‖ * ‖b‖ = r := by
        rw [← norm_mul, hcb, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have h5 : 0 < ‖a‖ := pos_of_mul_pos_left (h4 ▸ hr.1) (norm_nonneg b)
      exact (hq' b ⟨hb.1, by nlinarith⟩).2 h2

/-- Near the points of the band the domain of the curve is parametrised by the first half disc. -/
theorem contMDiffWithinAt_map_left {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ}
    (ha : a ∈ halfDisc B.radius) (har : r < B.radius * ‖a‖) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun b => B.map r (B.left b)) (halfDisc B.radius) a := by
  have := u.borderedRiemannSurface.toT2Space
  exact ((B.contMDiffOn_map r hr).contMDiffAt ((isOpen_offDiscs B.radius_pos B.isEdgeDisc_left
    B.isEdgeDisc_right hr.2).mem_nhds ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2
      har))).comp_contMDiffWithinAt a (B.isEdgeDisc_left.contMDiffOn a ha)

/-- A field along the curve with a band in the coordinate of the first half disc. -/
def thinField (B : Band J' i t₀ u) (r : ℝ) (w : (B.curve r).carrier → E) (a : ℂ) : Fin 3 → ℂ :=
  chartVector (B.chart r) ((B.curve r).toFun (B.map r (B.left a))) (w (B.map r (B.left a)))

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
  {e : ℂ → Fin 3 → ℂ}

/-- **Solutions over the band in the coordinate**: they solve the equation of the model, are real at
the boundary up to tangent vectors, and are zero where they are tangent to the curve. -/
theorem Turns.eventually_thinField (T : B.Turns N W) (hN : IsBandModel N W e)
    (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε),
      (∀ p ∉ B.map (ε ^ 2) '' (B.parts (ball 0 ρ))ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
          (fun p => -(T.turn ε p).comp (T.turn ε p)) (fun p => t • T.term ε p) w p = 0) →
      let z := B.thinField (ε ^ 2) w
      ContinuousOn z {a | 0 ≤ a.im ∧ ε ^ 2 < ρ * ‖a‖ ∧ ‖a‖ < ρ} ∧
        ∀ a : ℂ, 0 ≤ a.im → ε ^ 2 < ρ * ‖a‖ → ‖a‖ < ρ →
          (0 < a.im → DifferentiableAt ℝ z a ∧ ∃ c : ℂ,
            antiDeriv z a + (t / ε : ℂ) • W (a / ε) (z a) = c • bandTangent (a / ε)) ∧
          (a.im = 0 → ∃ (x : Fin 3 → ℂ) (c : ℂ), (∀ k, (x k).im = 0) ∧
            z a = x + c • bandTangent (a / ε)) ∧
          ((∃ c : ℂ, z a = c • bandTangent (a / ε)) → w (B.map (ε ^ 2) (B.left a)) = 0) := by
  filter_upwards [hB, T.isBoundaryRotation, T.turn_left, T.term_left, Ioo_mem_nhdsGT hρ.1] with ε
    hu hI hIN hAW hε t w hw h0 z
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : ε ^ 2 ∈ Ioo 0 (ρ ^ 2) := ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero⟩
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  have key (a : ℂ) (h1 : 0 ≤ a.im) (h2 : ε ^ 2 < ρ * ‖a‖) (h3 : ‖a‖ < ρ) :
      a ∈ halfDisc B.radius ∧ ε ^ 2 < B.radius * ‖a‖ ∧ a ∈ halfDisc T.size ∧
        ε ^ 2 < T.size * ‖a‖ :=
    ⟨⟨h1, h3.trans_le hρB.2⟩, h2.trans_le (mul_le_mul_of_nonneg_right hρB.2 (norm_nonneg a)),
      ⟨h1, h3.trans_le hρ.2⟩, h2.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))⟩
  refine ⟨fun a ha => ?_, fun a h1 h2 h3 => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := key a ha.1 ha.2.1 ha.2.2
    have h3 := (B.isFlatChart.contMDiffAt_chartVector (B.chart_curve hrB h1 h2).2.1
      (hw.1 _)).comp_contMDiffWithinAt a (contMDiffWithinAt_map_left hrB h1 h2)
    exact h3.continuousWithinAt.mono fun b hb => (key b hb.1 hb.2.1 hb.2.2).1
  · obtain ⟨h4, h5, h6, h7⟩ := key a h1 h2 h3
    obtain ⟨h8, h9, h10⟩ := B.chart_curve hrB h4 h5
    have ha : a / ε ∈ {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} := by
      refine ⟨div_ne_zero (norm_pos_iff.1 (pos_of_mul_pos_right (hr.1.trans h2) hρ.1.le)) hε0, ?_⟩
      rw [Complex.div_ofReal_im]
      exact lt_of_lt_of_le (by norm_num) (div_nonneg h1 hε.1.le)
    have hIN' := hIN a h6 h7
    have hAW' := hAW a h6 h7
    rw [h8] at hIN' hAW'
    refine ⟨fun h11 => ?_, fun h11 => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have h12 : halfDisc B.radius ∈ 𝓝 a := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h11,
          (isOpen_lt continuous_norm continuous_const).mem_nhds h4.2] with b hb hb'
          using ⟨le_of_lt hb, hb'⟩
      have h13 := map_left_notMem hr hρB ⟨h1, h3⟩ h2
      refine hN.1.exists_antiDeriv_eq B.isFlatChart hu (l := .proj 0)
        (((contMDiffWithinAt_map_left hrB h4 h5).contMDiffAt h12).mdifferentiableAt (by simp)) h9 ha
        ?_ ?_ hIN' hAW' hw.1 (h0 _ h13)
      · rw [h10]
        rfl
      · rw [B.parts_ball hρB.2] at h13
        filter_upwards [B.eventually_exists_eq hr.1 hr.2 hρB h13] with q hq
        obtain ⟨b, hb, hbr, rfl⟩ := hq
        obtain ⟨h14, h15, -⟩ := key b hb.1 hbr hb.2
        rw [(B.chart_curve hrB h14 h15).2.2]
        rfl
    · refine hN.1.exists_real_add B.isFlatChart hi h9 ha hIN' hw ?_
      exact (B.map_mem_boundary_iff _ hrB _ ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint
        h4).2 h5)).2 ((B.isEdgeDisc_left.mem_boundary_iff a h4).2 h11)
    · have h12 : T.turn ε (B.map (ε ^ 2) (B.left a)) (w (B.map (ε ^ 2) (B.left a))) = 0 :=
        B.isFlatChart.injective_mfderiv _ h9 (((hIN' _).trans
          ((hN.1.turn_eq_zero_iff _ ha _).2 ⟨c, hc⟩)).trans (map_zero _).symm)
      rw [← neg_eq_zero, ← hw.2.1, h12, map_zero]

/-- Off small half discs the limit curve and the curves with a band have a common part. -/
theorem Turns.exists_isCommonPart [FiniteDimensional ℝ E] (T : B.Turns N W)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 B.radius) : ∃ ψ : ∀ r, (B.curve r).carrier → u.carrier,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun
        (B.curve (ε ^ 2)).toFun (B.parts (ball 0 δ))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε)
          (T.transportInv ε) T.limit (T.turn ε) := by
  have := u.borderedRiemannSurface.toT2Space
  have hoff (p) (hp : p ∈ (B.parts (ball 0 δ))ᶜ) := (B.notMem_parts_iff hδ.2.le).1 hp
  obtain ⟨ψ, hψ⟩ := B.exists_inverse (δ := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.1, hδ.2]⟩
  have h1 := ((T.isTransport δ hδ.1).mono hoff).eventually_isCommonPart
    (B.isOpen_parts isOpen_ball).isClosed_compl.isCompact (v := fun e => B.curve (e ^ 2))
    (φ := fun e => B.map (e ^ 2)) (ψ := fun e => ψ (e ^ 2)) (I := T.limit) (I' := T.turn)
    (by simpa [B.path_zero] using hu.contMDiff) (hB.mono fun r hr => hr.contMDiff) (by
      filter_upwards [tendsto_sq_nhdsGT (Ioo_mem_nhdsGT (pow_pos (half_pos hδ.1) 2))] with e he p hp
      refine hψ _ he p fun a ha ha' => hoff p hp a ⟨ha.1, ?_⟩
      linarith [le_of_mul_le_mul_left ha' B.radius_pos, hδ.1])
    ((T.turn_map δ hδ.1).mono fun e he p hp => (he p (hoff p hp)).1)
  refine ⟨ψ, ?_⟩
  simpa [B.path_zero, B.time_zero] using h1

/-- A section along the curve with a band, carried to the limit curve, in coordinates. -/
def Turns.carriedField (T : B.Turns N W) (ε : ℝ) (w : (B.curve (ε ^ 2)).carrier → E)
    (p : u.carrier) : Fin 3 → ℂ :=
  chartVector (B.chart 0) (u.toFun p) (T.transportInv ε p (w (B.map (ε ^ 2) p)))

/-- Over the annuli the section carried to the limit curve has the same coordinates. -/
theorem Turns.eventually_carriedField_eq (T : B.Turns N W) {δ : ℝ} (hδ : δ ∈ Ioc 0 T.size)
    {ψ : ∀ r, (B.curve r).carrier → u.carrier} (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun (B.curve (ε ^ 2)).toFun
        (B.parts (ball 0 δ))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε) (T.transportInv ε) T.limit
          (T.turn ε)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε), ∀ a ∈ halfDisc T.size, δ ≤ ‖a‖ →
        let F := T.carriedField ε w
        (F (B.left a) = B.thinField (ε ^ 2) w a ∧ F (B.left a) 0 + F (B.left a) 1 = 0) ∧
          F (B.right a) = B.thinField (ε ^ 2) w (-ε ^ 2 / a) ∧
            F (B.right a) 0 + F (B.right a) 1 = 0 := by
  filter_upwards [hC, nhdsWithin_le_nhds T.transport_left, nhdsWithin_le_nhds T.transport_right,
    Ioo_mem_nhdsGT hδ.1] with ε hC hl hr hε w hw a ha haδ F
  have hr0 : 0 < ε ^ 2 := pow_pos hε.1 2
  have ha0 : a ≠ 0 := norm_pos_iff.1 (hδ.1.trans_le haδ)
  have haB : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans T.size_lt⟩
  have haT : ε ^ 2 < T.size * ‖a‖ := by
    have h1 := hε.1
    have h2 := hε.2
    have h3 := hδ.2
    nlinarith
  have haR : ε ^ 2 < B.radius * ‖a‖ := haT.trans_le
    (mul_le_mul_of_nonneg_right T.size_lt.le (norm_nonneg a))
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) := ⟨hr0, pow_lt_pow_left₀
    (hε.2.trans_le (hδ.2.trans T.size_lt.le)) hε.1.le two_ne_zero⟩
  have haδ' : a ∉ ball 0 δ := fun h => haδ.not_gt (mem_ball_zero_iff.1 h)
  -- the carried section is normal
  have hn (p) (hp : p ∈ (B.parts (ball 0 δ))ᶜ) (hp' : p ∈ B.parts (ball 0 T.size)) :
      F p = B.normalForm p (F p) • ![-1, 1, 0] + F p 2 • ![0, 0, 1] := by
    have h1 := T.isFlatPart.chartVector_normal hp' (T.transportInv ε p (w (B.map (ε ^ 2) p)))
    rwa [← hC.symm_turn hp, ← hC.symm_turn hp, hw.2.1, map_neg, map_neg, map_neg, neg_neg] at h1
  constructor
  · have h1 : B.left a ∈ (B.parts (ball 0 δ))ᶜ := fun h => haδ' ((B.left_mem_parts haB).1 h)
    have h2 := hn _ h1 ((B.left_mem_parts haB).2 (mem_ball_zero_iff.2 ha.2))
    have h3 := hl a ha ha0 haT.le (T.transportInv ε (B.left a) (w (B.map (ε ^ 2) (B.left a))))
    rw [(hC.symm_apply _ h1 _).2, (B.chart_curve hrB haB haR).1] at h3
    rw [B.normalForm_left haB] at h2
    have h4 : F (B.left a) 0 + F (B.left a) 1 = 0 := by
      rw [h2]
      simp
    refine ⟨?_, h4⟩
    refine Eq.trans ?_ h3.symm
    change F _ = (F _ 0 + F _ 1) • _ + F _ 1 • _ + F _ 2 • _
    rw [h4, zero_smul, zero_add]
    exact h2
  · have h1 : B.right a ∈ (B.parts (ball 0 δ))ᶜ := fun h => haδ' ((B.right_mem_parts haB).1 h)
    have h2 := hn _ h1 ((B.right_mem_parts haB).2 (mem_ball_zero_iff.2 ha.2))
    have h3 := hr a ha ha0 haT.le (T.transportInv ε (B.right a) (w (B.map (ε ^ 2) (B.right a))))
    rw [(hC.symm_apply _ h1 _).2, ← B.curve_map _ hrB _ (by
      rw [offDiscs_swap]
      exact (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm haB).2 haR)] at h3
    rw [B.normalForm_right haB] at h2
    have h4 : F (B.right a) 0 + F (B.right a) 1 = 0 := by
      rw [h2]
      simp
    refine ⟨?_, h4⟩
    have h5 : B.map (ε ^ 2) (B.left (-ε ^ 2 / a)) = B.map (ε ^ 2) (B.right a) := by
      refine map_left_eq hrB ?_ haB ?_
      · simpa using neg_div_mem_halfDisc hr0.le ha.1 haR
      · rw [div_mul_cancel₀ _ ha0, Complex.ofReal_pow]
    rw [thinField, h5]
    refine Eq.trans ?_ h3.symm
    change F _ = (F _ 0 + F _ 1) • _ - F _ 0 • _ + F _ 2 • _
    rw [h4, zero_smul, zero_sub, ← neg_smul]
    exact h2

/-- Over the annuli the section carried to the limit curve is holomorphic. -/
theorem Turns.eventually_dbar_carriedField_eq_zero (T : B.Turns N W) (hN : IsBandModel N W e)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ δ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) (hδ : δ ∈ Ioo 0 ρ)
    {ψ : ∀ r, (B.curve r).carrier → u.carrier} (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun (B.curve (ε ^ 2)).toFun
        (B.parts (ball 0 δ))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε) (T.transportInv ε) T.limit
          (T.turn ε)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε),
      (∀ p ∉ B.map (ε ^ 2) '' (B.parts (ball 0 ρ))ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
          (fun p => -(T.turn ε p).comp (T.turn ε p)) (fun p => t • T.term ε p) w p = 0) →
      ∀ p ∈ B.parts (ball 0 ρ \ closedBall 0 δ),
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (T.carriedField ε w) p ∧
          dbar (T.carriedField ε w) p = 0 := by
  have hi := hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp)
  filter_upwards [hC, T.eventually_carriedField_eq ⟨hδ.1, hδ.2.le.trans hρ.2⟩ hC,
    T.eventually_thinField hN hi hB hρ, Ioo_mem_nhdsGT (half_pos hδ.1)] with ε hC hF hz hε t w hw h0
  specialize hz t w hw h0
  specialize hF w hw
  have hsm (p) (hp : p ∈ B.parts (ball 0 ρ \ closedBall 0 δ)) :
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (T.carriedField ε w) p := by
    have hpK : p ∈ (B.parts (ball 0 δ))ᶜ := fun h => (chart_mem hp).2.2.2
      (ball_subset_closedBall (chart_mem h).2.2)
    exact B.isFlatChart.contMDiffAt_chartVector (chart_mem hp).1 (hC.contMDiffAt_symm p hpK _
      ((hw.1 _).comp p (hC.contMDiffAt_map p hpK)))
  let z := B.thinField (ε ^ 2) w
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := .proj 0 + .proj 1
  have hu' : IsBorderedCurve (J' (B.time 0)) i u.toFun := by rwa [B.time_zero]
  -- holomorphic functions of the coordinate
  have key {h : ℂ → ℂ} {p} (hp : p ∈ B.parts (ball 0 ρ \ closedBall 0 δ))
      (hh : DifferentiableAt ℂ h (B.coord p))
      (hF : ∀ᶠ q in 𝓝 p, T.carriedField ε w q = z (h (B.coord q)))
      (hz : DifferentiableAt ℝ z (h (B.coord p)) ∧ antiDeriv z (h (B.coord p)) = 0) :
      dbar (T.carriedField ε w) p = 0 := by
    obtain ⟨h3, h4⟩ := B.isFlatChart.hasMFDerivAt_comp hu' (chart_mem hp).1 l
    refine ContinuousLinearMap.ext fun d => (dbar_of_eventually_eq_comp
      ((hh.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p h3) (fun d => ?_) hz.1 hF d).trans ?_
    · refine (congrArg (fderiv ℂ h (B.coord p)) (h4 d)).trans ?_
      rw [← smul_eq_mul, map_smul]
      rfl
    · exact (congrArg _ hz.2).trans (smul_zero _)
  have hO : IsOpen ({a : ℂ | 0 < a.im} ∩ (ball 0 ρ \ closedBall 0 δ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_ball.sdiff isClosed_closedBall)
  have hmem {a : ℂ} (ha : a ∈ {a : ℂ | 0 < a.im} ∩ (ball 0 ρ \ closedBall 0 δ)) :
      a ∈ halfDisc T.size ∧ δ ≤ ‖a‖ ∧ ‖a‖ < ρ := by
    have h1 := mem_ball_zero_iff.1 ha.2.1
    exact ⟨⟨le_of_lt ha.1, h1.trans_le hρ.2⟩,
      le_of_lt (not_le.1 fun h => ha.2.2 (mem_closedBall_zero_iff.2 h)), h1⟩
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hol {a : ℂ} (h1 : 0 < a.im) (h2 : ε ^ 2 < ρ * ‖a‖) (h3 : ‖a‖ < ρ)
      (h4 : 1 / 2 ≤ |‖a / ε‖ - 1|) (h5 : ∀ᶠ b in 𝓝 a, z b 0 + z b 1 = 0) :
      DifferentiableAt ℝ z a ∧ antiDeriv z a = 0 := by
    obtain ⟨h6, c, hc⟩ := (hz.2 a h1.le h2 h3).1 h1
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h1
    have h7 : W (a / ε) = 0 := by
      refine (hN.2 (a / ε) (div_ne_zero ha0 hε0) ?_ ?_).2.2.1
      · rw [Complex.div_ofReal_im]
        exact lt_of_lt_of_le (by norm_num) (div_nonneg h1.le hε.1.le)
      · have h8 := abs_norm_sub_norm_le (a / ε : ℂ) Complex.I
        rw [Complex.norm_I] at h8
        exact h4.trans h8
    rw [h7, zero_apply, smul_zero, add_zero] at hc
    refine ⟨h6, antiDeriv_eq_zero h6 h5 (fun h8 => ?_) hc⟩
    rw [h8] at h4
    norm_num at h4
  have hint (p) (hp : p ∈ B.parts (ball 0 ρ \ closedBall 0 δ)) (hp' : 0 < (B.coord p).im) :
      dbar (T.carriedField ε w) p = 0 := by
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [B.coord_left ha.1] at hp'
      refine key (h := id) (.inl ⟨a, ha, rfl⟩) differentiableAt_id ?_ ?_
      · filter_upwards [(B.isEdgeDisc_left.isOpen_image hO).mem_nhds ⟨a, ⟨ha.1, hp', ha.2⟩, rfl⟩]
        rintro _ ⟨b, hb, rfl⟩
        rw [B.coord_left hb.1]
        exact (hF b (hmem hb.2).1 (hmem hb.2).2.1).1.1
      · rw [B.coord_left ha.1]
        change DifferentiableAt ℝ z a ∧ antiDeriv z a = 0
        have haO : a ∈ {a : ℂ | 0 < a.im} ∩ (ball 0 ρ \ closedBall 0 δ) := ⟨hp', ha.2⟩
        obtain ⟨h1, h2, h3⟩ := hmem haO
        refine hol hp' ?_ h3 ?_ ?_
        · rw [sq]
          exact mul_lt_mul'' (by linarith [hε.2, hδ.1, hδ.2]) (by linarith [hε.2, hδ.1]) hε.1.le
            hε.1.le
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          have h4 : 2 ≤ ‖a‖ / ε := (le_div_iff₀ hε.1).2 (by linarith [hε.2])
          exact (by linarith : 1 / 2 ≤ ‖a‖ / ε - 1).trans (le_abs_self _)
        · filter_upwards [hO.mem_nhds haO] with b hb
          have h4 := (hF b (hmem hb).1 (hmem hb).2.1).1
          rw [h4.1] at h4
          exact h4.2
    · rw [B.coord_right ha.1] at hp'
      have haO : a ∈ {a : ℂ | 0 < a.im} ∩ (ball 0 ρ \ closedBall 0 δ) := ⟨hp', ha.2⟩
      obtain ⟨h1, h2, h3⟩ := hmem haO
      have ha0 : a ≠ 0 := norm_pos_iff.1 (hδ.1.trans_le h2)
      have hd {b : ℂ} (hb : b ≠ 0) : DifferentiableAt ℂ (fun b : ℂ => -(ε : ℂ) ^ 2 / b) b :=
        (differentiableAt_const _).div differentiableAt_id hb
      refine key (h := fun b => -ε ^ 2 / b) (.inr ⟨a, ha, rfl⟩) ?_ ?_ ?_
      · rw [B.coord_right ha.1]
        exact hd ha0
      · filter_upwards [(B.isEdgeDisc_right.isOpen_image hO).mem_nhds ⟨a, ⟨ha.1, hp', ha.2⟩, rfl⟩]
        rintro _ ⟨b, hb, rfl⟩
        rw [B.coord_right hb.1]
        exact (hF b (hmem hb.2).1 (hmem hb.2).2.1).2.1
      · rw [B.coord_right ha.1]
        have h4 : ‖-(ε : ℂ) ^ 2 / a‖ = ε ^ 2 / ‖a‖ := by
          rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        have h5 : 0 < ‖a‖ := norm_pos_iff.2 ha0
        have h6 : ε / ‖a‖ < 1 / 2 := (div_lt_iff₀ h5).2 (by linarith [hε.2])
        refine hol ?_ ?_ ?_ ?_ ?_
        · have h7 := neg_div_im (ε ^ 2) a
          rw [Complex.ofReal_pow] at h7
          rw [h7]
          exact div_pos (mul_pos (pow_pos hε.1 2) hp') (Complex.normSq_pos.2 ha0)
        · rw [h4, mul_div_assoc', lt_div_iff₀ h5, mul_comm]
          exact mul_lt_mul_of_pos_right h3 (pow_pos hε.1 2)
        · rw [h4, sq, mul_div_assoc]
          nlinarith [hε.1, hε.2, hδ.1, hδ.2]
        · have h7 : ‖-(ε : ℂ) ^ 2 / a / ε‖ = ε / ‖a‖ := by
            rw [norm_div, h4, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            field_simp
          rw [h7, abs_sub_comm]
          exact (by linarith : 1 / 2 ≤ 1 - ε / ‖a‖).trans (le_abs_self _)
        · have h7 : -(ε : ℂ) ^ 2 / a ≠ 0 := div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hε0)) ha0
          have h8 {b : ℂ} (hb : b ≠ 0) : -(ε : ℂ) ^ 2 / (-ε ^ 2 / b) = b := by
            field_simp
          filter_upwards [(hd h7).continuousAt.eventually (hO.mem_nhds (by
            beta_reduce
            rwa [h8 ha0])), isOpen_ne.mem_nhds h7] with b hb hb0
          have h9 := (hF _ (hmem hb).1 (hmem hb).2.1).2
          rw [h9.1, h8 hb0] at h9
          exact h9.2
  refine fun p hp => ⟨hsm p hp, dbar_eq_zero_of_frequently (hsm p hp) ?_⟩
  have hO' : IsOpen (ball (0 : ℂ) ρ \ closedBall 0 δ) := isOpen_ball.sdiff isClosed_closedBall
  rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · refine (B.isEdgeDisc_left.frequently_im_pos ha.1 hO' ha.2).mono ?_
    rintro _ ⟨b, hb, hb', rfl⟩
    exact hint _ (.inl ⟨b, hb, rfl⟩) (by rwa [B.coord_left hb.1])
  · refine (B.isEdgeDisc_right.frequently_im_pos ha.1 hO' ha.2).mono ?_
    rintro _ ⟨b, hb, hb', rfl⟩
    exact hint _ (.inr ⟨b, hb, rfl⟩) (by rwa [B.coord_right hb.1])

/-- **Solutions over a band are near sections over both half discs.** -/
theorem Turns.exists_forall_near (T : B.Turns N W) (hN : IsBandModel N W e) (hW : SplitsBand W)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ δ : ℝ} (hρ : ρ ∈ Ioo 0 T.size) (hδ : δ ∈ Ioc 0 (ρ / 2))
    {ψ : ∀ r, (B.curve r).carrier → u.carrier} (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun (B.curve (ε ^ 2)).toFun
        (B.parts (ball 0 δ))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε) (T.transportInv ε) T.limit
          (T.turn ε)) : ∃ D : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε),
      (∀ p ∉ B.map (ε ^ 2) '' (B.parts (ball 0 ρ))ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
          (fun p => -(T.turn ε p).comp (T.turn ε p)) (fun p => t • T.term ε p) w p = 0) →
      let F := T.carriedField ε w
      ((∀ p ∉ B.parts (closedBall 0 (5 / 8 * ρ)), T.transportInv ε p (w (B.map (ε ^ 2) p)) = 0) →
        w = 0) ∧
      ∃ (x : ℝ) (H H' : ℂ → Fin 3 → ℂ),
        (∀ K ∈ ({H, H'} : Set (ℂ → Fin 3 → ℂ)), ∀ a ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ K a ∧
          (∃ c d : ℂ, K a = c • ![-1, 1, 0] + d • ![0, 0, 1]) ∧ (a.im = 0 → ∀ k, (K a k).im = 0)) ∧
        ∀ c, (∀ p ∈ B.parts (ball 0 ρ) \ B.parts (closedBall 0 (5 / 8 * ρ)),
            ‖B.normalForm p (F p)‖ ≤ c ∧ ‖F p 2‖ ≤ c) →
          (∀ p ∈ B.parts (ball 0 ρ \ closedBall 0 (ρ / 2)),
            ‖B.normalForm p (F p - B.glue H H' p) - x * B.poleFactor p‖ ≤ D * ε * c ∧
              ‖(F p - B.glue H H' p) 2‖ ≤ D * ε * c) ∧
          |(H 0 2).re - (H' 0 2).re - t / ε * x| ≤ D * t * c ∧ |x| ≤ D * c ∧
          |(ε * (B.thinField (ε ^ 2) w ε 1 - B.thinField (ε ^ 2) w ε 0)).re - x| ≤ D * ε * c := by
  have hi := hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp)
  have hρT : ρ ∈ Ioc 0 T.size := ⟨hρ.1, hρ.2.le⟩
  obtain ⟨C, r₀, hr₀, hS⟩ := hW ρ hρ.1
  refine ⟨4 * |C| + 32 * |C| * (2 * ρ + 1) / ρ ^ 3, ?_⟩
  filter_upwards [hC, T.eventually_carriedField_eq ⟨hδ.1, by linarith [hδ.2, hρ.1, hρ.2]⟩ hC,
    T.eventually_thinField hN hi hB hρT,
    Ioo_mem_nhdsGT (lt_min (Real.sqrt_pos.2 hr₀) (lt_min (half_pos hδ.1) one_pos))]
    with ε hC hF hz hε t ht w hw h0 F
  specialize hF w hw
  specialize hz t w hw h0
  have hε1 : ε < √r₀ := hε.2.trans_le (min_le_left _ _)
  have hε2 : ε < δ / 2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε0 := hε.1
  have hsq : √(ε ^ 2) = ε := Real.sqrt_sq hε0.le
  let z := B.thinField (ε ^ 2) w
  have hne {a : ℂ} (ha : ε ^ 2 < ρ * ‖a‖) : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at ha
    exact ha.not_ge (sq_nonneg ε)
  obtain ⟨x, f, g, f', g', h1, h2, h3⟩ := hS (ε ^ 2)
    ⟨pow_pos hε0 2, (Real.lt_sqrt hε0.le).1 hε1⟩ t ht z hz.1 (fun a ha ha' => by
      rw [hsq]
      exact (hz.2 a ha.1 ha.2.1 ha.2.2).1 ha') (fun a ha ha' => by
      obtain ⟨X, c, hX, hc⟩ := (hz.2 a ha.1 ha.2.1 ha.2.2).2.1 ha'
      exact im_eq_zero_of_eq_add hε0.ne' (hne ha.2.1) ha' hX hc)
  rw [hsq] at h3
  have hr : ε ^ 2 ∈ Ioo 0 (ρ ^ 2) := ⟨pow_pos hε0 2,
    pow_lt_pow_left₀ (by linarith [hδ.1, hδ.2]) hε0.le two_ne_zero⟩
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, (hρ.2.trans T.size_lt).le⟩
  have hhalf {a : ℂ} (h : 0 ≤ a.im) (h' : ‖a‖ < ρ) :
      a ∈ halfDisc T.size ∧ a ∈ halfDisc B.radius :=
    ⟨⟨h, h'.trans hρ.2⟩, ⟨h, h'.trans_le hρB.2⟩⟩
  constructor
  · intro h4
    funext q
    by_cases hq : q ∈ B.map (ε ^ 2) '' (B.parts (ball 0 ρ))ᶜ
    · obtain ⟨p, hp, rfl⟩ := hq
      have h5 : p ∉ B.parts (closedBall 0 (5 / 8 * ρ)) := fun h => hp (B.parts_mono
        (closedBall_subset_ball (by linarith [hρ.1])) h)
      refine (hC.symm_apply p (fun h => hp (B.parts_mono (ball_subset_ball
        (by linarith [hδ.2, hρ.1])) h)) (w (B.map (ε ^ 2) p))).2.symm.trans ?_
      rw [h4 p h5, map_zero]
      rfl
    · rw [B.parts_ball hρB.2] at hq
      obtain ⟨a, ha, har, rfl⟩ := (B.eventually_exists_eq hr.1 hr.2 hρB hq).self_of_nhds
      have h5 := h2 (fun b hb hb' => by
        have h5 : B.left b ∉ B.parts (closedBall 0 (5 / 8 * ρ)) := fun h => by
          have h7 := mem_closedBall_zero_iff.1 ((B.left_mem_parts (hhalf hb.1 hb.2.2).2).1 h)
          linarith [hρ.1]
        have h6 : F (B.left b) = 0 := by
          change chartVector (E := E) _ _ _ = 0
          rw [h4 _ h5, map_zero]
        have h7 := (hF b (hhalf hb.1 hb.2.2).1 (by linarith [hδ.2, hρ.1])).1.1
        have h8 : z b = 0 := h7.symm.trans h6
        simp [h8]) a ⟨ha.1, har, ha.2⟩
      exact (hz.2 a ha.1 har ha.2).2.2 ⟨_, eq_smul_bandTangent hε0.ne' (hne har) h5.1 h5.2⟩
  refine ⟨x, fun a => f a • ![-1, 1, 0] + g a • ![0, 0, 1],
    fun b => -f' b • ![-1, 1, 0] + g' b • ![0, 0, 1], ?_, fun c hc => ?_⟩
  · have h4 (h) (hh : h ∈ ({f, g, f', g'} : Set (ℂ → ℂ))) (a : ℂ) (ha : a ∈ ball 0 ρ) :
        DifferentiableAt ℂ h a := (h1 h hh).1.differentiableAt (isOpen_ball.mem_nhds ha)
    rintro K (rfl | rfl) a ha
    · refine ⟨((h4 f (by simp) a ha).smul_const _).add ((h4 g (by simp) a ha).smul_const _),
        ⟨_, _, rfl⟩, fun ha' k => ?_⟩
      have h5 := (h1 f (by simp)).2 a ha ha'
      have h6 := (h1 g (by simp)).2 a ha ha'
      fin_cases k <;> simp [h5, h6]
    · refine ⟨((h4 f' (by simp) a ha).neg.smul_const _).add ((h4 g' (by simp) a ha).smul_const _),
        ⟨_, _, rfl⟩, fun ha' k => ?_⟩
      have h5 := (h1 f' (by simp)).2 a ha ha'
      have h6 := (h1 g' (by simp)).2 a ha ha'
      fin_cases k <;> simp [h5, h6]
  -- the coordinates over both half discs
  have hleft (a : ℂ) (ha : 0 ≤ a.im) (ha1 : δ ≤ ‖a‖) (ha2 : ‖a‖ < ρ) : ε ^ 2 < ρ * ‖a‖ ∧
      F (B.left a) = z a ∧
        (1 + ε ^ 2 / a ^ 2) * z a 1 = (a * z a 1 - (ε ^ 2 : ℝ) / a * z a 0) / a := by
    obtain ⟨h4, h5⟩ := (hF a (hhalf ha ha2).1 ha1).1
    have ha0 : a ≠ 0 := norm_pos_iff.1 (hδ.1.trans_le ha1)
    refine ⟨?_, h4, ?_⟩
    · rw [sq]
      exact mul_lt_mul'' (by linarith [hδ.1, hδ.2]) (by linarith [hδ.1]) hε0.le hε0.le
    · have h6 : z a 0 = -z a 1 := by
        rw [h4] at h5
        exact eq_neg_of_add_eq_zero_left h5
      rw [h6]
      push_cast
      field_simp
      ring
  have hright (b : ℂ) (hb : 0 ≤ b.im) (hb1 : δ ≤ ‖b‖) (hb2 : ‖b‖ < ρ) : ∃ a : ℂ,
      (0 ≤ a.im ∧ ε ^ 2 < ρ * ‖a‖ ∧ ‖a‖ < ρ) ∧ a * b = -(ε ^ 2 : ℝ) ∧ F (B.right b) = z a ∧
        z a 0 = -z a 1 ∧
          (1 + ε ^ 2 / b ^ 2) * z a 1 = -((a * z a 1 - (ε ^ 2 : ℝ) / a * z a 0) / b) := by
    obtain ⟨h4, h5⟩ := (hF b (hhalf hb hb2).1 hb1).2
    have hb0 : b ≠ 0 := norm_pos_iff.1 (hδ.1.trans_le hb1)
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
    have h6 := neg_div_mem_halfDisc (s := ρ) (sq_nonneg ε) hb (by
      rw [sq]
      exact mul_lt_mul'' (by linarith [hδ.1, hδ.2]) (by linarith [hδ.1]) hε0.le hε0.le)
    rw [Complex.ofReal_pow] at h6
    refine ⟨-ε ^ 2 / b, ⟨h6.1, ?_, h6.2⟩, ?_, h4, ?_, ?_⟩
    · rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le,
        mul_div_assoc', lt_div_iff₀ (norm_pos_iff.2 hb0), mul_comm]
      exact mul_lt_mul_of_pos_right hb2 (pow_pos hε0 2)
    · rw [div_mul_cancel₀ _ hb0, Complex.ofReal_pow]
    · rw [h4] at h5
      exact eq_neg_of_add_eq_zero_left h5
    · have h7 : z (-ε ^ 2 / b) 0 = -z (-ε ^ 2 / b) 1 := by
        rw [h4] at h5
        exact eq_neg_of_add_eq_zero_left h5
      rw [h7]
      push_cast
      field_simp
      ring
  have hρ0 := hρ.1
  have hεδ : ε < ρ / 4 := by linarith [hδ.2]
  have hκ : 4 * ε ^ 2 / ρ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos hρ0 2)]
    nlinarith
  have hs (a : ℂ) (ha : ρ / 2 ≤ ‖a‖) : ‖(ε : ℂ) ^ 2 / a ^ 2‖ ≤ 4 * ε ^ 2 / ρ ^ 2 := by
    have ha0 : 0 < ‖a‖ := by linarith
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le,
      div_le_div_iff₀ (pow_pos ha0 2) (pow_pos hρ0 2)]
    nlinarith [mul_self_le_mul_self (by linarith) ha, pow_pos hε0 2]
  have hs' (a y : ℂ) (ha : ρ / 2 ≤ ‖a‖) (hy : ‖y‖ ≤ c) : ‖(1 + ε ^ 2 / a ^ 2) * y‖ ≤ 2 * c := by
    have h4 : ‖1 + (ε : ℂ) ^ 2 / a ^ 2‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith [hs a ha]
    rw [norm_mul]
    exact mul_le_mul h4 hy (norm_nonneg y) zero_le_two
  have hout {a : ℂ} (h : 3 / 4 * ρ ≤ ‖a‖) : a ∉ closedBall 0 (5 / 8 * ρ) := fun h' => by
    linarith [mem_closedBall_zero_iff.1 h']
  have hM := h3 (2 * c) (fun a ha ha' => by
    obtain ⟨-, h5, h6⟩ := hleft a ha.1 (by linarith [hδ.2]) ha.2.2
    have haB := (hhalf ha.1 ha.2.2).2
    have h7 := hc (B.left a) ⟨(B.left_mem_parts haB).2 (mem_ball_zero_iff.2 ha.2.2),
      fun h => hout ha' ((B.left_mem_parts haB).1 h)⟩
    rw [B.normalForm_left haB, h5] at h7
    refine ⟨?_, by linarith [h7.2, norm_nonneg (z a 2)]⟩
    rw [← h6]
    exact hs' a _ (by linarith) h7.1) fun a ha ha' => by
      have ha0 := hne ha.2.1
      have h5 : -((ε ^ 2 : ℝ) : ℂ) / a = -((ε ^ 2 : ℝ) / a) := neg_div _ _
      have h6 := neg_div_mem_halfDisc (sq_nonneg ε) ha.1 ha.2.1
      rw [h5] at h6
      have h7 : ‖-(((ε ^ 2 : ℝ) : ℂ) / a)‖ = ‖((ε ^ 2 : ℝ) : ℂ) / a‖ := norm_neg _
      obtain ⟨a', -, h8, h9, h10, h11⟩ := hright _ h6.1 (by linarith [hδ.2]) h6.2
      have h12 : a' = a := by
        have h13 : ((ε ^ 2 : ℝ) : ℂ) / a ≠ 0 :=
          div_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hε0 2).ne') ha0
        refine mul_right_cancel₀ (neg_ne_zero.2 h13) (h8.trans ?_)
        rw [mul_neg, mul_div_cancel₀ _ ha0]
      subst h12
      have haB := (hhalf h6.1 h6.2).2
      have h13 := hc (B.right _) ⟨(B.right_mem_parts haB).2 (mem_ball_zero_iff.2 h6.2),
        fun h => hout (by linarith) ((B.right_mem_parts haB).1 h)⟩
      rw [B.normalForm_right haB, h9] at h13
      refine ⟨?_, by linarith [h13.2, norm_nonneg (z a' 2)]⟩
      have h14 : ‖z a' 1‖ ≤ c := by
        have h15 : ‖-(z a' 0)‖ ≤ c := h13.1
        rwa [h10, neg_neg] at h15
      have h15 (y v : ℂ) : y / v = -(y / -v) := by rw [div_neg, neg_neg]
      rw [h15, ← h11]
      exact hs' _ _ (by linarith) h14
  obtain ⟨e1, e2, e3, e4, e5⟩ := hM
  have hc0 : 0 ≤ c := by
    have h4 : ‖((3 / 4 * ρ : ℝ) : ℂ)‖ = 3 / 4 * ρ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h5 := (hhalf (a := (3 / 4 * ρ : ℝ)) (by simp) (by linarith)).2
    exact (norm_nonneg _).trans (hc (B.left (3 / 4 * ρ : ℝ)) ⟨(B.left_mem_parts h5).2
      (mem_ball_zero_iff.2 (by linarith)), fun h => hout h4.ge ((B.left_mem_parts h5).1 h)⟩).2
  have hK := le_abs_self C
  have hK0 := abs_nonneg C
  have hR : 0 ≤ 32 * |C| * (2 * ρ + 1) / ρ ^ 3 := by positivity
  have fin {s φ ζ y : ℂ} (h4 : (1 + s) * ζ = φ) (h5 : ‖s‖ ≤ 4 * ε ^ 2 / ρ ^ 2)
      (h6 : ‖φ - y‖ ≤ C * ε * (2 * c)) (h7 : ‖φ‖ ≤ (4 * |C| * ρ * c + 2 * |C| * c) / (ρ / 2)) :
      ‖ζ - y‖ ≤ (4 * |C| + 32 * |C| * (2 * ρ + 1) / ρ ^ 3) * ε * c := by
    refine (norm_sub_le_of_mul h4 h5 hκ h6 h7).trans ?_
    have h8 : 2 * (4 * ε ^ 2 / ρ ^ 2) * ((4 * |C| * ρ * c + 2 * |C| * c) / (ρ / 2)) =
        32 * |C| * (2 * ρ + 1) / ρ ^ 3 * ε * (ε * c) := by
      field_simp
      ring
    rw [h8, add_mul, add_mul]
    refine add_le_add ?_ ?_
    · have h9 := mul_le_mul_of_nonneg_right hK (mul_nonneg hε0.le hc0)
      have h10 := mul_nonneg hK0 (mul_nonneg hε0.le hc0)
      linarith
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc0 hε3.le) (mul_nonneg hR hε0.le)
  have hx : |x| ≤ 2 * |C| * c := by
    have h4 := mul_le_mul_of_nonneg_right hK hc0
    linarith
  have hφ (a y : ℂ) (ha : 0 ≤ a.im ∧ ε ^ 2 < ρ * ‖a‖ ∧ ‖a‖ < ρ) (hy : ρ / 2 ≤ ‖y‖) :
      ‖(a * z a 1 - (ε ^ 2 : ℝ) / a * z a 0) / y‖ ≤
        (4 * |C| * ρ * c + 2 * |C| * c) / (ρ / 2) := by
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (hne ha.2.1)
    have h4 : ‖a‖ + ε ^ 2 / ‖a‖ ≤ 2 * ρ := by
      have h5 : ε ^ 2 / ‖a‖ < ρ := (div_lt_iff₀ ha0).2 ha.2.1
      linarith [ha.2.2]
    have h5 : ‖a * z a 1 - (ε ^ 2 : ℝ) / a * z a 0 - x‖ ≤ 4 * |C| * ρ * c := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul hK h4 (by positivity) hK0)
        (mul_nonneg zero_le_two hc0)
      linarith [e5 a ha]
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ (by linarith) hy
    have h6 := norm_add_le (a * z a 1 - (ε ^ 2 : ℝ) / a * z a 0 - x) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h6
    linarith
  have hD {y : ℝ} (hy : 0 ≤ y) :
      C * y * (2 * c) ≤ (4 * |C| + 32 * |C| * (2 * ρ + 1) / ρ ^ 3) * y * c := by
    have h4 := mul_le_mul_of_nonneg_right hK (mul_nonneg hy hc0)
    have h5 := mul_nonneg hK0 (mul_nonneg hy hc0)
    have h6 := mul_nonneg hR (mul_nonneg hy hc0)
    linarith
  refine ⟨?_, Eq.trans_le (by simp) (e3.trans (hD ht.1)), ?_, ?_⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · have h4 : ‖a‖ < ρ := mem_ball_zero_iff.1 ha.2.1
      have h5 : ρ / 2 ≤ ‖a‖ := le_of_lt (not_le.1 fun h => ha.2.2 (mem_closedBall_zero_iff.2 h))
      obtain ⟨h6, h7, h8⟩ := hleft a ha.1.1 (hδ.2.trans h5) h4
      have h9 := e1 a ⟨ha.1.1, h6, h4⟩ h5
      rw [B.normalForm_left ha.1, B.glue_left _ _ ha.1, poleFactor, B.glue_left _ _ ha.1, h7]
      have h10 := fin h8 (hs a h5) h9.1 (hφ a a ⟨ha.1.1, h6, h4⟩ h5)
      constructor
      · refine Eq.trans_le (congrArg norm ?_) h10
        change z a 1 - (f a * 1 + g a * 0) - x * a⁻¹ = _
        ring
      · refine Eq.trans_le (congrArg norm ?_) (h9.2.trans (hD hε0.le))
        change z a 2 - (f a * 0 + g a * 1) = _
        ring
    · have h4 : ‖b‖ < ρ := mem_ball_zero_iff.1 hb.2.1
      have h5 : ρ / 2 ≤ ‖b‖ := le_of_lt (not_le.1 fun h => hb.2.2 (mem_closedBall_zero_iff.2 h))
      obtain ⟨a, ha, hab, h6, h7, h8⟩ := hright b hb.1.1 (hδ.2.trans h5) h4
      have h9 := e2 a ha b hab h5
      rw [B.normalForm_right hb.1, B.glue_right _ _ hb.1, poleFactor, B.glue_right _ _ hb.1, h6]
      have h10 := fin (y := -(x / b + f' b)) h8 (hs b h5) (by
        rw [← neg_add', norm_neg, ← sub_eq_add_neg]
        exact h9.1) (by
        rw [norm_neg]
        exact hφ a b ha h5)
      constructor
      · refine Eq.trans_le (congrArg norm ?_) h10
        change -(z a 0 - (-f' b * -1 + g' b * 0)) - x * -b⁻¹ = _
        rw [h7]
        ring
      · refine Eq.trans_le (congrArg norm ?_) (h9.2.trans (hD hε0.le))
        change z a 2 - (-f' b * 0 + g' b * 1) = _
        ring
  · linarith [mul_nonneg hR hc0, mul_nonneg hK0 hc0]
  · have h4 : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have h5 := e5 ε ⟨by simp, by
      rw [h4, sq]
      exact mul_lt_mul_of_pos_right (by linarith) hε0, by linarith⟩
    have h6 : (ε : ℂ) * (z ε 1 - z ε 0) - x = ε * z ε 1 - (ε ^ 2 : ℝ) / ε * z ε 0 - x := by
      rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hε0.ne')]
      ring
    have h7 : ε + ε ^ 2 / ε = 2 * ε := by
      field_simp
      ring
    rw [← h6, h4, h7] at h5
    have h8 : ((ε : ℂ) * (z ε 1 - z ε 0)).re - x = ((ε : ℂ) * (z ε 1 - z ε 0) - x).re := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [h8]
    refine (Complex.abs_re_le_norm _).trans (h5.trans ?_)
    have h9 := mul_le_mul_of_nonneg_right hK (mul_nonneg hε0.le hc0)
    have h10 := mul_nonneg hR (mul_nonneg hε0.le hc0)
    linarith

end Band

end BareCurves

end
