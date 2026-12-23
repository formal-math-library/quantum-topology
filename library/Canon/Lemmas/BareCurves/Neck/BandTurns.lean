/-
Rotations of the normal planes of curves with a band at a node.
-/
import Canon.Lemmas.BareCurves.Neck.BandSections
import Canon.Lemmas.BareCurves.Neck.LocalRotation
import Canon.Lemmas.BareCurves.Neck.NodeFields
import Canon.Lemmas.BareCurves.Neck.NodeTransport
import Canon.Lemmas.BareCurves.Neck.PositiveCharts

/-!
# Rotations along the curves with a band

A curve with a node of hyperbolic type has a rotation of its normal planes that is adapted to frames
and constant near the node.  It is transported to the curves with a band, and over the band the
rotation of a model is put in; both agree at the ends of the band.

## Main definitions

* `BareCurves.Band.IsFlatTurn B s I`: near the node the rotation `I` is constant in coordinates.

## Main results

* `BareCurves.Band.exists_limit`: the rotation along the limit curve.
* `BareCurves.Band.apply_flatTransport`: at the ends of the band both rotations agree.
* `BareCurves.Band.exists_turn`: the rotations along the curves with a band.
* `BareCurves.Band.exists_turns`: **these rotations exist**, with frames and a section.
-/

open ComplexConjugate Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ}

/-- The band is an open part of the curve. -/
theorem Band.isOpen_compl_image (B : Band J' i t₀ u) {r s : ℝ} (hs : s ∈ Ioc 0 B.radius)
    (hr : r ∈ Ioo 0 (s ^ 2)) : IsOpen (B.map r '' (B.parts (ball 0 s))ᶜ)ᶜ := by
  have := (B.curve r).borderedRiemannSurface.toT2Space
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
  refine ((B.isOpen_parts isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
    ((B.contMDiffOn_map r hr').continuousOn.mono fun p hp a ha har => ?_)).isClosed.isOpen_compl
  exact (B.notMem_parts_iff hs.2).1 hp a ⟨ha.1, by nlinarith [hr.2, hs.1, hs.2, norm_nonneg a]⟩

/-- The points of the band, in the second half disc. -/
theorem Band.map_right_notMem (B : Band J' i t₀ u) {r s : ℝ} (hr : r ∈ Ioo 0 (s ^ 2))
    (hs : s ∈ Ioc 0 B.radius) {a : ℂ} (ha : a ∈ halfDisc s) (har : r < s * ‖a‖) :
    B.map r (B.right a) ∉ B.map r '' (B.parts (ball 0 s))ᶜ := by
  have h1 := neg_div_mem_halfDisc hr.1.le ha.1 har
  have h2 : a ≠ 0 := norm_pos_iff.1 (pos_of_mul_pos_right (hr.1.trans har) hs.1.le)
  have h3 : r < s * ‖-(r : ℂ) / a‖ := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_div_assoc',
      lt_div_iff₀ (norm_pos_iff.2 h2), mul_comm]
    exact mul_lt_mul_of_pos_right ha.2 hr.1
  rw [← Band.map_left_eq ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
    ⟨h1.1, h1.2.trans_le hs.2⟩ ⟨ha.1, ha.2.trans_le hs.2⟩ (div_mul_cancel₀ _ h2)]
  exact Band.map_left_notMem hr hs h1 h3

/-- At the boundary of the band the rotation of the model is real. -/
theorem IsBandModel.im_apply (hN : IsBandModel N W e) {s : ℂ} (hs : s ≠ 0) (hs' : s.im = 0)
    {z : Fin 3 → ℂ} (hz : ∀ k, (z k).im = 0) (k : Fin 3) : (N s z k).im = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = s := ⟨s.re, Complex.ext rfl hs'.symm⟩
  have hz' (k) : z k = (z k).re := Complex.ext rfl (hz k)
  have h1 : (1 + (r ^ 2)⁻¹ : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (by positivity)).ne'
  have h2 : 1 / 2 ≤ ‖(r : ℂ) - Complex.I‖ := by
    have h3 := Complex.abs_im_le_norm ((r : ℂ) - Complex.I)
    simp at h3
    linarith
  have h4 : -1 / 2 < (r : ℂ).im := by simp; norm_num
  obtain ⟨h5, h6, -⟩ := hN.2 r hs h4 h2
  have h7 := (hN.1.turn_eq_zero_iff r ⟨hs, h4⟩ (bandTangent r)).2 ⟨1, (one_smul ℂ _).symm⟩
  set α : ℝ := ((z 0).re + (z 1).re) / (1 + (r ^ 2)⁻¹) with hα
  have h8 : α * (1 + (r ^ 2)⁻¹) = (z 0).re + (z 1).re := div_mul_cancel₀ _ h1
  have h9 : z = (α : ℂ) • bandTangent r + ((α - (z 0).re : ℝ) : ℂ) • ![-1, 1, 0] +
      ((z 2).re : ℂ) • ![0, 0, 1] := by
    have h10 : (z 1).re = α * (r ^ 2)⁻¹ + (α - (z 0).re) := by linarith
    ext j
    fin_cases j
    · exact (hz' 0).trans (by simp [bandTangent])
    · exact (hz' 1).trans (by simp [h10, bandTangent])
    · exact (hz' 2).trans (by simp [bandTangent])
  rw [h9, map_add, map_add, map_smul, map_smul, map_smul, h5, h6, h7]
  fin_cases k <;> simp


/-- On half discs of radius `s` the rotation `I` along `u` is constant in coordinates. -/
def Band.IsFlatTurn (B : Band J' i t₀ u) (s : ℝ) (I : u.carrier → E →L[ℝ] E) : Prop :=
  ∀ a ∈ halfDisc s,
    (∀ v, let z := chartVector (B.chart 0) (u.toFun (B.left a)) v
      chartVector (B.chart 0) (u.toFun (B.left a)) (I (B.left a) v) =
        z 1 • ![0, 0, 1] - z 2 • ![-1, 1, 0]) ∧
    ∀ v, let z := chartVector (B.chart 0) (u.toFun (B.right a)) v
      chartVector (B.chart 0) (u.toFun (B.right a)) (I (B.right a) v) =
        -(z 0 • ![0, 0, 1] + z 2 • ![-1, 1, 0])

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Tangent vectors of the curve at the two ends. -/
theorem Band.curveDeriv_left_right (B : Band J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    {a : ℂ} (ha : a ∈ halfDisc B.radius) :
    (∀ v, v ∈ range (curveDeriv (E := E) u.toFun (B.left a)) ↔
      ∃ c : ℂ, chartVector (B.chart 0) (u.toFun (B.left a)) v = c • ![1, 0, 0]) ∧
    ∀ v, v ∈ range (curveDeriv (E := E) u.toFun (B.right a)) ↔
      ∃ c : ℂ, chartVector (B.chart 0) (u.toFun (B.right a)) v = c • ![0, 1, 0] := by
  have hu' : IsBorderedCurve (J' (B.time 0)) i (B.path 0) := by rwa [B.time_zero, B.path_zero]
  have h1 (v : E) := B.isNodeEnd_left.mem_range_curveDeriv_iff B.radius_pos B.isFlatChart hu' ha
    (v := v)
  have h2 (v : E) := B.isNodeEnd_right.mem_range_curveDeriv_iff B.radius_pos B.isFlatChart hu' ha
    (v := v)
  simp only [B.path_zero] at h1 h2
  exact ⟨h1, h2⟩

section Thin

variable (B : Band J' i t₀ u)
  (hN : IsBandModel N W e) {ε : ℝ} {R : (B.curve (ε ^ 2)).carrier → E →L[ℝ] E}
  {A : (B.curve (ε ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  (hR : IsModelTurn (B.chart (ε ^ 2)) {x | (ε ^ 2, x) ∈ B.region} ((ε : ℂ)⁻¹ • .proj 0) N W
    (B.curve (ε ^ 2)).toFun R A) (hε : ε ∈ Ioo 0 B.radius)
include hN hR hε

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At the ends of the band the rotation of the model commutes with the transport. -/
private theorem apply_transport {p : u.carrier} (hp : p ∈ offDiscs B.radius (ε ^ 2) B.left B.right)
    {b c : ℂ} (hb : (ε ^ 2, B.path (ε ^ 2) p) ∈ B.region ∧
      B.chart (ε ^ 2) (B.path (ε ^ 2) p) = ![b, c, 0]) (hb0 : b ≠ 0) (hbi : 0 ≤ b.im)
    (hbε : 1 / 2 ≤ ‖b / ε - Complex.I‖) {l l' : (Fin 3 → ℂ) →L[ℂ] ℂ} {τ : Fin 3 → ℂ}
    (hτ : ∃ k : ℂ, τ = k • bandTangent (b / ε)) {T I : E →L[ℝ] E}
    (hT : ∀ v, chartVector (B.chart (ε ^ 2)) (B.path (ε ^ 2) p) (T v) =
      l (chartVector (B.chart 0) (u.toFun p) v) • τ +
        l' (chartVector (B.chart 0) (u.toFun p) v) • ![-1, 1, 0] +
          chartVector (B.chart 0) (u.toFun p) v 2 • ![0, 0, 1])
    (hI : ∀ v, chartVector (B.chart 0) (u.toFun p) (I v) =
      l' (chartVector (B.chart 0) (u.toFun p) v) • ![0, 0, 1] -
        chartVector (B.chart 0) (u.toFun p) v 2 • ![-1, 1, 0])
    (hl : l ![-1, 1, 0] = 0 ∧ l ![0, 0, 1] = 0 ∧ l' ![-1, 1, 0] = 1 ∧ l' ![0, 0, 1] = 0) :
    (∀ v, R (B.map (ε ^ 2) p) (T v) = T (I v)) ∧ A (B.map (ε ^ 2) p) = 0 := by
  have hr : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero⟩
  have h2 := B.curve_map _ hr p hp
  obtain ⟨h3, h4⟩ := hR (B.map (ε ^ 2) p) (h2 ▸ hb.1)
  have hl₀ : ((ε : ℂ)⁻¹ • (.proj 0 : (Fin 3 → ℂ) →L[ℂ] ℂ)) (B.chart (ε ^ 2) (B.path (ε ^ 2) p)) =
      b / ε := by
    rw [hb.2, div_eq_inv_mul]
    rfl
  rw [h2, hl₀] at h3 h4
  have h5 : b / ε ≠ 0 := div_ne_zero hb0 (Complex.ofReal_ne_zero.2 hε.1.ne')
  have h6 : -1 / 2 < (b / ε : ℂ).im := by
    rw [Complex.div_ofReal_im]
    exact lt_of_lt_of_le (by norm_num) (div_nonneg hbi hε.1.le)
  obtain ⟨h7, h8, h9, -⟩ := hN.2 _ h5 h6 hbε
  have h10 : Function.Injective (chartVector (E := E) (B.chart (ε ^ 2)) (B.path (ε ^ 2) p)) :=
    B.isFlatChart.injective_mfderiv _ hb.1
  obtain ⟨k, rfl⟩ := hτ
  refine ⟨apply_transport_eq h10 h3 hT hI
    ⟨(hN.1.turn_eq_zero_iff _ ⟨h5, h6⟩ _).2 ⟨k, rfl⟩, h7, h8.trans ?_⟩
      ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, rfl⟩, ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun d => h10 ((h4 v d).trans ?_)⟩
  · ext k
    fin_cases k <;> simp
  · rw [h9]
    simp

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Over the ends of the band the rotation of the model comes from the rotation along `u`. -/
theorem Band.apply_flatTransport {s : ℝ} (hs : s < B.radius) {Θ : ℝ → u.carrier → E →L[ℝ] E}
    (hΘ : B.IsFlatTransport s Θ) {I : u.carrier → E →L[ℝ] E} (hI : B.IsFlatTurn s I) {a : ℂ}
    (ha : a ∈ halfDisc s) (haε : 2 * ε ≤ ‖a‖) :
    ((∀ v, R (B.map (ε ^ 2) (B.left a)) (Θ ε (B.left a) v) = Θ ε (B.left a) (I (B.left a) v)) ∧
      A (B.map (ε ^ 2) (B.left a)) = 0) ∧
    (∀ v, R (B.map (ε ^ 2) (B.right a)) (Θ ε (B.right a) v) = Θ ε (B.right a) (I (B.right a) v)) ∧
      A (B.map (ε ^ 2) (B.right a)) = 0 := by
  have ha' : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans hs⟩
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith [hε.1])
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have har : ε ^ 2 < s * ‖a‖ := by nlinarith [hε.1, ha.2]
  have har' := har.trans_le (mul_le_mul_of_nonneg_right hs.le (norm_nonneg a))
  have hr : ε ^ 2 ∈ ball 0 (B.radius ^ 2) := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (sq_nonneg ε)]
    exact pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero
  have har'' : |ε ^ 2| ≤ B.radius * ‖a‖ := by rw [abs_of_nonneg (sq_nonneg ε)]; exact har'.le
  obtain ⟨h2, h3⟩ := hΘ ε (by rw [mem_ball_zero_iff, Real.norm_of_nonneg hε.1.le]; exact hε.2) a ha
    ha0 har.le
  have h4 : 2 ≤ ‖a / ε‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact (le_div_iff₀ hε.1).2 haε
  have h5 := B.path_left _ hr a ha' har''
  have h6 := B.path_right _ hr a ha' har''
  have h7 := (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha').2 har'
  have h8 : B.right a ∈ offDiscs B.radius (ε ^ 2) B.left B.right :=
    offDiscs_swap ▸ (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm ha').2 har'
  have h9 : 1 / 2 ≤ ‖a / ε - Complex.I‖ := by
    have h10 := norm_sub_norm_le (a / ε : ℂ) Complex.I
    rw [Complex.norm_I] at h10
    linarith
  constructor
  · refine apply_transport B hN hR hε h7 (b := a) (c := -(ε ^ 2 : ℝ) / a) h5 ha0 ha.1 h9
      (l := .proj 0 + .proj 1) (l' := .proj 1) (τ := ![1, ε ^ 2 / a ^ 2, 0]) ⟨1, ?_⟩ h2 (hI a ha).1
        (by simp)
    rw [one_smul, bandTangent, div_pow, inv_div]
  · have hb0 : -(ε ^ 2 : ℝ) / a ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (pow_pos hε.1 2).ne')) ha0
    have h10 : -(ε ^ 2 : ℝ) / a / ε = -(ε / a : ℂ) := by
      push_cast
      field_simp
    have h11 : 1 / 2 ≤ ‖-(ε ^ 2 : ℝ) / a / ε - Complex.I‖ := by
      have h12 := norm_sub_norm_le Complex.I (-(ε ^ 2 : ℝ) / a / ε : ℂ)
      have h13 : ‖(ε / a : ℂ)‖ ≤ 2⁻¹ := by
        rw [← inv_div, norm_inv]
        exact inv_anti₀ two_pos h4
      rw [norm_sub_rev, Complex.norm_I, h10, norm_neg] at h12
      rw [h10]
      linarith
    refine apply_transport B hN hR hε h8 (b := -(ε ^ 2 : ℝ) / a) (c := a) h6 hb0 ?_ h11
      (l := .proj 0 + .proj 1) (l' := -.proj 0) (τ := ![ε ^ 2 / a ^ 2, 1, 0])
        ⟨ε ^ 2 / a ^ 2, ?_⟩ (fun v => (h3 v).trans ?_) (fun v => ((hI a ha).2 v).trans ?_) (by simp)
    · rw [neg_div_im]
      exact div_nonneg (mul_nonneg (sq_nonneg ε) ha.1) (Complex.normSq_nonneg a)
    · ext k
      fin_cases k
      · simp [bandTangent]
      · simp only [bandTangent, h10, neg_sq, div_pow, inv_div, smul_eq_mul, Pi.smul_apply]
        simp
        field_simp
      · simp [bandTangent]
    · ext k
      fin_cases k <;> simp
    · ext k
      fin_cases k <;> simp

/-- Over the band the model gives a rotation of the normal planes and a term of order zero. -/
theorem Band.isRotationAt_isTermAt
    (hu : IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun) {s : ℝ}
    (hs : s ∈ Ioc 0 B.radius) (hεs : ε < s) {q : (B.curve (ε ^ 2)).carrier}
    (hq : q ∉ B.map (ε ^ 2) '' (B.parts (ball 0 s))ᶜ) :
    IsRotationAt (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun R q ∧
      IsTermAt (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun (fun p => -(R p).comp (R p)) A q := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : 0 < ε ^ 2 := pow_pos hε.1 2
  have hrs : ε ^ 2 < s ^ 2 := pow_lt_pow_left₀ hεs hε.1.le two_ne_zero
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrs.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := (ε : ℂ)⁻¹ • .proj 0
  let Γ (b : ℂ) : Fin 3 → ℂ := ![ε * b, -ε / b, 0]
  have key {a : ℂ} (h1 : a ∈ halfDisc s) (h2 : ε ^ 2 < s * ‖a‖) :
      a ∈ halfDisc B.radius ∧ ε ^ 2 < B.radius * ‖a‖ ∧
      (ε ^ 2, (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.left a))) ∈ B.region ∧
      l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.left a)))) = a / ε ∧
      B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.left a))) = Γ (a / ε) := by
    have h3 : a ∈ halfDisc B.radius := ⟨h1.1, h1.2.trans_le hs.2⟩
    have h4 := h2.trans_le (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg a))
    obtain ⟨-, h5, h6⟩ := B.chart_curve hrB h3 h4
    refine ⟨h3, h4, h5, ?_, h6.trans ?_⟩
    · rw [h6]
      exact (div_eq_inv_mul _ _).symm
    · simp only [Γ]
      rw [mul_div_cancel₀ _ hε0, div_div_eq_mul_div, neg_mul, ← sq, Complex.ofReal_pow]
  have hq' := B.eventually_exists_eq hr hrs hs (by rwa [← B.parts_ball hs.2])
  obtain ⟨a, h1, h2, rfl⟩ := hq'.self_of_nhds
  obtain ⟨h3, h4, h5, h6, h7⟩ := key h1 h2
  have ha : a / ε ≠ 0 :=
    div_ne_zero (norm_pos_iff.1 (pos_of_mul_pos_right (hr.trans h2) hs.1.le)) hε0
  have hΩ : IsOpen {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} :=
    isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hl : l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.left a)))) ∈
      {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} := by
    rw [h6]
    refine ⟨ha, ?_⟩
    rw [Complex.div_ofReal_im]
    exact lt_of_lt_of_le (by norm_num) (div_nonneg h1.1 hε.1.le)
  refine ⟨hN.1.isRotationAt B.isFlatChart hu h5 hΩ hl hR (Γ := Γ) (c := ε) hε0 ?_ ?_
    fun hb z hz => ?_, hN.1.isTermAt B.isFlatChart hu h5 hΩ hl hR⟩
  · rw [h6]
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · simpa [bandTangent, Γ] using (hasDerivAt_id (a / ε : ℂ)).const_mul (ε : ℂ)
    · have h8 := (hasDerivAt_inv ha).const_mul (-ε : ℂ)
      simpa [bandTangent, Γ, div_eq_mul_inv] using h8
    · simpa [bandTangent, Γ] using hasDerivAt_const (a / ε : ℂ) (0 : ℂ)
  · filter_upwards [hq'] with q ⟨b, h8, h9, h10⟩
    obtain ⟨-, -, -, h11, h12⟩ := key h8 h9
    rw [← h10]
    exact h12.trans (congrArg Γ h11.symm)
  · have h8 := (B.isEdgeDisc_left.mem_boundary_iff a h3).1 ((B.map_mem_boundary_iff _ hrB _
      ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint h3).2 h4)).1 hb)
    rw [h6]
    exact hN.im_apply ha (by rw [Complex.div_ofReal_im, h8, zero_div]) hz

end Thin

/-- **Rotations along the curves with a band** that come from a rotation along the limit curve. -/
theorem Band.exists_turn (B : Band J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hN : IsBandModel N W e) {s : ℝ} (hs : s ∈ Ioo 0 B.radius) {I : u.carrier → E →L[ℝ] E}
    (hI : ∀ p, IsRotationAt (J' t₀) i u.toFun I p) (hIs : B.IsFlatTurn s I)
    {Θ Θ' : ℝ → u.carrier → E →L[ℝ] E}
    (hΘ : IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
      {B.left 0, B.right 0}ᶜ Θ Θ') (hΘs : B.IsFlatTransport s Θ) :
    ∃ (R : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] E)
      (A : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ᶠ e in 𝓝[>] 0, IsBoundaryRotation (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (R e) ∧
        A e ∈ bundlePotentials (J' (B.time (e ^ 2))) (B.curve (e ^ 2)).toFun
          fun p => -(R e p).comp (R e p)) ∧
      (∀ ρ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ x, (∀ a ∈ halfDisc ρ, x ≠ B.left a ∧ x ≠ B.right a) →
        (∀ v, R e (B.map (e ^ 2) x) (Θ e x v) = Θ e x (I x v)) ∧ A e (B.map (e ^ 2) x) = 0) ∧
      ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ halfDisc s, e ^ 2 < s * ‖a‖ → ∀ v,
        chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
            (R e (B.map (e ^ 2) (B.left a)) v) =
          N (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) v) ∧
        ∀ d, chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
            (A e (B.map (e ^ 2) (B.left a)) v d) =
          (conj (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
            (curveDeriv (E := E) (B.curve (e ^ 2)).toFun (B.map (e ^ 2) (B.left a)) d) 0) / e : ℂ) •
              W (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) v) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have hv := B.eventually_isBorderedCurve hJ hu hr hB
  have hu' : IsBorderedCurve (J' (B.time (0 ^ 2))) i (B.path (0 ^ 2)) := by
    rwa [zero_pow two_ne_zero, B.time_zero, B.path_zero]
  have hsB : s ∈ Ioc 0 B.radius := ⟨hs.1, hs.2.le⟩
  choose R₁ A₁ h₁ using fun e : ℝ => B.isFlatChart.exists_isModelTurn hu.finrank_eq (e ^ 2)
    (B.curve (e ^ 2)).toFun ((e : ℂ)⁻¹ • .proj 0) N W
  let V (e : ℝ) : Set (B.curve (e ^ 2)).carrier := (B.map (e ^ 2) '' (B.parts (ball 0 s))ᶜ)ᶜ
  let K : Set u.carrier := (B.parts (ball 0 (s / 2)))ᶜ
  have hV : ∀ᶠ e in 𝓝[>] 0, IsOpen (V e) ∧ V e ∪ B.map (e ^ 2) '' interior K = univ ∧ ∀ q ∈ V e,
      IsRotationAt (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (R₁ e) q ∧
        IsTermAt (J' (B.time (e ^ 2))) (B.curve (e ^ 2)).toFun
          (fun p => -(R₁ e p).comp (R₁ e p)) (A₁ e) q := by
    filter_upwards [hv, Ioo_mem_nhdsGT hs.1] with e he hes
    refine ⟨B.isOpen_compl_image hsB
      ⟨pow_pos hes.1 2, pow_lt_pow_left₀ hes.2 hes.1.le two_ne_zero⟩, eq_univ_of_forall fun q => ?_,
        fun q hq => B.isRotationAt_isTermAt hN (h₁ e) ⟨hes.1, hes.2.trans hs.2⟩ he hsB hes.2 hq⟩
    by_cases hq : q ∈ V e
    · exact .inl hq
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hq
      exact .inr ⟨x, interior_maximal (compl_subset_compl.2 (B.parts_mono ball_subset_closedBall))
        (B.isClosed_parts (by linarith [hs.1, hs.2])).isOpen_compl fun h =>
          hx (B.parts_mono (closedBall_subset_ball (by linarith [hs.1])) h), rfl⟩
  have hc {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ B.parts (ball 0 s), p ∉ B.parts (ball 0 ρ) →
      B.map (e ^ 2) p ∈ V e ∧ (∀ v, R₁ e (B.map (e ^ 2) p) (Θ e p v) = Θ e p (I p v)) ∧
        A₁ e (B.map (e ^ 2) p) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hρ) hs.1)] with e he
    have hes := lt_min_iff.1 he.2
    have heB : e ∈ Ioo 0 B.radius := ⟨he.1, hes.2.trans hs.2⟩
    have her : e ^ 2 ∈ Ioo 0 (s ^ 2) :=
      ⟨pow_pos he.1 2, pow_lt_pow_left₀ hes.2 he.1.le two_ne_zero⟩
    have key {a : ℂ} (ha : a ∈ halfDisc B.radius ∩ ball 0 s) (haρ : a ∉ ball (0 : ℂ) ρ) :
        a ∈ halfDisc s ∧ 2 * e ≤ ‖a‖ ∧ e ^ 2 < s * ‖a‖ := by
      have h1 : ρ ≤ ‖a‖ := not_lt.1 fun h => haρ (mem_ball_zero_iff.2 h)
      exact ⟨⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩, by linarith, by nlinarith [he.1]⟩
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) hp
    · obtain ⟨h1, h2, h3⟩ := key ha fun h => hp ((B.left_mem_parts ha.1).2 h)
      exact ⟨Band.map_left_notMem her hsB h1 h3,
        (B.apply_flatTransport hN (h₁ e) heB hs.2 hΘs hIs h1 h2).1⟩
    · obtain ⟨h1, h2, h3⟩ := key ha fun h => hp ((B.right_mem_parts ha.1).2 h)
      exact ⟨B.map_right_notMem her hsB h1 h3,
        (B.apply_flatTransport hN (h₁ e) heB hs.2 hΘs hIs h1 h2).2⟩
  obtain ⟨G, hG⟩ := B.exists_inverse (δ := s / 4) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have hKN : K ⊆ {B.left 0, B.right 0}ᶜ := by
    rintro p hp (rfl | rfl)
    exacts [hp ((B.left_mem_parts h0).2 (mem_ball_self (half_pos hs.1))),
      hp ((B.right_mem_parts h0).2 (mem_ball_self (half_pos hs.1)))]
  have hφ : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (B.map (e ^ 2)) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G (e ^ 2)) (B.map (e ^ 2) p) ∧
      (∀ᶠ q in 𝓝 p, G (e ^ 2) (B.map (e ^ 2) q) = q ∧
        (B.curve (e ^ 2)).toFun (B.map (e ^ 2) q) = B.path (e ^ 2) q ∧
        (B.map (e ^ 2) q ∈ (𝓡∂ 2).boundary (B.curve (e ^ 2)).carrier ↔
          q ∈ (𝓡∂ 2).boundary u.carrier)) ∧
      ∀ᶠ q in 𝓝 (B.map (e ^ 2) p), B.map (e ^ 2) (G (e ^ 2) q) = q := by
    have h1 : 0 < s / 4 := by linarith [hs.1]
    filter_upwards [tendsto_sq_nhdsGT (Ioo_mem_nhdsGT (pow_pos h1 2))] with e he p hp
    refine hG _ he p fun a ha ha' =>
      (B.notMem_parts_iff (by linarith [hs.1, hs.2])).1 hp a ⟨ha.1, ?_⟩
    linarith [le_of_mul_le_mul_left ha' B.radius_pos, hs.1]
  obtain ⟨R, A, hRV, hRK, hRA⟩ := (hΘ.mono hKN).exists_turn (v := fun e => B.curve (e ^ 2))
    (φ := fun e => B.map (e ^ 2)) (I := I) (W := V) (R₁ := R₁) (A₁ := A₁)
    (B.isOpen_parts isOpen_ball).isClosed_compl.isCompact hu' hv hφ
    (fun p _ => by
      have h := hI p
      rwa [← B.time_zero, ← B.path_zero, ← zero_pow (M₀ := ℝ) two_ne_zero] at h) hV
    ((hc (half_pos hs.1)).mono fun e he p hp hpV =>
      (he p (by_contra fun h => hpV ⟨p, h, rfl⟩) hp).2)
  refine ⟨R, A, hRA, fun ρ hρ => ?_, ?_⟩
  · filter_upwards [hRK, hc hρ] with e h1 h2 x hx
    by_cases h : x ∈ B.parts (ball 0 (s / 2))
    · obtain ⟨h3, h4⟩ := h2 x (B.parts_mono (ball_subset_ball (by linarith [hs.1])) h) (by
        rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        exacts [(hx a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩).1 rfl,
          (hx a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩).2 rfl])
      rwa [(hRV e _ h3).1, (hRV e _ h3).2]
    · exact h1 x h
  · filter_upwards [Ioo_mem_nhdsGT hs.1] with e he a ha har v
    have her : e ^ 2 ∈ Ioo 0 (s ^ 2) :=
      ⟨pow_pos he.1 2, pow_lt_pow_left₀ he.2 he.1.le two_ne_zero⟩
    obtain ⟨h2, h3, h4⟩ := B.chart_curve
      ⟨her.1, her.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2.le 2)⟩ ⟨ha.1, ha.2.trans hs.2⟩
        (har.trans_le (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg a)))
    obtain ⟨h5, h6⟩ := h₁ e _ h3
    have hl : ((e : ℂ)⁻¹ • (.proj 0 : (Fin 3 → ℂ) →L[ℂ] ℂ))
        (B.chart (e ^ 2) ((B.curve (e ^ 2)).toFun (B.map (e ^ 2) (B.left a)))) = a / e := by
      rw [h4]
      exact (div_eq_inv_mul _ _).symm
    obtain ⟨h7, h8⟩ := hRV e _ (Band.map_left_notMem her hsB ha har)
    rw [h7, h8, h2]
    rw [hl] at h5 h6
    refine ⟨h5 v, fun d => (h6 v d).trans (congrArg (· • _) ?_)⟩
    change conj ((e : ℂ)⁻¹ * _) = _
    rw [map_mul, map_inv₀, Complex.conj_ofReal, div_eq_inv_mul]
    rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **The rotation along the limit curve.** -/
theorem Band.exists_limit (B : Band J' i t₀ u) (hc : IsSpinTest closes)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.left 0))) :
    ∃ (I : u.carrier → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o))
      (n : u.carrier → E), IsNormalRotation (J' t₀) u.toFun I ∧
      IsFrameFor (E := E) i closes u.toFun f ∧ IsAdaptedWith (J' t₀) u.toFun i ∅ I f n ∧
      B.IsStandard f n ∧
      ∃ s ∈ Ioo 0 B.radius, B.IsFlatTurn s I := by
  have hu' : IsBorderedCurve (J' (B.time 0)) i u.toFun := by rwa [B.time_zero]
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have hZ : {B.left 0, B.right 0} ⊆ (𝓡∂ 2).boundary u.carrier := by
    rintro _ (rfl | rfl)
    exacts [(B.isEdgeDisc_left.mem_boundary_iff 0 h0).2 rfl,
      (B.isEdgeDisc_right.mem_boundary_iff 0 h0).2 rfl]
  have hlr : u.toFun (B.right 0) = u.toFun (B.left 0) := by
    refine B.isFlatChart.injOn 0 (B.chart_right h0).1 (B.chart_left h0).1 ?_
    rw [(B.chart_right h0).2, (B.chart_left h0).2]
  obtain ⟨I, f, n, hI, hf, hA, h1⟩ := B.isFlatChart.exists_isAdaptedWith (o := o) hu' hc
    (Z := {B.left 0, B.right 0}) (x := ![-1, 1, 0]) (y := ![0, 0, 1]) (toFinite _) (by
      rintro _ (rfl | rfl)
      exacts [(B.chart_left h0).1, (B.chart_right h0).1]) (by
      rintro _ (rfl | rfl) d a b hd
      · obtain ⟨c, hc⟩ := ((B.curveDeriv_left_right hu h0).1 _).1 ⟨d, rfl⟩
        rw [hc] at hd
        exact ⟨by simpa using (congrFun hd 1).symm, by simpa using (congrFun hd 2).symm⟩
      · obtain ⟨c, hc⟩ := ((B.curveDeriv_left_right hu h0).2 _).1 ⟨d, rfl⟩
        rw [hc] at hd
        exact ⟨by simpa using (congrFun hd 0).symm, by simpa using (congrFun hd 2).symm⟩) (by
      obtain ⟨⟨c, hc, h2⟩, c', hc', h3⟩ := B.exists_pos_smul_eq hu
      rintro _ (rfl | rfl) -
      · refine ⟨hp, !![1, 0, 0; -1, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three],
          ⟨c, hc, h2.trans ?_⟩, ?_, ?_⟩
        all_goals ext j; fin_cases j <;> simp
      · refine ⟨hlr ▸ hp, !![0, 1, 0; -1, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three],
          ⟨c', hc', h3.trans ?_⟩, ?_, ?_⟩
        all_goals ext j; fin_cases j <;> simp)
  rw [B.time_zero] at hI hA
  refine ⟨I, f, n, hI, hf, ⟨fun p hp => hA.1 p ?_, hA.2, hA.3, hA.4, hA.5⟩,
    h1.mono fun p hp => ?_, ?_⟩
  · rwa [union_eq_self_of_subset_right hZ, ← union_empty ((𝓡∂ 2).boundary u.carrier)]
  · refine ⟨hp.2.1.trans ?_, hp.2.2⟩
    ext k
    fin_cases k <;> simp
  · obtain ⟨s, hs, h2⟩ := B.exists_forall_halfDisc h1
    refine ⟨s, hs, fun a ha => ?_⟩
    have ha' : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans hs.2⟩
    obtain ⟨h3, h4⟩ := B.curveDeriv_left_right hu ha'
    refine ⟨fun v => ?_, fun v => ?_⟩
    · set z := chartVector (B.chart 0) (u.toFun (B.left a)) v with hz
      obtain ⟨w, hw⟩ := (B.isFlatChart.isInvertible_chartVector hu.finrank_eq
        (B.chart_left ha').1).surjective ((z 0 + z 1) • ![1, 0, 0])
      obtain ⟨d, hd⟩ := (h3 w).2 ⟨_, hw⟩
      refine (h2 a ha).1.1 v d (z 1) (z 2) ?_
      rw [hd, hw, ← hz]
      ext k
      fin_cases k <;> simp
    · set z := chartVector (B.chart 0) (u.toFun (B.right a)) v with hz
      obtain ⟨w, hw⟩ := (B.isFlatChart.isInvertible_chartVector hu.finrank_eq
        (B.chart_right ha').1).surjective ((z 0 + z 1) • ![0, 1, 0])
      obtain ⟨d, hd⟩ := (h4 w).2 ⟨_, hw⟩
      refine ((h2 a ha).2.1 v d (-z 0) (z 2) ?_).trans (by module)
      rw [hd, hw, ← hz]
      ext k
      fin_cases k <;> simp

/-- **Rotations of the normal planes of the curves with a band exist**, and the rotation along the
limit curve is adapted to frames that are standard near the node. -/
theorem Band.exists_turns (B : Band J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hc : IsSpinTest closes) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.left 0))) (hN : IsBandModel N W e) :
    ∃ (T : B.Turns N W) (f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o))
      (n : u.carrier → E), IsFrameFor (E := E) i closes u.toFun f ∧
        IsAdaptedWith (J' t₀) u.toFun i ∅ T.limit f n ∧ B.IsStandard f n := by
  obtain ⟨I, f, n, hI, hf, hA, hBs, s, hs, hIs⟩ := B.exists_limit hc hu hp
  obtain ⟨Θ, Θ', hΘ, hΘs⟩ := B.exists_transport hJ hr hu hB hs
  obtain ⟨R, A, h1, h2, h3⟩ := B.exists_turn hJ hr hu hB hN hs
    (hf.isRotationAt hu hI hA.turn_frame) hIs hΘ hΘs
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  refine ⟨{
    size := s
    limit := I
    transport := Θ
    transportInv := Θ'
    turn := R
    term := A
    size_pos := hs.1
    size_lt := hs.2
    isBoundaryRotation_limit := hf.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI
      (hA.isAdapted (empty_subset _))
    limit_left := fun a ha => (hIs a ha).1
    limit_right := fun a ha => (hIs a ha).2
    isTransport := fun ρ hρ => hΘ.mono ?_
    transport_left := ?_
    transport_right := ?_
    isBoundaryRotation := h1.mono fun e he => he.1
    term_mem := h1.mono fun e he => he.2
    turn_map := h2
    turn_left := h3.mono fun e he a ha har v => (he a ha har v).1
    term_left := h3.mono fun e he a ha har v => (he a ha har v).2 }, f, n, hf, hA, hBs⟩
  · rintro x hx (rfl | rfl)
    exacts [(hx 0 ⟨le_rfl, norm_zero.trans_lt hρ⟩).1 rfl,
      (hx 0 ⟨le_rfl, norm_zero.trans_lt hρ⟩).2 rfl]
  · filter_upwards [ball_mem_nhds 0 B.radius_pos] with e he a ha ha0 har
    exact (hΘs e he a ha ha0 har).1
  · filter_upwards [ball_mem_nhds 0 B.radius_pos] with e he a ha ha0 har
    exact (hΘs e he a ha ha0 har).2

end BareCurves

end
