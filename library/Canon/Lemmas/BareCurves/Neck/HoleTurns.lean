/-
Rotations of the normal planes of curves with a hole at a node.
-/
import Canon.Lemmas.BareCurves.Neck.LocalRotation
import Canon.Lemmas.BareCurves.Neck.NodeFields
import Canon.Lemmas.BareCurves.Neck.NodeTransport

/-!
# Rotations along the curves with a hole

A curve with a node of elliptic type has a rotation of its normal planes that is adapted to frames
and constant near the node.  It is transported to the curves with a hole, and near the hole the
rotation of a model is put in; both agree at the end of the thin part.

## Main definitions

* `BareCurves.Hole.IsFlatTurn B s I`: near the node the rotation `I` is constant in coordinates.

## Main results

* `BareCurves.Hole.exists_limit`: the rotation along the limit curve.
* `BareCurves.Hole.apply_flatTransport`: at the end of the thin part both rotations agree.
* `BareCurves.Hole.exists_turn`: the rotations along the curves with a hole.
* `BareCurves.Hole.exists_turns`: **these rotations exist**, with frames and a section.
-/

open ComplexConjugate Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ}

/-- At the boundary of the hole the rotation of the model is real. -/
theorem IsHoleModel.im_apply (hN : IsHoleModel N W e) {s : ℂ} (hs : ‖s‖ = 1) {z : Fin 3 → ℂ}
    (hz : ∀ k, (z k).im = 0) (k : Fin 3) : (N s z k).im = 0 := by
  have hz' (k) : z k = (z k).re := Complex.ext rfl (hz k)
  have hs0 : s ≠ 0 := norm_pos_iff.1 (hs ▸ one_pos)
  obtain ⟨c, hc, h1, h2, -⟩ := hN.2.2 s hs
  have h3 := (hN.1.turn_eq_zero_iff s (by rw [mem_ofPred_eq, hs]; norm_num)
    ![-(s.im : ℂ), s.re, 0]).2 ⟨Complex.I * s / 2, ?_⟩
  · have h4 : s.re ^ 2 + s.im ^ 2 = 1 := by
      have h5 := Complex.normSq_eq_norm_sq s
      rw [hs, Complex.normSq_apply] at h5
      linarith
    have h5 : z = (((z 1).re * s.re - (z 0).re * s.im : ℝ) : ℂ) • ![-(s.im : ℂ), s.re, 0] +
        (((z 0).re * s.re + (z 1).re * s.im : ℝ) : ℂ) • ![(s.re : ℂ), s.im, 0] +
          ((z 2).re : ℂ) • ![0, 0, 1] := by
      ext j
      fin_cases j
      · refine (hz' 0).trans ?_
        have h6 : (z 0).re = ((z 1).re * s.re - (z 0).re * s.im) * -s.im +
            ((z 0).re * s.re + (z 1).re * s.im) * s.re := by
          linear_combination -(z 0).re * h4
        simpa using congrArg Complex.ofReal h6
      · refine (hz' 1).trans ?_
        have h6 : (z 1).re = ((z 1).re * s.re - (z 0).re * s.im) * s.re +
            ((z 0).re * s.re + (z 1).re * s.im) * s.im := by
          linear_combination -(z 1).re * h4
        simpa using congrArg Complex.ofReal h6
      · exact (hz' 2).trans (by simp)
    rw [h5, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    fin_cases k <;> simp
  · have h4 : Complex.I * s / 2 * (1 - (s ^ 2)⁻¹) = Complex.I / 2 * (s - s⁻¹) := by
      field_simp
    have h5 : Complex.I * s / 2 * (-Complex.I * (1 + (s ^ 2)⁻¹)) = (s + s⁻¹) / 2 := by
      field_simp
      linear_combination -(s ^ 2 + 1) * Complex.I_mul_I
    ext j
    fin_cases j
    · refine Eq.trans ?_ h4.symm
      rw [Complex.inv_eq_conj hs, Complex.sub_conj]
      push_cast
      linear_combination -(s.im : ℂ) * Complex.I_mul_I
    · refine Eq.trans ?_ h5.symm
      rw [Complex.inv_eq_conj hs, Complex.add_conj]
      simp
    · simp [holeTangent]

/-- The points of the thin part. -/
theorem Hole.map_disc_notMem (B : Hole J' i t₀ u) {r s : ℝ} (hr : r ∈ Ioo 0 (s ^ 2))
    (hs : s ∈ Ioc 0 B.radius) {a : ℂ} (ha : a ∈ ball 0 s) (har : r ≤ ‖a‖ ^ 2) :
    B.map r (B.disc a) ∉ B.map r '' (B.disc '' ball 0 s)ᶜ := by
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
  rintro ⟨x, hx, hxa⟩
  obtain rfl := (B.bijOn_map r hr').injOn (fun h => hx (image_mono (fun b (hb : ‖b‖ ^ 2 < r) =>
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hs.1.le (hb.trans hr.2))) h))
      (B.disc_notMem hr' ((mem_ball_zero_iff.1 ha).trans_le hs.2) har) hxa
  exact hx ⟨a, ha, rfl⟩

/-- The thin part is an open part of the curve. -/
theorem Hole.isOpen_compl_image (B : Hole J' i t₀ u) {r s : ℝ} (hs : s ∈ Ioc 0 B.radius)
    (hr : r ∈ Ioo 0 (s ^ 2)) : IsOpen (B.map r '' (B.disc '' ball 0 s)ᶜ)ᶜ := by
  have := (B.curve r).borderedRiemannSurface.toT2Space
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
  refine ((B.isOpen_image_disc isOpen_ball (ball_subset_ball hs.2)).isClosed_compl.isCompact
    |>.image_of_continuousOn ((B.contMDiffOn_map r hr').continuousOn.mono
      (compl_subset_compl.2 (image_mono fun b (hb : ‖b‖ ^ 2 < r) => ?_)))).isClosed.isOpen_compl
  exact mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hs.1.le (hb.trans hr.2))

/-- On the disc of radius `s` the rotation `I` along `u` is constant in coordinates. -/
def Hole.IsFlatTurn (B : Hole J' i t₀ u) (s : ℝ) (I : u.carrier → E →L[ℝ] E) : Prop :=
  ∀ a ∈ ball (0 : ℂ) s, ∀ v, let z := chartVector (B.chart 0) (u.toFun (B.disc a)) v
    chartVector (B.chart 0) (u.toFun (B.disc a)) (I (B.disc a) v) =
      ((z 0 - Complex.I * z 1) / 2) • ![0, 0, 1] - z 2 • ![1, Complex.I, 0]

/-- The coordinate of the points of the thin part. -/
private theorem holeCoordinate_apply (ε r : ℝ) (a : ℂ) :
    ((ε : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1 : (Fin 3 → ℂ) →L[ℂ] ℂ))
      ![a + r / a, -Complex.I * (a - r / a), 0] = a / ε := by
  have h4 : a + r / a + Complex.I * (-Complex.I * (a - r / a)) = 2 * a := by
    linear_combination -(a - r / a) * Complex.I_mul_I
  change (ε : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (a + r / a + Complex.I * (-Complex.I * (a - r / a)))) = a / ε
  rw [h4, inv_mul_cancel_left₀ two_ne_zero, div_eq_inv_mul]

section Thin

variable (B : Hole J' i t₀ u) (hN : IsHoleModel N W e) {ε : ℝ}
  {R : (B.curve (ε ^ 2)).carrier → E →L[ℝ] E}
  {A : (B.curve (ε ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  (hR : IsModelTurn (B.chart (ε ^ 2)) {x | (ε ^ 2, x) ∈ B.region}
    ((ε : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1)) N W (B.curve (ε ^ 2)).toFun R A)
  (hε : ε ∈ Ioo 0 B.radius)
include hN hR hε

/-- At the end of the thin part the rotation of the model comes from the rotation along `u`. -/
theorem Hole.apply_flatTransport {s : ℝ} (hs : s < B.radius) {Θ : ℝ → u.carrier → E →L[ℝ] E}
    (hΘ : B.IsFlatTransport s Θ) {I : u.carrier → E →L[ℝ] E} (hI : B.IsFlatTurn s I) {a : ℂ}
    (ha : a ∈ ball 0 s) (haε : 4 * ε ≤ ‖a‖) :
    (∀ v, R (B.map (ε ^ 2) (B.disc a)) (Θ ε (B.disc a) v) = Θ ε (B.disc a) (I (B.disc a) v)) ∧
      A (B.map (ε ^ 2) (B.disc a)) = 0 := by
  have ha' := (mem_ball_zero_iff.1 ha).trans hs
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith [hε.1])
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero⟩
  have har : ε ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hε.1.le (by linarith [hε.1]) 2
  obtain ⟨h1, h2, h3⟩ := B.chart_curve hr ha' har
  obtain ⟨h4, h5⟩ := hR _ h2
  have hl : ((ε : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1 : (Fin 3 → ℂ) →L[ℂ] ℂ))
      (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc a)))) = a / ε := by
    rw [h3]
    exact holeCoordinate_apply ε (ε ^ 2) a
  rw [hl] at h4 h5
  rw [← h1] at h2 h4 h5
  have h6 : 4 ≤ ‖a / ε‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact (le_div_iff₀ hε.1).2 haε
  obtain ⟨h7, h8, h9, -⟩ := hN.2.1 _ h6
  have h10 : Function.Injective (chartVector (E := E) (B.chart (ε ^ 2))
    (B.path (ε ^ 2) (B.disc a))) := B.isFlatChart.injective_mfderiv _ h2
  have h11 : N (a / ε) (holeTangent (a / ε)) = 0 := (hN.1.turn_eq_zero_iff _ (by
    rw [mem_ofPred_eq]
    linarith) _).2 ⟨1, (one_smul ℂ _).symm⟩
  refine ⟨apply_transport_eq (D := chartVector (B.chart 0) (u.toFun (B.disc a))) h10 h4
    (l := (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1)) (l' := normalForm)
    (τ := holeTangent (a / ε)) (x := ![1, Complex.I, 0]) (fun v => (hΘ ε ?_ a ha ha0 ?_ v).trans ?_)
      (fun v => (hI a ha v).trans ?_) ⟨h11, h7, h8⟩ ?_,
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun d => h10 ((h5 v d).trans ?_)⟩
  · rw [mem_ball_zero_iff, Real.norm_of_nonneg hε.1.le]
    exact hε.2
  · nlinarith [hε.1, mem_ball_zero_iff.1 ha]
  · have h12 : ((a / ε) ^ 2)⁻¹ = ε ^ 2 / a ^ 2 := by rw [div_pow, inv_div]
    have h13 : (√5 : ℂ) / (a / ε) = √5 * ε / a := div_div_eq_mul_div _ _ _
    rw [h12, h13]
    congr 2
    · congr 1
      · exact div_eq_inv_mul _ _
      · ext k
        fin_cases k
        · simp [holeTangent, h12]
        · simp [holeTangent, h12]
          ring
        · simp [holeTangent]
    · rw [normalForm_apply, mul_smul]
  · rw [normalForm_apply]
  · refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> simp [normalForm_apply]
  · rw [h9]
    simp

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Over the thin part the model gives a rotation of the normal planes and a term of order zero. -/
theorem Hole.isRotationAt_isTermAt
    (hu : IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun) {s : ℝ}
    (hs : s ∈ Ioc 0 B.radius) (hεs : ε < s) {q : (B.curve (ε ^ 2)).carrier}
    (hq : q ∉ B.map (ε ^ 2) '' (B.disc '' ball 0 s)ᶜ) :
    IsRotationAt (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun R q ∧
      IsTermAt (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun (fun p => -(R p).comp (R p)) A q := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : 0 < ε ^ 2 := pow_pos hε.1 2
  have hrs : ε ^ 2 < s ^ 2 := pow_lt_pow_left₀ hεs hε.1.le two_ne_zero
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrs.trans_le (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := (ε : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1)
  let Γ (b : ℂ) : Fin 3 → ℂ := ![ε * b + ε / b, -Complex.I * (ε * b - ε / b), 0]
  have key {a : ℂ} (h1 : ε ^ 2 ≤ ‖a‖ ^ 2) (h2 : ‖a‖ < s) :
      (ε ^ 2, (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc a))) ∈ B.region ∧
      l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc a)))) = a / ε ∧
      B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc a))) = Γ (a / ε) := by
    obtain ⟨-, h3, h4⟩ := B.chart_curve hrB (h2.trans_le hs.2) h1
    refine ⟨h3, ?_, h4.trans ?_⟩
    · rw [h4]
      exact holeCoordinate_apply ε (ε ^ 2) a
    · simp only [Γ]
      rw [mul_div_cancel₀ _ hε0, div_div_eq_mul_div, ← sq, Complex.ofReal_pow]
  have hq' := B.eventually_exists_eq hr hrs hs hq
  obtain ⟨a, h1, h2, rfl⟩ := hq'.self_of_nhds
  obtain ⟨h3, h4, h5⟩ := key h1 h2
  have haε : 1 ≤ ‖a / ε‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact (one_le_div hε.1).2 ((pow_le_pow_iff_left₀ hε.1.le (norm_nonneg a) two_ne_zero).1 h1)
  have ha : a / ε ≠ 0 := norm_pos_iff.1 (one_pos.trans_le haε)
  have hΩ : IsOpen {s : ℂ | 9 / 10 < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have hl : l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc a)))) ∈
      {s : ℂ | 9 / 10 < ‖s‖} := by
    rw [h4]
    exact lt_of_lt_of_le (by norm_num) haε
  refine ⟨hN.1.isRotationAt B.isFlatChart hu h3 hΩ hl hR (Γ := Γ) (c := ε) hε0 ?_ ?_
    fun hb z hz => ?_, hN.1.isTermAt B.isFlatChart hu h3 hΩ hl hR⟩
  · rw [h4]
    refine hasDerivAt_pi.2 fun k => ?_
    have e1 := (hasDerivAt_id (a / ε : ℂ)).const_mul (ε : ℂ)
    have e2 : HasDerivAt (fun b : ℂ => ε / b) (ε * -((a / ε) ^ 2)⁻¹) (a / ε) := by
      simpa only [div_eq_mul_inv (ε : ℂ)] using (hasDerivAt_inv ha).const_mul (ε : ℂ)
    fin_cases k
    · refine (e1.fun_add e2).congr_deriv ?_
      change _ = (ε : ℂ) * (1 - ((a / ε) ^ 2)⁻¹)
      ring
    · refine ((e1.fun_sub e2).const_mul (-Complex.I)).congr_deriv ?_
      change _ = (ε : ℂ) * (-Complex.I * (1 + ((a / ε) ^ 2)⁻¹))
      ring
    · simpa [holeTangent, Γ] using hasDerivAt_const (a / ε : ℂ) (0 : ℂ)
  · filter_upwards [hq'] with q ⟨b, h8, h9, h10⟩
    obtain ⟨-, h11, h12⟩ := key h8 h9
    rw [← h10]
    exact h12.trans (congrArg Γ h11.symm)
  · rw [h4]
    refine hN.im_apply ?_ hz
    have h6 := h2.trans_le hs.2
    rcases (B.map_mem_boundary_iff _ hrB _ (B.disc_notMem hrB h6 h1)).1 hb with h7 | ⟨b, h7, h8⟩
    · exact absurd (B.disc_mem_interior a (mem_ball_zero_iff.2 h6))
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 h7))
    · have h9 : ‖b‖ = ε := (pow_left_inj₀ (norm_nonneg b) hε.1.le two_ne_zero).1 h7
      obtain rfl := B.injOn_disc (mem_ball_zero_iff.2 (h9.trans_lt hε.2))
        (mem_ball_zero_iff.2 h6) h8
      rw [norm_div, h9, Complex.norm_real, Real.norm_of_nonneg hε.1.le, div_self hε.1.ne']

end Thin

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Rotations along the curves with a hole** that come from a rotation along the limit curve. -/
theorem Hole.exists_turn (B : Hole J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hN : IsHoleModel N W e) {s : ℝ} (hs : s ∈ Ioo 0 B.radius) {I : u.carrier → E →L[ℝ] E}
    (hI : ∀ p, IsRotationAt (J' t₀) i u.toFun I p) (hIs : B.IsFlatTurn s I)
    {Θ Θ' : ℝ → u.carrier → E →L[ℝ] E}
    (hΘ : IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
      {B.disc 0}ᶜ Θ Θ') (hΘs : B.IsFlatTransport s Θ) :
    ∃ (R : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] E)
      (A : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ᶠ e in 𝓝[>] 0, IsBoundaryRotation (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (R e) ∧
        A e ∈ bundlePotentials (J' (B.time (e ^ 2))) (B.curve (e ^ 2)).toFun
          fun p => -(R e p).comp (R e p)) ∧
      (∀ ρ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ x, (∀ a ∈ ball (0 : ℂ) ρ, x ≠ B.disc a) →
        (∀ v, R e (B.map (e ^ 2) x) (Θ e x v) = Θ e x (I x v)) ∧ A e (B.map (e ^ 2) x) = 0) ∧
      ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ ball (0 : ℂ) s, e ≤ ‖a‖ → ∀ v,
        chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
            (R e (B.map (e ^ 2) (B.disc a)) v) =
          N (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) v) ∧
        ∀ d,
          let z := chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
            (curveDeriv (E := E) (B.curve (e ^ 2)).toFun (B.map (e ^ 2) (B.disc a)) d)
          chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
              (A e (B.map (e ^ 2) (B.disc a)) v d) =
            (conj ((z 0 + Complex.I * z 1) / 2) / e : ℂ) •
              W (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) v) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have hv := B.eventually_isBorderedCurve hJ hu hr hB
  have hu' : IsBorderedCurve (J' (B.time (0 ^ 2))) i (B.path (0 ^ 2)) := by
    rwa [zero_pow two_ne_zero, B.time_zero, B.path_zero]
  have hsB : s ∈ Ioc 0 B.radius := ⟨hs.1, hs.2.le⟩
  choose R₁ A₁ h₁ using fun e : ℝ => B.isFlatChart.exists_isModelTurn hu.finrank_eq (e ^ 2)
    (B.curve (e ^ 2)).toFun ((e : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (.proj 0 + Complex.I • .proj 1)) N W
  let V (e : ℝ) : Set (B.curve (e ^ 2)).carrier := (B.map (e ^ 2) '' (B.disc '' ball 0 s)ᶜ)ᶜ
  let K : Set u.carrier := (B.disc '' ball 0 (s / 2))ᶜ
  have hV : ∀ᶠ e in 𝓝[>] 0, IsOpen (V e) ∧ V e ∪ B.map (e ^ 2) '' interior K = univ ∧ ∀ q ∈ V e,
      IsRotationAt (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (R₁ e) q ∧
        IsTermAt (J' (B.time (e ^ 2))) (B.curve (e ^ 2)).toFun
          (fun p => -(R₁ e p).comp (R₁ e p)) (A₁ e) q := by
    filter_upwards [hv, Ioo_mem_nhdsGT hs.1] with e he hes
    refine ⟨B.isOpen_compl_image hsB
      ⟨pow_pos hes.1 2, pow_lt_pow_left₀ hes.2 hes.1.le two_ne_zero⟩, eq_univ_of_forall fun q => ?_,
        fun q hq => B.isRotationAt_isTermAt hN (h₁ e) ⟨hes.1, hes.2.trans hs.2⟩ he hsB hes.2
          (not_not.1 fun h => hq (not_not.1 h))⟩
    by_cases hq : q ∈ V e
    · exact .inl hq
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hq
      exact .inr ⟨x, interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        (B.isClosed_image_disc (by linarith [hs.1, hs.2])).isOpen_compl fun h =>
          hx (image_mono (closedBall_subset_ball (by linarith [hs.1])) h), rfl⟩
  have hc {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ ball (0 : ℂ) s, ρ ≤ ‖a‖ →
      B.map (e ^ 2) (B.disc a) ∈ V e ∧ (∀ v, R₁ e (B.map (e ^ 2) (B.disc a)) (Θ e (B.disc a) v) =
        Θ e (B.disc a) (I (B.disc a) v)) ∧ A₁ e (B.map (e ^ 2) (B.disc a)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (show 0 < ρ / 4 by positivity) hs.1)] with e he a ha haρ
    have hes := lt_min_iff.1 he.2
    have heB : e ∈ Ioo 0 B.radius := ⟨he.1, hes.2.trans hs.2⟩
    have her : e ^ 2 ∈ Ioo 0 (s ^ 2) :=
      ⟨pow_pos he.1 2, pow_lt_pow_left₀ hes.2 he.1.le two_ne_zero⟩
    exact ⟨B.map_disc_notMem her hsB ha (pow_le_pow_left₀ he.1.le (by linarith) 2),
      B.apply_flatTransport hN (h₁ e) heB hs.2 hΘs hIs ha (by linarith)⟩
  obtain ⟨G, hG⟩ := B.exists_inverse (δ := s / 4) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have hK : IsCompact K := (B.isOpen_image_disc isOpen_ball
    (ball_subset_ball (by linarith [hs.1, hs.2]))).isClosed_compl.isCompact
  have hKN : K ⊆ {B.disc 0}ᶜ := by
    rintro p hp rfl
    exact hp ⟨0, mem_ball_self (half_pos hs.1), rfl⟩
  have hφ : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (B.map (e ^ 2)) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G (e ^ 2)) (B.map (e ^ 2) p) ∧
      (∀ᶠ q in 𝓝 p, G (e ^ 2) (B.map (e ^ 2) q) = q ∧
        (B.curve (e ^ 2)).toFun (B.map (e ^ 2) q) = B.path (e ^ 2) q ∧
        (B.map (e ^ 2) q ∈ (𝓡∂ 2).boundary (B.curve (e ^ 2)).carrier ↔
          q ∈ (𝓡∂ 2).boundary u.carrier)) ∧
      ∀ᶠ q in 𝓝 (B.map (e ^ 2) p), B.map (e ^ 2) (G (e ^ 2) q) = q := by
    have h1 : 0 < s / 4 := by linarith [hs.1]
    filter_upwards [tendsto_sq_nhdsGT (Ioo_mem_nhdsGT (pow_pos h1 2))] with e he p hp
    exact hG _ he p fun h => hp (image_mono (closedBall_subset_ball (by linarith)) h)
  obtain ⟨R, A, hRV, hRK, hRA⟩ := (hΘ.mono hKN).exists_turn (v := fun e => B.curve (e ^ 2))
    (φ := fun e => B.map (e ^ 2)) (I := I) (W := V) (R₁ := R₁) (A₁ := A₁)
    hK hu' hv hφ
    (fun p _ => by
      have h := hI p
      rwa [← B.time_zero, ← B.path_zero, ← zero_pow (M₀ := ℝ) two_ne_zero] at h) hV
    ((hc (half_pos hs.1)).mono fun e he p hp hpV => by
      obtain ⟨a, ha, rfl⟩ := by_contra fun h => hpV ⟨p, h, rfl⟩
      exact (he a ha (not_lt.1 fun h => hp ⟨a, mem_ball_zero_iff.2 h, rfl⟩)).2)
  refine ⟨R, A, hRA, fun ρ hρ => ?_, ?_⟩
  · filter_upwards [hRK, hc hρ] with e h1 h2 x hx
    by_cases h : x ∈ K
    · exact h1 x h
    · obtain ⟨a, ha, rfl⟩ := not_not.1 h
      obtain ⟨h3, h4⟩ := h2 a (ball_subset_ball (by linarith [hs.1]) ha)
        (not_lt.1 fun h => hx a (mem_ball_zero_iff.2 h) rfl)
      rwa [(hRV e _ h3).1, (hRV e _ h3).2]
  · filter_upwards [Ioo_mem_nhdsGT hs.1] with e he a ha har v
    have her : e ^ 2 ∈ Ioo 0 (s ^ 2) :=
      ⟨pow_pos he.1 2, pow_lt_pow_left₀ he.2 he.1.le two_ne_zero⟩
    have har' : e ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ he.1.le har 2
    obtain ⟨h2, h3, h4⟩ := B.chart_curve
      ⟨her.1, her.2.trans_le (pow_le_pow_left₀ hs.1.le hs.2.le 2)⟩
        ((mem_ball_zero_iff.1 ha).trans hs.2) har'
    obtain ⟨h5, h6⟩ := h₁ e _ h3
    rw [h4, holeCoordinate_apply] at h5 h6
    obtain ⟨h7, h8⟩ := hRV e _ (B.map_disc_notMem her hsB ha har')
    rw [h7, h8, h2]
    refine ⟨h5 v, fun d => (h6 v d).trans (congrArg (· • _) ?_)⟩
    change conj ((e : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * _)) = _
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← div_eq_inv_mul, ← div_eq_inv_mul]
    rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **The rotation along the limit curve.** -/
theorem Hole.exists_limit (B : Hole J' i t₀ u) (hc : IsSpinTest closes)
    (hu : IsBorderedCurve (J' t₀) i u.toFun) :
    ∃ (I : u.carrier → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o))
      (n : u.carrier → E), IsNormalRotation (J' t₀) u.toFun I ∧
      IsFrameFor (E := E) i closes u.toFun f ∧
      IsAdaptedWith (J' t₀) u.toFun i {B.disc 0} I f n ∧ B.IsStandard n ∧
      ∃ s ∈ Ioo 0 B.radius, B.IsFlatTurn s I := by
  have hu' : IsBorderedCurve (J' (B.time 0)) i u.toFun := by rwa [B.time_zero]
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  have htan {a : ℂ} (ha : a ∈ ball 0 B.radius) (v : E) :
      v ∈ range (curveDeriv (E := E) u.toFun (B.disc a)) ↔
        ∃ c : ℂ, chartVector (B.chart 0) (u.toFun (B.disc a)) v = c • ![1, -Complex.I, 0] := by
    have h1 := B.isNodeEnd.mem_range_curveDeriv_iff B.radius_pos B.isFlatChart
      (by rwa [B.path_zero]) ha (v := v)
    rwa [B.path_zero] at h1
  obtain ⟨I, f, n, hI, hf, hA, h1⟩ := B.isFlatChart.exists_isAdaptedWith (o := o) hu' hc
    (Z := {B.disc 0}) (x := ![1, Complex.I, 0]) (y := ![0, 0, 1]) (finite_singleton _) (by
      rintro _ rfl
      exact (B.chart_disc h0).1) (by
      rintro _ rfl d a b hd
      obtain ⟨c, hc⟩ := (htan h0 _).1 ⟨d, rfl⟩
      rw [hc] at hd
      have e0 : c = a := by simpa using congrFun hd 0
      have e1 : -(c * Complex.I) = a * Complex.I := by simpa using congrFun hd 1
      rw [e0, neg_eq_self, mul_eq_zero, or_iff_left Complex.I_ne_zero] at e1
      exact ⟨e1, by simpa using (congrFun hd 2).symm⟩) (by
      rintro _ rfl h
      exact absurd (B.disc_mem_interior 0 h0)
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 h)))
  rw [B.time_zero] at hI hA
  rw [nhdsSet_singleton] at h1
  refine ⟨I, f, n, hI, hf, hA, h1.mono fun p hp => hp.2.1.trans ?_, ?_⟩
  · ext k
    fin_cases k <;> simp
  · obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1
      ((B.contMDiffOn_disc.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).eventually h1)
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hδ B.radius_pos)
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hs'
    refine ⟨s, ⟨hs, h4⟩, fun a ha v => ?_⟩
    have ha' : a ∈ ball 0 B.radius := ball_subset_ball h4.le ha
    set z := chartVector (B.chart 0) (u.toFun (B.disc a)) v with hz
    obtain ⟨w, hw⟩ := (B.isFlatChart.isInvertible_chartVector hu.finrank_eq
      (B.chart_disc ha').1).surjective (((z 0 + Complex.I * z 1) / 2) • ![1, -Complex.I, 0])
    obtain ⟨d, hd⟩ := (htan ha' w).2 ⟨_, hw⟩
    refine (h2 a (ball_subset_ball h3.le ha)).1 v d ((z 0 - Complex.I * z 1) / 2) (z 2) ?_
    rw [hd, hw, ← hz]
    ext k
    fin_cases k
    · simp
      ring
    · simp
      linear_combination z 1 * Complex.I_mul_I
    · simp

/-- **Rotations of the normal planes of the curves with a hole exist**, and the rotation along the
limit curve is adapted to frames by a section that is standard near the node. -/
theorem Hole.exists_turns (B : Hole J' i t₀ u) (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hc : IsSpinTest closes) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hN : IsHoleModel N W e) :
    ∃ (T : B.Turns N W) (f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o))
      (n : u.carrier → E), IsFrameFor (E := E) i closes u.toFun f ∧
        IsAdaptedWith (J' t₀) u.toFun i {B.disc 0} T.limit f n ∧ B.IsStandard n := by
  obtain ⟨I, f, n, hI, hf, hA, hBs, s, hs, hIs⟩ := B.exists_limit hc hu
  obtain ⟨Θ, Θ', hΘ, hΘs⟩ := B.exists_transport hJ hr hu hB hs
  obtain ⟨R, A, h1, h2, h3⟩ := B.exists_turn hJ hr hu hB hN hs
    (hf.isRotationAt hu hI hA.turn_frame) hIs hΘ hΘs
  refine ⟨{
    size := s
    limit := I
    transport := Θ
    transportInv := Θ'
    turn := R
    term := A
    size_pos := hs.1
    size_lt := hs.2
    isBoundaryRotation_limit := isBoundaryRotation_of_forall (hf.isRotationAt hu hI hA.turn_frame)
    limit_disc := hIs
    isTransport := fun ρ hρ => hΘ.mono ?_
    transport_disc := ?_
    isBoundaryRotation := h1.mono fun e he => he.1
    term_mem := h1.mono fun e he => he.2
    turn_map := h2
    turn_disc := h3.mono fun e he a ha har v => (he a ha har v).1
    term_disc := h3.mono fun e he a ha har v => (he a ha har v).2 }, f, n, hf, hA, hBs⟩
  · rintro x hx rfl
    exact hx 0 (mem_ball_self hρ) rfl
  · filter_upwards [ball_mem_nhds 0 B.radius_pos] with e he a ha ha0 har
    exact hΘs e he a ha ha0 har

end BareCurves

end
