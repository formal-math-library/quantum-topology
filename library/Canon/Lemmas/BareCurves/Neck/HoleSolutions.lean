/-
Solutions over the thin parts of curves with a hole.
-/
import Canon.Lemmas.BareCurves.Neck.ThinSolutions
import Canon.Lemmas.BareCurves.Neck.TurnModel

/-!
# Solutions over the thin parts of curves with a hole

## Main definitions

* `BareCurves.holeForm r a`: the coordinate of vectors normal to the curve with a hole.
* `BareCurves.Hole.thinField`: the coordinates of a field over the thin part.

## Main results

* `BareCurves.Hole.Turns.eventually_thinField`: the coordinates of a solution over the thin part
  solve the equation of the model.
-/

open ComplexConjugate Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A coordinate of the vectors that are normal to the conic at `(a + r / a, -i (a - r / a), 0)`. -/
def holeForm (r : ℝ) (a : ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (a / 2) • (ContinuousLinearMap.proj 0 - Complex.I • ContinuousLinearMap.proj 1) +
    (r / a / 2) • (ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1)

/-- The coordinate as a formula. -/
theorem holeForm_apply (r : ℝ) (a : ℂ) (z : Fin 3 → ℂ) : holeForm r a z =
    a * ((z 0 - Complex.I * z 1) / 2) + r / a * ((z 0 + Complex.I * z 1) / 2) := by
  change a / 2 * (z 0 - Complex.I * z 1) + r / a / 2 * (z 0 + Complex.I * z 1) = _
  ring

/-- The coordinate depends holomorphically on the point. -/
theorem differentiableAt_holeForm (r : ℝ) {a : ℂ} (ha : a ≠ 0) :
    DifferentiableAt ℂ (holeForm r) a := by
  have h1 : DifferentiableAt ℂ (fun a : ℂ => a / 2) a := by fun_prop
  have h2 : DifferentiableAt ℂ (fun a : ℂ => r / a / 2) a := by fun_prop (disch := exact ha)
  exact (h1.smul_const _).add (h2.smul_const _)

/-- The coordinate is zero on tangent vectors. -/
theorem holeForm_holeTangent (ε : ℝ) {a : ℂ} (ha : a ≠ 0) :
    holeForm (ε ^ 2) a (holeTangent (a / ε)) = 0 := by
  have h1 : ((a / ε) ^ 2)⁻¹ = ε ^ 2 / a ^ 2 := by rw [div_pow, inv_div]
  rw [holeForm_apply]
  change a * ((1 - ((a / ε) ^ 2)⁻¹ - Complex.I * (-Complex.I * (1 + ((a / ε) ^ 2)⁻¹))) / 2) +
    (ε ^ 2 : ℝ) / a * ((1 - ((a / ε) ^ 2)⁻¹ +
      Complex.I * (-Complex.I * (1 + ((a / ε) ^ 2)⁻¹))) / 2) = 0
  rw [h1, Complex.ofReal_pow]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The coordinate is real for real vectors at the boundary circle. -/
theorem im_holeForm {r : ℝ} {a : ℂ} (ha : a ≠ 0) (hr : ‖a‖ ^ 2 = r) {x : Fin 3 → ℂ}
    (hx : ∀ k, (x k).im = 0) : (holeForm r a x).im = 0 := by
  have h1 : (r : ℂ) / a = conj a := by
    rw [← hr, div_eq_iff ha, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have h2 : holeForm r a x = ((a * (x 0 - Complex.I * x 1)).re : ℂ) := by
    rw [holeForm_apply, h1, Complex.re_eq_add_conj, map_mul, map_sub, map_mul, Complex.conj_I,
      Complex.conj_eq_iff_im.2 (hx 0), Complex.conj_eq_iff_im.2 (hx 1)]
    ring
  rw [h2, Complex.ofReal_im]

variable {e : ℂ → Fin 3 → ℂ} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J' : ℝ → EndoField E X} {i : M → X}
  {t₀ : ℝ} {u : BareMap (range i)} {B : Hole J' i t₀ u}

/-- The coordinates of a field over the thin part of a curve with a hole. -/
def Hole.thinField (B : Hole J' i t₀ u) (r : ℝ) (w : (B.curve r).carrier → E) (a : ℂ) :
    Fin 3 → ℂ :=
  chartVector (B.chart r) ((B.curve r).toFun (B.map r (B.disc a))) (w (B.map r (B.disc a)))

/-- The complex coordinate on the curves with a hole. -/
private def holeCoordinate : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1)

private theorem holeCoordinate_apply (z : Fin 3 → ℂ) :
    holeCoordinate z = (z 0 + Complex.I * z 1) / 2 := by
  change (2 : ℂ)⁻¹ * (z 0 + Complex.I * z 1) = _
  ring

/-- The coordinates of a solution over the thin part of a curve with a hole solve **the equation of
the model**, with its boundary condition. -/
theorem Hole.Turns.eventually_thinField (T : B.Turns N W) (hN : IsHoleModel N W e)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε),
      (∀ p ∉ B.map (ε ^ 2) '' (B.disc '' ball 0 ρ)ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
          (fun p => -(T.turn ε p).comp (T.turn ε p)) (fun p => t • T.term ε p) w p = 0) →
      let z := B.thinField (ε ^ 2) w
      ContinuousOn z {a | ε ≤ ‖a‖ ∧ ‖a‖ < ρ} ∧
      (∀ a : ℂ, ε ≤ ‖a‖ → ‖a‖ < ρ → N (a / ε) (N (a / ε) (z a)) = -z a) ∧
      (∀ a : ℂ, ε < ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℝ z a ∧ ∃ c : ℂ,
        antiDeriv z a + (t / ε : ℂ) • W (a / ε) (z a) = c • holeTangent (a / ε)) ∧
      (∀ a : ℂ, ‖a‖ = ε → (holeForm (ε ^ 2) a (z a)).im = 0 ∧ (z a 2).im = 0) ∧
      ∀ a : ℂ, 4 * ε ≤ ‖a‖ → ‖a‖ < ρ →
        DifferentiableAt ℂ (fun b => holeForm (ε ^ 2) b (z b)) a ∧
          DifferentiableAt ℂ (fun b => z b 2) a := by
  filter_upwards [hB, T.isBoundaryRotation, T.turn_disc, T.term_disc, Ioo_mem_nhdsGT hρ.1] with ε
    hu hI hIN hAW hε t w hw h0 z
  have hr : 0 < ε ^ 2 := pow_pos hε.1 2
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hrρ : ε ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrρ.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  have hsq {a : ℂ} (ha : ε ≤ ‖a‖) : ε ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hε.1.le ha 2
  let α (a : ℂ) : (B.curve (ε ^ 2)).carrier := B.map (ε ^ 2) (B.disc a)
  have hmem {a : ℂ} (ha : ε ≤ ‖a‖) (ha' : ‖a‖ < ρ) :=
    B.disc_notMem hrB (ha'.trans_le hρB.2) (hsq ha)
  have hcurve {a : ℂ} (ha : ε ≤ ‖a‖) (ha' : ‖a‖ < ρ) :=
    B.chart_curve hrB (ha'.trans_le hρB.2) (hsq ha)
  have hIN' {a : ℂ} (ha : ε ≤ ‖a‖) (ha' : ‖a‖ < ρ) (v : E) :
      chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun (α a)) (T.turn ε (α a) v) =
        N (a / ε) (chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun (α a)) v) := by
    have h1 := hIN a (mem_ball_zero_iff.2 (ha'.trans_le hρ.2)) ha v
    rwa [(hcurve ha ha').1] at h1
  have hnorm (a : ℂ) : ‖a / ε‖ = ‖a‖ / ε := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
  have hΩ {a : ℂ} (ha : ε ≤ ‖a‖) : a / ε ∈ {s : ℂ | 9 / 10 < ‖s‖} := by
    change 9 / 10 < ‖a / ε‖
    rw [hnorm]
    exact lt_of_lt_of_le (by norm_num) ((one_le_div hε.1).2 ha)
  have hsub : {a : ℂ | ‖a‖ ^ 2 < ε ^ 2} ⊆ ball 0 ρ := fun a ha =>
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hρ.1.le (lt_trans ha hrρ))
  have hthin {a : ℂ} (ha : ε ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
      α a ∉ B.map (ε ^ 2) '' (B.disc '' ball 0 ρ)ᶜ := by
    rintro ⟨x, hx, hxa⟩
    obtain rfl := (B.bijOn_map _ hrB).injOn (fun h => hx (image_mono hsub h)) (hmem ha ha') hxa
    exact hx ⟨a, mem_ball_zero_iff.2 ha', rfl⟩
  have heq (a : ℂ) (ha : ε < ‖a‖) (ha' : ‖a‖ < ρ) : DifferentiableAt ℝ z a ∧ ∃ c : ℂ,
      antiDeriv z a + (t / ε : ℂ) • W (a / ε) (z a) = c • holeTangent (a / ε) := by
    obtain ⟨δ, h1, h2⟩ := exists_between ha
    obtain ⟨ψ, hψ⟩ := B.exists_inverse (δ := δ) ⟨hε.1.trans h1, h2.trans (ha'.trans_le hρB.2)⟩
    have h3 : B.disc a ∉ B.disc '' closedBall 0 δ := by
      rintro ⟨b, hb, hab⟩
      have hb' := mem_closedBall_zero_iff.1 hb
      have h4 := injOn_iff_injective.2 B.isOpenEmbedding_disc.injective
        (mem_ball_zero_iff.2 (hb'.trans_lt (h2.trans (ha'.trans_le hρB.2))))
        (mem_ball_zero_iff.2 (ha'.trans_le hρB.2)) hab
      exact h2.not_ge (h4 ▸ hb')
    have h4 := (hψ (ε ^ 2) ⟨hr, pow_lt_pow_left₀ h1 hε.1.le two_ne_zero⟩ _ h3).1
    have h5 := B.contMDiffOn_disc.contMDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (ha'.trans_le hρB.2)))
    have hl {a : ℂ} (ha : ε ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
        holeCoordinate (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (α a))) = a := by
      rw [(hcurve ha ha').2.2, holeCoordinate_apply]
      change (a + (ε ^ 2 : ℝ) / a + Complex.I * (-Complex.I * (a - (ε ^ 2 : ℝ) / a))) / 2 = a
      linear_combination -(a - (ε ^ 2 : ℝ) / a) / 2 * Complex.I_mul_I
    refine hN.1.exists_antiDeriv_eq B.isFlatChart hu (α := α)
      ((h4.mdifferentiableAt (by simp)).comp a (h5.mdifferentiableAt (by simp)))
      (hcurve ha.le ha').2.1 (hΩ ha.le) (l := holeCoordinate) (hl ha.le ha') ?_ (hIN' ha.le ha')
      (fun v d => ?_) hw.1 (h0 _ (hthin ha.le ha'))
    · filter_upwards [B.eventually_exists_eq hr hrρ hρB (hthin ha.le ha')] with q ⟨b, h6, h7, h8⟩
      rw [← h8]
      exact congrArg α (hl ((pow_le_pow_iff_left₀ hε.1.le (norm_nonneg b) two_ne_zero).1 h6) h7)
    · have h6 := hAW a (mem_ball_zero_iff.2 (ha'.trans_le hρ.2)) ha.le v d
      rw [(hcurve ha.le ha').1] at h6
      rw [holeCoordinate_apply]
      exact h6
  refine ⟨?_, fun a ha ha' => ?_, heq, fun a ha => ?_, fun a ha ha' => ?_⟩
  · intro a ha
    have h1 : ContinuousWithinAt α {a | ε ≤ ‖a‖ ∧ ‖a‖ < ρ} a := by
      refine ((B.contMDiffOn_map _ hrB).continuousOn _ (hmem ha.1 ha.2)).comp
        ((B.contMDiffOn_disc.continuousOn a
          (mem_ball_zero_iff.2 (ha.2.trans_le hρB.2))).mono fun b hb => ?_)
        fun b hb => hmem hb.1 hb.2
      exact mem_ball_zero_iff.2 (hb.2.trans_le hρB.2)
    exact ContinuousAt.comp_continuousWithinAt (f := α)
      (B.isFlatChart.contMDiffAt_chartVector (hcurve ha.1 ha.2).2.1 (hw.1 _)).continuousAt h1
  · have h1 := congrArg (chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun (α a)))
      (hw.2.1 (α a))
    rwa [hIN' ha ha', hIN' ha ha', map_neg] at h1
  · have ha' : ‖a‖ < ρ := ha.trans_lt hε.2
    have ha0 : a ≠ 0 := norm_pos_iff.1 (hε.1.trans_eq ha.symm)
    obtain ⟨x, c, hx, hxc⟩ := hN.1.exists_real_add B.isFlatChart
      (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp)) (hcurve ha.ge ha').2.1 (hΩ ha.ge)
      (hIN' ha.ge ha') hw ((B.map_mem_boundary_iff _ hrB _ (hmem ha.ge ha')).2
        (.inr ⟨a, congrArg (fun x => x ^ 2) ha, rfl⟩))
    have hz : z a = x + c • holeTangent (a / ε) := hxc
    constructor
    · rw [hz, map_add, map_smul, holeForm_holeTangent ε ha0, smul_zero, add_zero]
      exact im_holeForm ha0 (congrArg (fun x => x ^ 2) ha) hx
    · have h1 : z a 2 = x 2 := by
        rw [hz]
        exact (congrArg (x 2 + ·) (mul_zero c)).trans (add_zero _)
      rw [h1, hx]
  · have h1 : ε < ‖a‖ := by linarith [hε.1]
    have ha0 : a ≠ 0 := norm_pos_iff.1 (hε.1.trans h1)
    obtain ⟨h2, c, hc⟩ := heq a h1 ha'
    have h3 : W (a / ε) = 0 := (hN.2.1 (a / ε) (by rwa [hnorm, le_div_iff₀ hε.1])).2.2.1
    rw [h3, zero_apply, smul_zero, add_zero] at hc
    refine ⟨differentiableAt_coord (differentiableAt_holeForm (ε ^ 2) ha0) h2 ?_,
      differentiableAt_coord (F := fun _ => ContinuousLinearMap.proj 2) (w := z)
        (differentiableAt_const _) h2 ?_⟩
    · rw [hc, map_smul, holeForm_holeTangent ε ha0, smul_zero]
    · rw [hc]
      exact mul_zero c

end BareCurves
