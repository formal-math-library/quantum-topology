/-
Cut-offs at the scale of the neck, translated equations and tails of jets.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced

/-!
# Cut-offs at the scale of the neck

In gluing at the neck length `T` the cut-offs that patch the inverses of the pieces change from
zero to one over a time of order `T`, so that their slopes tend to zero.  This file gives these
cut-offs, the coefficients of a piece translated in time, and the fact that the part of an `L^p`
function beyond a time that tends to infinity tends to zero.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

/-- The step at the scale `T`: zero for `4 t / T + a ≤ 0`, one for `4 t / T + a ≥ 1`. -/
def upperCut (a T t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t / T + a)

/-- The complementary step. -/
def lowerCut (a T t : ℝ) : ℝ :=
  1 - upperCut a T t

theorem deriv_upperCut (a T t : ℝ) :
    deriv (upperCut a T) t = 4 / T * deriv Real.smoothTransition (4 * t / T + a) := by
  have h : HasDerivAt (fun t => 4 * t / T + a) (4 / T) t := by
    simpa using (((hasDerivAt_id t).const_mul 4).div_const T).add_const a
  have hd : DifferentiableAt ℝ Real.smoothTransition (4 * t / T + a) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have := hd.hasDerivAt.comp t h
  rw [mul_comm]
  exact this.deriv

theorem deriv_lowerCut (a T t : ℝ) : deriv (lowerCut a T) t = -deriv (upperCut a T) t := by
  show deriv (fun t => 1 - upperCut a T t) t = _
  rw [deriv_const_sub]

theorem abs_upperCut_le (a T t : ℝ) : |upperCut a T t| ≤ 1 := by
  rw [upperCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem abs_lowerCut_le (a T t : ℝ) : |lowerCut a T t| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (4 * t / T + a)
  have h₁ := Real.smoothTransition.le_one (4 * t / T + a)
  rw [lowerCut, upperCut, abs_le]
  constructor <;> linarith

theorem contDiff_upperCut (a T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (upperCut a T) :=
  Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const T).add
    contDiff_const)

/-- The slope of the steps is of order `1 / |T|`. -/
theorem exists_slope_upperCut :
    ∃ C, 0 ≤ C ∧ ∀ a T t, |deriv (upperCut a T) t| ≤ C / |T| := by
  obtain ⟨C, hC⟩ := exists_bound_deriv_smoothTransition
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨4 * C, by positivity, fun a T t => ?_⟩
  rw [deriv_upperCut, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_left (hC _) (by positivity)).trans_eq (by ring)

theorem isCutoff_upperCut (a T : ℝ) : IsCutoff (upperCut a T) := by
  obtain ⟨C, -, hC⟩ := exists_slope_upperCut
  exact ⟨contDiff_upperCut a T, abs_upperCut_le a T, C / |T|, hC a T⟩

theorem isCutoff_lowerCut (a T : ℝ) : IsCutoff (lowerCut a T) := by
  obtain ⟨C, -, hC⟩ := exists_slope_upperCut
  refine ⟨contDiff_const.sub (contDiff_upperCut a T), abs_lowerCut_le a T, C / |T|, fun t => ?_⟩
  rw [deriv_lowerCut, abs_neg]
  exact hC a T t

variable {a T t : ℝ}

theorem upperCut_eq_zero (h : 4 * t / T + a ≤ 0) : upperCut a T t = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem upperCut_eq_one (h : 1 ≤ 4 * t / T + a) : upperCut a T t = 1 :=
  Real.smoothTransition.one_of_one_le h

theorem lowerCut_eq_one (h : 4 * t / T + a ≤ 0) : lowerCut a T t = 1 := by
  rw [lowerCut, upperCut_eq_zero h, sub_zero]

theorem lowerCut_eq_zero (h : 1 ≤ 4 * t / T + a) : lowerCut a T t = 0 := by
  rw [lowerCut, upperCut_eq_one h, sub_self]

/-- Strictly beyond the transition the steps are constant. -/
theorem deriv_upperCut_eq_zero (h : 4 * t / T + a < 0 ∨ 1 < 4 * t / T + a) :
    deriv (upperCut a T) t = 0 := by
  have hc : ContinuousAt (fun t => 4 * t / T + a) t := by fun_prop
  have he : ∃ c, upperCut a T =ᶠ[𝓝 t] fun _ => c := by
    rcases h with h | h
    · exact ⟨0, (hc.eventually_lt continuousAt_const h).mono fun u hu => upperCut_eq_zero hu.le⟩
    · exact ⟨1, (continuousAt_const.eventually_lt hc h).mono fun u hu => upperCut_eq_one hu.le⟩
  obtain ⟨c, hc⟩ := he
  rw [hc.deriv_eq, deriv_const]

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficients moved in time: at `q` those at `(q.1, q.2 + s)`. -/
def shiftCoefficients (hμ : IsTimeInvariant μ) (c : GLUB.Coefficients μ p V) (s : ℝ) :
    GLUB.Coefficients μ p V where
  a q := c.a (timeShift s q)
  b q := c.b (timeShift s q)
  Da q := c.Da (timeShift s q)
  Db q := c.Db (timeShift s q)
  radius := c.radius
  bound := c.bound
  radius_pos := c.radius_pos
  bound_nonneg := c.bound_nonneg
  ae_hasFDeriv_a := (hμ s).quasiMeasurePreserving.ae c.ae_hasFDeriv_a
  ae_hasFDeriv_b := (hμ s).quasiMeasurePreserving.ae c.ae_hasFDeriv_b
  ae_bound := (hμ s).quasiMeasurePreserving.ae c.ae_bound
  ae_lipschitz := (hμ s).quasiMeasurePreserving.ae c.ae_lipschitz
  aestronglyMeasurable_comp x hx hball := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c.aestronglyMeasurable_comp (fun q => x (timeShift (-s) q))
      (hx.comp_measurePreserving (hμ (-s))) ((hμ (-s)).quasiMeasurePreserving.ae hball)
    have key : ∀ {U : Type _} [TopologicalSpace U] (f : S × ℝ → V → U),
        AEStronglyMeasurable (fun q => f q (x (timeShift (-s) q))) μ →
        AEStronglyMeasurable (fun q => f (timeShift s q) (x q)) μ := fun f hf => by
      simpa [Function.comp_def, timeShift] using hf.comp_measurePreserving (hμ s)
    exact ⟨key c.a h₁, key c.b h₂, key c.Da h₃, key c.Db h₄⟩
  memLp_b_zero := c.memLp_b_zero.comp_measurePreserving (hμ s)

/-- Translation in time as an isometry of `L^p`. -/
def translationEquiv (hμ : IsTimeInvariant μ) (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Lp E p μ ≃ₗᵢ[ℝ] Lp E p μ where
  toFun := translation hμ s
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := translation hμ (-s)
  left_inv f := by rw [translation_translation, neg_add_cancel, translation_zero]
  right_inv f := by rw [translation_translation, add_neg_cancel, translation_zero]
  norm_map' := norm_translation s

variable {hμ : IsTimeInvariant μ} {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ}
  {hW : IsJetSpace W hμ K}

theorem IsJetSpace.shift_zero (hW : IsJetSpace W hμ K) (ξ : W) : hW.shift 0 ξ = ξ :=
  Subtype.ext (translation_zero _)

/-- Translation in time as an isometry of a jet space. -/
def IsJetSpace.shiftEquiv (hW : IsJetSpace W hμ K) (s : ℝ) : W ≃ₗᵢ[ℝ] W where
  toFun := hW.shift s
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := hW.shift (-s)
  left_inv f := by rw [hW.shift_shift, neg_add_cancel, hW.shift_zero]
  right_inv f := by rw [hW.shift_shift, add_neg_cancel, hW.shift_zero]
  norm_map' := hW.norm_shift s

/-- The values and derivatives of a translate. -/
theorem IsJetSpace.coeFn_jets_shift (hW : IsJetSpace W hμ K) (s : ℝ) (ξ : W) :
    ∀ᵐ q ∂μ, hW.jets.val (hW.shift s ξ) q = hW.jets.val ξ (timeShift s q) ∧
      hW.jets.ds (hW.shift s ξ) q = hW.jets.ds ξ (timeShift s q) ∧
      hW.jets.dt (hW.shift s ξ) q = hW.jets.dt ξ (timeShift s q) := by
  filter_upwards [hW.coeFn_jets (hW.shift s ξ), (hμ s).quasiMeasurePreserving.ae (hW.coeFn_jets ξ),
    coeFn_translation (hμ := hμ) s (ξ : Lp (V × V × V) p μ)] with q ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩ h
  rw [h₁, h₂, h₃, k₁, k₂, k₃, hW.coe_shift, h]
  exact ⟨rfl, rfl, rfl⟩

/-- The values and derivatives of a cut-off section. -/
theorem IsJetSpace.coeFn_jets_cut (hW : IsJetSpace W hμ K) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (ξ : W) :
    ∀ᵐ q ∂μ, hW.jets.val (hW.cut hχ ξ) q = χ q.2 • hW.jets.val ξ q ∧
      hW.jets.ds (hW.cut hχ ξ) q = χ q.2 • hW.jets.ds ξ q ∧
      hW.jets.dt (hW.cut hχ ξ) q = χ q.2 • hW.jets.dt ξ q + deriv χ q.2 • hW.jets.val ξ q := by
  filter_upwards [hW.coeFn_jets (hW.cut hχ ξ), hW.coeFn_jets ξ, hW.coeFn_cut hχ ξ]
    with q ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩ h
  rw [h₁, h₂, h₃, k₁, k₂, k₃, h, cutField_apply]
  exact ⟨rfl, rfl, rfl⟩

/-- A section whose jet vanishes on the window of a piece is not seen by its functional. -/
theorem Piece.functional_congr (P : Piece hW) {ξ ξ' : W}
    (h : ∀ᵐ q ∂μ, |q.2| ≤ P.window →
      (ξ : Lp (V × V × V) p μ) q = (ξ' : Lp (V × V × V) p μ) q) :
    P.functional ξ = P.functional ξ' := by
  rw [← sub_eq_zero, ← map_sub]
  refine P.functional_eq_zero _ ?_
  filter_upwards [h, Lp.coeFn_sub (ξ : Lp (V × V × V) p μ) (ξ' : Lp (V × V × V) p μ)]
    with q hq hs h'
  rw [Submodule.coe_sub, hs, Pi.sub_apply, hq h', sub_self]

/-- The part of an `L^p` function in sets that eventually exclude every point tends to zero. -/
theorem exists_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hp : p ≠ ∞)
    (f : Lp E p μ) {A : ℝ → Set ℝ} (hA : ∀ T, MeasurableSet (A T))
    (h : ∀ t, ∀ᶠ T in atTop, t ∉ A T) :
    ∃ u : ℝ → Lp E p μ, Tendsto u atTop (𝓝 0) ∧
      ∀ T, ∀ᵐ q ∂μ, q.2 ∈ A T → u T q = f q := by
  have hbd : ∀ T, IsBoundedField μ
      fun q : S × ℝ => (A T).indicator (1 : ℝ → ℝ) q.2 • ContinuousLinearMap.id ℝ E := fun T => by
    refine IsBoundedField.of_bound (((measurable_one.indicator (hA T)).comp
      measurable_snd).stronglyMeasurable.smul_const _).aestronglyMeasurable 1 fun q => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    by_cases hq : q.2 ∈ A T <;> simp [hq]
  refine ⟨fun T => pointwiseOperator _ (hbd T) f, ?_, fun T => ?_⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have key := tendsto_eLpNorm_zero_of_dominated (l := atTop) hp0 hp (Lp.memLp f).norm
      (F := fun T (q : S × ℝ) => (A T).indicator (1 : ℝ → ℝ) q.2 • f q)
      (.of_forall fun T => ((measurable_one.indicator (hA T)).comp
        measurable_snd).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (.of_forall fun T => .of_forall fun q => by by_cases hq : q.2 ∈ A T <;> simp [hq])
      (.of_forall fun q => tendsto_nhds_of_eventually_eq <| (h q.2).mono fun T hT => by simp [hT])
    refine tendsto_zero_iff_norm_tendsto_zero.2 (((ENNReal.tendsto_toReal (by simp)).comp
      key).congr fun T => ?_)
    rw [Function.comp_apply, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [coeFn_pointwiseOperator _ (hbd T) f] with q hq
    rw [hq]
    rfl
  · filter_upwards [coeFn_pointwiseOperator _ (hbd T) f] with q hq hm
    simp [hq, hm]

end FloerAnalysis.GLUA
