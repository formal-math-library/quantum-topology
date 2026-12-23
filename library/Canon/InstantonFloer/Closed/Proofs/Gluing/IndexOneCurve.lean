/-
The curve of solutions through a point of a moduli space of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathCurveReadings
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyMoving
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CurveTangent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.WeightedCurve

/-!
# The curve of solutions through a solution of index one

At a point of a moduli space of index one the weighted corrections with a prescribed reading form
a curve.  Its points move differentiably: the readings by forms orthogonal to the orbit have as
derivative the products with a continuous form, which at the point itself is the form of a kernel
vector, and so do the phases.

## Main results

* `FarTopology.InstantonClosed.exists_weightedBordered`: the bordered equation in a flat weight.
* `FarTopology.InstantonClosed.hasDerivAt_readings_of_sections`: the derivatives along a curve.
* `FarTopology.InstantonClosed.exists_curveSections`: the sections along the curve.
* `FarTopology.InstantonClosed.exists_indexOneCurve`: the curve with its derivatives.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **Derivatives pass along a bounded graph**: where the pairs of two curves lie in a subspace
on which the second component is bounded by the first, a derivative of the first curve gives one
of the second, as near to the second component of a pair as the first is to the first. -/
theorem exists_hasDerivAt_of_bounded_graph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {W : Submodule ℝ (E × F)} {C : ℝ}
    (hW : ∀ z ∈ W, ‖z.2‖ ≤ C * ‖z.1‖) {w : ℝ → E} {b : ℝ → F} {r : ℝ} {L : E}
    (hz : ∀ᶠ s in 𝓝 r, (w s, b s) ∈ W) (hw : HasDerivAt w L r) :
    ∃ L', HasDerivAt b L' r ∧ ∀ z ∈ W, ‖L' - z.2‖ ≤ C * ‖L - z.1‖ := by
  have hsl := hasDerivAt_iff_tendsto_slope.1 hw
  have hmem : ∀ᶠ s in 𝓝[≠] r, (slope w r s, slope b r s) ∈ W :=
    (hz.filter_mono nhdsWithin_le_nhds).mono fun s hs => by
      simpa [slope_def_module] using W.smul_mem (s - r)⁻¹ (W.sub_mem hs hz.self_of_nhds)
  obtain ⟨L', hL'⟩ : ∃ L', Tendsto (slope b r) (𝓝[≠] r) (𝓝 L') := by
    refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨inferInstance, ?_⟩)
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (((hmem.prod_inl _).and (hmem.prod_inr _)).mono fun p hp =>
        (dist_eq_norm _ _).trans_le (hW _ (W.sub_mem hp.1 hp.2))) ?_
    simpa using (((hsl.comp tendsto_fst).sub (hsl.comp tendsto_snd)).norm).const_mul C
  exact ⟨L', hasDerivAt_iff_tendsto_slope.2 hL', fun z hz' =>
    le_of_tendsto_of_tendsto (hL'.sub_const z.2).norm ((hsl.sub_const z.1).norm.const_mul C)
      (hmem.mono fun s hs => hW _ (W.sub_mem hs hz'))⟩

/-- **The bordered equation in a flat weight**: where an equation is onto with one line of
solutions on which the functional is positive, its weighted equation is, for weights flat enough,
uniquely solvable bordered by every positive multiple of the functional, and the solution with
value one is, without the weight, a positive multiple of that of the line. -/
theorem exists_weightedBordered {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X}
    (hA : ∀ φ, Continuous fun t => A t φ) {B : ℝ →ᵇ (X →L[ℝ] X)}
    (honto : ∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeakPath i A B f v) {k : ℝ →ᵇ X}
    (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ X, IsWeakPath i A B 0 v → ∃ c : ℝ, v = c • k)
    (Q : (ℝ →ᵇ X) →L[ℝ] ℝ) (hQ : 0 < Q k) :
    ∃ ε > 0, ∀ (φ d : ℝ → ℝ) (t₀ : ℝ), (∀ t, HasDerivAt φ (d t) t) → Continuous d →
      (∀ t, |d t| ≤ ε) → (∀ t, 0 ≤ φ t) →
      (∀ w w' : ℝ →ᵇ X, w t₀ = w' t₀ → Q w = Q w') →
      ∃ (Bw : ℝ →ᵇ (X →L[ℝ] X)) (R : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)) (c : ℝ), 0 < c ∧
        (∀ t, Bw t = B t - d t • ContinuousLinearMap.id ℝ X) ∧
        (∀ w (v : ℝ →ᵇ X),
          (IsWeakPath i A Bw w.1 v ∧ (Real.exp (-φ t₀) • Q) v = w.2) ↔ v = R w) ∧
        ∀ t, Real.exp (-φ t) • R (0, 1) t = c • k t := by
  obtain ⟨R₀, hR₀⟩ := exists_borderedInverse_of_line hA honto hk hker Q hQ.ne'
  refine ⟨1 / (2 * (‖R₀‖ + 1)), by positivity, fun φ d t₀ hφ hd hdε hφ0 hQloc => ?_⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  set ε := 1 / (2 * (‖R₀‖ + 1))
  have hεd : ∀ t, ‖d t • ContinuousLinearMap.id ℝ X‖ ≤ ε := fun t => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hdε t) ContinuousLinearMap.norm_id_le (norm_nonneg _)
      ((abs_nonneg _).trans (hdε t))).trans_eq (mul_one ε)
  set D : ℝ →ᵇ (X →L[ℝ] X) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => d t • ContinuousLinearMap.id ℝ X) (hd.smul continuous_const) ε hεd
  have hDε : ‖D‖ ≤ ε :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hεd
  obtain ⟨R₁, hR₁⟩ := exists_borderedInverse_near (B' := B - D) hR₀ (by
    rw [sub_sub_cancel_left, norm_neg]
    refine (mul_le_mul hDε (le_add_of_nonneg_right zero_le_one : ‖R₀‖ ≤ ‖R₀‖ + 1) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [ε]
    field_simp)
  set a := Real.exp (-φ t₀)
  have ha : 0 < a := Real.exp_pos _
  set R := R₁.comp ((ContinuousLinearMap.fst ℝ (ℝ →ᵇ X) ℝ).prod
    (a⁻¹ • ContinuousLinearMap.snd ℝ (ℝ →ᵇ X) ℝ))
  have hR : ∀ w (v : ℝ →ᵇ X),
      (IsWeakPath i A (B - D : ℝ →ᵇ (X →L[ℝ] X)) w.1 v ∧ (a • Q) v = w.2) ↔ v = R w := fun w v => by
    simp only [R, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [← hR₁, eq_inv_mul_iff_mul_eq₀ ha.ne']
  obtain ⟨hz, hzQ⟩ := (hR (0, 1) _).2 rfl
  set q : ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (-φ t) • R (0, 1) t) (hφc.neg.rexp.smul (R (0, 1)).continuous) ‖R (0, 1)‖
    fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 t)))).trans ((R (0, 1)).norm_coe_le_norm t)
  have hq : IsWeakPath i A B 0 q := by
    convert (hz.change (⇑B)).timeSmul (χ := fun t => Real.exp (-φ t))
      (d := fun t => Real.exp (-φ t) * -d t) (fun t => (hφ t).neg.exp) using 1
    · funext t
      simp [D, smul_smul, mul_comm]
    · rfl
  obtain ⟨c, hc⟩ := hker q hq
  refine ⟨B - D, R, c, ?_, fun t => rfl, hR, fun t => ?_⟩
  · have h : a * Q (R (0, 1)) = c * Q k := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul Q, ← map_smul Q]
      refine hQloc _ _ ?_
      simpa [q, a] using congrArg (fun w : ℝ →ᵇ X => w t₀) hc
    simp only [smul_apply, smul_eq_mul] at hzQ
    nlinarith
  · simpa [q] using congrArg (fun w : ℝ →ᵇ X => w t) hc

/-- **The curve of weighted corrections** with each value of the bordering functional, with its
tangents, near that at the piece. -/
theorem exists_correctionCurve {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X}
    {Φ : ℝ × X → X} (hΦc : Continuous Φ) (hΦd : ∀ t, Differentiable ℝ fun y => Φ (t, y))
    (hfc : Continuous (Function.uncurry fun t => fderiv ℝ fun y => Φ (t, y))) {E : ℝ → X →L[ℝ] X}
    (hE : Continuous E) {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t)
    (hd : Continuous d) {g : ℝ → X} {p : ℝ →ᵇ X}
    (hwp : IsWeakPath i A 0 (fun t => g t - -Φ (t, p t)) p) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ t x y, ‖x‖ ≤ ‖p‖ + 1 → ‖y‖ ≤ ‖p‖ + 1 →
      ‖fderiv ℝ (fun z => Φ (t, z)) x - fderiv ℝ (fun z => Φ (t, z)) y‖ ≤ K * ‖x - y‖)
    {B Bw : ℝ →ᵇ (X →L[ℝ] X)}
    (hB : ∀ t, B t = -(fderiv ℝ (fun y => Φ (t, y)) (p t) + E t))
    (hBw : ∀ t, Bw t = B t - d t • ContinuousLinearMap.id ℝ X)
    (Q : (ℝ →ᵇ X) →L[ℝ] ℝ) {R : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)}
    (hR : ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A Bw w.1 v ∧ Q v = w.2) ↔ v = R w) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ (w : ℝ → ℝ →ᵇ X) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧ w 0 = 0 ∧
      (∀ s, |s| ≤ σ → ‖w s‖ ≤ ρ₀ ∧
        IsWeightedCorrection i A (fun t x => -Φ (t, x)) (fun t => -E t) g p φ (w s) ∧
        Q (w s) = s ∧ ∀ s', |s'| ≤ σ → ‖w s' - w s‖ ≤ C * |s' - s|) ∧
      ∀ s, |s| < σ → ∃ L, HasDerivAt w L s ∧ ‖L - R (0, 1)‖ ≤ C * (2 * |s|) := by
  have hneg : ∀ t x, fderiv ℝ (fun y => -Φ (t, y)) x = -fderiv ℝ (fun y => Φ (t, y)) x :=
    fun t x => fderiv_fun_neg
  have hlip' : ∀ t x y, ‖x‖ ≤ ‖p‖ + 1 → ‖y‖ ≤ ‖p‖ + 1 →
      ‖fderiv ℝ (fun z => -Φ (t, z)) x - fderiv ℝ (fun z => -Φ (t, z)) y‖ ≤ K * ‖x - y‖ :=
    fun t x y hx hy => by
      rw [hneg, hneg, neg_sub_neg, norm_sub_rev]
      exact hlip t x y hx hy
  obtain ⟨w, σ, C, hσ, hC, -, -, hw0, -, hw⟩ := exists_weightedCurve p
    (G := fun t y => -Φ (t, y)) (E := fun t => -E t) (g := g) (ρ₀ := min ρ₀ (1 / 2)) hE.neg hφ hφ0
    hd hwp hK (lt_min hρ₀ (by norm_num)) (fun t => (hΦd t).neg) hΦc.neg
    (hfc.neg.congr fun z => (hneg z.1 z.2).symm) hlip' le_rfl Bw
    (fun t => by rw [hBw, hB, hneg, neg_add]) Q hR
    (Sol := fun w => IsWeightedCorrection i A (fun t x => -Φ (t, x)) (fun t => -E t) g p φ w)
    (fun w => Iff.rfl) (fun w => Q w) Q.continuous.continuousOn id continuous_id.continuousAt
    (fun η hη => ⟨1, one_pos, fun w w' _ _ _ _ => by
      simp only [id, map_sub, sub_self, abs_zero]
      positivity⟩)
    (Eventually.of_forall fun y w _ _ hyw => hyw)
  refine ⟨w, σ, C, hσ, hC, hw0, fun s hs => ⟨(hw s hs).1.trans (min_le_left _ _), (hw s hs).2.1,
    (hw s hs).2.2.1, fun s' hs' => ((hw s hs).2.2.2.2 s' hs').1⟩, fun s hs => ?_⟩
  obtain ⟨hn, -, hQs, ⟨B', R', hB', hR'⟩, hlipw⟩ := hw s hs.le
  have hev : ∀ᶠ s' in 𝓝 s, |s'| ≤ σ :=
    Eventually.mono (isOpen_Ioo.mem_nhds (show s ∈ Ioo (-σ) σ from abs_lt.1 hs)) fun s' hs' =>
      (abs_lt.2 hs').le
  have hwd : HasDerivAt w (R' (0, 1)) s := by
    refine hasDerivAt_weightedCurve p (G := fun t y => -Φ (t, y)) (E := fun t => -E t) (g := g)
      hE.neg hφ hφ0 hd hwp hK (fun t => (hΦd t).neg) hΦc.neg hlip' le_rfl
      ((hn.trans (min_le_right _ _)).trans_lt (by norm_num)) hB' hR' (C := C) ?_
    filter_upwards [hev] with s' hs'
    exact ⟨(hw s' hs').2.1, by rw [(hw s' hs').2.2.1, hQs], (hlipw s' hs').1⟩
  refine ⟨_, hwd, le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 hwd).sub_const (R (0, 1))).norm
    ((((continuous_const.add continuous_abs).tendsto' s (2 * |s|) (two_mul _).symm).const_mul
      C).mono_left nhdsWithin_le_nhds) ?_⟩
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s' hs' hne
  have hne' : s' - s ≠ 0 := sub_ne_zero.2 hne
  have h := (hlipw s' hs').2
  rw [slope_def_module, ← inv_smul_smul₀ hne' (R (0, 1)), ← smul_sub, norm_smul, norm_inv,
    Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hne')]
  exact h.trans_eq (mul_comm _ _)

/-- **A short piece of a curve of parameters carries an injective curve** in a space to which
the parameters map continuously with a reading which is the bordering functional to first order. -/
theorem exists_scaledCurve {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] (Θ : E → Y) (k : Y → ℝ) (Q : E →L[ℝ] ℝ) {Sol : E → Prop} {w : ℝ → E}
    {σ C ρ₀ : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hw0 : w 0 = 0)
    (hΘ : ContinuousOn Θ {v | ‖v‖ ≤ ρ₀ ∧ Sol v})
    (hw : ∀ s, |s| ≤ σ → ‖w s‖ ≤ ρ₀ ∧ Sol (w s) ∧ Q (w s) = s ∧
      ∀ s', |s'| ≤ σ → ‖w s' - w s‖ ≤ C * |s' - s|)
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ v v', ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ → Sol v → Sol v' →
      |k (Θ v) - k (Θ v') - Q (v - v')| ≤ η * ‖v - v'‖) :
    ∃ σ₁ > 0, σ₁ < σ ∧ ContinuousOn (fun r => Θ (w (σ₁ * r))) (Icc (-1) 1) ∧
      InjOn (fun r => Θ (w (σ₁ * r))) (Icc (-1) 1) ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, ‖w (σ₁ * r)‖ ≤ ρ₀ ∧ Sol (w (σ₁ * r)) ∧
        ‖w (σ₁ * r)‖ ≤ C * σ₁ * |r| ∧
        ∀ r' ∈ Icc (-1 : ℝ) 1, ‖w (σ₁ * r') - w (σ₁ * r)‖ ≤ C * σ₁ * |r' - r| := by
  obtain ⟨ρ, hρ, hη⟩ := hread (1 / (2 * (C + 1))) (by positivity)
  obtain ⟨σ₁, hσ₁, hσ₁σ, hσ₁ρ⟩ : ∃ σ₁ > 0, σ₁ < σ ∧ C * σ₁ ≤ ρ :=
    ⟨min (σ / 2) (ρ / (C + 1)), lt_min (half_pos hσ) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hσ),
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hρ.le])⟩
  have habs : ∀ r ∈ Icc (-1 : ℝ) 1, |σ₁ * r| ≤ σ := fun r hr => by
    rw [abs_mul, abs_of_pos hσ₁]
    exact (mul_le_of_le_one_right hσ₁.le (abs_le.2 hr)).trans hσ₁σ.le
  have hlip : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ r' ∈ Icc (-1 : ℝ) 1,
      ‖w (σ₁ * r') - w (σ₁ * r)‖ ≤ C * σ₁ * |r' - r| := fun r hr r' hr' => by
    have h := (hw _ (habs r hr)).2.2.2 _ (habs r' hr')
    rwa [← mul_sub, abs_mul, abs_of_pos hσ₁, ← mul_assoc] at h
  have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, ‖w (σ₁ * r)‖ ≤ ρ₀ ∧ Sol (w (σ₁ * r)) ∧
      ‖w (σ₁ * r)‖ ≤ C * σ₁ * |r| := fun r hr => by
    refine ⟨(hw _ (habs r hr)).1, (hw _ (habs r hr)).2.1, ?_⟩
    simpa [hw0] using hlip 0 (by norm_num) r hr
  refine ⟨σ₁, hσ₁, hσ₁σ, hΘ.comp ?_ fun r hr => ⟨(hmem r hr).1, (hmem r hr).2.1⟩,
    fun r hr r' hr' hG => ?_,
    fun r hr => ⟨(hmem r hr).1, (hmem r hr).2.1, (hmem r hr).2.2, hlip r hr⟩⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := (C * σ₁).toNNReal) fun r' hr' r hr => ?_
      ).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
    exact hlip r hr r' hr'
  · have hle : ∀ {r}, r ∈ Icc (-1 : ℝ) 1 → ‖w (σ₁ * r)‖ ≤ ρ := fun {r} hr =>
      (hmem r hr).2.2.trans ((mul_le_of_le_one_right (by positivity) (abs_le.2 hr)).trans hσ₁ρ)
    have h := hη _ _ (hle hr) (hle hr') (hmem r hr).2.1 (hmem r' hr').2.1
    rw [congrArg k hG, sub_self, zero_sub, abs_neg, map_sub, (hw _ (habs r hr)).2.2.1,
      (hw _ (habs r' hr')).2.2.1, ← mul_sub, abs_mul, abs_of_pos hσ₁] at h
    have h2 : 1 / (2 * (C + 1)) * (C * σ₁ * |r - r'|) ≤ σ₁ * |r - r'| / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_nonneg hσ₁.le (abs_nonneg (r - r'))]
    have h3 := (h.trans (mul_le_mul_of_nonneg_left (hlip r' hr' r hr) (by positivity))).trans h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (by nlinarith [abs_nonneg (r - r')]))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The forms of weighted paths of fields**: the pairs of a weighted path of fields and their
forms are a subspace on which the forms are bounded by the path. -/
theorem exists_formGraph {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ t, δ * |t| - c ≤ φ t) :
    ∃ (W : Submodule ℝ ((ℝ →ᵇ Completion (PairFields e)) × (ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])))) (C : ℝ),
      0 ≤ C ∧ (∀ z ∈ W, ‖z.2‖ ≤ C * ‖z.1‖) ∧
      ∀ (u : smoothPaths M) (w : ℝ →ᵇ Completion (PairFields e)),
        (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingField H u t) = Real.exp (-φ t) • w t) →
        ∃ b : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]),
          (w, b) ∈ W ∧ ∀ t x a, b (t, x) a = ((u : PairPath M) t).2 a x :=
  exists_pathFormGraph H.smooth_frame (R₀ := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hn hδ hφ

omit [ConnectedSpace M] in
/-- **The functional of a reading**: on the weighted paths of fields it is the product of the
forms at the time with the form. -/
theorem exists_readingFunctional {n : ℕ} (t₀ : ℝ) {h : Form M} (hh : IsConnection h) :
    ∃ Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      ∀ (u : smoothPaths M) (w : ℝ →ᵇ Completion (PairFields e)) (r : ℝ),
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingField H u t₀) = r • w t₀ → r * Q w = l2Inner e ((u : PairPath M) t₀).2 h := by
  set ρ : M → ℝ := fun x => rootDensity e (H.frame t₀) x
  have hρ : IsConnection fun a x => (ρ x)⁻¹ • h a x := fun a =>
    ⟨((contMDiff_rootDensity e (H.frame t₀)).inv₀ fun x => (rootDensity_pos _ _ x).ne').smul
      (hh a).1, fun x => by simp [(hh a).2 x]⟩
  set Y := formField e (fun a x => (ρ x)⁻¹ • h a x) hρ
  refine ⟨((innerSL ℝ (Y : Completion (PairFields e))).comp
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)).comp
      (BoundedContinuousFunction.evalCLM ℝ t₀), fun u w r hu => ?_⟩
  rw [← smul_eq_mul, ← map_smul]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.coe_smul, ← hu,
    innerSL_apply_apply, inclusion_pow_embed_self, Completion.inner_coe]
  rw [inner_eq_l2Inner_of_fst_eq_zero (by rw [toPair_formField]), toPair_formField,
    show movingField H u t₀ = frameFields e (H.frame t₀) (smoothField (H.frame t₀) u t₀) from rfl,
    toPair_frameFields, toPair_smoothField]
  simp only [l2Inner]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [real_inner_smul_left, inner_smul_right, real_inner_comm (h a x), ← mul_assoc]
  rw [mul_inv_cancel₀ (rootDensity_pos e (H.frame t₀) x).ne', one_mul]

omit [T2Space M] [ConnectedSpace M] in
/-- **The derivatives of the readings and of the phases along a curve of corrections.**  Where the
points are transforms to the temporal gauge of the solution moved by sections which depend
Lipschitz on the parameter, with forms differentiable in the parameter in the supremum. -/
theorem hasDerivAt_readings_of_sections {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {G : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {v : ℝ → PairPath M} {u : ℝ → ℝ → M → ℍ[ℝ]}
    {b : ℝ → ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])} {L' : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])} {r δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K)
    (hu : ∀ᶠ s in 𝓝 r, v s ∈ sections e ∧ IsSmoothFamily (u s) ∧ (∀ t, u s t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun q => u s q x) (-(v s t).1 x * u s t x) t) ∧
      (∀ x, Tendsto (fun t => u s t x) atBot (𝓝 1)) ∧
      (∀ t x i, G s (t, x) i = gaugeTransform (H.frame t) (u s t) (A t + (v s t).2) i x) ∧
      (∀ t x i, b s (t, x) i = (v s t).2 i x))
    (hsize : ∀ t x, ‖(v r t).1 x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v r t).1 x‖ ≤ K * Real.exp (-δ * |t|))
    (hdiff : ∀ᶠ s in 𝓝 r, ∀ t x,
      ‖(v s t).1 x - (v r t).1 x‖ ≤ K * |s - r| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v s t).1 x - e.deriv i (v r t).1 x‖ ≤ K * |s - r| * Real.exp (-δ * |t|) ∧
        ‖(v s t).2 i x - (v r t).2 i x‖ ≤ K * |s - r|)
    (hb : HasDerivAt b L' r) :
    (∀ (f : OrientedFrame o) t (h : Form M), IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner f (fun i x => covDeriv (H.frame t) (pathForm (G r) t) ψ i x) h = 0) →
      HasDerivAt (fun s => l2Inner f (pathForm (G s) t) h)
        (l2Inner f (fun i x => star (u r t x) * L' (t, x) i * u r t x) h) r) ∧
    ∀ (f : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ), Continuous ρ →
      (∀ s, R < |s| → ρ s = 0) → (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
      (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
        ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun i y =>
          covDeriv (H.frame (κ * T + s)) (pathForm (G r) (κ * T + s)) ψ i y)
            (V T (κ * T + s)) = 0) →
      HasDerivAt (fun s => neckPhase f ρ κ V T (G s))
        (-κ * ∫ s, ρ s * l2Inner f (fun i y => star (u r (κ * T + s) y) * L' (κ * T + s, y) i *
          u r (κ * T + s) y) (V T (κ * T + s))) r :=
  hasDerivAt_readings_of_pathSections H.smooth_frame (R₀ := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hδ hK hu hsize hdiff hb

/-- The term of the linearised equation along a solution is a bounded path. -/
theorem exists_homotopyPieceTerm {α β : Form M} {A : ℝ → Form M} (hflow : H.IsFlowLine α β A)
    (hα : IsConnection α) (hβ : IsConnection β) {n : ℕ} (hn : 2 ≤ n)
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hlin : IsLinearisedField H n Φ Λ) {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t)))) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + Λ t (p t)) := by
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_homotopyTerm H hflow.1 hflow.2.1 hflow.2.2.2.1
    hflow.2.2.2.2 hα hβ
  obtain ⟨Bs, hBs, hl⟩ := hB₀.exists_lifts
  obtain ⟨C, hC⟩ := (hBs n hn 0).exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous C hC,
    fun t => SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial) (m := n) fun v => ?_⟩
  rw [neg_apply, add_apply, hp, fderiv_add_eq_neg_homotopyTerm H hlin t (hflow.1 t), map_neg,
    neg_neg]
  refine (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ?_
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hl n hn, inclusion_pow_embed_self,
    inclusion_pow_embed_self, hB₀.apply_coe]

omit [ConnectedSpace M] in
/-- Conjugation by gauge values near one moves little. -/
theorem norm_star_mul_mul_sub_le {q z l : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ‖star q * z * q - l‖ ≤ ‖z - l‖ + 2 * ‖q - 1‖ * ‖l‖ := by
  have h1 : star q * z * q - l =
      star q * (z - l) * q + (star q * l * (q - 1) + (star q - 1) * l) := by
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · simp [norm_mul, norm_star, hq]
  · rw [norm_mul, norm_mul, norm_mul, norm_star, hq, one_mul,
      show star q - 1 = star (q - 1) by rw [star_sub, star_one], norm_star]
    linarith [mul_comm ‖l‖ ‖q - 1‖]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A section with time component and first derivatives of size `K` has its transform to the
temporal gauge within a multiple of `K` of one. -/
theorem norm_temporal_sub_one_le {v : PairPath M} (hv : v ∈ sections e) {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ t x, ‖(v t).1 x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v t).1 x‖ ≤ K * Real.exp (-δ * |t|))
    {u : ℝ → M → ℍ[ℝ]} (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t)
    (hlim : ∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) (t : ℝ) (x : M) :
    ‖u t x - 1‖ ≤ 4 * (K / δ) := by
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hv.1 hv.2.1).1 hv.2.2.2
  exact (norm_temporalGauge_le (γ := fun t => (v t).1) hδ hv.1 hu
    (fun t x => (hv.2.2.1 t x).1) hug hud 0 x (hlim x)
    (tendsto_deriv_of_temporalGauge hv.1 (fun t x => (hv.2.2.1 t x).1) hδ'
      (fun n => (hvb n).1) hud hlim 0 x) (fun s => (hK s x).1) (fun s => (hK s x).2 0) t).1

variable {D : OrientationData P π} {D' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'} {f f' : Form M → ℝ}

/-- **The corrections through a point of a moduli space of index one**: decaying sections along
a parameter which give an injective curve of points, Lipschitz in it, with forms differentiable in
the supremum and derivatives near the form of a kernel vector. -/
theorem exists_curveSections (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ₁ δ₂ : ℝ}
    (hδ₁ : IsShift P π δ₁) (hδ₂ : IsShift P' π' δ₂) (hreg : H.IsRegular)
    (hpot : IsFlowPotentialPair H f f') (x : moduliSpace H D D' a c) {A : ℝ → Form M}
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M)
    (hone : IsIndexOneSolution H (D.rep a) (gaugeTransform e' g₀ (D'.rep c)) A)
    (hxA : pathForm x.1 = A) :
    ∃ (G : ℝ → moduliSpace H D D' a c) (v : ℝ → PairPath M) (k : PairPath M)
      (b : ℝ → ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])) (bk : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])) (δ K : ℝ),
      0 < δ ∧ 0 ≤ K ∧ ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      k ∈ sections e ∧ k ≠ 0 ∧ H.linearizedOperator A k = 0 ∧
      (∀ t y i, bk (t, y) i = (k t).2 i y) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, v r ∈ sections e ∧ (∀ t y i, b r (t, y) i = (v r t).2 i y) ∧
        (∃ U : ℝ → M → ℍ[ℝ], IsSmoothFamily U ∧ (∀ t, U t ∈ gaugeGroup M) ∧
          (∀ t y, HasDerivAt (fun s => U s y) (-(v r t).1 y * U t y) t) ∧
          (∀ y, Tendsto (fun t => U t y) atBot (𝓝 1)) ∧
          ∀ t y i, (G r).1 (t, y) i = gaugeTransform (H.frame t) (U t) (A t + (v r t).2) i y) ∧
        (∀ t y, ‖(v r t).1 y‖ ≤ K * |r| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v r t).1 y‖ ≤ K * |r| * Real.exp (-δ * |t|)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t y,
          ‖(v s t).1 y - (v r t).1 y‖ ≤ K * |s - r| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v s t).1 y - e.deriv i (v r t).1 y‖ ≤
              K * |s - r| * Real.exp (-δ * |t|) ∧
            ‖(v s t).2 i y - (v r t).2 i y‖ ≤ K * |s - r|) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ L, HasDerivAt b L r ∧ ‖L - bk‖ ≤ K * |r| := by
  have hflow := hone.1
  have hα := isConnection_rep D a
  have hβc := isConnection_gaugeTransform e' hg₀ (isConnection_rep D' c)
  -- the field maps and the piece
  obtain ⟨Φ, Λ, hdata⟩ := exists_homotopyFieldData H
  obtain ⟨hΦ3, -, -, hΛ3, -, -, -, hΦd, hfc, hlip, -, -, hlin, -⟩ := hdata 3 (by norm_num)
  obtain ⟨p, hp⟩ := exists_pieceFields H hflow hα hβc 3
  obtain ⟨B, hB⟩ := exists_homotopyPieceTerm H hflow hα hβc (by norm_num) hlin hp
  obtain ⟨honto, kp, u₀, hu₀, hu₀0, hu₀k, hkp, hkw, hkline⟩ := exists_indexOnePiece H hM
    ⟨rep_mem_criticalSet D a, isIrreducible_rep D a⟩
    ⟨gaugeTransform_mem_criticalSet P' π' hg₀ (rep_mem_criticalSet D' c),
      isIrreducible_gaugeTransform (isIrreducible_rep D' c) hg₀⟩ hδ₁ hδ₂ hreg hflow hone hlin hp hB
  -- the reading
  obtain ⟨t₀, h₀, hh₀, horth, hpos⟩ := exists_readingForm hflow hα hβc (isIrreducible_rep D a)
    hu₀ hu₀k fun h => hu₀0 (Subtype.ext h)
  obtain ⟨Q₀, hQ₀⟩ := exists_readingFunctional H (n := 3) t₀ hh₀
  have hQk : Q₀ kp = l2Inner e ((u₀ : PairPath M) t₀).2 h₀ := by
    simpa using hQ₀ u₀ kp 1 (by rw [one_smul, hkp])
  have hQloc : ∀ w w' : ℝ →ᵇ Completion (PairFields e), w t₀ = w' t₀ → Q₀ w = Q₀ w' := by
    intro w w' h
    have h' := hQ₀ 0 (w - w') 1 (by simp [h, movingField])
    simpa [l2Inner, sub_eq_zero] using h'
  -- the weight and the bordered equation
  obtain ⟨ε, hε, hweight⟩ := exists_weightedBordered
    (continuous_movingOrderHessian e H.frame H.smooth_frame 3) honto hkw hkline Q₀ (hQk ▸ hpos)
  obtain ⟨φ, d, δ, hδ, hφ, hd, hdε, hφ0, hφδ⟩ := exists_endWeight hε
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  obtain ⟨Bw, R, cR, hcR, hBw, hR, hR01⟩ :=
    hweight φ d t₀ hφ (hd 0).continuous hdε hφ0 hQloc
  -- the corrections
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Completion (PairFields e), ∀ t,
      g t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
        (formPart (frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t)))) -
          frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t)))) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨hwp, hSol0⟩ := isWeightedCorrection_zero H (φ := φ) (Λ := Λ)
    (fun k hk => (hdata k hk).2.2.1) le_rfl hflow.1 hg hp hflow
  obtain ⟨v, Cv, ρ₀, Ha, hCv, hρ₀, hHa, hv, hvd⟩ := exists_correctionLines H
    (fun k hk => (hdata k hk).1) (fun k hk => (hdata k hk).2.1) (fun k hk => (hdata k hk).2.2.1)
    (fun k hk => (hdata k hk).2.2.2.2.2.1) (fun k hk => (hdata k hk).2.2.2.1)
    (fun k hk => (hdata k hk).2.2.2.2.1) (fun k hk => (hdata k hk).2.2.2.2.2.2.1) le_rfl hφ hd hδ
    hφδ hflow.1 hg hp hg₀ (hpot.isIndexOneSolution_rep_iff D D' a c) hone
  let Sol : (ℝ →ᵇ Completion (PairFields e)) → Prop := fun w =>
    IsWeightedCorrection toCompletion (movingOrderHessian e H.frame 3) (fun t y => -Φ 3 (t, y))
      (fun t => -Λ 3 t (p t)) g p φ w
  obtain ⟨Θ, hΘu, hΘc, hΘ0, hΘr⟩ := exists_correctionPoints H hg₀ hone x hxA (Sol := Sol) hSol0
    (fun w => (v w : PairPath M)) hCv hδ hρ₀ hHa
    (fun w hw => ⟨(hv w hw).1, (hv w hw).2.2.1, (hv w hw).2.2.2.1, (hv w hw).2.2.2.2⟩) hvd
  obtain ⟨W, CW, hCW, hW, hWb⟩ := exists_formGraph H (n := 3) le_rfl hδ.le hφδ
  -- the curve of corrections
  obtain ⟨K, hK, hKlip⟩ := hlip (‖p‖ + 1)
  obtain ⟨w, σ, C, hσ, hC, hw0, hw, hwd⟩ := exists_correctionCurve (Φ := Φ 3)
    (E := fun t => Λ 3 t (p t)) hΦ3.continuous hΦd hfc
    ((hΛ3 0).continuous.clm_apply p.continuous) hφ hφ0 (hd 0).continuous hwp hK
    (fun t y z hy hz => (hKlip t y z hy hz).2.1) hB hBw (Real.exp (-φ t₀) • Q₀) hR hρ₀
  -- the curve of points
  obtain ⟨σ₁, hσ₁, hσ₁σ, hGc, hGi, hmem⟩ := exists_scaledCurve Θ
    (fun y => l2Inner e (pathForm y.1 t₀) h₀) (Real.exp (-φ t₀) • Q₀) hσ hC hw0 hΘc hw
    fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hΘr t₀ h₀ hh₀ horth η hη
      refine ⟨ρ, hρ, fun z z' hz hz' hs hs' => le_of_eq_of_le ?_ (h z z' hz hz' hs hs')⟩
      rw [smul_apply, smul_eq_mul, hQ₀ (v z - v z') (z - z') (Real.exp (-φ t₀)) (by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, smul_sub, ← (hv z hs).2.1,
          ← (hv z' hs').2.1]
        simp [movingField, map_sub])]
      rfl
  choose b hb using fun r : ℝ => show ∃ b : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]), r ∈ Icc (-1 : ℝ) 1 →
      (w (σ₁ * r), b) ∈ W ∧ ∀ t y i, b (t, y) i = ((v (w (σ₁ * r)) : PairPath M) t).2 i y from by
    by_cases hr : r ∈ Icc (-1 : ℝ) 1
    · obtain ⟨b, hb⟩ := hWb _ _ (hv _ (hmem r hr).2.1).2.1
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hr⟩
  let k : smoothPaths M := (σ₁ * cR) • u₀
  obtain ⟨bk, hbk, hbkv⟩ := hWb k (σ₁ • R (0, 1)) fun t => by
    rw [BoundedContinuousFunction.coe_smul, smul_comm, hR01, hkp, smul_smul]
    simp [k, movingField, map_smul]
  have hderiv : ∀ r, ∃ L : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]), r ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt b L r ∧ ‖L - bk‖ ≤ CW * (2 * C * σ₁ * σ₁ * |r|) := fun r => by
    by_cases hr : r ∈ Ioo (-1 : ℝ) 1
    swap
    · exact ⟨0, fun h => absurd h hr⟩
    obtain ⟨L₁, hwd', hnear⟩ := hwd (σ₁ * r) (by
      rw [abs_mul, abs_of_pos hσ₁]
      nlinarith [abs_lt.2 hr, hσ.le, abs_nonneg r])
    obtain ⟨L, hL, hLb⟩ := exists_hasDerivAt_of_bounded_graph hW (b := b)
      (w := fun s => w (σ₁ * s)) (L := σ₁ • L₁)
      (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs => (hb s (Ioo_subset_Icc_self hs)).1)
      (hwd'.scomp r (by simpa using (hasDerivAt_id r).const_mul σ₁))
    refine ⟨L, fun _ => ⟨hL, (hLb _ hbk).trans (mul_le_mul_of_nonneg_left ?_ hCW)⟩⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hσ₁.le]
    refine (mul_le_mul_of_nonneg_left hnear hσ₁.le).trans_eq ?_
    rw [abs_mul, abs_of_pos hσ₁]
    ring
  choose L hL using hderiv
  refine ⟨fun r => Θ (w (σ₁ * r)), fun r => (v (w (σ₁ * r)) : PairPath M), k, b, bk, δ,
    max (Cv * (C * σ₁)) (CW * (2 * C * σ₁ * σ₁)), hδ, le_max_of_le_left (by positivity), hGc, hGi,
    by simp [hw0, hΘ0], ?_, ?_, ?_, hbkv, fun r hr => ⟨(hv _ (hmem r hr).2.1).1, (hb r hr).2,
      hΘu _ (hmem r hr).1 (hmem r hr).2.1, fun t y => ?_, fun s hs t y => ?_⟩,
    fun r hr => ⟨L r, (hL r hr).1, (hL r hr).2.trans ?_⟩⟩
  · rw [Submodule.coe_smul, ← coe_sectionsSubmodule]
    exact Submodule.smul_mem _ _ (show (u₀ : PairPath M) ∈ sectionsSubmodule e by
      rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  · exact fun h => hu₀0 (smul_eq_zero.1 (Subtype.ext h : k = 0) |>.resolve_left (by positivity))
  · exact ((isLinearMap_homotopyOperator H hflow.1 le_rfl).map_smul (σ₁ * cR) u₀).trans
      ((congrArg _ hu₀k).trans (smul_zero _))
  · have hle : Cv * ‖w (σ₁ * r)‖ ≤ max (Cv * (C * σ₁)) (CW * (2 * C * σ₁ * σ₁)) * |r| :=
      (mul_le_mul_of_nonneg_left (hmem r hr).2.2.1 hCv).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (abs_nonneg r)))
    have hE := (Real.exp_pos (-δ * |t|)).le
    exact ⟨((hv _ (hmem r hr).2.1).2.2.2.1 t y).1.trans (mul_le_mul_of_nonneg_right hle hE),
      fun i => (((hv _ (hmem r hr).2.1).2.2.2.1 t y).2 i).1.trans
        (mul_le_mul_of_nonneg_right hle hE)⟩
  · have hle : Cv * ‖w (σ₁ * s) - w (σ₁ * r)‖ ≤
        max (Cv * (C * σ₁)) (CW * (2 * C * σ₁ * σ₁)) * |s - r| :=
      (mul_le_mul_of_nonneg_left ((hmem r hr).2.2.2 s hs) hCv).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (abs_nonneg _)))
    have hE := (Real.exp_pos (-δ * |t|)).le
    obtain ⟨h1, h2⟩ := hvd _ _ (hmem s hs).2.1 (hmem r hr).2.1 t y
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hE), fun i =>
      ⟨(h2 i).1.trans (mul_le_mul_of_nonneg_right hle hE), (h2 i).2.trans hle⟩⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg r)

/-- **The curve through a point of a moduli space of index one**: a continuous injective curve
which starts at the point, with a kernel vector there and forms near that of the vector with
which the readings and the phases along the curve have their derivatives. -/
theorem exists_indexOneCurve (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ₁ δ₂ : ℝ}
    (hδ₁ : IsShift P π δ₁) (hδ₂ : IsShift P' π' δ₂) (hreg : H.IsRegular)
    (hpot : IsFlowPotentialPair H f f') (x : moduliSpace H D D' a c) :
    ∃ (G : ℝ → moduliSpace H D D' a c) (k : PairPath M) (β : ℝ → ℝ → Form M),
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      k ∈ sections e ∧ k ≠ 0 ∧ H.linearizedOperator (pathForm x.1) k = 0 ∧
      (β 0 = fun t => (k t).2) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i y, ‖β r t i y - (k t).2 i y‖ ≤ ε) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1,
        (∀ i, Continuous fun q : ℝ × M => β r q.1 i q.2) ∧
        (∀ (g : OrientedFrame o) t (h : Form M), IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner g (fun i y => covDeriv (H.frame t) (pathForm (G r).1 t) ψ i y) h = 0) →
          HasDerivAt (fun s => l2Inner g (pathForm (G s).1 t) h) (l2Inner g (β r t) h) r) ∧
        ∀ (g : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ),
          Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
          (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
          (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
              covDeriv (H.frame (κ * T + s)) (pathForm (G r).1 (κ * T + s)) ψ i y)
                (V T (κ * T + s)) = 0) →
          HasDerivAt (fun s => neckPhase g ρ κ V T (G s).1)
            (-κ * ∫ s, ρ s * l2Inner g (β r (κ * T + s)) (V T (κ * T + s))) r := by
  obtain ⟨A, g₀, hg₀, hone, hxF⟩ := x.2
  have hxA : pathForm x.1 = A := funext fun t => funext fun i => funext fun y => hxF t y i
  rw [hxA]
  obtain ⟨G, v, k, b, bk, δ, K, hδ, hK, hGc, hGi, hG0, hks, hk0, hkk, hbk, hv, hL⟩ :=
    exists_curveSections H hM hδ₁ hδ₂ hreg hpot x hg₀ hone hxA
  have hflow := hone.1
  choose U hU using fun r : ℝ => show ∃ U : ℝ → M → ℍ[ℝ], r ∈ Icc (-1 : ℝ) 1 →
      IsSmoothFamily U ∧ (∀ t, U t ∈ gaugeGroup M) ∧
      (∀ t y, HasDerivAt (fun s => U s y) (-(v r t).1 y * U t y) t) ∧
      (∀ y, Tendsto (fun t => U t y) atBot (𝓝 1)) ∧
      ∀ t y i, (G r).1 (t, y) i = gaugeTransform (H.frame t) (U t) (A t + (v r t).2) i y from by
    by_cases hr : r ∈ Icc (-1 : ℝ) 1
    · obtain ⟨U, hU⟩ := (hv r hr).2.2.1
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hr⟩
  choose L hL using fun r : ℝ => show ∃ L, r ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt b L r ∧ ‖L - bk‖ ≤ K * |r| from by
    by_cases hr : r ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨L, hL⟩ := hL r hr
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hr⟩
  have hbound : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t i y,
      ‖star (U r t y) * L r (t, y) i * U r t y - (k t).2 i y‖ ≤
        (K + 2 * (4 * (K / δ)) * ‖bk‖) * |r| := fun r hr t i y => by
    have hr' := Ioo_subset_Icc_self hr
    obtain ⟨hus, hug, hud, hlim, -⟩ := hU r hr'
    have h1 := norm_temporal_sub_one_le (hv r hr').1 hδ (hv r hr').2.2.2.1 hus hug hud hlim t y
    refine (norm_star_mul_mul_sub_le ((hug t).2 y)).trans ?_
    rw [← hbk t y i]
    refine (add_le_add (((norm_le_pi_norm (L r (t, y) - bk (t, y)) i).trans
      ((L r - bk).norm_coe_le_norm (t, y))).trans (hL r hr).2)
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two)
        ((norm_le_pi_norm (bk (t, y)) i).trans (bk.norm_coe_le_norm (t, y))) (norm_nonneg _)
        (by positivity))).trans_eq ?_
    ring
  refine ⟨G, k, fun r t i y => star (U r t y) * L r (t, y) i * U r t y, hGc, hGi, hG0, hks, hk0,
    hkk, ?_, fun ε' hε' => ?_, fun r hr => ⟨fun i => ?_, ?_⟩⟩
  · funext t i y
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hbound 0 (by norm_num) t i y))
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num),
      (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).const_mul
        (K + 2 * (4 * (K / δ)) * ‖bk‖)).eventually
          (eventually_le_nhds (by simpa using hε')))] with r hr hsmall t i y
    exact (hbound r hr t i y).trans hsmall
  · have hUc : Continuous fun q : ℝ × M => U r q.1 q.2 :=
      (hU r (Ioo_subset_Icc_self hr)).1.continuous
    exact ((continuous_star.comp hUc).mul ((continuous_apply i).comp (L r).continuous)).mul hUc
  · have hr' := Ioo_subset_Icc_self hr
    exact hasDerivAt_readings_of_sections H hflow.1 (G := fun s => (G s).1) (v := v) (u := U)
      (b := b) (L' := L r) (r := r) (K := K) hδ hK
      (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs => by
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨h1, h2, h3, h4, h5⟩ := hU s hs'
        exact ⟨(hv s hs').1, h1, h2, h3, h4, h5, (hv s hs').2.1⟩)
      (fun t y => ⟨((hv r hr').2.2.2.1 t y).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hK (abs_le.2 hr')) (Real.exp_pos _).le),
        fun i => (((hv r hr').2.2.2.1 t y).2 i).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hK (abs_le.2 hr')) (Real.exp_pos _).le)⟩)
      (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs =>
        (hv r hr').2.2.2.2 s (Ioo_subset_Icc_self hs))
      (hL r hr).1

end FarTopology.InstantonClosed

end
