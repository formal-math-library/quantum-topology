import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

/-- `p_{{0,2}}` of `(10, 20, 30)` begins with `p_0 = 10`. -/
theorem subtuple_zero_two : Finset.subtuple ({0, 2} : Finset (Fin 3)) ![(10 : ℕ), 20, 30]
    ⟨0, by decide⟩ = 10 := by
  rw [Finset.subtuple, Function.comp_apply, Finset.orderEmbOfFin_zero]
  decide

/-- `p_{{1,2}}` of `(10, 20, 30)` begins with `p_1 = 20`, the smallest index of `K`. -/
theorem subtuple_one_two : Finset.subtuple ({1, 2} : Finset (Fin 3)) ![(10 : ℕ), 20, 30]
    ⟨0, by decide⟩ = 20 := by
  rw [Finset.subtuple, Function.comp_apply, Finset.orderEmbOfFin_zero]
  decide

/-- `p_{{a}} = (p_a)`. -/
theorem subtuple_singleton {α : Type*} {n : ℕ} (a : Fin n) (p : Fin n → α)
    (h : 0 < ({a} : Finset (Fin n)).card) :
    Finset.subtuple {a} p ⟨0, h⟩ = p a := by
  rw [Finset.subtuple, Function.comp_apply, Finset.orderEmbOfFin_zero _ (by simp),
    Finset.min'_singleton]

section Conj

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℂ} {b : X}
  (C : SimpleBranchChart f b)

/-- The conjugate point has the same value of `f`: `y(q̃) = y(q)`. -/
theorem SimpleBranchChart.apply_conj {q : X} (hq : q ∈ C.chart.source) : f (C.conj q) = f q := by
  have h2 := C.neg_mem_target _ (C.chart.map_source hq)
  rw [SimpleBranchChart.conj, C.eq_sq _ (C.chart.map_target h2), C.chart.right_inv h2,
    C.eq_sq q hq, neg_sq]

/-- Away from the branch point the conjugate point is a different point: `q̃ ≠ q`. -/
theorem SimpleBranchChart.conj_ne {q : X} (hq : q ∈ C.chart.source) (hqb : q ≠ b) :
    C.conj q ≠ q := by
  intro h
  have h2 := C.neg_mem_target _ (C.chart.map_source hq)
  have h3 : -C.chart q = C.chart q := by
    have := congrArg C.chart h
    rwa [SimpleBranchChart.conj, C.chart.right_inv h2] at this
  have h4 : C.chart q = 0 := by linear_combination (-1 / 2 : ℂ) * h3
  exact hqb (C.chart.injOn hq C.mem_source (by rw [h4, C.map_base]))

/-- The branch point is its own conjugate: `q̃ → b` as `q → b`. -/
theorem SimpleBranchChart.conj_base : C.conj b = b := by
  rw [SimpleBranchChart.conj, C.map_base, neg_zero, ← C.map_base, C.chart.left_inv C.mem_source]

end Conj

/-- The identity chart of `ℂ` is a square-root chart of `z ↦ z²` at `0`. -/
def sqChart : SimpleBranchChart (X := ℂ) (fun z : ℂ => z ^ 2) 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
    rwa [chartAt_self_eq] at this
  mem_source := by simp
  map_base := by simp
  neg_mem_target := by simp
  eq_sq := by simp

theorem extChart_comp (f : ℂ → ℂ) (p : ℂ) : f ∘ (extChartAt 𝓘(ℂ) p).symm = f := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_self (p : ℂ) : extChartAt 𝓘(ℂ) p p = p := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_symm_apply (p z : ℂ) : (extChartAt 𝓘(ℂ) p).symm z = z := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem deriv_sq_plane (z : ℂ) : deriv (fun z : ℂ => z ^ 2) z = 2 * z := by simp

/-- `1/(z - w)²` is analytic in `(z, w)` off the diagonal. -/
theorem analyticAt_inv_sq_sub {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => ((u.1 - u.2) ^ 2)⁻¹) (p, q) :=
  ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))

/-- On `ℂ`, a kernel `b` against `dx ⊗ dx` that is `dz dw/(z - w)²` wherever `dx ≠ 0` has the
double pole of `SpectralCurve.bergman_diag`, with finite part `h = 0`. -/
theorem plane_bergman_diag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (q : ℂ) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun u hne h1 h2 => ?_⟩
  rw [extChart_comp] at h1 h2 ⊢
  rw [extChart_symm_apply, extChart_symm_apply, add_zero]
  exact hb _ _ hne h1 h2

/-- On `ℂ`, the same kernel has no pole off the diagonal (`SpectralCurve.bergman_offDiag`): there
it is `h = 1/(z - w)²` itself. -/
theorem plane_bergman_offDiag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (p q : ℂ) (hpq : p ≠ q) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u := by
  refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, ?_, ?_⟩
  · rw [extChart_self, extChart_self]
    exact analyticAt_inv_sq_sub hpq
  · rw [extChart_self, extChart_self]
    have hne : ∀ᶠ u : ℂ × ℂ in 𝓝 (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    filter_upwards [hne] with u hu h1 h2
    rw [extChart_comp] at h1 ⊢
    rw [extChart_comp] at h2 ⊢
    rw [extChart_symm_apply, extChart_symm_apply]
    exact hb _ _ (sub_ne_zero.1 hu) h1 h2

/-- No function continuous at `(c, c)` is `1/(z - w)² + h`, `h` continuous at `(c, c)`, on a set
`G` that holds along `(c + t, c)`, `t → 0⁺`: the double pole is not a bounded function. -/
theorem not_eventually_eq_inv_sq_add {f h : ℂ × ℂ → ℂ} {c : ℂ}
    (hf : ContinuousAt f (c, c)) (hh : ContinuousAt h (c, c)) {G : ℂ × ℂ → Prop}
    (hG : ∀ᶠ t : ℝ in 𝓝[>] 0, G (c + (t : ℂ), c))
    (H : ∀ᶠ u in 𝓝 (c, c), u.1 ≠ u.2 → G u → f u = ((u.1 - u.2) ^ 2)⁻¹ + h u) : False := by
  have hγ : Tendsto (fun t : ℝ => ((c + (t : ℂ), c) : ℂ × ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (c, c)) := by
    have hc : Continuous fun t : ℝ => ((c + (t : ℂ), c) : ℂ × ℂ) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [ofReal_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => f (c + (t : ℂ), c) - h (c + (t : ℂ), c)) (𝓝[>] (0 : ℝ))
      (𝓝 (f (c, c) - h (c, c))) :=
    (hf.tendsto.comp hγ).sub (hh.tendsto.comp hγ)
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (c + (t : ℂ), c) - h (c + (t : ℂ), c) = (((t : ℂ)) ^ 2)⁻¹ := by
    filter_upwards [hγ.eventually H, hG, self_mem_nhdsWithin] with t ht hg hpos
    have hpos' : (0 : ℝ) < t := hpos
    have hne : c + (t : ℂ) ≠ c := by
      intro e
      have h0 : (t : ℂ) = 0 := by linear_combination e
      exact hpos'.ne' (by exact_mod_cast h0)
    rw [ht hne hg]
    simp
  have hnorm : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 ‖f (c, c) - h (c, c)‖) := by
    refine ((hlim.congr' heq).norm).congr fun t => ?_
    simp
  have htop : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
    have h2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := (continuous_pow 2 (M := ℝ)).tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : (0 : ℝ) < t := ht
        exact pow_pos ht' 2
    exact tendsto_inv_nhdsGT_zero.comp h2
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hnorm

/-- Failing case: `y = z⁷` in a square-root coordinate `z` has `y'(a) = 0`; no spectral curve
on `ℂ` whose square-root chart is the identity has it. -/
theorem toy_y_not_spectralCurve {ι : Type*} (S : SpectralCurve ℂ ι) (i : ι)
    (hc : (S.branchChart i).chart = OpenPartialHomeomorph.refl ℂ) : S.y ≠ fun z => z ^ 7 := by
  intro hy
  apply S.deriv_y_branchPoint_ne_zero i
  rw [hy, hc]
  show deriv (fun z : ℂ => z ^ 7) 0 = 0
  rw [(hasDerivAt_pow 7 (0 : ℂ)).deriv]; simp

/-- Failing case: `B(p, q) = p q` against `dx ⊗ dx` on `x = z²` has no pole on the diagonal; no
spectral curve has it. An analytic function is not `1/(z - w)² + h` near `(1, 1)`. -/
theorem toy_kernel_not_spectralCurve {ι : Type*} (S : SpectralCurve ℂ ι)
    (hx : S.x = fun z => z ^ 2) : S.bergman ≠ fun p q => p * q := by
  intro hB
  obtain ⟨h, hh, H⟩ := S.bergman_diag 1
  rw [hx, hB] at H
  simp only [extChart_comp, extChart_self, extChart_symm_apply, deriv_sq_plane] at H hh
  refine not_eventually_eq_inv_sq_add (f := fun u : ℂ × ℂ => u.1 * u.2 * (2 * u.1) * (2 * u.2))
    (h := h) (c := 1) (G := fun u => 2 * u.1 ≠ 0 ∧ 2 * u.2 ≠ 0) (by fun_prop) hh.continuousAt
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    refine ⟨mul_ne_zero two_ne_zero ?_, by norm_num⟩
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + t).ne'
  · filter_upwards [H] with u hu hne hG using hu hne hG.1 hG.2

/-- The clause `bergman_diag` has teeth where its guard fails. At the branch point `0` of
`x = z²` the coefficient `B/(dx dx)` has no value, and on the lines `z = 0`, `w = 0` nothing is
asked; still, for every spectral curve on `ℂ` with `x = z²`, off those lines and off the
diagonal `4 z w · bergman(z, w)` is `1/(z - w)² + h(z, w)` near `(0, 0)` with `h` analytic at
`(0, 0)`. -/
theorem bergman_diag_branchPoint {ι : Type*} (S : SpectralCurve ℂ ι)
    (hx : S.x = fun z => z ^ 2) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h ((0 : ℂ), (0 : ℂ)) ∧
      ∀ᶠ u : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), u.1 ≠ u.2 → u.1 ≠ 0 → u.2 ≠ 0 →
        S.bergman u.1 u.2 * (2 * u.1) * (2 * u.2) = ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  obtain ⟨h, hh, H⟩ := S.bergman_diag 0
  rw [hx] at H
  simp only [extChart_comp, extChart_self, extChart_symm_apply, deriv_sq_plane] at H hh
  exact ⟨h, hh, H.mono fun u hu hne h1 h2 =>
    hu hne (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h2)⟩

theorem residue_eq_of_eq_div {f : ℂ → ℂ} {c : ℂ} (h : ∀ z, z ≠ 0 → f z = c / z) :
    residue f 0 = c := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [circleIntegral.integral_congr hr.le (g := fun z => c * (z - 0)⁻¹) fun z hz => by
      show f z = c * (z - 0)⁻¹
      rw [h z (Metric.ne_of_mem_sphere hz hr.ne'), sub_zero, div_eq_mul_inv]]
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- `Res_{z→0} h(z)/z = h(0)` for `h` holomorphic near `0` (Cauchy's formula). -/
theorem residue_eq_of_differentiableOn {f h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hf : ∀ z, z ≠ 0 → ‖z‖ < R → f z = h z / z) : residue f 0 = h 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [circleIntegral.integral_congr hr.1.le (g := fun z => (z - 0)⁻¹ • h z) fun z hz => by
      have hz' : ‖z‖ = r := by simpa using hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz'; linarith [hr.1]
      show f z = (z - 0)⁻¹ • h z
      rw [hf z hz0 (hz' ▸ hr.2), sub_zero, smul_eq_mul, div_eq_inv_mul]]
  rw [(hh.mono (Metric.closedBall_subset_ball hr.2)).circleIntegral_sub_inv_smul
    (Metric.mem_ball_self hr.1), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- `Res_{z→0} (a/z³ + h(z)/z) = h(0)` for `h` holomorphic near `0`: a pole of order three
whose `z⁻²` term vanishes. -/
theorem residue_eq_of_cube {f h : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hf : ∀ z, z ≠ 0 → ‖z‖ < R → f z = a / z ^ 3 + h z / z) : residue f 0 = h 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 ∧ ‖z‖ < R := fun z hz => by
    have hz' : ‖z‖ = r := by simpa using hz
    refine ⟨fun h0 => ?_, hz' ▸ hr.2⟩
    rw [h0, norm_zero] at hz'
    exact hr.1.ne hz'
  have hc1 : ContinuousOn (fun z : ℂ => a * (z - 0) ^ (-3 : ℤ)) (Metric.sphere 0 r) := by
    refine continuousOn_const.mul (ContinuousOn.zpow₀ (by fun_prop) _ fun z hz => ?_)
    exact Or.inl (by simpa using (hsph z hz).1)
  have hc2 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹ • h z) (Metric.sphere 0 r) := by
    have hi : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (Metric.sphere 0 r) :=
      ContinuousOn.inv₀ (f := fun z : ℂ => z - 0) (by fun_prop) fun z hz => by
        simpa using (hsph z hz).1
    exact hi.smul (hh.continuousOn.mono fun z hz => by simpa using (hsph z hz).2)
  rw [circleIntegral.integral_congr hr.1.le
      (g := fun z => a * (z - 0) ^ (-3 : ℤ) + (z - 0)⁻¹ • h z) fun z hz => by
      show f z = a * (z - 0) ^ (-3 : ℤ) + (z - 0)⁻¹ • h z
      rw [hf z (hsph z hz).1 (hsph z hz).2, sub_zero, smul_eq_mul,
        (by norm_num : (-3 : ℤ) = -((3 : ℕ) : ℤ)), zpow_neg, zpow_natCast]
      ring]
  rw [circleIntegral.integral_add (hc1.circleIntegrable hr.1.le) (hc2.circleIntegrable hr.1.le),
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-3 : ℤ) ≠ -1),
    (hh.mono (Metric.closedBall_subset_ball hr.2)).circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hr.1), mul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hπ, one_mul]

section Generic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] (S : SpectralCurve X ι) (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ)

/-- `W_2^{(0)}(p₁, p₂) = B_κ(p₁, p₂)`. -/
theorem correlator_zero_one (p : Fin 2 → X) :
    S.correlator κ 0 1 p = S.modifiedBergman κ (p 0) (p 1) := by
  simp only [SpectralCurve.correlator]

/-- `W_1^{(0)} = 0`. -/
theorem correlator_zero_zero (p : Fin 1 → X) : S.correlator κ 0 0 p = 0 := by
  simp only [SpectralCurve.correlator]

/-- `W_2^{(0)} = B_κ`, for an index `n` that is `1` only propositionally. -/
theorem correlator_zero_of_eq_one (n : ℕ) (hn : n = 1) (w : Fin (n + 1) → X) :
    S.correlator κ 0 n w = S.modifiedBergman κ (w 0) (w (Fin.succ ⟨0, by omega⟩)) := by
  subst hn; rw [SpectralCurve.correlator]; rfl

/-- `W_3^{(0)}(p₀, p₁, p₂) = Σ_i Res_{q→a_i} dE_{i,q}(p₀)/ω_i(q) [B_κ(q, p₁) B_κ(q̄, p₂) +
B_κ(q, p₂) B_κ(q̄, p₁)]`: the two terms `J = {1}`, `J = {2}` of Definition 4.2. -/
theorem correlator_zero_two (v : Fin 3 → X) :
    S.correlator κ 0 2 v = ∑ i, residue (fun z =>
      S.arrowPropagator κ i z (v 0) * (2 * z) ^ 2 / S.vertex i z *
        (S.modifiedBergman κ ((S.branchChart i).chart.symm z) (v 1) *
            S.modifiedBergman κ ((S.branchChart i).chart.symm (-z)) (v 2) +
          S.modifiedBergman κ ((S.branchChart i).chart.symm z) (v 2) *
            S.modifiedBergman κ ((S.branchChart i).chart.symm (-z)) (v 1))) 0 := by
  rw [SpectralCurve.correlator]
  rotate_left
  · intro _ _ h; omega
  · intro _ _ h; omega
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; funext z
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [dite_true, add_zero, Fin.val_zero, Nat.sub_zero]
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, show ({1} : Finset (Fin 2))ᶜ = {0} by decide]
  simp only [Finset.card_empty, Finset.card_singleton, true_and, and_true, or_true, dite_true,
    OfNat.ofNat_ne_zero, one_ne_zero, false_or, add_zero,
    show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
  rw [correlator_zero_of_eq_one S κ _ (Finset.card_singleton _),
    correlator_zero_of_eq_one S κ _ (Finset.card_singleton _),
    correlator_zero_of_eq_one S κ _ (Finset.card_singleton _),
    correlator_zero_of_eq_one S κ _ (Finset.card_singleton _)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [dif_neg (show ¬(1 : ℕ) = 2 by decide), dif_neg (show ¬(1 : ℕ) = 2 by decide),
    subtuple_singleton, subtuple_singleton]
  simp
  rfl

/-- `W_1^{(1)}(p) = Σ_i Res_{q→a_i} dE_{i,q}(p)/ω_i(q) · B_κ(q, q̄)`: for `g = 1`, `k = 0` only the
term `W_2^{(0)}(q, q̄)` of Definition 4.2 is left, at the conjugate pair `q`, `q̄`. -/
theorem correlator_one_zero (p : Fin 1 → X) :
    S.correlator κ 1 0 p = ∑ i, residue (fun z =>
      S.arrowPropagator κ i z (p 0) * (2 * z) ^ 2 / S.vertex i z *
        S.modifiedBergman κ ((S.branchChart i).chart.symm z)
          ((S.branchChart i).chart.symm (-z))) 0 := by
  have hB : ∀ v : Fin (0 + 1 + 1) → X,
      S.correlator κ 0 (0 + 1) v = S.modifiedBergman κ (v 0) (v 1) :=
    fun v => correlator_zero_one S κ v
  have hJ : ∀ (m : Fin (1 + 1)) (J : Finset (Fin 0)),
      (m.1 = 0 ∧ J.card = 0) ∨ (m.1 = 1 ∧ J.card = 0) := by
    intro m J; have := m.isLt; have := J.card_le_univ; simp only [Fintype.card_fin] at *; omega
  simp only [SpectralCurve.correlator, hJ, dite_true, Finset.sum_const_zero, zero_add,
    one_ne_zero, dite_false, Nat.sub_self, hB, Fin.cons_zero, Fin.cons_one]

/-- With no branch points (`x` unramified) `W_1^{(1)} = 0` and `W_3^{(0)} = 0`. -/
theorem correlator_eq_zero_of_isEmpty [IsEmpty ι] (p : Fin 1 → X) (p' : Fin 3 → X) :
    S.correlator κ 1 0 p = 0 ∧ S.correlator κ 0 2 p' = 0 := by
  constructor <;>
    (unfold SpectralCurve.correlator; simp only [Finset.univ_eq_empty, Finset.sum_empty])

/-- On the unmodified kernel: `W̄_2^{(0)} = B`. -/
theorem unmodifiedCorrelator_zero_one (p : Fin 2 → X) :
    S.unmodifiedCorrelator 0 1 p = S.bergman (p 0) (p 1) := by
  simp [SpectralCurve.unmodifiedCorrelator, correlator_zero_one, SpectralCurve.modifiedBergman]

/-- `W_2^{(0)} - W̄_2^{(0)} = 2πi Σ du_i κ_ij du_j`. -/
theorem correlator_sub_unmodified (p : Fin 2 → X) :
    S.correlator κ 0 1 p - S.unmodifiedCorrelator 0 1 p = 2 * π * I *
      ∑ i, ∑ j, S.holomorphicForm i (p 0) * κ i j * S.holomorphicForm j (p 1) := by
  rw [unmodifiedCorrelator_zero_one, correlator_zero_one, SpectralCurve.modifiedBergman]
  ring

variable (τB F₀ : ℂ)

/-- `(2 - 2g) F^{(g)} = Σ_i Res_{q→a_i} Φ(q) W_1^{(g)}(q)` for `g ≥ 2`. -/
theorem freeEnergy_mul (g : ℕ) :
    (2 - 2 * ((g + 2 : ℕ) : ℂ)) * S.freeEnergy κ τB F₀ (g + 2) =
      ∑ i, residue (fun z => S.primitive ((S.branchChart i).chart.symm z) *
        S.correlator κ (g + 2) 0 (fun _ => (S.branchChart i).chart.symm z) * (2 * z)) 0 := by
  have hne : (2 - 2 * ((g + 2 : ℕ) : ℂ)) ≠ 0 := by
    intro h0
    apply Nat.cast_add_one_ne_zero (R := ℂ) g
    push_cast at h0
    linear_combination (-1 / 2 : ℂ) * h0
  simp only [SpectralCurve.freeEnergy, SpectralCurve.freeEnergyResidue]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- `W_0^{(g)} = -F^{(g)}` for `g ≥ 2`. -/
theorem zeroPointCorrelator_eq (g : ℕ) (hg : 2 ≤ g) :
    S.zeroPointCorrelator κ g hg = -S.freeEnergy κ τB F₀ g := by
  rcases g with _ | _ | n
  · exact absurd hg (by norm_num)
  · exact absurd hg (by norm_num)
  · rfl

/-- With no branch points, `W_0^{(g)} = 0`. -/
theorem zeroPointCorrelator_of_isEmpty [IsEmpty ι] (g : ℕ) (hg : 2 ≤ g) :
    S.zeroPointCorrelator κ g hg = 0 := by
  simp [SpectralCurve.zeroPointCorrelator, SpectralCurve.freeEnergyResidue]

/-- `F̄^{(1)} = F^{(1)} + ln det κ`. -/
theorem unmodifiedFreeEnergy_one :
    S.unmodifiedFreeEnergy τB F₀ 1 = S.freeEnergy κ τB F₀ 1 + log κ.det := by
  simp only [SpectralCurve.unmodifiedFreeEnergy, SpectralCurve.freeEnergy,
    SpectralCurve.freeEnergyOne]
  ring

/-- `F̄^{(g)} = F^{(g)}|_{κ=0}` for `g ≥ 2`. -/
theorem unmodifiedFreeEnergy_add_two (g : ℕ) :
    S.unmodifiedFreeEnergy τB F₀ (g + 2) = S.freeEnergy 0 τB F₀ (g + 2) := rfl

/-- In `ln Z_N = -Σ_g N^{2-2g} F^{(g)}` the coefficient of `(N⁻²)^{g-1}` is `-F^{(g)}`. -/
theorem logTauFunction_coeff (g : ℕ) :
    (S.logTauFunction κ τB F₀).coeff ((g : ℤ) - 1) = -S.freeEnergy κ τB F₀ g := by
  rw [SpectralCurve.logTauFunction, sub_eq_add_neg, HahnSeries.coeff_single_mul_add,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  ring

/-- The leading term of `ln Z_N` is `-N² F^{(0)}`. -/
theorem logTauFunction_coeff_neg_one :
    (S.logTauFunction κ τB F₀).coeff (-1) = -F₀ := by
  simpa [SpectralCurve.freeEnergy] using logTauFunction_coeff S κ τB F₀ 0

end Generic

/-- The kernel of the sphere on `x = z²`, written against `dx ⊗ dx`, is `dz dw/(z - w)²`
wherever `dx ≠ 0`: the finite part of `SpectralCurve.bergman_diag` is `h = 0`. -/
theorem airy_kernel_mul_deriv (z w : ℂ) (hne : z ≠ w)
    (h1 : deriv (fun z : ℂ => z ^ 2) z ≠ 0) (h2 : deriv (fun z : ℂ => z ^ 2) w ≠ 0) :
    1 / (4 * z * w * (z - w) ^ 2) * deriv (fun z : ℂ => z ^ 2) z *
      deriv (fun z : ℂ => z ^ 2) w = ((z - w) ^ 2)⁻¹ := by
  simp only [deriv_sq_plane] at h1 h2 ⊢
  have hz : z ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  have hw : w ≠ 0 := fun h => h2 (by rw [h, mul_zero])
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- `x = z²`, `y = z`, `B = dz dw/(z - w)²` (against `dx ⊗ dx`: `1/(4 z w (z - w)²)`), genus `0`. -/
def airyCurve : SpectralCurve ℂ Unit where
  x z := z ^ 2
  y z := z
  meromorphicAt_x p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_id.pow 2).meromorphicAt
  meromorphicAt_y p := by
    rw [extChart_comp, extChart_self]; exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := by
    rw [extChart_comp, extChart_self, deriv_sq_plane]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨analyticAt_id.pow 2, by simp⟩
    · rintro ⟨-, h⟩
      have : p = 0 := by simpa using h
      exact ⟨(), this.symm⟩
  branchChart _ := sqChart
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => z) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => z) 0 ≠ 0
    simp
  bergman a b := 1 / (4 * a * b * (a - b) ^ 2)
  bergman_symm a b := by rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring]; ring
  bergman_diag := plane_bergman_diag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  bergman_offDiag := plane_bergman_offDiag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  genus := 0
  holomorphicForm j := j.elim0
  holomorphicForm_analytic j := j.elim0
  primitive z := 2 / 3 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt (fun z : ℂ => 2 / 3 * z ^ 3) (z * (2 * z)) z
    refine ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℂ)).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring

theorem airy_symm (i : Unit) (z : ℂ) : (airyCurve.branchChart i).chart.symm z = z := rfl

theorem airy_bergman (a b : ℂ) :
    airyCurve.modifiedBergman 0 a b = 1 / (4 * a * b * (a - b) ^ 2) := by
  simp only [SpectralCurve.modifiedBergman, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

/-- The Airy kernel has the double pole of `bergman_diag` with the explicit finite part `h = 0`:
against `dz dw` it is `1/(z - w)²` wherever `z, w ≠ 0`, also near the branch point `(0, 0)`. -/
theorem airy_bergman_diag (z w : ℂ) (hne : z ≠ w) (hz : z ≠ 0) (hw : w ≠ 0) :
    airyCurve.bergman z w * (2 * z) * (2 * w) = ((z - w) ^ 2)⁻¹ + 0 := by
  have h := airy_kernel_mul_deriv z w hne
    (by rw [deriv_sq_plane]; exact mul_ne_zero two_ne_zero hz)
    (by rw [deriv_sq_plane]; exact mul_ne_zero two_ne_zero hw)
  simp only [deriv_sq_plane] at h
  rw [add_zero]
  exact h

/-- `ω(q) = (y(q) - y(q̄)) dx(q) = (z + z) 2z dz = 4 z² dz` on the Airy curve, Eq. (10-87). -/
theorem airy_vertex (z : ℂ) : airyCurve.vertex () z = 4 * z ^ 2 := by
  show (z - -z) * (2 * z) = 4 * z ^ 2
  ring

/-- On the Airy curve `y'(0) = 1` and there are no cycles: `F^{(1)} = -½ ln τ_{Bx}`. -/
theorem airy_freeEnergy_one (κ : Matrix (Fin 0) (Fin 0) ℂ) (τB F₀ : ℂ) :
    airyCurve.freeEnergy κ τB F₀ 1 = -(1 / 2) * log τB := by
  show -(1 / 2) * log τB - (1 / 24) * log (∏ _i : Unit, deriv (fun z : ℂ => z) 0) -
    log κ.det = -(1 / 2) * log τB
  simp

/-- Source Eq. (10-87): `dE_q(p) = q dp/(q² - p²)` on `x = p²`, `B = dp dq/(p - q)²`, written
against `dp = dx(p)/(2p)`, for `p` off the segment from `q` to `q̄`. -/
theorem airy_arrow (z p : ℂ) (hz : z ≠ 0)
    (hzp : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * z ≠ p) :
    airyCurve.arrowPropagator 0 () z p * (2 * p) = z / (z ^ 2 - p ^ 2) := by
  have hp : p ≠ 0 := fun h => hzp 0 (by norm_num) (by simp [h])
  have h1 : z - p ≠ 0 := sub_ne_zero.2 fun h => hzp 1 (by norm_num) (by simp [h])
  have h2 : -z - p ≠ 0 := sub_ne_zero.2 fun h => hzp (-1) (by norm_num) (by simp [h])
  have hne : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, (s : ℂ) * z - p ≠ 0 := fun s hs =>
    sub_ne_zero.2 (hzp s (by simpa [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] using hs))
  have hae : ∫ s in (-1 : ℝ)..1, (s : ℂ) * airyCurve.modifiedBergman 0
      ((airyCurve.branchChart ()).chart.symm (s * z)) p =
      ∫ s in (-1 : ℝ)..1, 1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.volume.ae_ne (0 : ℝ)] with s hs _
    rw [airy_symm, airy_bergman]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -1 / (4 * z ^ 2 * p) * ((s : ℂ) * z - p)⁻¹)
      (1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2)) s := by
    intro s hs
    have h := ((((hasDerivAt_id (s : ℂ)).mul_const z).sub_const p).inv (hne s hs)).const_mul
      (-1 / (4 * z ^ 2 * p))
    refine (h.comp_ofReal).congr_deriv ?_
    have := hne s hs
    simp only [id]
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2))
      MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have := hne s hs
    simp [hz, hp, this]
  have h3 : z ^ 2 - p ^ 2 ≠ 0 := by
    rw [show z ^ 2 - p ^ 2 = -((z - p) * (-z - p)) by ring]; exact neg_ne_zero.2 (mul_ne_zero h1 h2)
  rw [SpectralCurve.arrowPropagator, hae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  field_simp
  ring

private theorem sub_ne_zero_of_norm_lt {z a : ℂ} (h : ‖z‖ < ‖a‖) : z - a ≠ 0 :=
  sub_ne_zero.2 fun e => (e ▸ h).false

private theorem add_ne_zero_of_norm_lt {z a : ℂ} (h : ‖z‖ < ‖a‖) : z + a ≠ 0 := by
  rw [← sub_neg_eq_add]; exact sub_ne_zero_of_norm_lt (by rwa [norm_neg])

/-- Source Theorem 4.1, Eq. (4-20), on the Airy curve: `W_3^{(0)} = Res B B B/(dx dy)`,
that is `W_3^{(0)}(p, p₁, p₂) = dp dp₁ dp₂/(2 p² p₁² p₂²)`, written against
`dx(p) dx(p₁) dx(p₂)`. -/
theorem airy_correlator_zero_two (p p₁ p₂ : ℂ) (hp : p ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    airyCurve.correlator 0 0 2 ![p, p₁, p₂] * (2 * p) * (2 * p₁) * (2 * p₂) =
      1 / (2 * p ^ 2 * p₁ ^ 2 * p₂ ^ 2) := by
  set R := min ‖p‖ (min ‖p₁‖ ‖p₂‖)
  have hR : 0 < R := lt_min (norm_pos_iff.2 hp) (lt_min (norm_pos_iff.2 hp₁) (norm_pos_iff.2 hp₂))
  have hnz : ∀ z : ℂ, ‖z‖ < R → z - p ≠ 0 ∧ z + p ≠ 0 ∧ z - p₁ ≠ 0 ∧ z + p₁ ≠ 0 ∧
      z - p₂ ≠ 0 ∧ z + p₂ ≠ 0 := fun z hz => by
    have h0 : ‖z‖ < ‖p‖ := hz.trans_le (min_le_left _ _)
    have h1 : ‖z‖ < ‖p₁‖ := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖z‖ < ‖p₂‖ := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨sub_ne_zero_of_norm_lt h0, add_ne_zero_of_norm_lt h0, sub_ne_zero_of_norm_lt h1,
      add_ne_zero_of_norm_lt h1, sub_ne_zero_of_norm_lt h2, add_ne_zero_of_norm_lt h2⟩
  set h : ℂ → ℂ := fun z => -1 / (32 * p * p₁ * p₂) / ((z - p) * (z + p)) *
    (1 / ((z - p₁) ^ 2 * (z + p₂) ^ 2) + 1 / ((z - p₂) ^ 2 * (z + p₁) ^ 2)) with hh
  have hdiff : DifferentiableOn ℂ h (Metric.ball 0 R) := by
    intro z hz
    have hz' : ‖z‖ < R := by simpa using hz
    obtain ⟨a, b, c, d, e, f⟩ := hnz z hz'
    apply DifferentiableAt.differentiableWithinAt
    simp only [hh]
    fun_prop (disch := simp [a, b, c, d, e, f])
  have hres := residue_eq_of_differentiableOn (f := fun z =>
      airyCurve.arrowPropagator 0 () z p * (2 * z) ^ 2 / airyCurve.vertex () z *
        (airyCurve.modifiedBergman 0 ((airyCurve.branchChart ()).chart.symm z) p₁ *
            airyCurve.modifiedBergman 0 ((airyCurve.branchChart ()).chart.symm (-z)) p₂ +
          airyCurve.modifiedBergman 0 ((airyCurve.branchChart ()).chart.symm z) p₂ *
            airyCurve.modifiedBergman 0 ((airyCurve.branchChart ()).chart.symm (-z)) p₁))
    hR hdiff fun z hz0 hz => by
      obtain ⟨a, b, c, d, e, f⟩ := hnz z hz
      have hzp : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * z ≠ p := fun s hs he => by
        have : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 hs)
        rw [he] at this
        exact lt_irrefl _ (this.trans_lt (hz.trans_le (min_le_left _ _)))
      have harrow := eq_div_of_mul_eq (mul_ne_zero two_ne_zero hp) (airy_arrow z p hz0 hzp)
      have hv : airyCurve.vertex () z = 4 * z ^ 2 := by
        show (z - -z) * (2 * z) = 4 * z ^ 2; ring
      rw [hv, airy_symm, airy_symm, airy_bergman, airy_bergman, airy_bergman, airy_bergman,
        harrow, hh]
      rw [show z ^ 2 - p ^ 2 = (z - p) * (z + p) by ring, show -z - p₂ = -(z + p₂) by ring,
        show -z - p₁ = -(z + p₁) by ring]
      field_simp
      ring
  rw [correlator_zero_two, Fintype.sum_unique]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (default : Unit) = () from rfl, hres, hh]
  simp only [zero_sub, zero_add, neg_sq, neg_mul]
  field_simp
  ring

/-- `W_1^{(1)}(p) = dp/(16 p⁴)` on the Airy curve, written against `dx(p) = 2p dp`:
`Res_{z→0} dE_z(p)/ω(z) · B(z, -z)`, with `dE_z(p) = z dp/(z² - p²)`, `ω(z) = 4z² dz`,
`B(z, -z) = -dz²/(4z²)`, is the residue of `dz/(32 p³ z³) + dz/(32 p³ (p² - z²) z)`. -/
theorem airy_correlator_one_zero (p : ℂ) (hp : p ≠ 0) :
    airyCurve.correlator 0 1 0 ![p] = 1 / (32 * p ^ 5) := by
  have hR : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hnz : ∀ z : ℂ, ‖z‖ < ‖p‖ → z - p ≠ 0 ∧ z + p ≠ 0 := fun z hz =>
    ⟨sub_ne_zero_of_norm_lt hz, add_ne_zero_of_norm_lt hz⟩
  set h : ℂ → ℂ := fun z => 1 / (32 * p ^ 3 * (p ^ 2 - z ^ 2)) with hh
  have hdiff : DifferentiableOn ℂ h (Metric.ball 0 ‖p‖) := by
    intro z hz
    have hz' : ‖z‖ < ‖p‖ := by simpa using hz
    obtain ⟨a, b⟩ := hnz z hz'
    have h4 : p ^ 2 - z ^ 2 ≠ 0 := by
      rw [show p ^ 2 - z ^ 2 = -((z - p) * (z + p)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero a b)
    apply DifferentiableAt.differentiableWithinAt
    simp only [hh]
    fun_prop (disch := simp [hp, h4])
  have hres := residue_eq_of_cube (f := fun z =>
      airyCurve.arrowPropagator 0 () z p * (2 * z) ^ 2 / airyCurve.vertex () z *
        airyCurve.modifiedBergman 0 ((airyCurve.branchChart ()).chart.symm z)
          ((airyCurve.branchChart ()).chart.symm (-z))) (a := 1 / (32 * p ^ 3))
    hR hdiff fun z hz0 hz => by
      obtain ⟨h1, h2⟩ := hnz z hz
      have hzp : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * z ≠ p := fun s hs he => by
        have : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 hs)
        rw [he] at this
        exact lt_irrefl _ (this.trans_lt hz)
      have harrow := eq_div_of_mul_eq (mul_ne_zero two_ne_zero hp) (airy_arrow z p hz0 hzp)
      have h3 : z ^ 2 - p ^ 2 ≠ 0 := by
        rw [show z ^ 2 - p ^ 2 = (z - p) * (z + p) by ring]; exact mul_ne_zero h1 h2
      have h4 : p ^ 2 - z ^ 2 ≠ 0 := by
        rw [show p ^ 2 - z ^ 2 = -((z - p) * (z + p)) by ring]
        exact neg_ne_zero.2 (mul_ne_zero h1 h2)
      have h5 : z - -z ≠ 0 := by
        intro e; apply hz0; linear_combination e / 2
      rw [airy_vertex, airy_symm, airy_symm, airy_bergman, harrow, hh]
      field_simp
      ring
  rw [correlator_one_zero, Fintype.sum_unique]
  simp only [Matrix.cons_val_zero]
  rw [show (default : Unit) = () from rfl, hres, hh]
  show 1 / (32 * p ^ 3 * (p ^ 2 - 0 ^ 2)) = 1 / (32 * p ^ 5)
  congr 1
  ring

/-- On the sphere, `E(p, q) = p - q`: `γ_{0,1}` with `o = 2`, `o' = 3` is `1/3`. -/
theorem primeFormGamma_sphere :
    primeFormGamma (Y := ℂ) (fun p q => p - q) 2 3 0 1 = 1 / 3 := by
  norm_num [primeFormGamma]

/-- For an antisymmetric `E`, `γ_{α,β}(o, o') = γ_{β,α}(o', o)`. -/
theorem primeFormGamma_swap {X : Type*} (E : X → X → ℂ) (hE : ∀ p q, E p q = -E q p)
    (o o' α β : X) : primeFormGamma E o o' α β = primeFormGamma E o' o β α := by
  rw [primeFormGamma, primeFormGamma, hE β α, hE o' o]
  ring

/-- The translation `ζ = z - c` as a chart of `ℂ`. -/
def shiftChart (c : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.subRight c).toOpenPartialHomeomorph

theorem shiftChart_apply (c z : ℂ) : shiftChart c z = z - c := rfl

theorem shiftChart_symm_apply (c z : ℂ) : (shiftChart c).symm z = z + c := rfl

theorem shiftChart_source (c : ℂ) : (shiftChart c).source = Set.univ := rfl

theorem shiftChart_target (c : ℂ) : (shiftChart c).target = Set.univ := rfl

/-- A translation is an analytic chart of the model space `ℂ`. -/
theorem shiftChart_mem_maximalAtlas (c : ℂ) :
    shiftChart c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he'
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  rw [OpenPartialHomeomorph.refl_symm]
  have h₁ : ContDiffOn ℂ ω (fun z : ℂ => z + c) Set.univ :=
    (contDiff_id.add contDiff_const).contDiffOn
  have h₂ : ContDiffOn ℂ ω (fun z : ℂ => z - c) Set.univ :=
    (contDiff_id.sub contDiff_const).contDiffOn
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨(h₁.mono (Set.subset_univ _)).congr fun x _ => ?_,
      (h₂.mono (Set.subset_univ _)).congr fun x _ => ?_⟩ <;>
      simp [shiftChart, mfld_simps]
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨(h₂.mono (Set.subset_univ _)).congr fun x _ => ?_,
      (h₁.mono (Set.subset_univ _)).congr fun x _ => ?_⟩ <;>
      simp [shiftChart, mfld_simps]

/-- `ζ = z - 1` is a square-root chart of `x = 3 + (z - 1)²` at the simple branch point `1`:
`x = x(a) + ζ²` with `x(a) = 3`, the local model of §C.1 at a point other than the origin.
See more: eynard-orantin-topological-recursion, §C.1, p. 79 and Eq. (10-86), p. 60. -/
def shiftedSqChart : SimpleBranchChart (X := ℂ) (fun z : ℂ => 3 + (z - 1) ^ 2) 1 where
  chart := shiftChart 1
  mem_maximalAtlas := shiftChart_mem_maximalAtlas 1
  mem_source := by rw [shiftChart_source]; exact Set.mem_univ _
  map_base := by rw [shiftChart_apply, sub_self]
  neg_mem_target := by intro z _; rw [shiftChart_target]; exact Set.mem_univ _
  eq_sq := by intro q _; rw [shiftChart_apply]; ring

/-- The conjugate point of `shiftedSqChart` is the reflection `q ↦ 2 - q` through `a = 1`. -/
theorem shiftedSqChart_conj (q : ℂ) : shiftedSqChart.conj q = 2 - q := by
  show (shiftChart 1).symm (-(shiftChart 1 q)) = 2 - q
  rw [shiftChart_symm_apply, shiftChart_apply]; ring

/-- The index set of the branch points of the Airy curve: its single branch point `a = 0`, the
only zero of `dx = 2p dp` (§10.5, Eq. (10-86)). -/
inductive AiryBranch
  /-- The branch point `a = 0`. -/ | a
  deriving DecidableEq

instance : Unique AiryBranch := ⟨⟨.a⟩, fun x => by cases x; rfl⟩

instance : Fintype AiryBranch := Unique.fintype

/-- The Airy curve `x = p²`, `y = p`, `B = dp dq/(p - q)²` (against `dx ⊗ dx`: `1/(4pq(p - q)²)`),
genus `0`, its single branch point `a = 0` with the chart `ζ = p` indexed by `AiryBranch`.
See more: eynard-orantin-topological-recursion, §10.5, Eq. (10-85)–(10-87), p. 60. -/
def airyCurveIndexed : SpectralCurve ℂ AiryBranch where
  x z := z ^ 2
  y z := z
  meromorphicAt_x p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_id.pow 2).meromorphicAt
  meromorphicAt_y p := by
    rw [extChart_comp, extChart_self]; exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := Subsingleton.elim _ _
  mem_range_branchPoint p := by
    rw [extChart_comp, extChart_self]
    have hd : deriv (fun z : ℂ => z ^ 2) p = 2 * p := by simp
    rw [hd]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨analyticAt_id.pow 2, by simp⟩
    · rintro ⟨-, h⟩
      have : p = 0 := by simpa using h
      exact ⟨.a, this.symm⟩
  branchChart _ := sqChart
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => z) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => z) 0 ≠ 0
    simp
  bergman a b := 1 / (4 * a * b * (a - b) ^ 2)
  bergman_symm a b := by rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring]; ring
  bergman_diag := plane_bergman_diag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  bergman_offDiag := plane_bergman_offDiag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  genus := 0
  holomorphicForm j := j.elim0
  holomorphicForm_analytic j := j.elim0
  primitive z := 2 / 3 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt (fun z : ℂ => 2 / 3 * z ^ 3) (z * (2 * z)) z
    refine ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℂ)).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring

/-- `ω(q) = (y(q) - y(q̄)) dx(q) = (p + p) 2p dp = 4 p² dp` on the Airy curve, Eq. (10-87). -/
theorem airyIndexed_vertex (z : ℂ) : airyCurveIndexed.vertex .a z = 4 * z ^ 2 := by
  show (z - -z) * (2 * z) = 4 * z ^ 2
  ring

/-- The Airy curve has exactly one branch point. -/
theorem airyIndexed_card_branchPoint : Fintype.card AiryBranch = 1 := Fintype.card_unique

end TopologicalRecursion

end

namespace TopologicalRecursionBasicSanity

open TopologicalRecursion

/-- `d/dz (x₀ + (z - b)ⁿ⁺¹) = (n + 1) (z - b)ⁿ`. -/
lemma hasDerivAt_const_add_sub_pow (x₀ b p : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => x₀ + (z - b) ^ (n + 1)) ((n + 1) * (p - b) ^ n) p := by
  have h1 : HasDerivAt (fun z : ℂ => z - b) 1 p := (hasDerivAt_id p).sub_const b
  have h2 : HasDerivAt (fun z : ℂ => (z - b) ^ (n + 1)) ((n + 1) * (p - b) ^ n) p := by
    refine (h1.pow (n + 1)).congr_deriv ?_
    simp
  exact h2.const_add x₀

/-- On the two planes `ℂ ⊕ ℂ` the chart at a point of the first sheet is the coordinate of that
sheet: composing a function with its inverse restricts the function to the sheet. -/
lemma comp_extChartAt_inl (f : ℂ ⊕ ℂ → ℂ) (p : ℂ) :
    f ∘ (extChartAt 𝓘(ℂ) (Sum.inl p : ℂ ⊕ ℂ)).symm = fun w => f (Sum.inl w) := by
  funext w
  rw [Function.comp_apply, extChartAt_coe_symm, ChartedSpace.sum_chartAt_inl, chartAt_self_eq]
  rfl

/-- The chart of `ℂ ⊕ ℂ` at `inl p` sends `inl p` to `p`. -/
lemma extChartAt_inl_self (p : ℂ) : extChartAt 𝓘(ℂ) (Sum.inl p : ℂ ⊕ ℂ) (Sum.inl p) = p := by
  rw [extChartAt_coe, Function.comp_apply, sum_chartAt_inl_apply, chartAt_self_eq]
  rfl

/-- The same on the second sheet. -/
lemma comp_extChartAt_inr (f : ℂ ⊕ ℂ → ℂ) (p : ℂ) :
    f ∘ (extChartAt 𝓘(ℂ) (Sum.inr p : ℂ ⊕ ℂ)).symm = fun w => f (Sum.inr w) := by
  funext w
  rw [Function.comp_apply, extChartAt_coe_symm, ChartedSpace.sum_chartAt_inr, chartAt_self_eq]
  rfl

/-- The chart of `ℂ ⊕ ℂ` at `inr p` sends `inr p` to `p`. -/
lemma extChartAt_inr_self (p : ℂ) : extChartAt 𝓘(ℂ) (Sum.inr p : ℂ ⊕ ℂ) (Sum.inr p) = p := by
  rw [extChartAt_coe, Function.comp_apply, sum_chartAt_inr_apply, chartAt_self_eq]
  rfl

/-- On `ℂ ⊕ ℂ` with `x = 3 + (z - 1)²` on the first sheet and `3 + (z - 2)²` on the second, the
zeros of `dx`, read in the charts, are `inl 1` and `inr 2`. -/
lemma twoSheet_critical (p : ℂ ⊕ ℂ) :
    (AnalyticAt ℂ ((Sum.elim (fun z : ℂ => 3 + (z - 1) ^ 2) (fun z : ℂ => 3 + (z - 2) ^ 2)) ∘
        (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      deriv ((Sum.elim (fun z : ℂ => 3 + (z - 1) ^ 2) (fun z : ℂ => 3 + (z - 2) ^ 2)) ∘
        (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0) ↔
      p = Sum.inl 1 ∨ p = Sum.inr 2 := by
  rcases p with z | z
  · rw [comp_extChartAt_inl, extChartAt_inl_self]
    simp only [Sum.elim_inl]
    rw [(hasDerivAt_const_add_sub_pow 3 1 z 1).deriv]
    constructor
    · rintro ⟨-, h⟩
      have h1 : z - 1 = 0 := by simpa using h
      exact Or.inl (congrArg Sum.inl (sub_eq_zero.1 h1))
    · rintro (h | h)
      · obtain rfl : z = 1 := Sum.inl.inj h
        exact ⟨by fun_prop, by simp⟩
      · exact absurd h (by simp)
  · rw [comp_extChartAt_inr, extChartAt_inr_self]
    simp only [Sum.elim_inr]
    rw [(hasDerivAt_const_add_sub_pow 3 2 z 1).deriv]
    constructor
    · rintro ⟨-, h⟩
      have h1 : z - 2 = 0 := by simpa using h
      exact Or.inr (congrArg Sum.inr (sub_eq_zero.1 h1))
    · rintro (h | h)
      · exact absurd h (by simp)
      · obtain rfl : z = 2 := Sum.inr.inj h
        exact ⟨by fun_prop, by simp⟩

/-- A spectral curve on two planes with `x = 3 + (z - 1)²` on the first and `x = 3 + (z - 2)²` on
the second has exactly two branch points, `inl 1` and `inr 2`; this tests `SpectralCurve`, whose
fields `mem_range_branchPoint` and `branchPoint_injective` make the branch points the zeros of
`dx` in the charts, each listed once, on a surface whose charts are not the identity. The row may
hold vacuously: no spectral curve on `ℂ ⊕ ℂ` is built in this library. -/
theorem spectralCurve_twoSheet_branchPoints {ι : Type*} (S : SpectralCurve (ℂ ⊕ ℂ) ι)
    (hx : S.x = Sum.elim (fun z => 3 + (z - 1) ^ 2) (fun z => 3 + (z - 2) ^ 2)) :
    Set.range S.branchPoint = {Sum.inl 1, Sum.inr 2} ∧ Nat.card ι = 2 := by
  have hr : Set.range S.branchPoint = {Sum.inl 1, Sum.inr 2} := by
    ext p
    rw [S.mem_range_branchPoint, hx, twoSheet_critical, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨hr, ?_⟩
  rw [← Nat.card_range_of_injective S.branchPoint_injective, hr, Nat.card_coe_set_eq,
    Set.ncard_pair (by simp)]

/-- A near miss: on two planes, `x = 3 + (z - 1)²`, `3 + (z - 2)⁴` is the `x` of no spectral
curve, whatever the index type, because its critical point `inr 2` would be a branch point and
`3 + (z - 2)⁴`, four-to-one near `2`, is not `x(2) + ζ²` in any chart `ζ`; this tests
`SpectralCurve`, whose fields `mem_range_branchPoint` and `branchChart` admit simple branch points
only. -/
theorem spectralCurve_twoSheet_simple_only (ι : Type) (S : SpectralCurve (ℂ ⊕ ℂ) ι) :
    S.x ≠ Sum.elim (fun z => 3 + (z - 1) ^ 2) (fun z => 3 + (z - 2) ^ 4) := by
  intro hx
  have hX : ∀ z : ℂ, S.x (Sum.inr z) = 3 + (z - 2) ^ 4 := fun z => by rw [hx]; rfl
  have h2 : (Sum.inr 2 : ℂ ⊕ ℂ) ∈ Set.range S.branchPoint := by
    rw [S.mem_range_branchPoint, comp_extChartAt_inr, extChartAt_inr_self]
    simp only [hX]
    rw [(hasDerivAt_const_add_sub_pow 3 2 2 3).deriv]
    exact ⟨by fun_prop, by simp⟩
  obtain ⟨i, hi⟩ := h2
  have key : ∀ (b : ℂ ⊕ ℂ) (C : SimpleBranchChart S.x b), b = Sum.inr 2 → False := by
    rintro b C rfl
    have hopen : IsOpen (Sum.inr ⁻¹' C.chart.source : Set ℂ) :=
      C.chart.open_source.preimage continuous_inr
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hopen.mem_nhds (show (2 : ℂ) ∈ Sum.inr ⁻¹' C.chart.source from C.mem_source))
    set q : ℂ := ((ε / 2 : ℝ) : ℂ) with hq
    have hq0 : q ≠ 0 := by
      rw [hq]; exact_mod_cast (half_pos hε).ne'
    have hnorm : ‖q‖ < ε := by
      rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have m1 : Sum.inr (2 + q) ∈ C.chart.source := hball (by simpa [dist_eq_norm] using hnorm)
    have m2 : Sum.inr (2 - q) ∈ C.chart.source := hball (by simpa [dist_eq_norm] using hnorm)
    have m3 : Sum.inr (2 + I * q) ∈ C.chart.source :=
      hball (by simpa [dist_eq_norm] using hnorm)
    have e1 := C.eq_sq _ m1
    have e2 := C.eq_sq _ m2
    have e3 := C.eq_sq _ m3
    rw [hX, hX] at e1 e2 e3
    have s2 : C.chart (Sum.inr (2 - q)) ^ 2 = C.chart (Sum.inr (2 + q)) ^ 2 := by
      linear_combination e1 - e2
    have s3 : C.chart (Sum.inr (2 + I * q)) ^ 2 = C.chart (Sum.inr (2 + q)) ^ 2 := by
      have hI : (I * q) ^ 4 = q ^ 4 := by rw [mul_pow, I_pow_four, one_mul]
      linear_combination e1 - e3 + hI
    have n2 : C.chart (Sum.inr (2 - q)) = -C.chart (Sum.inr (2 + q)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 s2 with h | h
      · have h' := Sum.inr.inj (C.chart.injOn m2 m1 h)
        exact absurd (by linear_combination (-1 / 2 : ℂ) * h' : q = 0) hq0
      · exact h
    have n3 : C.chart (Sum.inr (2 + I * q)) = -C.chart (Sum.inr (2 + q)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 s3 with h | h
      · have h' := Sum.inr.inj (C.chart.injOn m3 m1 h)
        have hI : (I - 1) * q = 0 := by linear_combination h'
        rcases mul_eq_zero.1 hI with h1 | h1
        · have h3 := congrArg Complex.re h1
          simp at h3
        · exact absurd h1 hq0
      · exact h
    have h' := Sum.inr.inj (C.chart.injOn m3 m2 (n3.trans n2.symm))
    have hI : (I + 1) * q = 0 := by linear_combination h'
    rcases mul_eq_zero.1 hI with h1 | h1
    · have h3 := congrArg Complex.re h1
      simp at h3
    · exact hq0 h1
  exact key _ (S.branchChart i) hi

end TopologicalRecursionBasicSanity
