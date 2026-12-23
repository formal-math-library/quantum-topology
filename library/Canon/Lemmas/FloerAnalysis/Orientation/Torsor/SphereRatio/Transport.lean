/-
Complex linear transport between the tangent spaces along a map of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Zeros
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Transport along a map of the plane

On a compact complex manifold a partition of unity by charts gives complex linear maps between
the tangent spaces at any two points, smooth in both and the identity on the diagonal.  Composed
along short vertical steps they trivialise the tangent spaces along a map of the plane that is
constant outside a square.

## Main results

* `FloerAnalysis.Orientation.exists_transport`: the maps between tangent spaces.
* `FloerAnalysis.Orientation.exists_planeTransport`: the trivialisation along a map.
-/

open scoped Manifold ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A smooth map read in a chart is smooth. -/
theorem contDiffAt_chart_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → X}
    {q : E} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) ∞ u q) {z : X}
    (hz : u q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (u p)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])).comp q hu)

/-- Along a smooth map the changes of the derivatives of the charts are smooth. -/
theorem contDiffAt_chartDeriv_mul_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → X} {q : E} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) ∞ u q) {z w : X}
    (hz : u q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hw : u q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source) :
    ContDiffAt ℝ ∞
      (fun p => chartDeriv (d := d) z (u p) * Ring.inverse (chartDeriv w (u p))) q := by
  refine ((((exists_coordChange hw hz).1.fderiv_right le_rfl)).comp q
    (contDiffAt_chart_comp hu hw)).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.eventually_mem ((isOpen_extChartAt_source z).mem_nhds hz),
    hu.continuousAt.eventually_mem ((isOpen_extChartAt_source w).mem_nhds hw)] with p hpz hpw
  rw [(exists_coordChange hpw hpz).2, ← ContinuousLinearMap.mul_def, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_chartDeriv hpw), mul_one]
  rfl

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

variable (d X) in
/-- **Transport between nearby tangent spaces.**  Complex linear maps between the tangent spaces
at any two points, smooth in the charts, are the identity on the diagonal. -/
theorem exists_transport :
    ∃ P : X → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ y, P y y = 1) ∧ (∀ y y', Commute (P y y') (Gauge.mulI d)) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u u' : E → X) (q : E),
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) ∞ u q →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) ∞ u' q → ∀ z z' : X,
          u q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
          u' q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z').source →
          ContDiffAt ℝ ∞ (fun p => chartDeriv z (u p) * P (u p) (u' p) *
            Ring.inverse (chartDeriv z' (u' p))) q := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X => (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (fun z => isOpen_extChartAt_source z)
    fun z _ => mem_iUnion.2 ⟨z, mem_extChartAt_source z⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin d → ℂ) isClosed_univ
    (fun z : t => (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)).source)
    (fun z => isOpen_extChartAt_source _) fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  have hsrc : ∀ (i : t) {y : X}, f i y ≠ 0 → y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (i : X)).source :=
    fun i y h => hf i (subset_tsupport _ h)
  have hsq : ∀ y, 0 < ∑ i, f i y ^ 2 := fun y => by
    have h1 : ∑ i, f i y = 1 := by rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ y)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f i y)).1 h.symm
    rw [Finset.sum_eq_zero fun i hi => pow_eq_zero_iff two_ne_zero |>.1 (h0 i hi)] at h1
    exact zero_ne_one h1
  refine ⟨fun y y' => (∑ i, f i y ^ 2)⁻¹ • ∑ i : t, (f i y * f i y') •
    (Ring.inverse (chartDeriv (i : X) y) * chartDeriv (i : X) y'), fun y => ?_, fun y y' => ?_, ?_⟩
  · beta_reduce
    rw [Finset.sum_congr rfl fun i _ =>
      show (f i y * f i y) • (Ring.inverse (chartDeriv (d := d) (i : X) y) * chartDeriv (i : X) y) =
        f i y ^ 2 • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) by
        by_cases h : f i y = 0
        · simp [h]
        · rw [Ring.inverse_mul_cancel _ (isUnit_chartDeriv (hsrc i h)), sq],
      ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ (hsq y).ne', one_smul]
  · refine commute_smul (Commute.sum_left _ _ _ fun i _ => ?_) _
    by_cases h : f i y * f i y' = 0
    · simp [h]
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      exact commute_smul ((commute_inverse (commute_mulI_iff.2 (chartDeriv_smul_I (hsrc i h1)))
        (isUnit_chartDeriv (hsrc i h1))).mul_left
          (commute_mulI_iff.2 (chartDeriv_smul_I (hsrc i h2)))) _
  intro E _ _ u u' q hu hu' z z' hz hz'
  have hfu : ∀ i, ContDiffAt ℝ ∞ (fun p => f i (u p)) q ∧ ContDiffAt ℝ ∞ (fun p => f i (u' p)) q :=
    fun i => ⟨contMDiffAt_iff_contDiffAt.1 ((f i).contMDiff.contMDiffAt.comp q hu),
      contMDiffAt_iff_contDiffAt.1 ((f i).contMDiff.contMDiffAt.comp q hu')⟩
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine ((ContDiffAt.sum fun i _ => (hfu i).1.pow 2).inv (hsq _).ne').smul
    (ContDiffAt.sum fun i _ => ?_)
  by_cases h : u q ∈ tsupport (f i) ∧ u' q ∈ tsupport (f i)
  · refine (((hfu i).1.mul (hfu i).2).smul
      ((contDiffAt_chartDeriv_mul_inverse hu hz (hf i h.1)).mul
        (contDiffAt_chartDeriv_mul_inverse hu' (hf i h.2) hz'))).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.smul_apply', mul_assoc]
  · refine (contDiffAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr_of_eventuallyEq ?_
    rcases not_and_or.1 h with h | h
    · filter_upwards [hu.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h)] with p hp
      simp only [hp, Pi.zero_apply, zero_mul, zero_smul]
    · filter_upwards [hu'.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h)] with p hp
      simp only [hp, Pi.zero_apply, mul_zero, zero_smul]

/-- The height up to which the transport runs: the height itself on `[-1, 1]`, held to `[-2, 2]`. -/
def clampHeight (b : ℝ) : ℝ := blend (-2) b 2 (b / 2)

theorem contDiff_clampHeight : ContDiff ℝ ∞ clampHeight :=
  contDiff_blend (-2) 2 contDiff_id (contDiff_id.div_const 2)

/-- Its bounds. -/
theorem clampHeight_spec (b : ℝ) :
    clampHeight b ∈ Icc (-2 : ℝ) 2 ∧ (1 ≤ b → 1 ≤ clampHeight b) ∧
      (b ≤ -1 → clampHeight b ≤ -1) := by
  rcases le_or_gt 2 b with h | h
  · rw [clampHeight, blend_of_ge (by linarith)]
    exact ⟨by norm_num, fun _ => by norm_num, fun h' => by linarith⟩
  rcases le_or_gt b (-2) with h' | h'
  · rw [clampHeight, blend_of_le (by linarith)]
    exact ⟨by norm_num, fun h'' => by linarith, fun _ => by norm_num⟩
  rcases le_total 0 b with hb | hb
  · have s0 := Real.smoothTransition.nonneg (2 * (b / 2) - 1)
    have s1 := Real.smoothTransition.le_one (2 * (b / 2) - 1)
    rw [clampHeight, blend_of_nonneg (by linarith)]
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith, fun _ => by linarith⟩
  · have s0 := Real.smoothTransition.nonneg (-(2 * (b / 2)) - 1)
    have s1 := Real.smoothTransition.le_one (-(2 * (b / 2)) - 1)
    rw [clampHeight, blend_of_nonpos (by linarith)]
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ => by linarith, fun _ => by nlinarith⟩

/-- **Trivialisation along a map.**  Along a smooth map of the plane that is `x` outside the unit
square there is a smooth field of complex frames, the standard one at `x` to the sides of the
square and below it, and independent of the height from two on. -/
theorem exists_planeTransport {v : ℝ × ℝ → X} {x : X}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v)
    (hx : ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x) :
    ∃ Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ p, IsUnit (Φ p) ∧ Commute (Φ p) (Gauge.mulI d)) ∧
      (∀ p z, v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffAt ℝ ∞ (fun p' => chartDeriv z (v p') * Φ p') p) ∧
      (∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ p.2 ≤ -1 → Φ p = 1) ∧
      ∀ a b, 2 ≤ b → Φ (a, b) = Φ (a, 2) := by
  obtain ⟨P, hP1, hPI, hPs⟩ := exists_transport d X
  -- near the diagonal the maps are invertible
  set D := (fun p => (p, p)) '' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) with hD
  have hN : ∀ c ∈ D, ∀ᶠ c' in 𝓝 c, IsUnit (P (v c'.1) (v c'.2)) := by
    rintro _ ⟨p, -, rfl⟩
    have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (v p)
    have hc := hPs (fun c : (ℝ × ℝ) × (ℝ × ℝ) => v c.1) (fun c => v c.2) (p, p)
      ((hv _).comp _ contDiffAt_fst.contMDiffAt) ((hv _).comp _ contDiffAt_snd.contMDiffAt)
      (v p) (v p) hz hz
    have h0 : IsUnit (chartDeriv (d := d) (v p) (v p) * P (v p) (v p) *
        Ring.inverse (chartDeriv (v p) (v p))) := by
      rw [hP1, mul_one, Ring.mul_inverse_cancel _ (isUnit_chartDeriv hz)]
      exact isUnit_one
    filter_upwards [hc.continuousAt.eventually_mem (Units.isOpen.mem_nhds h0),
      (hv.continuous.comp continuous_fst).continuousAt.eventually_mem
        ((isOpen_extChartAt_source (v p)).mem_nhds hz),
      (hv.continuous.comp continuous_snd).continuousAt.eventually_mem
        ((isOpen_extChartAt_source (v p)).mem_nhds hz)] with c hc h1 h2
    have := ((isUnit_chartDeriv (d := d) h1).ringInverse.mul
      (show IsUnit _ from hc)).mul (isUnit_chartDeriv (d := d) h2)
    simp only [Function.comp_apply] at this h1 h2
    rwa [← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_chartDeriv h1), one_mul,
      mul_assoc, Ring.inverse_mul_cancel _ (isUnit_chartDeriv h2), mul_one] at this
  obtain ⟨δ, hδ, hsub⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_id.prodMk continuous_id))
      |>.exists_thickening_subset_open
      isOpen_interior (fun c hc => mem_interior_iff_mem_nhds.2 (hN c hc))
  obtain ⟨N, hN'⟩ := exists_nat_gt (4 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN'
  -- the steps
  set γ : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p => (p.1, -2 + (clampHeight p.2 + 2) * (k / N)) with hγ
  have hγs : ∀ k, ContDiff ℝ ∞ (γ k) := fun k =>
    contDiff_fst.prodMk (contDiff_const.add
      (((contDiff_clampHeight.comp contDiff_snd).add contDiff_const).mul contDiff_const))
  have hvγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun p => v (γ k p) := fun k =>
    hv.comp (hγs k).contMDiff
  have hfrac : ∀ k, k ≤ N → (k / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hk)⟩
  have hflat : ∀ k, k ≤ N → ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ p.2 ≤ -1 → v (γ k p) = x := by
    intro k hk p hp
    refine hx _ (hp.imp id fun h => le_abs.2 (Or.inr ?_))
    obtain ⟨⟨h2, -⟩, -, h3⟩ := clampHeight_spec p.2
    obtain ⟨f0, f1⟩ := hfrac k hk
    simp only [hγ]
    nlinarith [h3 h]
  have hstep : ∀ k, k + 1 ≤ N → ∀ p, IsUnit (P (v (γ (k + 1) p)) (v (γ k p))) := by
    intro k hk p
    rcases le_or_gt 1 |p.1| with h | h
    · rw [hflat _ hk p (Or.inl h), hflat _ (by omega) p (Or.inl h), hP1]
      exact isUnit_one
    have hmem : ∀ j, j ≤ N → γ j p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := fun j hj => by
      obtain ⟨⟨h2, h3⟩, -⟩ := clampHeight_spec p.2
      obtain ⟨f0, f1⟩ := hfrac j hj
      obtain ⟨a1, a2⟩ := abs_lt.1 h
      exact ⟨⟨by simp only [hγ]; linarith, by simp only [hγ]; linarith⟩,
        by simp only [hγ]; constructor <;> nlinarith⟩
    refine show (γ (k + 1) p, γ k p) ∈ {c : (ℝ × ℝ) × (ℝ × ℝ) | IsUnit (P (v c.1) (v c.2))} from
      interior_subset (hsub (Metric.mem_thickening_iff.2
        ⟨_, mem_image_of_mem _ (hmem k (by omega)), ?_⟩))
    simp only [Prod.dist_eq, dist_self]
    have : |(clampHeight p.2 + 2) / (N : ℝ)| < δ := by
      obtain ⟨⟨h2, h3⟩, -⟩ := clampHeight_spec p.2
      rw [abs_div, abs_of_pos hN0, div_lt_iff₀ hN0, abs_of_nonneg (by linarith)]
      rw [div_lt_iff₀ hδ] at hN'
      linarith
    have e : -2 + (clampHeight p.2 + 2) * (((k + 1 : ℕ) : ℝ) / N) -
        (-2 + (clampHeight p.2 + 2) * ((k : ℝ) / N)) = (clampHeight p.2 + 2) / N := by
      push_cast
      ring
    simp only [hγ, dist_self, Real.dist_eq, e]
    simpa [hδ] using this
  set Φ : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k p =>
    Nat.rec 1 (fun j Q => P (v (γ (j + 1) p)) (v (γ j p)) * Q) k with hΦdef
  have hΦ : ∀ k, k ≤ N → (∀ p, IsUnit (Φ k p) ∧ Commute (Φ k p) (Gauge.mulI d)) ∧
      (∀ p z, v (γ k p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffAt ℝ ∞ (fun p' => chartDeriv z (v (γ k p')) * Φ k p') p) ∧
      ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ p.2 ≤ -1 → Φ k p = 1 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun p => ⟨isUnit_one, Commute.one_left _⟩, fun p z _ => ?_, fun p _ => rfl⟩
      refine (contDiffAt_const (c := chartDeriv (d := d) z x)).congr_of_eventuallyEq
        (Eventually.of_forall fun p' => ?_)
      show chartDeriv z (v (γ 0 p')) * 1 = _
      rw [mul_one, hx _ (Or.inr (by simp [hγ]))]
    | succ k ih =>
      obtain ⟨hu, hs, h1⟩ := ih (by omega)
      refine ⟨fun p => ⟨(hstep k hk p).mul (hu p).1, (hPI _ _).mul_left (hu p).2⟩,
        fun p z hz => ?_, fun p hp => ?_⟩
      · have hz' := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (v (γ k p))
        refine ((hPs (fun p => v (γ (k + 1) p)) (fun p => v (γ k p)) p (hvγ _ p) (hvγ _ p) z
          (v (γ k p)) hz hz').mul (hs p (v (γ k p)) hz')).congr_of_eventuallyEq ?_
        filter_upwards [(hvγ k).continuous.continuousAt.eventually_mem
          ((isOpen_extChartAt_source (v (γ k p))).mem_nhds hz')] with p' hp'
        show chartDeriv z _ * (P _ _ * Φ k p') = _
        rw [mul_assoc (chartDeriv z (v (γ (k + 1) p')) * _), ← mul_assoc (Ring.inverse _),
          Ring.inverse_mul_cancel _ (isUnit_chartDeriv hp'), one_mul, mul_assoc]
      · show P _ _ * Φ k p = 1
        rw [hflat _ hk p hp, hflat _ (by omega) p hp, hP1, h1 p hp, one_mul]
  obtain ⟨hu, hs, h1⟩ := hΦ N le_rfl
  have hlast : ∀ p, v (γ N p) = v p := fun p => by
    obtain ⟨-, h2, h3⟩ := clampHeight_spec p.2
    have e : γ N p = (p.1, clampHeight p.2) := by simp [hγ, hN0.ne']
    rw [e]
    rcases le_or_gt |p.2| 1 with h | h
    · rw [clampHeight, blend_of_abs_le (by rw [abs_div, abs_two]; linarith), Prod.mk.eta]
    · rw [hx p (Or.inr h.le), hx _ (Or.inr ?_)]
      show 1 ≤ |clampHeight p.2|
      rcases lt_abs.1 h with h | h
      · exact le_abs.2 (Or.inl (h2 h.le))
      · exact le_abs.2 (Or.inr (by linarith [h3 (by linarith)]))
  refine ⟨Φ N, hu, fun p z hz => ?_, h1, fun a b hb => ?_⟩
  · simpa only [hlast] using hs p z (by rwa [hlast])
  · have e : ∀ j, γ j (a, b) = γ j (a, 2) := fun j => by
      simp only [hγ, clampHeight]
      rw [blend_of_ge (show (1 : ℝ) ≤ b / 2 by linarith),
        blend_of_ge (show (1 : ℝ) ≤ 2 / 2 by norm_num)]
    simp only [hΦdef, e]

end FloerAnalysis.Orientation
