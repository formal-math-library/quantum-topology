/-
The Dirichlet integral of a sum over the points of a holomorphic curve in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sums over the points of a curve

For a function `ψ` on a surface supported in one chart of the maximal atlas and a map `u` of the plane into a
symmetric product whose points in the support move holomorphically, the others arbitrarily, the
Dirichlet integral of `z ↦ ∑ ψ` over the points of `u z` is at most `d k` times that of `ψ` in the
chart,
where `k` bounds the preimages of the divisors of the points of the chart.  So a bump of the
logarithm of a long annulus gives a function of small Dirichlet integral.

## Main definitions

* `FloerAnalysis.pointSum ψ`: the sum of `ψ` over an unordered tuple.
* `FloerAnalysis.sqGrad f`: the square of the gradient of a function on the plane.

## Main results

* `FloerAnalysis.lintegral_sqGrad_pointSum_le`: the bound.
-/

open MeasureTheory Set Function Filter SymmetricProductSpace
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The square of the gradient of a function on the complex plane. -/
def sqGrad (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z Complex.I ^ 2

/-- The square of the gradient is not negative. -/
theorem sqGrad_nonneg (f : ℂ → ℝ) (z : ℂ) : 0 ≤ sqGrad f z := by
  unfold sqGrad; positivity

/-- The square of the gradient of a composite with a holomorphic map. -/
theorem sqGrad_comp {f : ℂ → ℝ} {h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (h z))
    (hh : DifferentiableAt ℂ h z) :
    sqGrad (f ∘ h) z = sqGrad f (h z) * |(fderiv ℝ h z).det| := by
  set a := deriv h z with ha
  have hL : fderiv ℝ h z = (ContinuousLinearMap.mul ℝ ℂ) a := by
    rw [hh.fderiv_restrictScalars ℝ]
    ext v
    simp [ha, ← toSpanSingleton_deriv, mul_comm]
  have hdet : ((ContinuousLinearMap.mul ℝ ℂ) a).det = a.re * a.re + a.im * a.im := by
    rw [det_eq_im_conj_mul]
    simp [Complex.mul_im]
  rw [sqGrad, sqGrad, fderiv_comp z hf (hh.restrictScalars ℝ), hL, hdet,
    abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  have hsplit : ∀ w : ℂ, fderiv ℝ f (h z) w =
      w.re * fderiv ℝ f (h z) 1 + w.im * fderiv ℝ f (h z) Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [hsplit (a * 1), hsplit (a * Complex.I)]
  simp
  ring

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum of a function over the points of an unordered tuple. -/
def pointSum (ψ : S → ℝ) (x : SymmetricProductSpace S d) : ℝ :=
  ((points x).map ψ).sum

/-- The sum over an ordered representative. -/
theorem pointSum_mk (ψ : S → ℝ) (p : Fin d → S) : pointSum ψ (mk p) = ∑ k, ψ (p k) := by
  rw [pointSum, points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The sum over the points is continuous. -/
theorem continuous_pointSum {ψ : S → ℝ} (hψ : Continuous ψ) :
    Continuous (pointSum ψ : SymmetricProductSpace S d → ℝ) := by
  rw [isQuotientMap_mk.continuous_iff]
  simp only [comp_def, pointSum_mk]
  fun_prop

/-- A tuple without a point in the support has sum zero. -/
theorem pointSum_eq_zero {ψ : S → ℝ} {x : SymmetricProductSpace S d}
    (h : ∀ p ∈ points x, ψ p = 0) : pointSum ψ x = 0 :=
  Multiset.sum_eq_zero fun a ha => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
    exact h p hp

/-- For a non-negative function one point is below the sum. -/
theorem le_pointSum {ψ : S → ℝ} (hψ : ∀ q, 0 ≤ ψ q) {x : SymmetricProductSpace S d} {p : S}
    (hp : p ∈ points x) : ψ p ≤ pointSum ψ x :=
  Multiset.single_le_sum (fun a ha => by
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 ha
    exact hψ q) _ (Multiset.mem_map_of_mem ψ hp)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {u : ℂ → SymmetricProductSpace S d}
  {W : Set ℂ} {P : ℂ → Fin d → S} {z : ℂ}

/-- Where the curve satisfies the Cauchy-Riemann equations the entries of a lift are complex
differentiable in every chart. -/
theorem IsLocalLift.differentiableAt_chart (hP : IsLocalLift u W P) (hz : z ∈ W)
    (hCR : planeDeriv u z Complex.I = Complex.I • planeDeriv u z 1) (k : Fin d)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : P z k ∈ φ.source) :
    DifferentiableAt ℂ (fun w => φ (P w k)) z := by
  obtain ⟨-, hinj, hmd, hd⟩ := hP.2 z hz
  have hL : (fun k => derivAt (fun z => P z k) z Complex.I) =
      Complex.I • fun k => derivAt (fun z => P z k) z 1 := by
    refine (bijective_mkDeriv hinj).1 ?_
    rw [mkDeriv_smul_I, hd, hd, hCR]
  set e := chartAt ℂ (P z k) with he
  set L := derivAt (fun z => P z k) z
  have hf := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp (hmd k) (L := L) rfl
  have hg : DifferentiableAt ℂ (fun w => e (P w k)) z :=
    differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hf.differentiableAt, by rw [hf.fderiv]; exact congrFun hL k⟩
  have hT : DifferentiableAt ℂ (φ ∘ e.symm) (e (P z k)) :=
    (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (P z k)) hφ
      (mem_chart_source ℂ _) hc).1
  refine (hT.comp z hg).congr_of_eventuallyEq ?_
  filter_upwards [(hmd k).continuousAt.eventually
    (e.open_source.mem_nhds (mem_chart_source ℂ _))] with w hw
  exact congrArg φ (e.left_inv hw).symm

omit [RiemannSurface S] [Nonempty S] in
/-- A chart of the maximal atlas and its inverse are differentiable over the reals. -/
theorem mdifferentiable_real_of_mem_maximalAtlas {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
  ⟨fun q hq =>
    (⟨((contMDiffOn_of_mem_maximalAtlas hφ q hq).mdifferentiableWithinAt (by simp)).1,
      ((contMDiffOn_of_mem_maximalAtlas hφ q hq).mdifferentiableWithinAt (by simp)).2.restrictScalars
        ℝ⟩ : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ φ.source q),
    fun q hq =>
    (⟨((contMDiffOn_symm_of_mem_maximalAtlas hφ q hq).mdifferentiableWithinAt (by simp)).1,
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ q hq).mdifferentiableWithinAt
        (by simp)).2.restrictScalars ℝ⟩ :
      MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm φ.target q)⟩

variable {ψ : S → ℝ} {U : Set S} {φ : OpenPartialHomeomorph S ℂ}
  (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
include hφ

/-- At a point of a lift the square of the gradient of the sum is at most `d` times the sum of
those of the entries, each of which is that of `ψ` in the chart times the Jacobian. -/
theorem sqGrad_pointSum_le (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψU : tsupport ψ ⊆ U)
    (hUc : U ⊆ φ.source) (hP : IsLocalLift u W P) (hz : z ∈ W)
    (hhol : ∀ k, P z k ∈ U → DifferentiableAt ℂ (fun w => φ (P w k)) z) :
    ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z) ≤
      ∑ k, (d : ℝ≥0∞) * ({w | P w k ∈ U}.indicator (fun w =>
        ENNReal.ofReal |(fderiv ℝ (fun y => φ (P y k)) w).det| *
          ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) (φ (P w k)))) z) := by
  obtain ⟨-, -, hmd, -⟩ := hP.2 z hz
  set f : Fin d → ℂ → ℝ := fun k w => ψ (P w k)
  set b : Fin d → ℝ := fun k => sqGrad (f k) z
  have hfd : ∀ k, DifferentiableAt ℝ (f k) z := fun k =>
    mdifferentiableAt_iff_differentiableAt.1
      ((hψ.contMDiffAt.mdifferentiableAt (by simp)).comp z (hmd k))
  have hev : (fun w => pointSum ψ (u w)) =ᶠ[𝓝 z] fun w => ∑ k, f k w := by
    filter_upwards [hP.1.mem_nhds hz] with w hw
    rw [← (hP.2 w hw).1, pointSum_mk]
  have hsum : HasFDerivAt (fun w => ∑ k, f k w) (∑ k, fderiv ℝ (f k) z) z :=
    HasFDerivAt.fun_sum fun k _ => (hfd k).hasFDerivAt
  have hle : sqGrad (fun w => pointSum ψ (u w)) z ≤ ∑ k, (d : ℝ) * b k := by
    rw [sqGrad, hev.fderiv_eq, hsum.fderiv, sum_apply, sum_apply, ← Finset.mul_sum]
    simp only [b, sqGrad, Finset.sum_add_distrib, mul_add]
    refine add_le_add ((sq_sum_le_card_mul_sum_sq).trans_eq ?_)
      ((sq_sum_le_card_mul_sum_sq).trans_eq ?_) <;> simp
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg d.cast_nonneg (sqGrad_nonneg _ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_mul d.cast_nonneg, ENNReal.ofReal_natCast]
  refine mul_le_mul' le_rfl ?_
  by_cases hkU : P z k ∈ U
  · rw [indicator_of_mem (show z ∈ {w | P w k ∈ U} from hkU)]
    have hsrc : ∀ᶠ w in 𝓝 z, P w k ∈ φ.source :=
      (hmd k).continuousAt.eventually (φ.open_source.mem_nhds (hUc hkU))
    have hev' : f k =ᶠ[𝓝 z] (ψ ∘ φ.symm) ∘ fun w => φ (P w k) :=
      hsrc.mono fun w hw => congrArg ψ (φ.left_inv hw).symm
    have hψd : DifferentiableAt ℝ (ψ ∘ φ.symm) (φ (P z k)) :=
      mdifferentiableAt_iff_differentiableAt.1 ((hψ.contMDiffAt.mdifferentiableAt (by simp)).comp _
        ((mdifferentiable_real_of_mem_maximalAtlas hφ).mdifferentiableAt_symm
          (φ.map_source (hUc hkU))))
    change ENNReal.ofReal (sqGrad (f k) z) ≤ _
    rw [sqGrad, hev'.fderiv_eq, ← sqGrad, sqGrad_comp hψd (hhol k hkU), mul_comm,
      ENNReal.ofReal_mul (abs_nonneg _)]
  · have h0 : f k =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(hmd k).continuousAt.eventually ((isClosed_tsupport ψ).isOpen_compl.mem_nhds
        fun h => hkU (hψU h))] with w hw
      exact image_eq_zero_of_notMem_tsupport (f := ψ) hw
    simp [sqGrad, h0.fderiv_eq]

/-- **The bound.**  If `ψ` has its support in the open set `U` of one chart, the entries in `U` of
the lifts of `u` are complex differentiable in it and at most `k` points of `Ω` go to the divisor
of each point of `U`, then the Dirichlet integral of the sum of `ψ` over the points of `u` is at most `d k`
times that of `ψ` in the chart. -/
theorem lintegral_sqGrad_pointSum_le (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hU : IsOpen U)
    (hψU : tsupport ψ ⊆ U) (hUc : U ⊆ φ.source) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u Ω)
    (hhol : ∀ (W : Set ℂ) (P : ℂ → Fin d → S), IsLocalLift u W P → ∀ z ∈ W ∩ Ω, ∀ k,
      P z k ∈ U → DifferentiableAt ℂ (fun w => φ (P w k)) z)
    (hdiag : {z ∈ Ω | ¬ (points (u z)).Nodup}.Countable) {k : ℕ}
    (hcount : ∀ q ∈ U, {z ∈ Ω | q ∈ points (u z)}.encard ≤ k) :
    ∫⁻ z in Ω, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z) ≤
      d * k * ∫⁻ y in φ '' U,
        ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) := by
  classical
  set Z : Set ℂ := {z ∈ Ω | ¬ (points (u z)).Nodup} with hZ
  obtain ⟨W, P, hWP, hcover⟩ := exists_countable_lifts (u := u) (T := Ω \ Z) fun z hz =>
    exists_isLocalLift hΩ hu hz.1 (not_not.1 fun hn => hz.2 ⟨hz.1, hn⟩)
  set E : ℕ → Set ℂ := fun n => disjointed W n ∩ (Ω \ Z) with hE
  have hEW : ∀ n, E n ⊆ W n := fun n z hz => disjointed_subset W n hz.1
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (MeasurableSet.disjointed (fun i => (hWP i).1.measurableSet) n).inter
      (hΩ.measurableSet.diff hdiag.measurableSet)
  have hEd : Pairwise (Disjoint on E) := fun i i' hi =>
    (disjoint_disjointed W hi).mono inter_subset_left inter_subset_left
  have hEU : (⋃ n, E n) = Ω \ Z := by
    rw [hE, ← iUnion_inter, iUnion_disjointed, inter_eq_right]
    exact hcover
  set g : ℂ → ℝ≥0∞ := (φ '' U).indicator fun y =>
    ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) with hg
  have hopen : IsOpen (φ '' U) := φ.isOpen_image_of_subset_source hU hUc
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp
    (((measurable_fderiv_apply_const ℝ _ 1).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ _ Complex.I).pow_const 2))).indicator hopen.measurableSet
  set s : ℕ × Fin d → Set ℂ := fun a => {z ∈ E a.1 | P a.1 z a.2 ∈ U} with hs
  set h : ℕ × Fin d → ℂ → ℂ := fun a z => φ (P a.1 z a.2) with hh
  have hsm : ∀ a, MeasurableSet (s a) := fun a => by
    have hc : ContinuousOn (fun z => P a.1 z a.2) (W a.1) := fun z hz =>
      ((hWP a.1).2 z hz).2.2.1 a.2 |>.continuousAt.continuousWithinAt
    have he : s a = E a.1 ∩ (W a.1 ∩ (fun z => P a.1 z a.2) ⁻¹' U) := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hEW _ hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    rw [he]
    exact (hEm _).inter (hc.isOpen_inter_preimage (hWP _).1 hU).measurableSet
  have hd : ∀ a, ∀ z ∈ s a, HasFDerivAt (h a) (fderiv ℝ (h a) z) z := fun a z hz =>
    (mdifferentiableAt_iff_differentiableAt.1
      (((mdifferentiable_real_of_mem_maximalAtlas hφ).mdifferentiableAt (hUc hz.2)).comp z
        (((hWP a.1).2 z (hEW _ hz.1)).2.2.1 a.2))).hasFDerivAt
  have hd' : ∀ a, ∀ z ∈ s a, HasFDerivWithinAt (h a) (fderiv ℝ (h a) z) (s a) z :=
    fun a z hz => (hd a z hz).hasFDerivWithinAt
  have hEint : ∀ n, ∫⁻ z in E n, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z) ≤
      ∑ j : Fin d, (d : ℝ≥0∞) * ∫⁻ y, ((s (n, j) ∩ h (n, j) ⁻¹' {y}).encard : ℝ≥0∞) * g y := by
    intro n
    set F : Fin d → ℂ → ℝ≥0∞ := fun j z =>
      ENNReal.ofReal |(fderiv ℝ (h (n, j)) z).det| * g (h (n, j) z)
    have hFm : ∀ j, AEMeasurable ((s (n, j)).indicator (F j)) (volume.restrict (E n)) := fun j =>
      ((aemeasurable_indicator_iff (hsm _)).2
        ((ENNReal.measurable_ofReal.comp (measurable_norm.comp
          (ContinuousLinearMap.continuous_det.measurable.comp
            (measurable_fderiv ℝ (h (n, j)))))).aemeasurable.mul
          (hgm.comp_aemeasurable (ContinuousOn.aemeasurable (fun z hz =>
            (hd (n, j) z hz).continuousAt.continuousWithinAt) (hsm _))))).restrict
    calc ∫⁻ z in E n, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z)
        ≤ ∫⁻ z in E n, ∑ j : Fin d, (d : ℝ≥0∞) * (s (n, j)).indicator (F j) z := by
          refine setLIntegral_mono' (hEm n) fun z hz => ?_
          refine (sqGrad_pointSum_le hφ hψ hψU hUc (hWP n) (hEW n hz)
            (hhol _ _ (hWP n) z ⟨hEW n hz, hz.2.1⟩)).trans (Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl ?_)
          by_cases hj : P n z j ∈ U
          · rw [indicator_of_mem (show z ∈ {w | P n w j ∈ U} from hj),
              indicator_of_mem (show z ∈ s (n, j) from ⟨hz, hj⟩)]
            simp only [F, hg, hh, indicator_of_mem (mem_image_of_mem φ hj)]
            rfl
          · simp [indicator_of_notMem (show z ∉ {w | P n w j ∈ U} from hj)]
      _ = ∑ j : Fin d, (d : ℝ≥0∞) * ∫⁻ z in s (n, j), F j z := by
          rw [lintegral_finsetSum' _ fun j _ => (hFm j).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_const_mul'' _ (hFm j), lintegral_indicator (hsm _),
            Measure.restrict_restrict (hsm _),
            inter_eq_left.2 fun z (hz : z ∈ s (n, j)) => hz.1]
      _ = _ := Finset.sum_congr rfl fun j _ => congrArg _
          (lintegral_abs_det_mul_eq_lintegral_encard_mul volume (hsm _) (hd' (n, j)) hgm)
  have hcountg : ∀ y, (∑' a, ((s a ∩ h a ⁻¹' {y}).encard : ℝ≥0∞)) * g y ≤ (k : ℝ≥0∞) * g y := by
    intro y
    by_cases hy : y ∈ φ '' U
    swap
    · simp [hg, indicator_of_notMem hy]
    obtain ⟨q, hq, rfl⟩ := hy
    refine mul_le_mul' ?_ le_rfl
    set T : ℕ × Fin d → Set ℂ := fun a => s a ∩ h a ⁻¹' {φ q}
    have hmem : ∀ a, ∀ z ∈ T a, P a.1 z a.2 = q := fun a z hz =>
      φ.injOn (hUc hz.1.2) (hUc hq) hz.2
    have hdisj : Pairwise (Disjoint on T) := by
      rintro ⟨n, j⟩ ⟨n', j'⟩ hne
      refine Set.disjoint_left.2 fun z hz hz' => hne ?_
      obtain rfl : n = n' := by_contra fun hn => Set.disjoint_left.1 (hEd hn) hz.1.1 hz'.1.1
      exact Prod.ext rfl (((hWP n).2 z (hEW n hz.1.1)).2.1
        ((hmem _ z hz).trans (hmem _ z hz').symm))
    rw [← encard_iUnion_eq_tsum hdisj]
    refine le_trans (ENat.toENNReal_mono ((encard_le_encard ?_).trans (hcount q hq))) (by simp)
    rintro z hz
    obtain ⟨a, hz⟩ := mem_iUnion.1 hz
    exact ⟨hz.1.1.2.1, (((hWP a.1).2 z (hEW _ hz.1.1)).1) ▸ mem_points_mk.2 ⟨a.2, hmem a z hz⟩⟩
  calc ∫⁻ z in Ω, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z)
      = ∫⁻ z in ⋃ n, E n, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z) := by
        rw [hEU]
        exact setLIntegral_congr (sdiff_null_ae_eq_self (hdiag.measure_zero _)).symm
    _ = ∑' n, ∫⁻ z in E n, ENNReal.ofReal (sqGrad (fun w => pointSum ψ (u w)) z) :=
        lintegral_iUnion hEm hEd _
    _ ≤ ∑' (n) (j : Fin d), (d : ℝ≥0∞) *
          ∫⁻ y, ((s (n, j) ∩ h (n, j) ⁻¹' {y}).encard : ℝ≥0∞) * g y :=
        ENNReal.tsum_le_tsum fun n => (hEint n).trans_eq (tsum_fintype _).symm
    _ = d * ∫⁻ y, (∑' a, ((s a ∩ h a ⁻¹' {y}).encard : ℝ≥0∞)) * g y := by
        rw [← ENNReal.tsum_prod' (f := fun a : ℕ × Fin d => (d : ℝ≥0∞) *
          ∫⁻ y, ((s a ∩ h a ⁻¹' {y}).encard : ℝ≥0∞) * g y), ENNReal.tsum_mul_left,
          ← lintegral_tsum (f := fun a y => ((s a ∩ h a ⁻¹' {y}).encard : ℝ≥0∞) * g y) fun a =>
            (aemeasurable_encard_preimage volume (hsm a) (hd' a)).mul hgm.aemeasurable]
        simp only [ENNReal.tsum_mul_right]
    _ ≤ d * ∫⁻ y, (k : ℝ≥0∞) * g y := mul_le_mul' le_rfl (lintegral_mono hcountg)
    _ = _ := by
        rw [lintegral_const_mul _ hgm, hg, lintegral_indicator hopen.measurableSet, mul_assoc]

end FloerAnalysis
