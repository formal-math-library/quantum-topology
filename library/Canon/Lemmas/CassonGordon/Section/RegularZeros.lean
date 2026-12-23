/-
Complex functions with regular zeros, from Sard's theorem for real functions applied twice.
-/
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Complex functions with regular zeros

A smooth complex function `f` on a manifold without boundary has arbitrarily small constants `c`
such that the differential of `f` is onto at the zeros of `f + c` in a given compact set.  First
the real part is made to have a regular level; near a point of this level the level is the image
of a slice of a chart in which the real part is a coordinate, and the imaginary part is then made
regular on each of finitely many slices, both times by Sard's theorem for real functions.

Regularity of the zeros on a compact set is stable, so constants can be chosen one after the
other for finitely many functions which are equal to `1` on open sets.

## Main results

* `Manifold.exists_norm_lt_forall_surjective_mfderiv`: a small regular value of a complex
  function.
* `Manifold.eventually_forall_surjective_mfderiv`: stability of regular zeros.
* `Manifold.exists_forall_surjective_mfderiv_of_plateaus`: regular zeros on a finite union of
  plateaus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [IsManifold I ∞ N] [FiniteDimensional ℝ E] in
/-- The differential of a complex function at `x`, read in the chart at `x`. -/
theorem surjective_fderiv_comp_extChartAt_symm_of_surjective_mfderiv {f : N → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {x : N} (h : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) :
    Surjective (fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
  have hm : MDifferentiableAt I 𝓘(ℝ, ℂ) f x := hf.mdifferentiableAt (by simp)
  rw [hm.mfderiv, fderivWithin_of_mem_nhds (by simp [I.range_eq_univ])] at h
  have hw : writtenInExtChartAt I 𝓘(ℝ, ℂ) x f = f ∘ (extChartAt I x).symm := by
    ext z
    simp only [writtenInExtChartAt, extChartAt, mfld_simps]
    rfl
  rw [hw] at h
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- If a function read through the inverse of a chart has surjective derivative, the function
has surjective differential. -/
theorem surjective_mfderiv_of_surjective_fderiv_comp {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {φ : W → N} {z : W}
    (hφ : MDifferentiableAt 𝓘(ℝ, W) I φ z) (h : Surjective (fderiv ℝ (f ∘ φ) z)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) f (φ z)) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp z (hf.mdifferentiableAt (by simp)) hφ] at h
  exact Surjective.of_comp h

/-- A pair of real derivatives is onto the plane when the second is not zero on the kernel of the
first, which is not zero. -/
theorem surjective_of_re_im {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) {v w : V} (hv : (L v).re = 1) (hw : (L w).re = 0) (hw' : (L w).im ≠ 0) :
    Surjective L := by
  intro z
  refine ⟨z.re • v + ((z.im - z.re * (L v).im) / (L w).im) • w, Complex.ext ?_ ?_⟩
  · simp [hv, hw]
  · simp only [map_add, map_smul, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    ring

/-- **A small regular value of a complex function.**  For a smooth complex function `f` and a
compact set `K` there are arbitrarily small constants `c` such that the differential of `f` is
onto at the points of `K` at which `f + c` vanishes. -/
theorem exists_norm_lt_forall_surjective_mfderiv [SigmaCompactSpace N] {f : N → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {K : Set N} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℂ, ‖c‖ < ε ∧ ∀ x ∈ K, f x + c = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x) := by
  classical
  set u : N → ℝ := fun x => (f x).re with hu
  have huc : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := Complex.reCLM.contMDiff.comp hf
  have hint : ∀ x : N, I.IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  obtain ⟨a, ha, hareg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero hint huc
    (a := -(ε / 2)) (b := ε / 2) (by linarith)
  set L : Set N := K ∩ u ⁻¹' {a} with hL
  have hLc : IsCompact L := hK.inter_right (isClosed_singleton.preimage huc.continuous)
  have hsurj : ∀ x : L, Surjective (mfderiv I 𝓘(ℝ, ℝ) u x) := by
    intro x
    have h0 := hareg x x.2.2
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I (x : N), mfderiv I 𝓘(ℝ, ℝ) u x v ≠ 0 := by
      by_contra hcon
      exact h0 (ContinuousLinearMap.ext fun v => by_contra fun hv => hcon ⟨v, hv⟩)
    intro t
    refine ⟨((show ℝ from t) / (show ℝ from mfderiv I 𝓘(ℝ, ℝ) u x v)) • v, ?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ (show ℝ from t) hv
  choose P e hpe hes heu hev he hei using fun x : L => exists_submersionChart huc (hsurj x)
  obtain ⟨t, ht⟩ := hLc.elim_nhds_subcover' (fun x hx => (e ⟨x, hx⟩).source)
    fun x hx => (e ⟨x, hx⟩).open_source.mem_nhds (hpe ⟨x, hx⟩)
  -- the imaginary part on the slices
  let W : L → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ))) :=
    fun x => {w | (w, a) ∈ (e x).target}
  let g : L → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ)) → ℝ :=
    fun x w => (f ((e x).symm (w, a))).im
  have hWo : ∀ x, IsOpen (W x) := fun x => (e x).open_target.preimage (by fun_prop)
  have hge : ∀ x, ContDiffOn ℝ ∞ (f ∘ (e x).symm) (e x).target := fun x =>
    (hf.comp_contMDiffOn (hei x)).contDiffOn
  have hg : ∀ x, ContDiffOn ℝ ∞ (g x) (W x) := fun x =>
    Complex.imCLM.contDiff.comp_contDiffOn
      ((hge x).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw => hw)
  have hnull : volume (⋃ x ∈ t, g x '' {w | w ∈ W x ∧ fderiv ℝ (g x) w = 0}) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).2 fun x _ =>
      Sard.volume_image_setOf_fderiv_eq_zero (hWo x) (hg x)
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ Ioo (-(ε / 2)) (ε / 2),
      b ∉ ⋃ x ∈ t, g x '' {w | w ∈ W x ∧ fderiv ℝ (g x) w = 0} := by
    refine not_subset.1 fun hsub => ?_
    have h1 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  refine ⟨-((a : ℂ) + b * Complex.I), ?_, fun y hy h0 => ?_⟩
  · rw [norm_neg]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_lt.2 ha, abs_lt.2 hb]
  · have hfy : f y = (a : ℂ) + b * Complex.I := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h0
    have hyu : u y = a := by simp [hu, hfy]
    obtain ⟨x, hx, hys⟩ := mem_iUnion₂.1 (ht (show y ∈ L from ⟨hy, hyu⟩))
    set w := P x (extChartAt I (x : N) y) with hw
    have hey : e x y = (w, a) := by
      rw [hev x y hys]
      exact Prod.ext rfl hyu
    have hwW : w ∈ W x := by
      show (w, a) ∈ (e x).target
      rw [← hey]
      exact (e x).map_source hys
    have hsymm : (e x).symm (w, a) = y := by rw [← hey]; exact (e x).left_inv hys
    have hgw : g x w = b := by simp [g, hsymm, hfy]
    have hd : fderiv ℝ (g x) w ≠ 0 := fun hd =>
      hbn (mem_iUnion₂.2 ⟨x, hx, w, ⟨hwW, hd⟩, hgw⟩)
    -- the derivative of `f` read in the chart
    set D := fderiv ℝ (f ∘ (e x).symm) (w, a) with hD
    have hfd : HasFDerivAt (f ∘ (e x).symm) D (w, a) :=
      (((hge x).contDiffAt ((e x).open_target.mem_nhds hwW)).differentiableAt
        (by simp)).hasFDerivAt
    have hre : (Complex.reCLM : ℂ →L[ℝ] ℝ).comp D = ContinuousLinearMap.snd ℝ _ ℝ := by
      refine HasFDerivAt.unique (Complex.reCLM.hasFDerivAt.comp (w, a) hfd)
        (hasFDerivAt_snd.congr_of_eventuallyEq ?_)
      filter_upwards [(e x).open_target.mem_nhds hwW] with q hq
      have h1 := hev x _ ((e x).map_target hq)
      rw [(e x).right_inv hq] at h1
      exact (congrArg Prod.snd h1).symm
    obtain ⟨k, hk⟩ : ∃ k, fderiv ℝ (g x) w k ≠ 0 := by
      by_contra hcon
      exact hd (ContinuousLinearMap.ext fun k => by_contra fun hk => hcon ⟨k, hk⟩)
    have him : fderiv ℝ (g x) w k = (D (k, 0)).im := by
      have h2 : HasFDerivAt (fun w' => (w', a))
          ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ)) w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const a w)
      have h3 : HasFDerivAt (fun w' => (f ∘ (e x).symm) (w', a))
          (D.comp ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ))) w := hfd.comp w h2
      have h1 : HasFDerivAt (g x) (Complex.imCLM.comp (D.comp
          ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ)))) w :=
        Complex.imCLM.hasFDerivAt.comp w h3
      rw [h1.fderiv]
      rfl
    have hreD : ∀ q, (D q).re = q.2 := fun q => congrArg (fun T => T q) hre
    have hsurjD : Surjective D :=
      surjective_of_re_im D (v := (0, 1)) (w := (k, 0)) (hreD _) (hreD _) (him ▸ hk)
    rw [← hsymm]
    exact surjective_mfderiv_of_surjective_fderiv_comp hf
      ((((hei x).contMDiffAt ((e x).open_target.mem_nhds hwW))).mdifferentiableAt (by simp))
      hsurjD

omit [FiniteDimensional ℝ E] in
/-- **Regular zeros are stable.**  If the differential of `f` is onto at its zeros in a compact
set, the same holds for `f + c ψ` for all small `c`. -/
theorem eventually_forall_surjective_mfderiv {f ψ : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hψ : ContMDiff I 𝓘(ℝ, ℂ) ∞ ψ) {Q : Set N} (hQ : IsCompact Q)
    (h : ∀ x ∈ Q, f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) :
    ∀ᶠ c in 𝓝 (0 : ℂ), ∀ x ∈ Q, f x + c * ψ x = 0 →
      Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f y + c * ψ y) x) := by
  refine hQ.eventually_forall_of_forall_eventually fun x hx => ?_
  by_cases h0 : f x = 0
  · have hD := surjective_fderiv_comp_extChartAt_symm_of_surjective_mfderiv hf (h x hx h0)
    set χ := extChartAt I x with hχ
    set S := fderiv ℝ (f ∘ χ.symm) (χ x) with hS
    obtain ⟨R, hR⟩ := S.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
    have hfon : ContDiffOn ℝ ∞ (f ∘ χ.symm) χ.target :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    have hψon : ContDiffOn ℝ ∞ (ψ ∘ χ.symm) χ.target :=
      (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    have hto : IsOpen χ.target := isOpen_extChartAt_target x
    -- derivatives near the point, followed by the right inverse
    let T : ℂ × N → (ℂ →L[ℝ] ℂ) := fun p =>
      (fderiv ℝ (f ∘ χ.symm) (χ p.2) + p.1 • fderiv ℝ (ψ ∘ χ.symm) (χ p.2)).comp R
    have hcont : ContinuousAt T (0, x) := by
      have hc : ContinuousAt (fun p : ℂ × N => χ p.2) (0, x) :=
        (continuousAt_extChartAt x).comp_of_eq continuousAt_snd rfl
      have h1 := ((hfon.continuousOn_fderiv_of_isOpen hto (by simp)).continuousAt
        (hto.mem_nhds (mem_extChartAt_target x))).comp_of_eq hc rfl
      have h2 := ((hψon.continuousOn_fderiv_of_isOpen hto (by simp)).continuousAt
        (hto.mem_nhds (mem_extChartAt_target x))).comp_of_eq hc rfl
      exact ((ContinuousLinearMap.compL ℝ ℂ E ℂ).flip R).continuous.continuousAt.comp
        (h1.add (continuousAt_fst.smul h2))
    have hT0 : IsUnit (T (0, x)) := by
      have : T (0, x) = 1 := by
        refine ContinuousLinearMap.ext fun z => ?_
        simpa [T, S] using congrArg (fun A : ℂ →L[ℝ] ℂ => A z) hR
      rw [this]
      exact isUnit_one
    have hev : ∀ᶠ p in 𝓝 ((0 : ℂ), x), IsUnit (T p) :=
      hcont.eventually (Units.isOpen.mem_nhds hT0)
    have hsrc : ∀ᶠ p in 𝓝 ((0 : ℂ), x), p.2 ∈ χ.source :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x)
    filter_upwards [hev, hsrc] with ⟨c, y⟩ hu hys _
    have hyt : χ y ∈ χ.target := χ.map_source hys
    have hfy := ((hfon.contDiffAt (hto.mem_nhds hyt)).differentiableAt (by simp))
    have hψy := ((hψon.contDiffAt (hto.mem_nhds hyt)).differentiableAt (by simp))
    have hsum : fderiv ℝ ((fun y => f y + c * ψ y) ∘ χ.symm) (χ y) =
        fderiv ℝ (f ∘ χ.symm) (χ y) + c • fderiv ℝ (ψ ∘ χ.symm) (χ y) := by
      have e : (fun y => f y + c * ψ y) ∘ χ.symm =
          fun z => (f ∘ χ.symm) z + c • (ψ ∘ χ.symm) z := rfl
      rw [e, fderiv_fun_add hfy (hψy.fun_const_smul c), fderiv_fun_const_smul hψy]
    have hsurj : Surjective (fderiv ℝ ((fun y => f y + c * ψ y) ∘ χ.symm) (χ y)) := by
      obtain ⟨U, hU⟩ := hu
      intro z
      refine ⟨R ((↑U⁻¹ : ℂ →L[ℝ] ℂ) z), ?_⟩
      rw [hsum]
      have h1 := congrArg (fun A : ℂ →L[ℝ] ℂ => A z) U.mul_inv
      rw [hU] at h1
      exact h1
    have := surjective_mfderiv_of_surjective_fderiv_comp
      (f := fun y => f y + c * ψ y) (hf.add ((ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hψ))
      (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        (hto.mem_nhds hyt)).mdifferentiableAt (by simp)) hsurj
    rwa [χ.left_inv hys] at this
  · have hc : Continuous fun p : ℂ × N => f p.2 + p.1 * ψ p.2 :=
      (hf.continuous.comp continuous_snd).add
        (continuous_fst.mul (hψ.continuous.comp continuous_snd))
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (show f x + (0 : ℂ) * ψ x ≠ 0 by simpa using h0))] with p hp hp0
    exact absurd hp0 hp

/-- **Regular zeros on finitely many plateaus.**  Let `f` be a smooth complex function and
`ψ i` finitely many smooth functions, each equal to `1` on an open set `U i` that contains a
compact set `T i`.  There are coefficients of norm less than `δ` such that the differential of
`f + ∑ cᵢ ψᵢ` is onto at its zeros in the sets `T i`. -/
theorem exists_forall_surjective_mfderiv_of_plateaus [SigmaCompactSpace N] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    {ψ : ι → N → ℂ} (hψ : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (ψ i)) {T U : ι → Set N}
    (hU : ∀ i, IsOpen (U i)) (hTU : ∀ i, T i ⊆ U i) (hψU : ∀ i, ∀ y ∈ U i, ψ i y = 1)
    (hT : ∀ i, IsCompact (T i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ < δ) ∧ ∀ i ∈ s, ∀ y ∈ T i, f y + ∑ j ∈ s, c j * ψ j y = 0 →
      Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f y + ∑ j ∈ s, c j * ψ j y) y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => by rw [norm_zero]; exact hδ,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hreg⟩ := ih
    set g : N → ℂ := fun y => f y + ∑ j ∈ s, c j * ψ j y with hg'
    have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g :=
      hf.add (contMDiff_finsetSum fun j _ => (ContinuousLinearMap.mul ℝ ℂ (c j)).contMDiff.comp (hψ j))
    obtain ⟨η, hη, hstab⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_forall_surjective_mfderiv hg (hψ a) (s.isCompact_biUnion fun i _ => hT i)
        fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
          exact hreg i hi x hxi)
    obtain ⟨v, hv, hvreg⟩ := exists_norm_lt_forall_surjective_mfderiv hg (hT a)
      (lt_min hδ hη)
    have hfun : (fun y => f y + ∑ j ∈ insert a s, update c a v j * ψ j y) =
        fun y => g y + v * ψ a y := by
      funext y
      rw [Finset.sum_insert ha, update_self, Finset.sum_congr rfl fun j hj =>
        show update c a v j * ψ j y = c j * ψ j y by
          rw [update_of_ne fun h : j = a => ha (h ▸ hj)]]
      ring
    refine ⟨update c a v, fun i => ?_, fun i hi y hy h0 => ?_⟩
    · rcases eq_or_ne i a with rfl | hia
      · rw [update_self]; exact hv.trans_le (min_le_left _ _)
      · rw [update_of_ne hia]; exact hc i
    · rw [hfun]
      have h0' : g y + v * ψ a y = 0 := (congrFun hfun y).symm.trans h0
      rcases Finset.mem_insert.1 hi with rfl | his
      · have heq : (fun y => g y + v * ψ i y) =ᶠ[𝓝 y] fun y => g y + v := by
          filter_upwards [(hU i).mem_nhds (hTU i hy)] with z hz
          rw [hψU i z hz, mul_one]
        rw [hψU i y (hTU i hy), mul_one] at h0'
        rw [heq.mfderiv_eq]
        intro z
        obtain ⟨q, hq⟩ := hvreg y hy h0' z
        refine ⟨q, ?_⟩
        have hd := ((hg.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℂ) g y)
          |>.hasMFDerivAt.add (hasMFDerivAt_const v y)).mfderiv
        rw [show (fun y => g y + v) = g + fun _ => v from rfl, hd]
        show (show ℂ from mfderiv I 𝓘(ℝ, ℂ) g y q) + 0 = z
        rw [add_zero]
        exact hq
      · exact hstab v (mem_ball_zero_iff.2 (hv.trans_le (min_le_right _ _))) y
          (mem_iUnion₂.2 ⟨i, his, hy⟩) h0'

end Manifold
