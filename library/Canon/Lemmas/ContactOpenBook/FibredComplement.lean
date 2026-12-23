/-
A field that turns the argument of a complex function fibres the complement of its zeros.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold3.CircleFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fibration by the argument

Let `s : M → ℂ` be smooth with regular zeros on a closed manifold and `X` a vector field with
`c ‖s‖ ^ 2 ≤ Im (conj s * ds X)` for some `c > 0`.  Then `ds X` vanishes with `s`, to first order,
so the flow of `X` keeps the zeros; off them it turns the argument at a rate at least `c`, and
after the change of time to the angle it shows that the argument is a fibre bundle.

* `ContactOpenBook.exists_isFiberBundle_arg`: the fibre bundle.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Function Filter

noncomputable section

namespace ContactOpenBook

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiff_mfderiv_field {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x)) := by
  have h := (hs.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  have h1 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp h
  rw [show chartedSpaceSelf (ModelProd ℂ ℂ) = prodChartedSpace ℂ ℂ ℂ ℂ from
    chartedSpaceSelf_prod.symm] at h1
  exact contMDiff_snd.comp h1

/-- A field that turns the argument forward kills a function at its regular zeros. -/
theorem mfderiv_eq_zero_of_turning {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {ψ : M → ℂ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hnonneg : ∀ x, 0 ≤ (conj (s x) * ψ x).im)
    {x : M} (hx : s x = 0) (hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) : ψ x = 0 := by
  set φ := extChartAt (𝓡 3) x
  set u := φ x
  have hu : φ.target ∈ 𝓝 u :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hsymm : φ.symm u = x := extChartAt_to_inv x
  have hF : DifferentiableAt ℝ (s ∘ φ.symm) u :=
    ((contMDiffOn_iff_contDiffOn.1 (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).contDiffAt
      hu).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ (ψ ∘ φ.symm) u :=
    ((contMDiffOn_iff_contDiffOn.1 (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).contDiffAt
      hu).differentiableAt (by simp)
  have hD : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v = fderiv ℝ (s ∘ φ.symm) u v := fun v => by
    rw [((hs x).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, chartAt_self_eq, φ, u]
    rfl
  have hG : HasFDerivAt (fun y => (conj ((s ∘ φ.symm) y) * (ψ ∘ φ.symm) y).im) _ u :=
    Complex.imCLM.hasFDerivAt.comp u
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u hF.hasFDerivAt).mul hP.hasFDerivAt)
  have hmin : IsLocalMin (fun y => (conj ((s ∘ φ.symm) y) * (ψ ∘ φ.symm) y).im) u := by
    refine Eventually.of_forall fun y => ?_
    show (conj (s (φ.symm u)) * ψ (φ.symm u)).im ≤ _
    rw [hsymm, hx, map_zero, zero_mul, Complex.zero_im]
    exact hnonneg _
  have h0 := hmin.hasFDerivAt_eq_zero hG
  have key : ∀ a : ℂ, (conj a * ψ x).im = 0 := fun a => by
    obtain ⟨v, rfl⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ (s ∘ φ.symm) u v = a :=
      (hreg a).imp fun v hv => (hD v).symm.trans hv
    have h := DFunLike.congr_fun h0 v
    simp [comp_def, hsymm, hx] at h
    simpa [comp_def, sub_eq_add_neg, mul_comm] using h
  have h1 := key 1
  have h2 := key Complex.I
  simp at h1 h2
  exact Complex.ext h2 h1

variable [CompactSpace M]

/-- A smooth function that vanishes at the regular zeros of `s` is at most a multiple of `s`. -/
theorem exists_norm_le_mul {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {ψ : M → ℂ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x))
    (hzero : ∀ x, s x = 0 → ψ x = 0) : ∃ C, 0 ≤ C ∧ ∀ x, ‖ψ x‖ ≤ C * ‖s x‖ := by
  set f : Fin 2 → M → ℝ := ![fun x => (s x).re, fun x => (s x).im] with hf
  have hz : ∀ x, x ∈ Manifold.zeroSet f ↔ s x = 0 := fun x => by
    simp [Manifold.zeroSet, hf, Fin.forall_fin_two, Complex.ext_iff]
  have hfs : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f l) := Fin.forall_fin_two.2
    ⟨Complex.reCLM.contMDiff.comp hs, Complex.imCLM.contMDiff.comp hs⟩
  have hreg' : Manifold.IsRegularZeroSet (𝓡 3) 1 f := by
    refine ⟨hfs, fun x _ => BoundarylessManifold.isInteriorPoint, by simp, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x ((hz x).1 hx) (⟨w 0, w 1⟩ : ℂ)
    have hd := (hs x).mdifferentiableAt (by simp)
    refine ⟨v, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ s) x v = w 0
      rw [mfderiv_comp_apply x Complex.reCLM.mdifferentiableAt hd, hv, Complex.reCLM.mfderiv_eq]
      rfl
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ s) x v = w 1
      rw [mfderiv_comp_apply x Complex.imCLM.mdifferentiableAt hd, hv, Complex.imCLM.mfderiv_eq]
      rfl
  have hall : ∀ t : Set M, t ⊆ univ → IsCompact t →
      ∃ C, 0 ≤ C ∧ ∀ x ∈ t, ‖ψ x‖ ≤ C * ‖s x‖ := fun t _ ht => by
    refine ht.induction_on (p := fun t => ∃ C, 0 ≤ C ∧ ∀ x ∈ t, ‖ψ x‖ ≤ C * ‖s x‖)
      ⟨0, le_rfl, by simp⟩ (fun _ _ hst ⟨C, hC, h⟩ => ⟨C, hC, fun x hx => h x (hst hx)⟩) ?_
      fun x _ => ?_
    · rintro s₁ s₂ ⟨C, hC, h⟩ ⟨D, hD, h'⟩
      refine ⟨max C D, hC.trans (le_max_left _ _), fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact (h x hx).trans (by gcongr; exact le_max_left _ _)
      · exact (h' x hx).trans (by gcongr; exact le_max_right _ _)
    rcases eq_or_ne (s x) 0 with hx | hx
    · obtain ⟨d⟩ := hreg'.nonempty_zeroSetChart ⟨x, (hz x).2 hx⟩
      set P : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1) → ℂ := fun q => ψ (d.toFlat.symm q)
      have hPc : ContDiffOn ℝ ∞ P d.toFlat.target :=
        contMDiffOn_iff_contDiffOn.1 (hψ.comp_contMDiffOn d.toFlat.contMDiffOn_invFun)
      set q₀ := d.toFlat x with hq₀
      have hq : q₀ ∈ d.toFlat.target := d.toFlat.map_source d.mem_source
      obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (d.toFlat.open_target.mem_nhds hq)
      obtain ⟨C, hC⟩ := (isCompact_closedBall q₀ ρ).exists_bound_of_continuousOn
        ((hPc.continuousOn_fderiv_of_isOpen d.toFlat.open_target (by simp)).mono hball)
      set W := d.toFlat.source ∩ d.toFlat ⁻¹' Metric.ball q₀ ρ
      have hW : W ∈ 𝓝 x := (d.toFlat.contMDiffOn.continuousOn.isOpen_inter_preimage
        d.toFlat.open_source Metric.isOpen_ball).mem_nhds ⟨d.mem_source, Metric.mem_ball_self hρ⟩
      refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, max C 0, le_max_right _ _, fun y hy => ?_⟩
      set q := d.toFlat y with hqy
      have hqm : q ∈ Metric.closedBall q₀ ρ := Metric.ball_subset_closedBall hy.2
      have hq₀1 : q₀.1 = 0 := by
        rw [hq₀, d.fst_eq x d.mem_source]
        exact funext fun l => (hz x).2 hx l
      have hq0m : ((0 : Fin 2 → ℝ), q.2) ∈ Metric.closedBall q₀ ρ := by
        rw [Metric.mem_closedBall, Prod.dist_eq] at hqm ⊢
        rw [hq₀1, dist_self]
        exact max_le hρ.le ((le_max_right _ _).trans hqm)
      have hlip := (convex_closedBall q₀ ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hzb => (hPc.contDiffAt (d.toFlat.open_target.mem_nhds (hball hzb))).differentiableAt
          (by simp)) hC hq0m hqm
      have hP0 : P (0, q.2) = 0 :=
        hzero _ ((hz _).1 (d.symm_zero_mem (hball hq0m)))
      have hPq : P q = ψ y := congrArg ψ (d.toFlat.left_inv hy.1)
      rw [hP0, sub_zero, hPq] at hlip
      have hnorm : ‖q - ((0 : Fin 2 → ℝ), q.2)‖ ≤ ‖s y‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self, norm_zero,
          hqy, d.fst_eq y hy.1]
        refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.forall_fin_two.2
          ⟨?_, ?_⟩)) (norm_nonneg _)
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      exact hlip.trans (mul_le_mul (le_max_left _ _) hnorm (norm_nonneg _) (le_max_right _ _))
    · set C := ‖ψ x‖ / ‖s x‖ + 1
      have hlt : ‖ψ x‖ < C * ‖s x‖ := by
        rw [show C * ‖s x‖ = ‖ψ x‖ + ‖s x‖ by
          simp only [C]; rw [add_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]]
        linarith [norm_pos_iff.2 hx]
      have hev : ∀ᶠ y in 𝓝 x, ‖ψ y‖ < C * ‖s y‖ :=
        hψ.continuous.norm.continuousAt.eventually_lt
          (continuous_const.mul hs.continuous.norm).continuousAt hlt
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, C, by positivity, fun y hy => le_of_lt hy⟩
  obtain ⟨C, hC, h⟩ := hall univ Subset.rfl isCompact_univ
  exact ⟨C, hC, fun x => h x (mem_univ x)⟩

variable [T2Space M]

/-- If a field turns the argument of `s` forward at a rate bounded below, then the argument is a
fibre bundle over the circle on the complement of the zeros. -/
theorem exists_isFiberBundle_arg {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x))
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    {c : ℝ} (hc : 0 < c)
    (hturn : ∀ x, c * ‖s x‖ ^ 2 ≤
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))).im) :
    ∃ p : ↥({x | s x = 0}ᶜ : Set M) → Circle, (∀ x, (p x : ℂ) = s x / (‖s x‖ : ℂ)) ∧
      Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  set ψ : M → ℂ := fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := contMDiff_mfderiv_field hs hX
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul hs hψ hreg fun x hx =>
    mfderiv_eq_zero_of_turning hs hψ
      (fun y => le_trans (by positivity) (hturn y)) hx (hreg x hx)
  obtain ⟨Φ, hΦ, hΦ0, hΦc, hΦadd, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hΦcont : Continuous fun q : ℝ × M => Φ q.1 q.2 := hΦ.continuous
  have hd : ∀ x t, HasDerivAt (fun t => s (Φ t x)) (ψ (Φ t x)) t := fun x t => by
    have h1 := ((hs (Φ t x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hΦc x t)
    have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
    refine h2.congr_deriv ?_
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (Φ t x)) (one_smul ℝ (X (Φ t x)))
  -- the flow keeps the zeros and their complement
  have hsq : ∀ x t, HasDerivAt (fun t => ‖s (Φ t x)‖ ^ 2)
      (2 * ⟪s (Φ t x), ψ (Φ t x)⟫) t := fun x t => (hd x t).norm_sq
  have hinv : ∀ x t, s x ≠ 0 → s (Φ t x) ≠ 0 := by
    intro x t hx hzero
    have hbd : ∀ u, |⟪s (Φ u x), ψ (Φ u x)⟫| ≤ C * ‖s (Φ u x)‖ ^ 2 := fun u => by
      calc |⟪s (Φ u x), ψ (Φ u x)⟫| ≤ ‖s (Φ u x)‖ * ‖ψ (Φ u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖s (Φ u x)‖ * (C * ‖s (Φ u x)‖) := by gcongr; exact hC _
        _ = _ := by ring
    have hpos : 0 < ‖s (Φ 0 x)‖ ^ 2 := by rw [hΦ0]; positivity
    have hz2 : ‖s (Φ t x)‖ ^ 2 = 0 := by rw [hzero]; simp
    rcases le_total 0 t with ht | ht
    · have hm : Monotone fun u => ‖s (Φ u x)‖ ^ 2 * Real.exp (2 * C * u) := by
        refine monotone_of_hasDerivAt_nonneg (fun u => (hsq x u).mul
          (((hasDerivAt_id u).const_mul (2 * C)).exp)) fun u => ?_
        have := (abs_le.1 (hbd u)).1
        simp only [id_eq, mul_one, Pi.zero_apply]
        nlinarith [Real.exp_pos (2 * C * u)]
      have h := hm ht
      simp only [hz2, zero_mul, mul_zero, Real.exp_zero, mul_one] at h
      linarith
    · have hm : Antitone fun u => ‖s (Φ u x)‖ ^ 2 * Real.exp (-(2 * C) * u) := by
        refine antitone_of_hasDerivAt_nonpos (fun u => (hsq x u).mul
          (((hasDerivAt_id u).const_mul (-(2 * C))).exp)) fun u => ?_
        have := (abs_le.1 (hbd u)).2
        simp only [id_eq, mul_one, Pi.zero_apply]
        nlinarith [Real.exp_pos (-(2 * C) * u)]
      have h := hm ht
      simp only [hz2, zero_mul, mul_zero, Real.exp_zero, mul_one] at h
      linarith
  set Y : Set M := {x | s x = 0}ᶜ
  let F : ℝ → ↥Y → ↥Y := fun t x => ⟨Φ t x, hinv x t x.2⟩
  have hF : Continuous fun q : ℝ × ↥Y => F q.1 q.2 :=
    (hΦcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hFadd : ∀ a b x, F a (F b x) = F (a + b) x := fun a b x => Subtype.ext (hΦadd a b x).symm
  let rate : ↥Y → ℝ := fun x => (conj (s x) * ψ x).im / ‖s x‖ ^ 2
  have hrate : Continuous rate := by
    refine (Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (hs.continuous.comp continuous_subtype_val)).mul
        (hψ.continuous.comp continuous_subtype_val))).div
      ((hs.continuous.comp continuous_subtype_val).norm.pow 2) fun x => ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 x.2)
  have hrc : ∀ x, c ≤ rate x := fun x => by
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.2 x.2) 2)]
    exact hturn x
  -- the angle turned in a given time, and its inverse
  let θ : ↥Y → ℝ → ℝ := fun x t => ∫ u in (0 : ℝ)..t, rate (F u x)
  have hθc : Continuous fun q : ↥Y × ℝ => θ q.1 q.2 :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (f := fun x u => rate (F u x))
      (hrate.comp (hF.comp (continuous_snd.prodMk continuous_fst)))
  have hFx : ∀ x, Continuous fun u => rate (F u x) := fun x =>
    hrate.comp (hF.comp (continuous_id.prodMk continuous_const))
  have hθd : ∀ x t, HasDerivAt (θ x) (rate (F t x)) t := fun x t =>
    (hFx x).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hθ0 : ∀ x, θ x 0 = 0 := fun x => intervalIntegral.integral_same
  have hlin : ∀ x, Monotone fun t => θ x t - c * t := fun x =>
    monotone_of_hasDerivAt_nonneg (fun t => (hθd x t).sub ((hasDerivAt_id t).const_mul c))
      fun t => by simpa using hrc (F t x)
  have hmono : ∀ x, StrictMono (θ x) := fun x a b hab => by
    have := hlin x hab.le
    have := mul_lt_mul_of_pos_left hab hc
    simp only at *
    linarith
  have hsurj : ∀ x, Surjective (θ x) := fun x σ => by
    have hct : Continuous (θ x) := hθc.comp (continuous_const.prodMk continuous_id)
    have h1 := hlin x (show (0 : ℝ) ≤ |σ| / c by positivity)
    have h2 := hlin x (show -(|σ| / c) ≤ (0 : ℝ) by simp; positivity)
    simp only [hθ0, mul_zero, sub_zero, mul_neg, mul_div_cancel₀ |σ| hc.ne'] at h1 h2
    exact mem_range_of_exists_le_of_exists_ge hct
      ⟨-(|σ| / c), by linarith [neg_abs_le σ]⟩ ⟨|σ| / c, by linarith [le_abs_self σ]⟩
  choose τ hτ using hsurj
  have hτc : Continuous fun q : ℝ × ↥Y => τ q.2 q.1 := by
    refine continuous_iff_continuousAt.2 fun ⟨σ₀, x₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
    set a := τ x₀ σ₀
    have hlo : θ x₀ (a - ε) < σ₀ := by
      rw [← hτ x₀ σ₀]; exact hmono x₀ (by linarith)
    have hhi : σ₀ < θ x₀ (a + ε) := by
      conv_lhs => rw [← hτ x₀ σ₀]
      exact hmono x₀ (by linarith)
    have h1 : ∀ᶠ q : ℝ × ↥Y in 𝓝 (σ₀, x₀), θ q.2 (a - ε) < q.1 :=
      (hθc.comp (continuous_snd.prodMk continuous_const)).continuousAt.eventually_lt
        continuous_fst.continuousAt hlo
    have h2 : ∀ᶠ q : ℝ × ↥Y in 𝓝 (σ₀, x₀), q.1 < θ q.2 (a + ε) :=
      continuous_fst.continuousAt.eventually_lt
        (hθc.comp (continuous_snd.prodMk continuous_const)).continuousAt hhi
    filter_upwards [h1, h2] with q hq1 hq2
    rw [← hτ q.2 q.1] at hq1 hq2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hmono q.2).lt_iff_lt.1 hq1, (hmono q.2).lt_iff_lt.1 hq2]
  have hθadd : ∀ x a b, θ x (a + b) = θ x b + θ (F b x) a := fun x a b => by
    have h1 : θ (F b x) a = ∫ u in b..(a + b), rate (F u x) := by
      show (∫ u in (0 : ℝ)..a, rate (F u (F b x))) = _
      simp only [hFadd]
      rw [intervalIntegral.integral_comp_add_right (fun u => rate (F u x)), zero_add]
    rw [h1]
    exact (intervalIntegral.integral_add_adjacent_intervals ((hFx x).intervalIntegrable _ _)
      ((hFx x).intervalIntegrable _ _)).symm
  -- the argument
  let p : ↥Y → Circle := fun x => ⟨s x / (‖s x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 x.2)])⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk ((hs.continuous.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (hs.continuous.comp continuous_subtype_val).norm)
      fun x => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
  have hturned : ∀ (x : ↥Y) t, p (F t x) = Circle.exp (θ x t) * p x := by
    intro x t
    let h : ℝ → ℂ := fun u =>
      Complex.exp (-((θ x u : ℂ) * Complex.I)) * (s (Φ u x) / (‖s (Φ u x)‖ : ℂ))
    have hh : ∀ u, HasDerivAt h 0 u := by
      intro u
      have hne : s (Φ u x) ≠ 0 := hinv x u x.2
      have hn : HasDerivAt (fun u => ‖s (Φ u x)‖)
          (⟪s (Φ u x), ψ (Φ u x)⟫ / ‖s (Φ u x)‖) u := by
        have h2 := (hsq x u).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
        simp only [Real.sqrt_sq (norm_nonneg _)] at h2
        refine h2.congr_deriv ?_
        field_simp
      refine ((((hθd x u).ofReal_comp).mul_const Complex.I).neg.cexp.mul
        ((hd x u).div hn.ofReal_comp (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)))
        ).congr_deriv ?_
      simp only [rate, F, Pi.div_apply, Pi.neg_apply]
      have hin : (⟪s (Φ u x), ψ (Φ u x)⟫ : ℂ) +
          ((conj (s (Φ u x)) * ψ (Φ u x)).im : ℂ) * Complex.I =
          conj (s (Φ u x)) * ψ (Φ u x) := by
        rw [show ⟪s (Φ u x), ψ (Φ u x)⟫ = (conj (s (Φ u x)) * ψ (Φ u x)).re by
          rw [real_inner_comm]; simp [Complex.inner]]
        exact Complex.re_add_im _
      have hcs : conj (s (Φ u x)) * s (Φ u x) = (‖s (Φ u x)‖ : ℂ) ^ 2 :=
        Complex.conj_mul' _
      have hN : (‖s (Φ u x)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      push_cast
      field_simp
      linear_combination (-Complex.exp (-((θ x u : ℂ) * Complex.I))) *
        (s (Φ u x) * hin + ψ (Φ u x) * hcs)
    have hconst := is_const_of_deriv_eq_zero (fun u => (hh u).differentiableAt)
      (fun u => (hh u).deriv) t 0
    simp only [h, hθ0, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
      hΦ0] at hconst
    apply Subtype.ext
    show s (Φ t x) / (‖s (Φ t x)‖ : ℂ) = (Circle.exp (θ x t) : ℂ) * (s x / (‖s x‖ : ℂ))
    rw [Circle.coe_exp, ← hconst, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  refine ⟨p, fun x => rfl, Manifold3.isFiberBundle_of_flow p hp (fun σ x => F (τ x σ) x)
    (hF.comp (hτc.prodMk continuous_snd)) (fun x => ?_) (fun a b x => ?_) fun σ x => ?_⟩
  · have h0 : τ x 0 = 0 := (hmono x).injective (by rw [hτ, hθ0])
    rw [h0]
    exact Subtype.ext (hΦ0 x)
  · rw [hFadd]
    congr 1
    refine (hmono x).injective ?_
    rw [hθadd, hτ, hτ, hτ]
    ring
  · rw [hturned, hτ]

end ContactOpenBook
