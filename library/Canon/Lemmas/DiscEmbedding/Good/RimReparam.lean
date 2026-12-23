/-
Discs read in another time along their rims.
-/
import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Another time along the rims

A change `θ` of the time on the circle of degree one, with positive speed, extends over the unit
disc as a diffeomorphism of the plane which keeps all norms, is the identity on a given smaller
disc and undoes `θ` near the rim.  Read through it, discs whose collars follow framed circles in
the time `θ` get collars following the circles themselves, and nothing else changes.

## Main results

* `DiscEmbedding.exists_planeTime`: the diffeomorphism.
* `DiscEmbedding.PlumbedDiscs.exists_rimReparam`: the discs.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- **A change of time extended over the plane.**  The map keeps norms, fixes the disc of radius
`r` and near the unit circle undoes the change of time. -/
theorem exists_planeTime {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ s, 0 < deriv θ s)
    (hper : ∀ s, θ (s + 1) = θ s + 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ (∀ x, Bijective (fderiv ℝ φ x)) ∧ Bijective φ ∧
      (∀ x, ‖φ x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ r → φ x = x) ∧ ∃ r' < (1 : ℝ), ∀ ρ s : ℝ, r' ≤ ρ →
        φ ((ρ : ℂ) * exp ((2 * Real.pi * θ s : ℝ) * I)) =
          (ρ : ℂ) * exp ((2 * Real.pi * s : ℝ) * I) := by
  have hperZ : ∀ (s : ℝ) (n : ℤ), θ (s + n) = θ s + n := fun s n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hper, ih, add_assoc]
    | pred k ih =>
      push_cast at ih ⊢
      have h := hper (s + (-(k : ℝ) - 1))
      rw [show s + (-(k : ℝ) - 1) + 1 = s + -(k : ℝ) by ring, ih] at h
      linarith
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set r' := (1 + r) / 2
  have hr' : r < r' ∧ r' < 1 := ⟨by simp only [r']; linarith, by simp only [r']; linarith⟩
  -- the change read in the coordinates `t + i s`, the point being `exp (2 π (t + i s))`
  set lam : ℝ → ℝ := fun t =>
    Real.smoothTransition ((Real.exp (2 * Real.pi * t) - r) / (r' - r))
  have hlam : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)
  have hlam0 : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set g : ℝ → ℝ → ℝ := fun t s => s + lam t * (θ s - s)
  have hgper : ∀ (t s : ℝ) (n : ℤ), g t (s + n) = g t s + n := fun t s n => by
    simp only [g, hperZ]
    ring
  have hgd : ∀ t s, HasDerivAt (g t) (1 + lam t * (deriv θ s - 1)) s := fun t s =>
    (hasDerivAt_id s).add ((((hθ.differentiable (by simp)) s).hasDerivAt.sub
      (hasDerivAt_id s)).const_mul (lam t))
  have hgpos : ∀ t s, 0 < 1 + lam t * (deriv θ s - 1) := fun t s => by
    rcases (hlam0 t).2.lt_or_eq with h | h
    · nlinarith [hpos s, (hlam0 t).1, mul_nonneg (hlam0 t).1 (hpos s).le]
    · rw [h]
      linarith [hpos s]
  have hgmono : ∀ t, StrictMono (g t) := fun t => strictMono_of_deriv_pos fun s => by
    rw [(hgd t s).deriv]
    exact hgpos t s
  have hgsurj : ∀ t, Surjective (g t) := fun t u => by
    have h0 : ∀ n : ℤ, g t n = g t 0 + n := fun n => by simpa using hgper t 0 n
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show ((⌊u - g t 0⌋ : ℤ) : ℝ) ≤
      ((⌊u - g t 0⌋ + 1 : ℤ) : ℝ) by push_cast; linarith)
      (continuous_iff_continuousAt.2 fun s => (hgd t s).continuousAt).continuousOn
      (show u ∈ Icc (g t _) (g t _) by
        rw [h0, h0]
        push_cast
        exact ⟨by linarith [Int.floor_le (u - g t 0)],
          by linarith [Int.lt_floor_add_one (u - g t 0)]⟩)
    exact ⟨s, hs⟩
  set E : ℂ → ℂ := fun z => exp ((2 * Real.pi : ℝ) * z)
  set G : ℂ → ℂ := fun z => (z.re : ℂ) + (g z.re z.im : ℂ) * I
  set F : ℂ → ℂ := fun x => if x = 0 then 0 else E (G (log x / (2 * Real.pi : ℝ)))
  have hE : ∀ z, E z ≠ 0 := fun z => exp_ne_zero _
  have hEeq : ∀ z w, E z = E w ↔ ∃ n : ℤ, z = w + (n : ℂ) * I := fun z w => by
    have hc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi
    simp only [E, exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · refine mul_left_cancel₀ hc (h.trans ?_)
      push_cast
      ring
    · rw [h]
      push_cast
      ring
  have hGadd : ∀ z (n : ℤ), G (z + (n : ℂ) * I) = G z + (n : ℂ) * I := fun z n => by
    simp only [G, add_re, mul_re, intCast_re, intCast_im, I_re, I_im, mul_zero, sub_self,
      add_zero, add_im, mul_im, mul_one, hgper]
    push_cast
    ring
  have hElog : ∀ x : ℂ, x ≠ 0 → E (log x / (2 * Real.pi : ℝ)) = x := fun x hx => by
    simp only [E]
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hpi), exp_log hx]
  have hFE : ∀ z, F (E z) = E (G z) := fun z => by
    simp only [F, if_neg (hE z)]
    obtain ⟨n, hn⟩ := (hEeq _ z).1 (hElog _ (hE z))
    rw [hn, hGadd]
    exact (hEeq _ _).2 ⟨n, rfl⟩
  have hEn : ∀ z : ℂ, ‖E z‖ = Real.exp (2 * Real.pi * z.re) := fun z => by
    simp only [E, Complex.norm_exp, re_ofReal_mul]
  have hGre : ∀ z, (G z).re = z.re := fun z => by simp [G]
  have hGim : ∀ z, (G z).im = g z.re z.im := fun z => by simp [G]
  have hcase : ∀ x : ℂ, x = 0 ∨ ∃ z, x = E z := fun x =>
    (eq_or_ne x 0).imp_right fun hx => ⟨_, (hElog x hx).symm⟩
  have hnorm : ∀ x, ‖F x‖ = ‖x‖ := fun x => by
    rcases hcase x with rfl | ⟨z, rfl⟩
    · simp [F]
    · rw [hFE, hEn, hEn, hGre]
  have hfix : ∀ x, ‖x‖ ≤ r → F x = x := fun x hx => by
    rcases hcase x with rfl | ⟨z, rfl⟩
    · simp [F]
    · rw [hEn] at hx
      have h0 : lam z.re = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr'.1]))
      rw [hFE]
      exact congrArg E (Complex.ext (hGre z) (by rw [hGim]; simp [g, h0]))
  have hGs : ContDiff ℝ ∞ G := by
    have hg : ContDiff ℝ ∞ fun z : ℂ => g z.re z.im :=
      imCLM.contDiff.add ((hlam.comp reCLM.contDiff).mul
        ((hθ.comp imCLM.contDiff).sub imCLM.contDiff))
    exact (ofRealCLM.contDiff.comp reCLM.contDiff).add
      ((ofRealCLM.contDiff.comp hg).mul contDiff_const)
  have hEs : ContDiff ℝ ∞ E := contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x₀ => by
    rcases eq_or_ne x₀ 0 with rfl | hx₀
    · exact contDiffAt_id.congr_of_eventuallyEq (eventuallyEq_of_mem (ball_mem_nhds 0 hr0)
        fun x hx => hfix x (mem_ball_zero_iff.1 hx).le)
    set L : ℂ → ℂ := fun x => (log (x / x₀) + log x₀) / (2 * Real.pi : ℝ)
    have hLs : ContDiffAt ℝ ∞ L x₀ :=
      ((((contDiffAt_log (by rw [id_eq, div_self hx₀]; simp [slitPlane])).restrict_scalars ℝ).comp
        x₀ (contDiffAt_id.div_const _)).add contDiffAt_const).div_const _
    refine (hEs.contDiffAt.comp x₀ (hGs.contDiffAt.comp x₀ hLs)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ne.mem_nhds hx₀) fun x hx => ?_)
    have hL : E (L x) = x := by
      simp only [E, L]
      rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hpi), exp_add, exp_log (div_ne_zero hx hx₀),
        exp_log hx₀, div_mul_cancel₀ _ hx₀]
    show F x = E (G (L x))
    rw [← hFE, hL]
  have hdE : ∀ z, ∃ c : ℂ, c ≠ 0 ∧ HasFDerivAt E ((ContinuousLinearMap.mul ℝ ℂ) c) z := fun z => by
    refine ⟨E z * (2 * Real.pi : ℝ), mul_ne_zero (hE z) (ofReal_ne_zero.2 hpi), ?_⟩
    have h : HasDerivAt E (E z * (2 * Real.pi : ℝ)) z := by
      simpa [E] using ((hasDerivAt_id z).const_mul ((2 * Real.pi : ℝ) : ℂ)).cexp
    exact (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext v; simp [mul_comm])
  have hFb : ∀ x, Bijective (fderiv ℝ F x) := fun x => by
    suffices h : Injective (fderiv ℝ F x) from
      ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F x : ℂ →ₗ[ℝ] ℂ))).1 h⟩
    rcases eq_or_ne x 0 with rfl | hx
    · have he : F =ᶠ[𝓝 (0 : ℂ)] id := eventuallyEq_of_mem (ball_mem_nhds 0 hr0)
        fun x hx => hfix x (mem_ball_zero_iff.1 hx).le
      rw [he.fderiv_eq, fderiv_id]
      exact injective_id
    obtain ⟨z, rfl⟩ := (hcase x).resolve_left hx
    obtain ⟨c, hc, hc'⟩ := hdE z
    obtain ⟨e, he, he'⟩ := hdE (G z)
    have h1 := ((hFs.differentiable (by simp)) _).hasFDerivAt.comp z hc'
    have h2 := he'.comp z ((hGs.differentiable (by simp)) z).hasFDerivAt
    rw [show F ∘ E = E ∘ G from funext hFE] at h1
    have hkey := h1.unique h2
    -- the coordinate change is regular
    have hG : Injective (fderiv ℝ G z) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hd := ((hGs.differentiable (by simp)) z).hasFDerivAt
      have hre : (reCLM.comp (fderiv ℝ G z)) = reCLM :=
        (((reCLM.hasFDerivAt).comp z hd).congr_of_eventuallyEq
          (.of_forall fun w => (hGre w).symm)).unique reCLM.hasFDerivAt
      have hv0 : v.re = 0 := by
        simpa [hv] using (DFunLike.congr_fun hre v).symm
      -- along the vertical line
      have hline : HasDerivAt (fun u : ℝ => (G ((z.re : ℂ) + (u : ℂ) * I)).im)
          ((fderiv ℝ G z I).im) z.im := by
        have hl : HasDerivAt (fun u : ℝ => (z.re : ℂ) + (u : ℂ) * I) I z.im := by
          simpa using ((ofRealCLM.hasDerivAt (x := z.im)).mul_const I).const_add (z.re : ℂ)
        have hd' : HasFDerivAt G (fderiv ℝ G z) ((z.re : ℂ) + (z.im : ℂ) * I) := by
          rwa [re_add_im]
        exact imCLM.hasFDerivAt.comp_hasDerivAt z.im (hd'.comp_hasDerivAt z.im hl)
      have him : (fderiv ℝ G z I).im = 1 + lam z.re * (deriv θ z.im - 1) :=
        hline.unique ((hgd z.re z.im).congr_of_eventuallyEq (.of_forall fun u => by
          simp [hGim]))
      have hv' : v = v.im • I := Complex.ext (by simp [hv0]) (by simp)
      have h3 : v.im * (1 + lam z.re * (deriv θ z.im - 1)) = 0 := by
        have h4 := congrArg Complex.im hv
        rw [hv', map_smul, Complex.smul_im, him] at h4
        simpa using h4
      exact Complex.ext (by simp [hv0])
        (by simpa [(hgpos z.re z.im).ne'] using h3)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h5 := DFunLike.congr_fun hkey (c⁻¹ * v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      mul_inv_cancel_left₀ hc, hv] at h5
    have h6 := hG ((mul_eq_zero.1 h5.symm).resolve_left he |>.trans (map_zero _).symm)
    simpa [hc] using h6
  have hFbij : Bijective F := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rcases eq_or_ne x 0 with rfl | hx
      · exact (norm_eq_zero.1 (by rw [← hnorm y, ← hxy, hnorm, norm_zero])).symm
      have hy : y ≠ 0 := fun h => hx (norm_eq_zero.1 (by rw [← hnorm x, hxy, hnorm, h, norm_zero]))
      obtain ⟨z, rfl⟩ := (hcase x).resolve_left hx
      obtain ⟨w, rfl⟩ := (hcase y).resolve_left hy
      rw [hFE, hFE, hEeq] at hxy
      obtain ⟨n, hn⟩ := hxy
      rw [← hGadd] at hn
      have hre : z.re = (w + (n : ℂ) * I).re := by rw [← hGre z, hn, hGre]
      refine (hEeq _ _).2 ⟨n, Complex.ext hre ((hgmono z.re).injective ?_)⟩
      have := congrArg Complex.im hn
      rw [hGim, hGim, ← hre] at this
      exact this
    · rcases hcase y with rfl | ⟨z, rfl⟩
      · exact ⟨0, by simp [F]⟩
      obtain ⟨s, hs⟩ := hgsurj z.re z.im
      exact ⟨E ((z.re : ℂ) + (s : ℂ) * I), by
        rw [hFE]
        exact congrArg E (Complex.ext (by simp [hGre]) (by simp [hGim, hs]))⟩
  -- the inverse
  set φ : ℂ → ℂ := invFunOn F univ
  have hφF : ∀ x, φ (F x) = x := fun x =>
    hFbij.1.injOn (s := univ) |>.leftInvOn_invFunOn (mem_univ x)
  have hFφ : ∀ y, F (φ y) = y := fun y => by
    obtain ⟨x, rfl⟩ := hFbij.2 y
    rw [hφF]
  have hφs : ContDiff ℝ ∞ φ := by
    obtain ⟨-, h⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hFs.contDiffOn
      hFbij.1.injOn fun x _ => hFb x
    rw [image_univ, hFbij.2.range_eq] at h
    exact contDiffOn_univ.1 h
  refine ⟨φ, hφs, fun y => ?_, bijective_iff_has_inverse.2 ⟨F, hFφ, hφF⟩,
    fun y => by rw [← hnorm (φ y), hFφ], fun x hx => ?_, r', hr'.2, fun ρ s hρ => ?_⟩
  · have h1 := ((hφs.differentiable (by simp)) (F (φ y))).hasFDerivAt.comp (φ y)
      ((hFs.differentiable (by simp)) (φ y)).hasFDerivAt
    rw [show φ ∘ F = id from funext hφF] at h1
    have hk := h1.unique (hasFDerivAt_id _)
    have hs : Surjective (fderiv ℝ φ (F (φ y))) := fun w =>
      ⟨fderiv ℝ F (φ y) w, by simpa using DFunLike.congr_fun hk w⟩
    rw [hFφ] at hs
    exact ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℝ φ y : ℂ →ₗ[ℝ] ℂ))).2 hs, hs⟩
  · exact (congrArg φ (hfix x hx)).symm.trans (hφF x)
  · have hρ0 : 0 < ρ := (hr0.trans hr'.1).trans_le hρ
    set t := Real.log ρ / (2 * Real.pi)
    have ht : Real.exp (2 * Real.pi * t) = ρ := by
      rw [mul_div_cancel₀ _ hpi, Real.exp_log hρ0]
    have hEz : ∀ u : ℝ, E ((t : ℂ) + (u : ℂ) * I) =
        (ρ : ℂ) * exp ((2 * Real.pi * u : ℝ) * I) := fun u => by
      simp only [E, mul_add, exp_add, ← ofReal_mul, ← ofReal_exp, ht, ← mul_assoc]
    have hl : lam t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith [hr'.1])).2 (by rw [ht]; linarith))
    rw [← hEz, ← hEz, show (t : ℂ) + (θ s : ℂ) * I = G ((t : ℂ) + (s : ℂ) * I) from
      Complex.ext (by simp [hGre]) (by simp [hGim, g, hl]), ← hFE, hφF]

namespace PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] {ι : Type*}

/-- **Discs read in another time along their rims.**  Collars following framed circles in the time
`θ` become collars following the circles; discs, double points and what is said of them stay. -/
theorem exists_rimReparam (D : PlumbedDiscs J M ι) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ s, 0 < deriv θ s) (hper : ∀ s, θ (s + 1) = θ s + 1) :
    ∃ D' : PlumbedDiscs J M ι,
      D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign ∧
      (∀ i, D'.disc i = D.disc i) ∧ D'.support = D.support ∧
      (∀ X, D.AttachedTo X → D'.AttachedTo X) ∧
      (∀ ν o, D.PreservesOrientation ν o → D'.PreservesOrientation ν o) ∧
      (∀ i (C : ℂ × ℂ → M),
        D.HasCollar i (fun p => C ((θ p.1.re : ℂ) + (p.1.im : ℂ) * I, p.2)) → D'.HasCollar i C) ∧
      ∀ X, DualTori J X D → Nonempty (DualTori J X D') := by
  obtain ⟨r, hr0, hr, hrp⟩ : ∃ r, 0 < r ∧ r < 1 ∧
      ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ r ∧ ‖pq.2.2‖ + D.radius ≤ r := by
    have h : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧
        ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ r ∧ ‖pq.2.2‖ + D.radius ≤ r :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_pos)).and
        ((Filter.eventually_all_finset D.pairs).2 fun pq hpq =>
          (eventually_nhdsWithin_of_eventually_nhds
            (eventually_ge_nhds (D.norm_pairs pq hpq).1)).and
          (eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds (D.norm_pairs pq hpq).2)))
    obtain ⟨r, ⟨hr0, hr⟩, hr1⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr1, hr⟩
  obtain ⟨φ, hφs, hφd, hφb, hφn, hφr, r', hr', hφrim⟩ := exists_planeTime hθ hpos hper hr0 hr
  have hin : ∀ {i : ι} {p : (ι × ℂ) × (ι × ℂ)} (_ : p ∈ D.pairs) {a : ℂ}, ‖a‖ < D.radius →
      φ (p.1.2 + a) = p.1.2 + a ∧ φ (p.2.2 + a) = p.2.2 + a := fun {_ p} hp {a} ha =>
    ⟨hφr _ ((norm_add_le _ _).trans (by linarith [(hrp p hp).1])),
      hφr _ ((norm_add_le _ _).trans (by linarith [(hrp p hp).2]))⟩
  have hflip : ∀ (b : Bool) (a : ℂ), ‖sheetFlip b a‖ = ‖a‖ := fun b a => norm_sheetFlip b a
  set Φ : ℂ × ℂ → ℂ × ℂ := fun p => (φ p.1, p.2)
  have hΦs : ContDiff ℝ ∞ Φ := (hφs.comp contDiff_fst).prodMk contDiff_snd
  have hΦm : ∀ {R : ℝ}, MapsTo Φ (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R)
      (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := fun {R} p hp =>
    ⟨mem_ball_zero_iff.2 ((hφn _).trans_lt (mem_ball_zero_iff.1 hp.1)), hp.2⟩
  have hfun : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (D.toFun i ∘ Φ)
      (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := fun i =>
    (D.contMDiffOn i).comp hΦs.contMDiff.contMDiffOn hΦm
  -- the points the new discs pass are the old ones
  have hball : ∀ {x : ℂ}, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1 := fun h => (hφn _).trans_le h
  let D' : PlumbedDiscs J M ι :=
    { toFun := fun i => D.toFun i ∘ Φ
      radius := D.radius
      pairs := D.pairs
      sign := D.sign
      radius_pos := D.radius_pos
      contMDiffOn := hfun
      bijective_mfderiv := fun i p hp => by
        have hΦd : HasFDerivAt Φ _ p := ((((hφs.differentiable (by simp)) p.1).hasFDerivAt).comp p
          hasFDerivAt_fst).prodMk hasFDerivAt_snd
        rw [mfderiv_comp p ((D.contMDiffOn i).contMDiffAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds (hΦm hp)) |>.mdifferentiableAt (by simp))
          (hΦs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
          hΦd.fderiv]
        refine (D.bijective_mfderiv i _ (hΦm hp)).comp ⟨fun a b h => ?_, fun w => ?_⟩
        · exact Prod.ext ((hφd p.1).1 (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
        · obtain ⟨a, ha⟩ := (hφd p.1).2 w.1
          exact ⟨(a, w.2), Prod.ext ha rfl⟩
      mem_interior := fun i p hp => D.mem_interior i _ (hΦm hp)
      norm_pairs := D.norm_pairs
      separated := D.separated
      plumbed := fun pq h a b ha hb => by
        simp only [Function.comp_apply, Φ, (hin (i := pq.1.1) h ha).1,
          (hin (i := pq.1.1) h (a := sheetFlip (D.sign pq) b) (by rwa [hflip])).2]
        exact D.plumbed pq h a b ha hb
      eq_imp := fun i j x hx y hy v w hv hw he => by
        have hsmall : ∀ {p q : ℂ}, ‖p‖ + D.radius ≤ r → ‖φ q - p‖ < D.radius → φ q = q :=
          fun {p q} hp hq => hφr _ (by
            rw [← hφn q]
            calc ‖φ q‖ = ‖p + (φ q - p)‖ := by rw [add_sub_cancel]
              _ ≤ _ := (norm_add_le _ _).trans (by linarith))
        rcases D.eq_imp i j _ (mem_closedBall_zero_iff.2 (hball (mem_closedBall_zero_iff.1 hx)))
          _ (mem_closedBall_zero_iff.2 (hball (mem_closedBall_zero_iff.1 hy))) v w hv hw he with
          ⟨hi, hxy, hvw⟩ | ⟨pq, hpq, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
        · exact Or.inl ⟨hi, hφb.1 hxy, hvw⟩
        · refine Or.inr ⟨pq, hpq, Or.inl ⟨h1, h2, ?_, ?_⟩⟩
          · rwa [← hsmall (hrp pq hpq).1 h3]
          · rwa [← hsmall (hrp pq hpq).2 h4]
        · refine Or.inr ⟨pq, hpq, Or.inr ⟨h1, h2, ?_, ?_⟩⟩
          · rwa [← hsmall (hrp pq hpq).2 h3]
          · rwa [← hsmall (hrp pq hpq).1 h4] }
  have hdisc : ∀ i, D'.disc i = D.disc i := fun i => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ x, mem_closedBall_zero_iff.2 (hball (mem_closedBall_zero_iff.1 hx)), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hφb.2 x
      exact ⟨y, mem_closedBall_zero_iff.2 ((hφn y).symm.trans_le (mem_closedBall_zero_iff.1 hx)),
        rfl⟩
  have hsupp : D'.support = D.support := iUnion_congr hdisc
  refine ⟨D', rfl, rfl, rfl, hdisc, hsupp, fun X h i x hx => ?_, fun ν o h i p hp => ?_,
    fun i C hC => ?_, fun X T => ⟨{ T with
      mem_support := fun i z w hw hm => T.mem_support i z w hw (by simpa [hdisc] using hm)
      mem_disc := fun i w hw => (hdisc i).symm ▸ T.mem_disc i w hw
      disc_eq := fun i j w hw hm => T.disc_eq i j w hw (hdisc j ▸ hm) }⟩⟩
  · show D.toFun i (φ x, 0) ∈ X ↔ _
    rw [h i (φ x) (mem_closedBall_zero_iff.2 (hball (mem_closedBall_zero_iff.1 hx))), hφn]
  · have hopen : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := isOpen_ball.prod isOpen_ball
    have h0 : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
      ⟨mem_ball_self two_pos, mem_ball_self D.radius_pos⟩
    have hev : D'.toFun i =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] D.toFun i :=
      eventuallyEq_of_mem ((continuous_fst.isOpen_preimage _ isOpen_ball).mem_nhds
        (show ((0 : ℂ), (0 : ℂ)).1 ∈ ball (0 : ℂ) r from mem_ball_self hr0)) fun q hq => by
          show D.toFun i (φ q.1, q.2) = _
          rw [hφr _ (mem_ball_zero_iff.1 hq).le]
    exact Manifold.Orientation.PreservesAt.of_isPreconnected
      ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) D.radius)).isPreconnected
      (fun q hq => ((hfun i).contMDiffAt (hopen.mem_nhds hq)).of_le (by simp))
      (D'.bijective_mfderiv i) h0 ((h i _ h0).congr_of_eventuallyEq hev.symm) hp
  · obtain ⟨δ, hδ, hC⟩ := hC
    refine ⟨min δ (1 - r'), lt_min hδ (by linarith), fun s ρ v hρ hv => ?_⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, θ σ = s := by
      have hc : Continuous θ := hθ.continuous
      have hZ : ∀ n : ℕ, θ n = θ 0 + n ∧ θ (-n) = θ 0 - n := fun n => by
        induction n with
        | zero => simp
        | succ k ih =>
          push_cast
          refine ⟨by rw [hper, ih.1]; ring, ?_⟩
          have := hper (-((k : ℝ) + 1))
          rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring, ih.2] at this
          linarith
      obtain ⟨n, hn⟩ := exists_nat_ge |s - θ 0|
      obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc
        (show -(n : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
        hc.continuousOn (show s ∈ Icc (θ (-n)) (θ n) by
          rw [(hZ n).1, (hZ n).2]
          constructor <;> linarith [abs_le.1 hn])
      exact ⟨σ, hσ⟩
    show D.toFun i (φ _, v) = _
    rw [hφrim (1 - ρ) σ (by linarith [le_abs_self ρ, hρ.trans_le (min_le_right δ (1 - r'))]),
      hC σ ρ v (hρ.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))]
    exact congrArg (fun z : ℂ => C (z, (⟨ρ, v.im⟩ : ℂ))) (Complex.ext (by simp) (by simp))

end PlumbedDiscs

end DiscEmbedding
