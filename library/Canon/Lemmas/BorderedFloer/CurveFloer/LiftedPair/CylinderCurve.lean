/-
Straightening an embedded periodic line of the plane.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.CylinderLog
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.Schoenflies.Smooth.Presented
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Straightening a periodic line

A smooth embedded line `c` of the plane with `c (t + 1) = c t + 1` is taken to the real axis by a
diffeomorphism of the plane that commutes with the translation by one.  In the cylinder, the
punctured plane, the line becomes a smooth Jordan curve; the smooth Schoenflies theorem presents
it as the image of the unit circle by a homeomorphism fixing the origin that is a diffeomorphism
elsewhere, and this homeomorphism is lifted to the plane.

## Main results

* `BorderedFloer.CurveFloer.Cylinder.exists_straightening`: the diffeomorphism.
-/

open Complex Filter Topology Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace BorderedFloer.CurveFloer.Cylinder

/-- The real Jacobian of multiplication by a non-zero complex number is positive. -/
theorem det_toSpanSingleton_pos {a : ℂ} (ha : a ≠ 0) :
    0 < ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, ha]

/-- A map invariant under translation by one is invariant under integer translations. -/
theorem apply_add_int {G : ℂ → ℂ} (hG : ∀ z, G (z + 1) = G z) (z : ℂ) (n : ℤ) :
    G (z + n) = G z := by
  simpa using (Function.Periodic.int_mul (f := G) hG n) z

variable {c : ℝ → ℂ}

/-- The collar of the line along the normal. -/
theorem exists_tube (hc : ContDiff ℝ ∞ c) (hper : ∀ t, c (t + 1) = c t + 1) :
    ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ (∀ z, G (z + 1) = G z) ∧ (∀ s : ℝ, G s = cyl (c s)) ∧
      ∀ s : ℝ, HasDerivAt G (2 * (Real.pi : ℂ) * I * cyl (c s) * deriv c s) s := by
  set F : ℂ → ℂ := fun z => c z.re + z.im • (I * deriv c z.re)
  have hc' : ContDiff ℝ ∞ (deriv c) := contDiff_infty_iff_deriv.1 hc |>.2
  have hdper : ∀ t, deriv c (t + 1) = deriv c t := fun t => by
    rw [← deriv_comp_add_const, show (fun x => c (x + 1)) = fun x => c x + 1 from funext hper]
    exact deriv_add_const _
  refine ⟨fun z => cyl (F z), contDiff_cyl.comp ?_, fun z => ?_, fun s => ?_, fun s => ?_⟩
  · exact (hc.comp reCLM.contDiff).add
      (imCLM.contDiff.smul (contDiff_const.mul (hc'.comp reCLM.contDiff)))
  · show cyl (F (z + 1)) = cyl (F z)
    rw [← cyl_add_one (F z)]
    simp [F, hper, hdper, add_right_comm]
  · simp [F]
  · have h1 : HasFDerivAt (fun z : ℂ => c z.re) (reCLM.smulRight (deriv c s)) (s : ℂ) := by
      have := ((hc.differentiable (by simp) _).hasDerivAt (x := s)).hasFDerivAt
      refine ((by simpa using this : HasFDerivAt c _ (reCLM (s : ℂ))).comp (s : ℂ)
        reCLM.hasFDerivAt).congr_fderiv ?_
      ext h
      simp
    have h2 : HasFDerivAt (fun z : ℂ => z.im • (I * deriv c z.re))
        (imCLM.smulRight (I * deriv c s)) (s : ℂ) := by
      have hg : DifferentiableAt ℝ (fun z : ℂ => I * deriv c z.re) (s : ℂ) :=
        ((contDiff_const.mul (hc'.comp reCLM.contDiff)).differentiable (by simp)) _
      refine (imCLM.hasFDerivAt.smul hg.hasFDerivAt).congr_fderiv ?_
      ext h
      simp
    have hF : HasDerivAt F (deriv c s) (s : ℂ) := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ (h1.add h2) ?_)
      ext h
      simp [ContinuousLinearMap.toSpanSingleton_apply]
      rw [← mul_assoc, ← add_mul, re_add_im]
    have hFs : F s = c s := by simp [F]
    exact (hFs ▸ hasDerivAt_cyl (F s) : HasDerivAt cyl _ (F s)).comp (s : ℂ) hF

/-- The curve of the line in the cylinder is the image of the unit circle under a map that is
smooth and injective with positive Jacobian near the circle. -/
theorem exists_collar (hc : ContDiff ℝ ∞ c) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : Function.Injective c) (hper : ∀ t, c (t + 1) = c t + 1) :
    ∃ (Φ : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ sphere (0 : ℂ) 1 ⊆ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      InjOn Φ V ∧ (∀ x ∈ V, 0 < (fderiv ℝ Φ x).det) ∧
      Φ '' sphere (0 : ℂ) 1 = range fun t => cyl (c t) := by
  obtain ⟨G, hG, hG1, hGs, hGd⟩ := exists_tube hc hper
  set Φ : ℂ → ℂ := fun w => G (cylLog 0 w)
  have hΦ : ∀ z₀ : ℂ, Φ =ᶠ[𝓝 (cyl z₀)] fun w => G (cylLog z₀ w) := fun z₀ => by
    filter_upwards [isOpen_ne.eventually_mem (cyl_ne_zero z₀)] with w hw
    obtain ⟨n, hn⟩ := cyl_eq_iff.1 ((cyl_cylLog 0 hw).trans (cyl_cylLog z₀ hw).symm)
    simp only [Φ, hn, apply_add_int hG1]
  have hsurj : ∀ w ∈ sphere (0 : ℂ) 1, ∃ s : ℝ, cyl s = w := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
    have him := norm_cyl_eq_one_iff.1 ((congrArg norm (cyl_cylLog 0 hw0)).trans hw)
    refine ⟨(cylLog 0 w).re, ?_⟩
    rw [show (((cylLog 0 w).re : ℝ) : ℂ) = cylLog 0 w from Complex.ext rfl (by simp [him])]
    exact cyl_cylLog 0 hw0
  have hval : ∀ s : ℝ, Φ (cyl s) = cyl (c s) := fun s => by
    rw [(hΦ s).eq_of_nhds, cylLog_cyl, hGs]
  have hsmooth : ContDiffOn ℝ ∞ Φ {0}ᶜ := fun w hw => by
    have hw' : cyl (cylLog 0 w) = w := cyl_cylLog 0 hw
    have h := hG.contDiffAt.comp _ (contDiffAt_cylLog (cylLog 0 w))
    exact (hw' ▸ h.congr_of_eventuallyEq (hΦ _)).contDiffWithinAt
  have hder : ∀ w ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ Φ w).det := fun w hw => by
    obtain ⟨s, rfl⟩ := hsurj w hw
    have h := (((hGd s).comp_of_eq (cyl s) (hasDerivAt_cylLog s) (cylLog_cyl _).symm).congr_of_eventuallyEq
      (hΦ s)).hasFDerivAt.restrictScalars ℝ
    rw [h.fderiv]
    exact det_toSpanSingleton_pos (mul_ne_zero (mul_ne_zero (mul_ne_zero two_pi_I_ne
      (cyl_ne_zero _)) (hd s)) (inv_ne_zero (mul_ne_zero two_pi_I_ne (cyl_ne_zero _))))
  have hne : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 0 := fun w hw =>
    norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hw) ▸ one_pos)
  have hdiff : ∀ w ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ ∞ Φ w := fun w hw =>
    hsmooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hne w hw))
  have hinjS : InjOn Φ (sphere (0 : ℂ) 1) := fun w hw w' hw' h => by
    obtain ⟨s, rfl⟩ := hsurj w hw
    obtain ⟨s', rfl⟩ := hsurj w' hw'
    rw [hval, hval] at h
    obtain ⟨n, hn⟩ := cyl_eq_iff.1 h
    have hq : ∀ t, c (t + n) = c t + n := fun t => by
      have := (Function.Periodic.int_mul (f := fun x => c x - x) (c := 1)
        (fun x => by simp [hper]) n) t
      simp only [mul_one, ofReal_add, ofReal_intCast] at this
      linear_combination this
    rw [← hq s'] at hn
    rw [hinj hn, ofReal_add, ofReal_intCast, cyl_add_int]
  have hloc : ∀ w ∈ sphere (0 : ℂ) 1, ∃ u ∈ 𝓝 w, InjOn Φ u := fun w hw => by
    have h : HasFDerivAt Φ (((fderiv ℝ Φ w).toContinuousLinearEquivOfDetNeZero
        (hder w hw).ne' : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) w := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact ((hdiff w hw).differentiableAt (by simp)).hasFDerivAt
    set P := (hdiff w hw).toOpenPartialHomeomorph Φ h (by simp)
    exact ⟨P.source, P.open_source.mem_nhds
      ((hdiff w hw).mem_toOpenPartialHomeomorph_source h (by simp)), P.injOn⟩
  obtain ⟨T, hTo, hT, hTinj⟩ := hinjS.exists_isOpen_superset (isCompact_sphere 0 1)
    (fun w hw => (hdiff w hw).continuousAt) hloc
  set D : Set ℂ := {0}ᶜ ∩ (fun w => (fderiv ℝ Φ w).det) ⁻¹' Ioi 0
  have hD : IsOpen D := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hsmooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp))).isOpen_inter_preimage
      isOpen_compl_singleton isOpen_Ioi
  refine ⟨Φ, D ∩ T, hD.inter hTo, fun w hw => ⟨⟨hne w hw, hder w hw⟩, hT hw⟩,
    hsmooth.mono fun w hw => hw.1.1, hTinj.mono inter_subset_right, fun x hx => hx.1.2, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, rfl⟩ := hsurj w hw
    exact ⟨s, (hval s).symm⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨cyl s, mem_sphere_zero_iff_norm.2 (norm_cyl_eq_one_iff.2 (ofReal_im s)), hval s⟩

/-- The curve of the line in the cylinder is the image of the unit circle under a homeomorphism
of the plane fixing the origin that is a diffeomorphism elsewhere. -/
theorem exists_homeomorph (hc : ContDiff ℝ ∞ c) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : Function.Injective c) (hper : ∀ t, c (t + 1) = c t + 1) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ H '' sphere (0 : ℂ) 1 = (range fun t => cyl (c t)) ∧
      (∀ w, w ≠ 0 → ContDiffAt ℝ ∞ H w) ∧ ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ H.symm w := by
  obtain ⟨Φ, V, hV, hSV, hΦ, hΦinj, hΦdet, hΦimg⟩ := exists_collar hc hd hinj hper
  obtain ⟨O, -, ⟨p₀, hp₀⟩, hO⟩ := Schoenflies.exists_homeomorph_of_contDiffOn_nhds_sphere
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hV hSV hΦ hΦinj hΦdet
  obtain ⟨H, hH0, hHS, hHd, -, hHs⟩ := hO p₀ hp₀
  rw [hΦimg] at hHS
  -- the origin is inside the curve
  have h0 : (0 : ℂ) ∈ H '' ball 0 1 := by
    by_contra hball
    have hq : ∀ w : ℂ, ‖w‖ ≤ 1 → H w ≠ 0 := fun w hw e => by
      rcases hw.lt_or_eq with hlt | heq
      · exact hball ⟨w, mem_ball_zero_iff.2 hlt, e⟩
      · have := hHS ▸ mem_image_of_mem H (mem_sphere_zero_iff_norm.2 heq)
        obtain ⟨t, ht⟩ := this
        exact cyl_ne_zero _ (ht.trans e)
    set r : ℂ → ℂ := fun w => (max 1 ‖w‖)⁻¹ • w
    have hr : ∀ w, ‖r w‖ ≤ 1 := fun w => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
        inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
      exact le_max_right _ _
    obtain ⟨f, hf, hfH⟩ := exists_lift (g := fun w => H (r w))
      (H.continuous.comp (((continuous_const.max continuous_norm).inv₀ fun w =>
        (lt_max_of_lt_left one_pos).ne').smul continuous_id)) fun w => hq _ (hr w)
    set γ : ℝ → ℂ := fun t => H.symm (cyl (c t))
    have hγ : ∀ t, ‖γ t‖ = 1 := fun t => by
      obtain ⟨w, hw, e⟩ := hHS.symm ▸ (mem_range_self t : cyl (c t) ∈ range fun t => cyl (c t))
      simp only [γ, ← e, H.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.1 hw
    obtain ⟨n, hn⟩ := exists_eq_add_int (f := fun t => f (γ t)) (g := c)
      (hf.comp (H.symm.continuous.comp (continuous_cyl.comp hc.continuous))) hc.continuous
      fun t => by
        rw [hfH]
        simp [r, hγ t]
        simp [γ]
    have e : γ 1 = γ 0 := by
      simp only [γ]
      rw [show c 1 = c 0 + 1 by simpa using hper 0, cyl_add_one]
    have h1 := hn 1
    rw [show f (γ 1) = f (γ 0) by rw [e], hn 0, show c 1 = c 0 + 1 by simpa using hper 0] at h1
    exact one_ne_zero (α := ℂ) (by linear_combination -h1)
  -- push the image of the origin to the origin
  obtain ⟨π, -, hπ, hπ0⟩ := FloerAnalysis.BP.exists_diffeomorph_push (S := ℂ)
    (H.isOpenMap _ isOpen_ball) ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      H.continuous.continuousOn) (hH0 ▸ mem_image_of_mem H (mem_ball_self one_pos)) h0
  have hπC : ∀ y ∈ range (fun t => cyl (c t)), π y = y := fun y hy => by
    refine hπ y fun hy' => ?_
    obtain ⟨w, hw, rfl⟩ := hy'
    rw [← hHS] at hy
    have h1 := mem_sphere_zero_iff_norm.1 (H.injective.mem_set_image.1 hy)
    linarith [mem_ball_zero_iff.1 hw]
  have hπd : ∀ y, ContDiffAt ℝ ∞ π y := fun y =>
    (contMDiff_iff_contDiff.1 π.contMDiff).contDiffAt
  have hπs : ∀ y, ContDiffAt ℝ ∞ π.symm y := fun y =>
    (contMDiff_iff_contDiff.1 π.symm.contMDiff).contDiffAt
  refine ⟨H.trans π.toHomeomorph, ?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · show π (H 0) = 0
    rw [hH0, hπ0]
  · show (fun w => π (H w)) '' sphere 0 1 = _
    rw [← image_image π H, hHS]
    exact (image_congr hπC).trans (image_id' _)
  · exact (hπd _).comp w (hHd.contDiffAt (isOpen_compl_singleton.mem_nhds hw))
  · exact (hHs _ fun e => hw (by rw [← π.apply_symm_apply w]; exact e ▸ hπ0)).comp w (hπs w)

/-- A regular real function commuting with the translation by one has a smooth inverse doing the
same. -/
theorem exists_inverse_of_periodic {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hd : ∀ t, deriv a t ≠ 0)
    (hper : ∀ t, a (t + 1) = a t + 1) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, a (b t) = t) ∧ (∀ t, b (a t) = t) ∧
      ∀ t, b (t + 1) = b t + 1 := by
  have hpos : ∀ t, 0 < deriv a t := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_univ (𝕜 := ℝ))
      (fun t _ => ((ha.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := univ)))
      (fun t _ => hd t) with h | h
    · have := strictAnti_of_deriv_neg (fun t => h t (mem_univ t)) zero_lt_one
      linarith [show a 1 = a 0 + 1 by simpa using hper 0]
    · exact fun t => h t (mem_univ t)
  have hmono : StrictMono a := strictMono_of_deriv_pos hpos
  have hint : ∀ n : ℤ, a n = a 0 + n := fun n => by
    have := (Function.Periodic.int_mul (f := fun x => a x - x) (c := 1)
      (fun x => by simp [hper]) n) 0
    simp only [zero_add, mul_one, sub_zero] at this
    linarith
  have hsurj : Function.Surjective a := fun y => by
    set n : ℤ := ⌊y - a 0⌋
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (n : ℝ) ≤ (n + 1 : ℤ) by simp)
      ha.continuous.continuousOn (show y ∈ Icc (a n) (a (n + 1 : ℤ)) by
        rw [hint, hint]
        push_cast
        constructor <;> linarith [Int.floor_le (y - a 0), Int.lt_floor_add_one (y - a 0)])
    exact ⟨x, hx⟩
  set e := (hmono.orderIsoOfSurjective a hsurj).toHomeomorph
  have hb : ∀ t, e.symm (a t) = t := e.symm_apply_apply
  refine ⟨e.symm, e.contDiff_symm_deriv hd (fun t => (ha.differentiable (by simp) t).hasDerivAt)
    ha, e.apply_symm_apply, hb, fun t => ?_⟩
  conv_lhs => rw [← e.apply_symm_apply t, show e (e.symm t) + 1 = a (e.symm t + 1) from
    (hper _).symm, hb]

/-- **Straightening a periodic line.** -/
theorem exists_straightening (hc : ContDiff ℝ ∞ c) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : Function.Injective c) (hper : ∀ t, c (t + 1) = c t + 1) :
    ∃ f g : ℂ → ℂ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ z, g (f z) = z) ∧ (∀ z, f (g z) = z) ∧
      (∀ z, f (z + 1) = f z + 1) ∧ ∀ t : ℝ, f (c t) = t := by
  obtain ⟨H, hH0, hHS, hHd, hHs⟩ := exists_homeomorph hc hd hinj hper
  have hne : ∀ z, H (cyl z) ≠ 0 := fun z e => cyl_ne_zero z (H.injective (e.trans hH0.symm))
  have hne' : ∀ z, H.symm (cyl z) ≠ 0 := fun z e =>
    cyl_ne_zero z (by rw [← H.apply_symm_apply (cyl z), e, hH0])
  obtain ⟨ψ, hψ, hψH⟩ := exists_lift (H.continuous.comp continuous_cyl) hne
  obtain ⟨φ, hφ, hφH⟩ := exists_lift (H.symm.continuous.comp continuous_cyl) hne'
  have hψd : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_of_cyl_comp hψ.continuousAt hψH
      ((hHd _ (cyl_ne_zero z)).comp z contDiff_cyl.contDiffAt)
  have hφd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_of_cyl_comp hφ.continuousAt hφH
      ((hHs _ (cyl_ne_zero z)).comp z contDiff_cyl.contDiffAt)
  simp only [Function.comp_apply] at hψH hφH
  obtain ⟨m, hm⟩ := exists_eq_add_int (hφ.comp hψ) continuous_id fun z => by
    simp [hφH, hψH]
  obtain ⟨m', hm'⟩ := exists_eq_add_int (hψ.comp hφ) continuous_id fun z => by
    simp [hφH, hψH]
  obtain ⟨k, hk⟩ := exists_eq_add_int (f := fun z => ψ (z + 1)) (g := ψ)
    (hψ.comp (continuous_id.add continuous_const)) hψ fun z => by rw [hψH, hψH, cyl_add_one]
  obtain ⟨k', hk'⟩ := exists_eq_add_int (f := fun z => φ (z + 1)) (g := φ)
    (hφ.comp (continuous_id.add continuous_const)) hφ fun z => by rw [hφH, hφH, cyl_add_one]
  simp only [Function.comp_apply, id_eq] at hm hm'
  have hφint : ∀ z (n : ℤ), φ (z + n) = φ z + n * k' := fun z n => by
    have := (Function.Periodic.int_mul (f := fun x => φ x - x * k') (c := (1 : ℂ))
      (fun x => by simp only [hk']; ring) n) z
    simp only [mul_one] at this
    linear_combination this
  have hkk : k = 1 ∨ k = -1 := by
    have h1 : φ (ψ (0 + 1)) = φ (ψ 0) + k * k' := by rw [hk, hφint]
    rw [hm, hm] at h1
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast (by linear_combination -h1 :
      (k : ℂ) * k' = 1))
  have hk2 : (k : ℂ) * k = 1 := by rcases hkk with h | h <;> simp [h]
  have hk2' : (k : ℝ) * k = 1 := by rcases hkk with h | h <;> simp [h]
  -- the lift sending the axis forwards
  set p : ℂ → ℂ := fun z => ψ ((k : ℂ) * z)
  set q : ℂ → ℂ := fun z => (k : ℂ) * (φ z - m)
  have hqp : ∀ z, q (p z) = z := fun z => by
    simp only [p, q, hm, add_sub_cancel_right]
    rw [← mul_assoc, hk2, one_mul]
  have hpq : ∀ z, p (q z) = z := fun z => by
    have hsurj : ψ (φ (z - m') ) = z := by rw [hm']; ring
    have e : φ z - m = φ (z - m') := by
      conv_lhs => rw [← hsurj, hm]
      ring
    simp only [p, q, ← mul_assoc, hk2, one_mul, e, hsurj]
  have hp1 : ∀ z, p (z + 1) = p z + 1 := fun z => by
    rcases hkk with rfl | rfl
    · simpa [p] using hk z
    · have := hk (-z - 1)
      simp only [p, Int.cast_neg, Int.cast_one, neg_one_mul, neg_add]
      rw [show -z + -1 = -z - 1 by ring]
      rw [sub_add_cancel] at this
      simp at this
      linear_combination -this
  have hq1 : ∀ z, q (z + 1) = q z + 1 := fun z => by
    conv_lhs => rw [← hpq z, ← hp1, hqp]
  have hqd : ContDiff ℝ ∞ q := contDiff_const.mul (hφd.sub contDiff_const)
  -- the line runs along the image of the axis
  have himag : ∀ t, (q (c t)).im = 0 := fun t => by
    obtain ⟨w, hw, e⟩ := hHS.symm ▸ (mem_range_self t : cyl (c t) ∈ range fun t => cyl (c t))
    have h1 : ‖cyl (φ (c t))‖ = 1 := by
      rw [hφH, ← e, H.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.1 hw
    simp [q, norm_cyl_eq_one_iff.1 h1]
  set a : ℝ → ℝ := fun t => (q (c t)).re
  have hca : ∀ t, q (c t) = a t := fun t => Complex.ext rfl (by simp [himag t])
  have had : ContDiff ℝ ∞ a := reCLM.contDiff.comp (hqd.comp hc)
  have ha1 : ∀ t, a (t + 1) = a t + 1 := fun t => by simp [a, hper, hq1]
  have ha0 : ∀ t, deriv a t ≠ 0 := fun t e => hd t (by
    have h : HasDerivAt (fun t => ((a t : ℝ) : ℂ)) 0 t := by
      simpa [e] using ((had.differentiable (by simp) t).hasDerivAt).ofReal_comp
    have hp : ContDiff ℝ ∞ p := hψd.comp (contDiff_const.mul contDiff_id)
    have h2 := ((hp.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h
    rw [map_zero] at h2
    have h3 : c = p ∘ fun t => ((a t : ℝ) : ℂ) := funext fun t => by
      simp [Function.comp_apply, ← hca, hpq]
    rw [h3]
    exact h2.deriv)
  obtain ⟨b, hb, hab, hba, hb1⟩ := exists_inverse_of_periodic had ha0 ha1
  refine ⟨fun z => (b (q z).re : ℂ) + (q z).im * I,
    fun z => p ((a z.re : ℂ) + z.im * I),
    ((ofRealCLM.contDiff.comp (hb.comp (reCLM.contDiff.comp hqd))).add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp hqd)).mul contDiff_const)),
    (hψd.comp (contDiff_const.mul ((ofRealCLM.contDiff.comp (had.comp reCLM.contDiff)).add
      ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)))),
    fun z => ?_, fun z => ?_, fun z => ?_, fun t => ?_⟩
  · simp [hab, re_add_im, hpq]
  · simp [hqp, hba, re_add_im]
  · simp [hq1, hb1, add_right_comm]
  · simp [hca, hba]

end BorderedFloer.CurveFloer.Cylinder
