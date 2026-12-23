/-
The zero section and the shifted conormal of a knot are a closed Lagrangian submanifold.
-/
import Canon.Lemmas.BareCurves.Brane.Range
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The threefold is Lagrangian

## Main results

* `BareCurves.fderiv_conormalPoint_zero`: the tangent spaces of the shifted conormal.
* `BareCurves.contMDiffAt_phaseBrane`: the threefold is smooth, with its tangent spaces.
* `BareCurves.isLagrangianEmbedding_phaseBrane`: it is closed and Lagrangian.
-/

open Homfly (shadow)
open KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private theorem continuous_norm_shadow : Continuous fun p : R3 => ‖shadow p‖ :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : R3 => (p 0, p 1))).norm

/-- The parts are open. -/
theorem eventually_phasePart_eq (m : thickening phaseRegion) :
    ∀ᶠ m' : thickening phaseRegion in 𝓝 m, phasePart m' = phasePart m := by
  have hc := (continuous_norm_shadow.comp
    (continuous_subtype_val (p := (· ∈ thickening phaseRegion)))).continuousAt (x := m)
  rcases mem_thickening_phaseRegion.1 m.2 with h | h
  · have h1 : ‖shadow (m : R3)‖ < 3 / 4 := h.trans (by norm_num)
    filter_upwards [hc.eventually_lt continuousAt_const h1] with m' hm'
    exact (if_pos hm').trans (if_pos h1).symm
  · have h1 : 3 / 4 < ‖shadow (m : R3)‖ := lt_trans (by norm_num) h.1
    filter_upwards [continuousAt_const.eventually_lt hc h1] with m' hm'
    exact (if_neg hm'.not_gt).trans (if_neg h1.not_gt).symm

/-- The derivative of a map with a smooth left inverse. -/
private theorem bijective_fderiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ V = Module.finrank ℝ W) {f : V → W} {g : W → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    Function.Bijective (fderiv ℝ f x) := by
  have h1 := ((hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
    (h.mono fun y hy => hy.symm)).unique (hasFDerivAt_id x)
  have h2 : Function.Injective (fderiv ℝ f x) :=
    Function.LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => DFunLike.congr_fun h1 v
  exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℝ f x).toLinearMap)).1 h2⟩

/-- A map of the threefold that is given by a smooth map of three-space. -/
private theorem contMDiffAt_and_threefoldDeriv_eq {i : thickening phaseRegion → Phase}
    {m : thickening phaseRegion} {F : R3 → Phase} (hF : ContDiffAt ℝ ∞ F m)
    (hi : ∀ᶠ m' in 𝓝 m, i m' = F m') :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Phase) ∞ i m ∧ threefoldDeriv i m = fderiv ℝ F m := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : thickening phaseRegion → R3) :=
    contMDiff_subtype_val
  refine ⟨(hF.contMDiffAt.comp m (h1 m)).congr_of_eventuallyEq hi, ?_⟩
  have h2 := ((hF.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp m
    ((h1.mdifferentiableAt (by simp)).hasMFDerivAt)).congr_of_eventuallyEq hi
  rw [mfderiv_opens_subtype_val] at h2
  exact h2.mfderiv

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} (h : IsConormalFrame K b g N N')

include h

/-- The part of the covectors that does not depend on the fibre is smooth. -/
private theorem contDiff_shiftCovector :
    ContDiff ℝ ∞ fun t => (b t / ‖deriv (K 0) t‖ ^ 2) • deriv (K 0) t := by
  have hK : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  exact (h.contDiff_shift.1.div (hK.norm_sq ℝ) fun t => by simpa using K.deriv_ne_zero 0 t).smul hK

theorem contDiff_conormalPoint_zero : ContDiff ℝ ∞ (conormalPoint K b g N N' 0 0 0) := by
  have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun x : ℝ × ℂ => f x.1 := hf.comp contDiff_fst
  rw [funext (conormalPoint_zero h)]
  exact (h1 (K.contDiff 0)).prodMk (((((h1 h.contDiff_shift.2).mul
    (Complex.reCLM.contDiff.comp contDiff_snd)).smul (h1 h.contDiff.1)).add
      (((h1 h.contDiff_shift.2).mul (Complex.imCLM.contDiff.comp contDiff_snd)).smul
        (h1 h.contDiff.2))).add (h1 (contDiff_shiftCovector h)))

/-- **The tangent spaces of the shifted conormal.** -/
theorem fderiv_conormalPoint_zero (x : ℝ × ℂ) : ∃ Z : Space, ∀ w : ℝ × ℂ,
    fderiv ℝ (conormalPoint K b g N N' 0 0 0) x w = (w.1 • deriv (K 0) x.1,
      w.1 • Z + (g x.1 * w.2.re) • N x.1 + (g x.1 * w.2.im) • N' x.1) := by
  have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : ContDiff ℝ ∞ f) :
      HasFDerivAt (fun x : ℝ × ℂ => f x.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f x.1)).comp (.fst ℝ ℝ ℂ)) x :=
    ((hf.differentiable (by simp) x.1).hasDerivAt.hasFDerivAt).comp x hasFDerivAt_fst
  have h2 := (h1 (K.contDiff 0)).prodMk (((((h1 h.contDiff_shift.2).mul
    (Complex.reCLM.hasFDerivAt.comp x hasFDerivAt_snd)).smul (h1 h.contDiff.1)).add
      (((h1 h.contDiff_shift.2).mul (Complex.imCLM.hasFDerivAt.comp x hasFDerivAt_snd)).smul
        (h1 h.contDiff.2))).add (h1 (contDiff_shiftCovector h)))
  refine ⟨(deriv g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.re) • deriv N x.1 +
    (deriv g x.1 * x.2.im) • N' x.1 + (g x.1 * x.2.im) • deriv N' x.1 +
      deriv (fun t => (b t / ‖deriv (K 0) t‖ ^ 2) • deriv (K 0) t) x.1, fun w => ?_⟩
  rw [funext (conormalPoint_zero h)]
  refine (DFunLike.congr_fun h2.fderiv w).trans (Prod.ext (by simp) ?_)
  simp
  module

/-- **The tangent spaces of the threefold**: those of the zero section and of the shifted conormal.
-/
theorem contMDiffAt_phaseBrane (m : thickening phaseRegion) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Phase) ∞ (phaseBrane K b g N N') m ∧
    ((phasePart m = 0 ∧ ∃ T : R3 →L[ℝ] Space, Function.Bijective T ∧
      ∀ v, threefoldDeriv (phaseBrane K b g N N') m v = (T v, (0 : Space))) ∨
    ∃ x, ringPoint x = m ∧ ∃ T : R3 →L[ℝ] ℝ × ℂ, Function.Bijective T ∧
      ∀ v, threefoldDeriv (phaseBrane K b g N N') m v =
        fderiv ℝ (conormalPoint K b g N N' 0 0 0) x (T v)) := by
  by_cases hm : phasePart m = 0
  · have h0 : ‖shadow (m : R3)‖ < 1 / 2 := (mem_thickening_phaseRegion.1 m.2).resolve_right
      fun h1 => by
        have h2 : ‖shadow (m : R3)‖ < 3 / 4 := by
          by_contra h3
          exact one_ne_zero ((if_neg h3).symm.trans hm)
        linarith [h1.1]
    have h1 := contDiffAt_discPoint h0
    obtain ⟨h2, h3⟩ := contMDiffAt_and_threefoldDeriv_eq (i := phaseBrane K b g N N') (m := m)
      (F := fun p => (discPoint p, 0)) (h1.prodMk contDiffAt_const)
        ((eventually_phasePart_eq m).mono fun m' hm' => if_pos (hm'.trans hm))
    refine ⟨h2, .inl ⟨hm, fderiv ℝ discPoint m, ?_, fun v => ?_⟩⟩
    · refine bijective_fderiv rfl (h1.differentiableAt (by simp))
        (contDiff_discInverse.differentiable (by simp) _) ?_
      filter_upwards [continuous_norm_shadow.continuousAt.eventually_lt continuousAt_const h0]
        with p hp using discInverse_discPoint hp
    · rw [h3]
      exact DFunLike.congr_fun ((h1.differentiableAt (by simp)).hasFDerivAt.prodMk
        (hasFDerivAt_const (0 : Space) _)).fderiv v
  · obtain ⟨x, rfl⟩ : ∃ x, ringPoint x = m := ⟨_, ringPoint_torusCoord 0 hm⟩
    have h0 := norm_shadow_torusPoint_mem x
    have h1 : ContDiffAt ℝ ∞ (torusCoord x.1) (ringPoint x) := contDiffAt_torusCoord x
    have h4 : torusCoord x.1 (ringPoint x) = x := torusCoord_torusPoint x
    obtain ⟨h2, h3⟩ := contMDiffAt_and_threefoldDeriv_eq (i := phaseBrane K b g N N')
      (m := ringPoint x) (F := fun p => conormalPoint K b g N N' 0 0 0 (torusCoord x.1 p))
        ((contDiff_conormalPoint_zero h).contDiffAt.comp _ h1)
          ((eventually_phasePart_eq (ringPoint x)).mono fun m' hm' => by
            rw [← phaseBrane_ringPoint h, ringPoint_torusCoord x.1 (hm' ▸ hm)])
    refine ⟨h2, .inr ⟨x, rfl, fderiv ℝ (torusCoord x.1) (ringPoint x), ?_, fun v => ?_⟩⟩
    · refine bijective_fderiv (g := fun x => (torusPoint x : R3)) (by simp)
        (h1.differentiableAt (by simp)) (contDiff_coe_torusPoint.differentiable (by simp) _) ?_
      filter_upwards [continuous_norm_shadow.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds h0)] with p hp using congrArg Subtype.val
          (torusPoint_torusCoord x.1 ⟨p, Homfly.Annulus.mem_thickening_region.2 hp⟩)
    · rw [h3]
      have h5 := (((contDiff_conormalPoint_zero h).differentiable (by simp) _).hasFDerivAt.comp _
        (h1.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h4] at h5
      exact DFunLike.congr_fun h5 v

/-- The coordinates of a normal vector. -/
private theorem inner_frame (t r s : ℝ) :
    ⟪r • N t + s • N' t, N t⟫ = r ∧ ⟪r • N t + s • N' t, N' t⟫ = s := by
  obtain ⟨h1, h2⟩ := h.orthonormal t
  have h3 : ‖N t‖ = 1 := h1 0
  have h4 : ‖N' t‖ = 1 := h1 1
  have h5 : ⟪N t, N' t⟫ = 0 := h2 (i := 0) (j := 1) (by simp)
  have h6 : ⟪N' t, N t⟫ = 0 := h2 (i := 1) (j := 0) (by simp)
  simp [inner_add_left, real_inner_smul_left, h3, h4, h5, h6]

theorem injective_threefoldDeriv_phaseBrane (m : thickening phaseRegion) :
    Function.Injective (threefoldDeriv (E := Phase) (phaseBrane K b g N N') m) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rcases (contMDiffAt_phaseBrane h m).2 with ⟨-, T, hT, hT'⟩ | ⟨x, -, T, hT, hT'⟩ <;>
    refine hT.1 (Eq.trans ?_ (map_zero T).symm) <;> rw [hT'] at hv
  · exact congrArg Prod.fst hv
  · obtain ⟨Z, hZ⟩ := fderiv_conormalPoint_zero h x
    rw [hZ] at hv
    have h1 : (T v).1 = 0 := (smul_eq_zero.1 (congrArg Prod.fst hv)).resolve_right
      (K.deriv_ne_zero 0 x.1)
    have h2 := congrArg Prod.snd hv
    simp only [h1, zero_smul, zero_add] at h2
    obtain ⟨h3, h4⟩ := inner_frame h x.1 (g x.1 * (T v).2.re) (g x.1 * (T v).2.im)
    rw [h2] at h3 h4
    have h5 := (h.shift_pos x.1).2.ne'
    refine Prod.ext h1 (Complex.ext ?_ ?_)
    · simpa [h5] using h3
    · simpa [h5] using h4

/-- The values of the covectors of the shifted conormal. -/
theorem inner_conormalPoint_zero (x : ℝ × ℂ) :
    ⟪(conormalPoint K b g N N' 0 0 0 x).2, N x.1⟫ = g x.1 * x.2.re ∧
    ⟪(conormalPoint K b g N N' 0 0 0 x).2, N' x.1⟫ = g x.1 * x.2.im ∧
    ⟪(conormalPoint K b g N N' 0 0 0 x).2, deriv (K 0) x.1⟫ = b x.1 := by
  obtain ⟨h1, h2⟩ := inner_frame h x.1 (g x.1 * x.2.re) (g x.1 * x.2.im)
  obtain ⟨h3, h4⟩ := h.inner_deriv x.1
  have h5 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 x.1)
  rw [conormalPoint_zero h]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, h1, real_inner_smul_left, real_inner_comm, h3, mul_zero, add_zero]
  · rw [inner_add_left, h2, real_inner_smul_left, real_inner_comm, h4, mul_zero, add_zero]
  · simp [inner_add_left, real_inner_smul_left, h3, h4, h5]

/-- The points of the two parts. -/
private theorem phaseBrane_cases (a : ℝ) (m : thickening phaseRegion) :
    (‖shadow (m : R3)‖ < 1 / 2 ∧ phaseBrane K b g N N' m = (discPoint m, 0)) ∨
      ringPoint (torusCoord a m) = m ∧
        phaseBrane K b g N N' m = conormalPoint K b g N N' 0 0 0 (torusCoord a m) := by
  by_cases hm : phasePart m = 0
  · refine .inl ⟨(mem_thickening_phaseRegion.1 m.2).resolve_right fun h1 => ?_, if_pos hm⟩
    exact one_ne_zero ((if_neg (by linarith [h1.1])).symm.trans hm)
  · have h1 := ringPoint_torusCoord a hm
    exact .inr ⟨h1, by rw [← phaseBrane_ringPoint h, h1]⟩

theorem injective_phaseBrane : Function.Injective (phaseBrane K b g N N') := by
  have h0 (x : ℝ × ℂ) (y : Space) (hx : conormalPoint K b g N N' 0 0 0 x = (y, 0)) : False := by
    have h1 := (inner_conormalPoint_zero h x).2.2
    rw [hx, inner_zero_left] at h1
    exact (h.shift_pos x.1).1.ne h1
  intro m m' hm
  rcases phaseBrane_cases h 0 m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases phaseBrane_cases h 0 m' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at hm
  · refine Subtype.ext ?_
    rw [← discInverse_discPoint h1, (Prod.mk.inj hm).1, discInverse_discPoint h3]
  · exact (h0 _ _ hm.symm).elim
  · exact (h0 _ _ hm).elim
  · rw [← h1, ← h3]
    generalize torusCoord 0 m = x at hm
    generalize torusCoord 0 m' = x' at hm
    obtain ⟨h5, h6, -⟩ := inner_conormalPoint_zero h x
    obtain ⟨h7, h8, -⟩ := inner_conormalPoint_zero h x'
    have h9 : K 0 x.1 = K 0 x'.1 := by
      have h10 := congrArg Prod.fst hm
      rwa [conormalPoint_zero h, conormalPoint_zero h] at h10
    obtain ⟨-, k, hk⟩ := K.injective h9
    have h10 : x.1 = x'.1 + k * (2 * Real.pi) := by linarith
    rw [hm, h10, h.periodic.1.int_mul k, h7, h.periodic_shift.2.int_mul k] at h5
    rw [hm, h10, h.periodic.2.int_mul k, h8, h.periodic_shift.2.int_mul k] at h6
    have h11 := (h.shift_pos x'.1).2.ne'
    have h12 : torusPoint x' = torusPoint x := torusPoint_eq_iff.2 ⟨k, Prod.ext h10 (by
      rw [Prod.snd_add, add_zero]
      exact Complex.ext (mul_left_cancel₀ h11 h5).symm (mul_left_cancel₀ h11 h6).symm)⟩
    have h13 : (torusPoint x : R3) = torusPoint x' := congrArg Subtype.val h12.symm
    exact Subtype.ext h13

/-- The threefold is a closed part of the cotangent bundle. -/
theorem isClosedEmbedding_phaseBrane : IsClosedEmbedding (phaseBrane K b g N N') := by
  have hc : Continuous (phaseBrane K b g N N') :=
    (show ContMDiff (𝓡 3) 𝓘(ℝ, Phase) ∞ _ from fun m => (contMDiffAt_phaseBrane h m).1).continuous
  refine .of_continuous_injective_isClosedMap hc (injective_phaseBrane h)
    (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩).isClosedMap
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨ε, hε, hg⟩ : ∃ ε > 0, ∀ t ∈ Icc 0 (2 * Real.pi), ε ≤ g t := by
    obtain ⟨t, ht, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
      h.contDiff_shift.2.continuous.continuousOn
    exact ⟨g t, (h.shift_pos t).2, h1⟩
  let d (x : Space) : thickening phaseRegion :=
    ⟨discInverse x, mem_thickening_phaseRegion.2 (.inl (norm_shadow_discInverse_lt x))⟩
  have hd : Continuous d := contDiff_discInverse.continuous.subtype_mk _
  have hr : Continuous ringPoint := contDiff_coe_torusPoint.continuous.subtype_mk _
  refine ((((isCompact_closedBall (0 : Space) R).image hd).union
    ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).prod
      (isCompact_closedBall (0 : ℂ) (R / ε + R / ε)) |>.image hr))).of_isClosed_subset
        (hC.isClosed.preimage hc) fun m hm => ?_
  have h1 : ‖phaseBrane K b g N N' m‖ ≤ R := hR _ hm
  rcases phaseBrane_cases h Real.pi m with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h3] at h1
    exact .inl ⟨discPoint m, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans h1),
      Subtype.ext (discInverse_discPoint h2)⟩
  · rw [h3] at h1
    have h4 : (torusCoord Real.pi m).1 ∈ Icc 0 (2 * Real.pi) := by
      have h5 := Complex.arg_mem_Ioc (shadow (m : R3) * Complex.exp (-Real.pi * Complex.I))
      rw [torusCoord]
      constructor <;> linarith [h5.1, h5.2]
    refine .inr ⟨torusCoord Real.pi m, ⟨h4, ?_⟩, h2⟩
    generalize torusCoord Real.pi m = x at h1 h4
    obtain ⟨h5, h6, -⟩ := inner_conormalPoint_zero h x
    have h7 (r : ℝ) (y : Space) (hy : ‖y‖ = 1)
        (hr : ⟪(conormalPoint K b g N N' 0 0 0 x).2, y⟫ = g x.1 * r) : |r| ≤ R / ε := by
      have h8 := abs_real_inner_le_norm (conormalPoint K b g N N' 0 0 0 x).2 y
      rw [hr, hy, mul_one, abs_mul, abs_of_pos (h.shift_pos x.1).2] at h8
      rw [le_div_iff₀ hε, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hg _ h4) (abs_nonneg r)).trans
        (h8.trans ((le_max_right _ _).trans h1))
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
      (h7 _ _ ((h.orthonormal x.1).1 0) h5) (h7 _ _ ((h.orthonormal x.1).1 1) h6))

/-- The symplectic form vanishes on the threefold. -/
theorem phaseForm_threefoldDeriv_phaseBrane (m : thickening phaseRegion) (v w : R3) :
    phaseForm ![threefoldDeriv (phaseBrane K b g N N') m v,
      threefoldDeriv (phaseBrane K b g N N') m w] = 0 := by
  rw [phaseForm_apply, liouvillePairing]
  rcases (contMDiffAt_phaseBrane h m).2 with ⟨-, T, -, hT⟩ | ⟨x, -, T, -, hT⟩
  · simp [hT]
  · obtain ⟨Z, hZ⟩ := fderiv_conormalPoint_zero h x
    simp [hT, hZ, inner_add_left, real_inner_smul_left, real_inner_smul_right, h.inner_deriv x.1]
    ring

/-- **The threefold is closed and Lagrangian.** -/
theorem isLagrangianEmbedding_phaseBrane :
    phase.IsLagrangianEmbedding (𝓡 3) (phaseBrane K b g N N') ∧
      range (phaseBrane K b g N N') = {q | q.2 = 0} ∪ knotConormal K b ∧
      IsClosed (range (phaseBrane K b g N N')) := by
  have hc := isClosedEmbedding_phaseBrane h
  exact ⟨⟨⟨hc.isEmbedding, fun m => (contMDiffAt_phaseBrane h m).1,
    injective_threefoldDeriv_phaseBrane h⟩, by simp, phaseForm_threefoldDeriv_phaseBrane h⟩,
    Set.ext fun q => mem_range_phaseBrane h, hc.isClosed_range⟩

end BareCurves
