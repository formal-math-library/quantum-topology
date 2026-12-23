/-
A function made quadratic near an extremum without losing the radial derivative.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Keeping

/-!
# Radial change of a function near an extremum

Near a minimum with positive second derivative a function increases along the rays and lies above
`u 0 + c |y|²`. Blending it with this quadratic form by a radial cut-off keeps it increasing along
the rays. On a manifold this gives a Morse chart at an extremum with the same lines through the
centre as a given chart.

## Main results

* `FloerAnalysis.KnotSplit.exists_radial_change`: the change in coordinates;
* `FloerAnalysis.KnotSplit.exists_isMorseChart_radial`: the change on a three-manifold.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a minimum with positive second derivative a function increases along the rays and lies
above a quadratic form. -/
theorem exists_quadratic_lower {u : E → ℝ} {S : Set E} (hS : IsOpen S) (h0 : (0 : E) ∈ S)
    (hu : ContDiffOn ℝ ∞ u S) (h1 : fderiv ℝ u 0 = 0)
    (h2 : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) 0 v v) :
    ∃ r > 0, ∃ c > 0, closedBall 0 r ⊆ S ∧ ∀ y ∈ closedBall 0 r, y ≠ 0 →
      0 < fderiv ℝ u y y ∧ u 0 + c * ‖y‖ ^ 2 ≤ u y := by
  set B := fderiv ℝ (fderiv ℝ u) 0
  obtain ⟨m, hm, hB⟩ : ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ B v v := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) (f := fun v => B v v) (by fun_prop)
    refine ⟨B v₀ v₀, h2 _ fun h => by simp [h] at hv₀, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h : B v₀ v₀ ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hmin (show ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 by simp [norm_smul, hvn])
    calc B v₀ v₀ * ‖v‖ ^ 2 ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = B v v := by simp; field_simp
  have hd : HasFDerivAt (fderiv ℝ u) B 0 :=
    (((hu.contDiffAt (hS.mem_nhds h0)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hS.mem_nhds h0) (hd.isLittleO.def (half_pos hm)))
  have hlow : ∀ y ∈ closedBall (0 : E) r, m / 2 * ‖y‖ ^ 2 ≤ fderiv ℝ u y y := by
    intro y hy
    have h := (hball hy).2
    simp only [mem_ofPred_eq, h1, sub_zero] at h
    have h' : |(fderiv ℝ u y - B y) y| ≤ m / 2 * ‖y‖ * ‖y‖ :=
      ((fderiv ℝ u y - B y).le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [sub_apply] at h'
    nlinarith [abs_le.1 h', hB y]
  refine ⟨r, hr, m / 4, by positivity, fun y hy => (hball hy).1, fun y hy hy0 =>
    ⟨lt_of_lt_of_le (by positivity) (hlow y hy), ?_⟩⟩
  set g : ℝ → ℝ := fun t => u (t • y) - m / 4 * ‖y‖ ^ 2 * t ^ 2 with hg
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ closedBall (0 : E) r := fun t ht => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.1 hy)
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ u (t • y) y - m / 4 * ‖y‖ ^ 2 * (2 * t)) t := fun t ht => by
    have h := ((hu.contDiffAt (hS.mem_nhds (hball (hin t ht)).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const y).congr_deriv (one_smul ℝ y))
    exact h.sub (((hasDerivAt_pow 2 t).const_mul (m / 4 * ‖y‖ ^ 2)).congr_deriv (by simp))
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hgd t (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    have h := hlow _ (hin t (Ioo_subset_Icc_self ht))
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.1.le] at h
    nlinarith [ht.1]
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp [hg] at h01
  linarith

/-- A function with a minimum with positive second derivative is made quadratic near it inside a
ball, keeping its increase along the rays. -/
theorem exists_radial_change {u : E → ℝ} {S : Set E} (hS : IsOpen S) (h0 : (0 : E) ∈ S)
    (hu : ContDiffOn ℝ ∞ u S) (h1 : fderiv ℝ u 0 = 0)
    (h2 : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) 0 v v) :
    ∃ r > 0, ∃ c > 0, ∃ G : E → ℝ, closedBall 0 r ⊆ S ∧ ContDiffOn ℝ ∞ G S ∧
      (∀ y, r ≤ ‖y‖ → G y = u y) ∧ (∀ᶠ y in 𝓝 0, G y = u 0 + c * ‖y‖ ^ 2) ∧
      ∀ y ∈ closedBall 0 r, y ≠ 0 → 0 < fderiv ℝ u y y ∧ 0 < fderiv ℝ G y y := by
  obtain ⟨r, hr, c, hc, hrS, hlow⟩ := exists_quadratic_lower hS h0 hu h1 h2
  set w : E → ℝ := fun y => 2 * ‖y‖ ^ 2 / r ^ 2 - 1
  set χ : E → ℝ := fun y => 1 - Real.smoothTransition (w y)
  set G : E → ℝ := fun y => u y + χ y * (u 0 + c * ‖y‖ ^ 2 - u y)
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _).sub contDiff_const
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (Real.smoothTransition.contDiff.comp hw)
  refine ⟨r, hr, c, hc, G, hrS, hu.add (hχ.contDiffOn.mul
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffOn.sub hu)),
    fun y hy => ?_, ?_, fun y hy hy0 => ⟨(hlow y hy hy0).1, ?_⟩⟩
  · have : 1 ≤ w y := by
      have : r ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hr.le hy 2
      simp only [w]
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      linarith
    simp [G, χ, Real.smoothTransition.one_of_one_le this]
  · filter_upwards [(hw.continuous.tendsto' 0 (-1) (by simp [w])).eventually
      (eventually_le_nhds (show (-1 : ℝ) < 0 by norm_num))] with y hy
    simp [G, χ, Real.smoothTransition.zero_of_nonpos hy]
  obtain ⟨hpos, hle⟩ := hlow y hy hy0
  have hyu := ((hu.contDiffAt (hS.mem_nhds (hrS hy))).differentiableAt (by simp)).hasFDerivAt
  -- the derivatives along the ray
  have hline : HasDerivAt (fun t : ℝ => t • y) y 1 :=
    ((hasDerivAt_id (1 : ℝ)).smul_const y).congr_deriv (one_smul ℝ y)
  have hu' : HasDerivAt (fun t : ℝ => u (t • y)) (fderiv ℝ u y y) 1 :=
    hyu.comp_hasDerivAt_of_eq (1 : ℝ) hline (one_smul ℝ y).symm
  have hw' : HasDerivAt (fun t : ℝ => w (t • y)) (4 * ‖y‖ ^ 2 / r ^ 2) 1 := by
    refine ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul (2 * ‖y‖ ^ 2 / r ^ 2)).sub_const 1)
      |>.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [w, norm_smul, mul_pow, sq_abs]
    ring
  set d := deriv Real.smoothTransition (w y)
  have hd : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  have hχ' : HasDerivAt (fun t : ℝ => χ (t • y)) (-(d * (4 * ‖y‖ ^ 2 / r ^ 2))) 1 := by
    have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) (w y)).hasDerivAt
    exact ((h.comp_of_eq (1 : ℝ) hw' (by rw [one_smul])).const_sub 1).congr_deriv rfl
  have hq : HasDerivAt (fun t : ℝ => u 0 + c * ‖t • y‖ ^ 2 - u (t • y))
      (2 * c * ‖y‖ ^ 2 - fderiv ℝ u y y) 1 := by
    refine HasDerivAt.sub ?_ hu'
    refine ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul (c * ‖y‖ ^ 2)).const_add (u 0))
      |>.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [norm_smul, mul_pow, sq_abs]
    ring
  have hG : HasDerivAt (fun t : ℝ => G (t • y)) _ 1 := hu'.add (hχ'.mul hq)
  have hGy : DifferentiableAt ℝ G y := hyu.differentiableAt.add
    (((hχ.differentiable (by simp)) y).mul (((contDiff_const.add (contDiff_const.mul
      (contDiff_norm_sq ℝ))).differentiable (n := ∞) (by simp) y).sub hyu.differentiableAt))
  rw [(hGy.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (one_smul ℝ y).symm).unique hG]
  simp only [one_smul]
  have hχI : χ y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hlast : 0 ≤ -(d * (4 * ‖y‖ ^ 2 / r ^ 2)) * (u 0 + c * ‖y‖ ^ 2 - u y) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith)
  have hq0 : 0 < 2 * c * ‖y‖ ^ 2 := by positivity
  rcases hχI.1.eq_or_lt with h | h
  · rw [← h]
    nlinarith
  · nlinarith [mul_pos h hq0, mul_nonneg (sub_nonneg.2 hχI.2) hpos.le]

end Space

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ} {p : M.carrier}
  {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}

/-- Inside a neighbourhood of an extremum, of index `i`, a Morse function gets a Morse chart
which is a multiple of a given chart, keeping the sign of its derivative along the rays. -/
theorem exists_isMorseChart_radial (hf : IsMorseFunction (𝓡 3) f) {i : ℕ} (hi : i = 0 ∨ i = 3)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (he0 : e p = 0)
    (hc : IsCriticalPoint (𝓡 3) f p)
    (hpos : ∀ v, v ≠ 0 → 0 < morseSign i (0 : Fin 3) * chartHessian (𝓡 3) f p v v)
    {U : Set M.carrier} (hU : IsOpen U) (hpU : p ∈ U) (hUe : U ⊆ e.source) :
    ∃ f', IsMorseFunction (𝓡 3) f' ∧ (∀ x ∉ U, f' =ᶠ[𝓝 x] f) ∧
      (∀ x, IsCriticalPoint (𝓡 3) f' x ↔ IsCriticalPoint (𝓡 3) f x) ∧
      (∀ x ∈ U, x ≠ p → f' =ᶠ[𝓝 x] f ∨
        0 < morseSign i (0 : Fin 3) * fderiv ℝ (f' ∘ e.symm) (e x) (e x)) ∧
      ∃ ψ, IsMorseChart f' p i ψ ∧ ψ.source ⊆ e.source ∧
        ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ ψ.source, ψ x = a • e x := by
  classical
  set σ := morseSign i (0 : Fin 3)
  have hσl : ∀ l : Fin 3, morseSign i l = σ := fun l => by
    rcases hi with rfl | rfl <;> simp [σ, morseSign, l.isLt]
  have hσσ : σ * σ = 1 := morseSign_mul_self i _
  have hpe := hUe hpU
  have hf2 : ∀ x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f x := fun x =>
    hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  set S := e.target ∩ e.symm ⁻¹' U
  have hS : IsOpen S := e.isOpen_inter_preimage_symm hU
  have hs0 : e.symm 0 = p := he0 ▸ e.left_inv hpe
  have h0S : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S :=
    ⟨he0 ▸ e.map_source hpe, show e.symm 0 ∈ U by rwa [hs0]⟩
  have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) S := (contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hf.1 (contMDiffOn_symm_of_mem_maximalAtlas he))).mono
      inter_subset_left
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => σ * f (e.symm y)
  have hu1 : fderiv ℝ (f ∘ e.symm) 0 = 0 := by
    simpa [he0] using (isCriticalPoint_iff_fderiv_extend_eq_zero he hpe
      BoundarylessManifold.isInteriorPoint (hf2 p)).1 hc
  have hdu : ∀ y ∈ S, fderiv ℝ u y = σ • fderiv ℝ (f ∘ e.symm) y := fun y hy =>
    fderiv_const_mul ((hfe.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)) σ
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas he hpe (hf2 p) hc
  have hu2 : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) 0 v v := fun v hv => by
    have hev : fderiv ℝ u =ᶠ[𝓝 0] fun y => σ • fderiv ℝ (f ∘ e.symm) y :=
      eventually_of_mem (hS.mem_nhds h0S) hdu
    have hd2 := ((hfe.contDiffAt (hS.mem_nhds h0S)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_fun_const_smul hd2]
    have := hpos (T.symm v) (by simpa using hv)
    rw [hT, he0, T.apply_symm_apply] at this
    simpa using this
  obtain ⟨r, hr, c, hc0, G, hrS, hG, hGout, hGin, hGd⟩ := exists_radial_change hS h0S
    (u := u) (contDiffOn_const.mul hfe) (by rw [hdu 0 h0S, hu1, smul_zero]) hu2
  set f' : M.carrier → ℝ := fun x => if x ∈ U then σ * G (e x) else f x with hf'
  set C : Set M.carrier := e.symm '' closedBall 0 r
  have hC : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (hrS.trans inter_subset_left))).isClosed
  have hCU : C ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrS hy).2
  have hfar : ∀ x ∉ C, f' =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun z hz => by
      by_cases hzU : z ∈ U
      · have : r ≤ ‖e z‖ := by
          by_contra h
          exact hz ⟨e z, by simpa using (not_le.1 h).le, e.left_inv (hUe hzU)⟩
        simp [hf', hzU, hGout _ this, u, e.left_inv (hUe hzU), ← mul_assoc, hσσ]
      · simp [hf', hzU]
  have hon : ∀ x ∈ U, f' =ᶠ[𝓝 x] fun z => σ * G (e z) := fun x hx =>
    eventually_of_mem (hU.mem_nhds hx) fun z hz => if_pos hz
  have hmem : ∀ {x}, x ∈ U → e x ∈ S := fun {x} hx =>
    ⟨e.map_source (hUe hx), show e.symm (e x) ∈ U by rwa [e.left_inv (hUe hx)]⟩
  have hf's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ U
    · exact (contMDiffAt_const.mul
        ((hG.contDiffAt (hS.mem_nhds (hmem hx))).contMDiffAt.comp x
          (contMDiffAt_of_mem_maximalAtlas he (hUe hx)))).congr_of_eventuallyEq (hon x hx)
    · exact hf.1.contMDiffAt.congr_of_eventuallyEq (hfar x fun h => hx (hCU h))
  have hrad : ∀ x ∈ U, x ∈ C → x ≠ p → 0 < σ * fderiv ℝ (f' ∘ e.symm) (e x) (e x) := by
    intro x hx hxC hxp
    have hev : f' ∘ e.symm =ᶠ[𝓝 (e x)] fun y => σ * G y :=
      eventually_of_mem (hS.mem_nhds (hmem hx)) fun y hy => by
        simp [hf', show e.symm y ∈ U from hy.2, e.right_inv hy.1]
    obtain ⟨y, hy, rfl⟩ := hxC
    rw [e.right_inv (hrS hy).1] at hev ⊢
    rw [hev.fderiv_eq, fderiv_const_mul ((hG.contDiffAt (hS.mem_nhds (hrS hy))).differentiableAt
      (by simp))]
    simpa [← mul_assoc, hσσ] using (hGd y hy fun h => hxp (h ▸ hs0)).2
  -- the Morse chart
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hGin
  set A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (√c) (Real.sqrt_ne_zero'.2 hc0))
  set W := U ∩ e ⁻¹' (O ∩ ball 0 r)
  have hW : IsOpen W := by
    have := (e.isOpen_inter_preimage (hOo.inter isOpen_ball (t := ball 0 r))).inter hU
    convert this using 1
    ext x
    exact ⟨fun h => ⟨⟨hUe h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hpW : p ∈ W := ⟨hpU, by simp [he0, h0O, hr]⟩
  have hsrc : ∀ x, x ∈ ((e.restr W).transHomeomorph A.toHomeomorph).source ↔ x ∈ W := fun x => by
    rw [OpenPartialHomeomorph.transHomeomorph_source, e.restr_source' _ hW]
    exact ⟨fun h => h.2, fun h => ⟨hUe h.1, h⟩⟩
  have happ : ∀ x, (e.restr W).transHomeomorph A.toHomeomorph x = √c • e x := fun x => by
    simp [A]
  have hψ : IsMorseChart f' p i ((e.restr W).transHomeomorph A.toHomeomorph) := by
    refine ⟨transHomeomorph_mem_maximalAtlas_of_contDiff (restr_mem_maximalAtlas' he hW) _
      A.contDiff A.symm.contDiff, (hsrc p).2 hpW, by simp [happ, he0], fun x hx => ?_⟩
    rw [hsrc] at hx
    simp only [hf', hx.1, hpU, if_true, happ, he0, hσl, hO _ hx.2.1, hO _ h0O,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hc0.le]
    simp only [Finset.mul_sum, mul_add, mul_left_comm σ c]
    simp
  have hf'2 : ∀ x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f' x := fun x =>
    hf's.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hnone : ∀ x ∈ C, x ≠ p → ¬IsCriticalPoint (𝓡 3) f' x := fun x hx hxp h => by
    have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he (hUe (hCU hx))
      BoundarylessManifold.isInteriorPoint (hf'2 x)).1 h
    have := hrad x (hCU hx) hx hxp
    simp at h0
    rw [h0] at this
    simp at this
  have hnone' : ∀ x ∈ C, x ≠ p → ¬IsCriticalPoint (𝓡 3) f x := fun x hx hxp h => by
    have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he (hUe (hCU hx))
      BoundarylessManifold.isInteriorPoint (hf2 x)).1 h
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
      id_eq, e.right_inv (hrS hy).1] at h0
    have := (hGd y hy fun h => hxp (h ▸ hs0)).1
    rw [hdu y (hrS hy), h0] at this
    simp at this
  have hiff : ∀ x, IsCriticalPoint (𝓡 3) f' x ↔ IsCriticalPoint (𝓡 3) f x := fun x => by
    by_cases hx : x ∈ C
    · by_cases hxp : x = p
      · subst hxp
        exact ⟨fun _ => hc, fun _ => (hψ.isNondegenerateCriticalPoint (hf'2 x)).2.2.1⟩
      · exact iff_of_false (hnone x hx hxp) (hnone' x hx hxp)
    · exact isCriticalPoint_iff_of_eventuallyEq (hfar x hx)
  refine ⟨f', ⟨hf's, fun x hx => ?_⟩, fun x hx => hfar x fun h => hx (hCU h), hiff,
    fun x hx hxp => ?_, _, hψ, fun x hx => hUe ((hsrc x).1 hx).1, √c, Real.sqrt_ne_zero'.2 hc0,
    fun x _ => happ x⟩
  · by_cases hxp : x = p
    · exact hxp ▸ hψ.isNondegenerateCriticalPoint (hf'2 p)
    · exact (hf.2 x ((hiff x).1 hx)).congr_of_eventuallyEq
        (hfar x fun hxC => hnone x hxC hxp hx)
  · by_cases hxC : x ∈ C
    exacts [.inr (hrad x hx hxC hxp), .inl (hfar x hxC)]

end FloerAnalysis.KnotSplit

end
