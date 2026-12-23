/-
An adapted function with Morse charts in which the knot is an axis.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.RadialChange

/-!
# Morse charts along a knot for an adapted function

An adapted Morse function is changed near its critical points, keeping the function on a given
closed set without critical points, its critical points and which of them are low, so that it has
a Morse chart at each of them, in which the knot is the first axis at its two ends.

## Main results

* `FloerAnalysis.IsKnotHeight.exists_forall_isMorseChart_axis`.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {f : M.carrier → ℝ}

/-- The angle of `q e^{ib}` from `q` is `b`. -/
theorem angleChart_mul_exp (q : Circle) {b : ℝ} (hb : b ∈ Ioo (-π) π) :
    angleChart q (q * Circle.exp b) 0 = b := by
  have h : (EuclideanSpace.single (0 : Fin 1) b) ∈ (angleChart q).target :=
    show (EuclideanSpace.single (0 : Fin 1) b : EuclideanSpace ℝ (Fin 1)) 0 ∈ Ioo (-π) π by
      simpa using hb
  have := (angleChart q).right_inv h
  rw [show (angleChart q).symm (EuclideanSpace.single (0 : Fin 1) b) = q * Circle.exp b by
    simp [angleChart]] at this
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) this

/-- Near an end of the knot, radial increase in an axis chart gives the sign of the derivative
along the knot. -/
theorem deriv_sign_of_radial {q : Circle} (hq : (q : ℂ).im = 0)
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} (hφ : IsAxisChart K q φ)
    (hKc : Continuous K) {g : M.carrier → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (hs : K (Circle.exp θ) ∈ φ.source)
    (hsmall : ‖φ (K (Circle.exp θ))‖ < 1)
    (hpos : 0 < (q : ℂ).re *
      fderiv ℝ (g ∘ φ.symm) (φ (K (Circle.exp θ))) (φ (K (Circle.exp θ)))) :
    0 < Real.sin θ * deriv (fun s => g (K (Circle.exp s))) θ := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set a := angleChart q (Circle.exp θ) 0 with ha
  have hy : φ (K (Circle.exp θ)) = a • e₀ := by
    rw [hφ.apply_curve _ hs, smul_single_one, ha]
  have ha1 : |a| < 1 := by simpa [hy, norm_smul, e₀] using hsmall
  have hab : ∀ᶠ s in 𝓝 θ, a + (s - θ) ∈ Ioo (-π) π ∧ K (Circle.exp s) ∈ φ.source := by
    refine ((continuous_const.add (continuous_id.sub continuous_const)).tendsto' θ a
      (by simp [ha])).eventually (Ioo_mem_nhds ?_ ?_) |>.and
        (((hKc.comp Circle.exp.continuous).continuousAt).preimage_mem_nhds
          (φ.open_source.mem_nhds hs)) <;>
      linarith [abs_lt.1 ha1, Real.pi_gt_three]
  have hexp : Circle.exp θ = q * Circle.exp a :=
    ((angleChart q).left_inv (hφ.mem_angle _ hs)).symm
  have hev : (fun s => g (K (Circle.exp s))) =ᶠ[𝓝 θ]
      fun s => (g ∘ φ.symm) ((a + (s - θ)) • e₀) := hab.mono fun s hs' => by
    have h : Circle.exp s = q * Circle.exp (a + (s - θ)) := by
      rw [Circle.exp_add, ← mul_assoc, ← hexp, ← Circle.exp_add, add_sub_cancel]
    have : φ (K (Circle.exp s)) = (a + (s - θ)) • e₀ := by
      rw [hφ.apply_curve _ hs'.2, h, angleChart_mul_exp q hs'.1, smul_single_one]
    show g (K (Circle.exp s)) = g (φ.symm _)
    rw [← this, φ.left_inv hs'.2]
  have hd : HasDerivAt (fun s => (g ∘ φ.symm) ((a + (s - θ)) • e₀))
      (fderiv ℝ (g ∘ φ.symm) (a • e₀) e₀) θ := by
    have hline : HasDerivAt (fun s : ℝ => (a + (s - θ)) • e₀) e₀ θ :=
      ((((hasDerivAt_id θ).sub_const θ).const_add a).smul_const e₀).congr_deriv (one_smul ℝ e₀)
    have ht : a • e₀ ∈ φ.target := hy ▸ φ.map_source hs
    exact ((((contMDiffOn_iff_contDiffOn.1 (ContMDiff.comp_contMDiffOn hg
      (contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_atlas))).contDiffAt
        (φ.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
      θ hline (by simp)
  rw [hev.deriv_eq, hd.deriv]
  rw [hy, map_smul, smul_eq_mul] at hpos
  have hsin : Real.sin θ = (q : ℂ).re * Real.sin a := by
    have := congrArg (fun z : Circle => (z : ℂ).im) hexp
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, hq] using this
  have ha0 : a ≠ 0 := fun h => hθ (by rw [hsin, h]; simp)
  have hsa : 0 < Real.sin a / a := by
    rcases ha0.lt_or_gt with h | h
    · exact div_pos_of_neg_of_neg
        (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [abs_lt.1 ha1, Real.pi_gt_three])) h
    · exact div_pos (Real.sin_pos_of_pos_of_lt_pi h
        (by linarith [abs_lt.1 ha1, Real.pi_gt_three])) h
  have := mul_pos hsa hpos
  rw [hsin]
  calc (0 : ℝ) < _ := this
    _ = _ := by field_simp

/-- An adapted Morse function is changed inside a given neighbourhood of an end of the knot so
that it has a Morse chart there in which the knot is the first axis. -/
theorem exists_isMorseChart_axis_at_end (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {q : Circle} {i : ℕ}
    (hq : q = 1 ∧ i = 0 ∨ q = -1 ∧ i = 3) {U : Set M.carrier} (hU : IsOpen U) (hqU : K q ∈ U)
    (hqU' : K (-q) ∉ U) :
    ∃ f', IsMorseFunction (𝓡 3) f' ∧ IsKnotHeight K f' ∧ (∀ x ∉ U, f' =ᶠ[𝓝 x] f) ∧
      (∀ x, IsCriticalPoint (𝓡 3) f' x ↔ IsCriticalPoint (𝓡 3) f x) ∧
      ∃ ψ, IsMorseChart (n := 3) f' (K q) i ψ ∧ ∀ x ∈ ψ.source, x ∈ range K ↔ perp (ψ x) = 0 := by
  have hσ : morseSign i (0 : Fin 3) = (q : ℂ).re ∧ (q : ℂ).im = 0 := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [morseSign]
  have hc : IsCriticalPoint (𝓡 3) f (K q) := by
    rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hf.source_critical, hf.sink_critical]
  have hpos : ∀ v, v ≠ 0 → 0 < morseSign i (0 : Fin 3) * chartHessian (𝓡 3) f (K q) v v := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro v hv
    · simpa [morseSign] using hf.source_pos v hv
    · simpa [morseSign] using hf.sink_neg v hv
  obtain ⟨φ, hφ⟩ := exists_isAxisChart hK q
  set U' := φ.source ∩ φ ⁻¹' Metric.ball 0 1 ∩ U
  obtain ⟨f', hm', hfar, hiff, hrad, ψ, hψ, hψs, a, ha, hψe⟩ :=
    exists_isMorseChart_radial hm (i := i) (by rcases hq with h | h <;> simp [h.2])
      hφ.mem_atlas hφ.map_center hc hpos (U := U')
      ((φ.isOpen_inter_preimage Metric.isOpen_ball).inter hU)
      ⟨⟨hφ.mem_source, by simp [hφ.map_center]⟩, hqU⟩ fun x hx => hx.1.1
  have hf'2 : ∀ x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f' x := fun x =>
    hm'.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hother : f' =ᶠ[𝓝 (K (-q))] f := hfar _ fun h => hqU' h.2
  have hhess : ∀ v, v ≠ 0 → 0 < morseSign i (0 : Fin 3) * chartHessian (𝓡 3) f' (K q) v v := by
    intro v hv
    obtain ⟨A, hA⟩ := hψ.exists_chartHessian_eq
    obtain ⟨l, hl⟩ : ∃ l, A v l ≠ 0 := by
      by_contra! h
      exact hv (A.map_eq_zero_iff.1 (PiLp.ext fun l => by simpa using h l))
    rw [hA, Finset.mul_sum]
    have hi : ∀ j : Fin 3, morseSign i j = morseSign i (0 : Fin 3) := fun j => by
      rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [morseSign, j.isLt]
    have key : ∀ j, morseSign i (0 : Fin 3) * (2 * morseSign i j * A v j * A v j) =
        2 * A v j ^ 2 := fun j => by
      rw [hi j]; linear_combination (2 * A v j ^ 2) * morseSign_mul_self i (0 : Fin 3)
    simp only [key]
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨l, Finset.mem_univ l, by positivity⟩
  have hcq : IsCriticalPoint (𝓡 3) f' (K q) := (hiff _).2 hc
  refine ⟨f', hm', ⟨hm'.1, fun θ hθ => ?_, (hiff _).2 hf.source_critical,
    (hiff _).2 hf.sink_critical, fun v hv => ?_, fun v hv => ?_⟩,
    fun x hx => hfar x fun h => hx h.2, hiff, ψ, hψ, fun x hx => ?_⟩
  · have hgerm : f' =ᶠ[𝓝 (K (Circle.exp θ))] f →
        0 < Real.sin θ * deriv (fun s => f' (K (Circle.exp s))) θ := fun h => by
      have hev : (fun s => f' (K (Circle.exp s))) =ᶠ[𝓝 θ] fun s => f (K (Circle.exp s)) :=
        ((hK.isEmbedding.continuous.comp Circle.exp.continuous).tendsto θ).eventually h
      rw [hev.deriv_eq]
      exact hf.deriv_sign θ hθ
    by_cases hU' : K (Circle.exp θ) ∈ U'
    swap
    · exact hgerm (hfar _ hU')
    have hne : K (Circle.exp θ) ≠ K q := fun h => hθ <| by
      have := congrArg (fun z : Circle => (z : ℂ).im) (hK.isEmbedding.injective h)
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hσ.2] using this
    rcases hrad _ hU' hne with h | h
    · exact hgerm h
    · exact deriv_sign_of_radial hσ.2 hφ hK.isEmbedding.continuous hm'.1 hθ hU'.1.1
        (by simpa using hU'.1.2) (hσ.1 ▸ h)
  · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [morseSign] using hhess v hv
    · rw [neg_neg] at hother
      rw [chartHessian_congr_of_eventuallyEq hother]
      exact hf.source_pos v hv
  · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [chartHessian_congr_of_eventuallyEq hother]
      exact hf.sink_neg v hv
    · simpa [morseSign] using hhess v hv
  · rw [hφ.mem_range_iff x (hψs hx), hψe x hx, perp_eq_zero_iff, perp_eq_zero_iff]
    simp [ha]

/-- An adapted Morse function is changed, keeping it on a closed set without critical points, its
critical points and which of them are low, so that it has Morse charts in which the knot is the
first axis at the two ends and Morse charts at the other critical points. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_forall_isMorseChart_axis
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f) {C : Set M.carrier} (hC : IsClosed C)
    (hCc : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ C) :
    ∃ (f' : M.carrier → ℝ)
      (ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))), IsMorseFunction (𝓡 3) f' ∧ IsKnotHeight K f' ∧ EqOn f' f C ∧
      (∀ x, IsCriticalPoint (𝓡 3) f' x ↔ IsCriticalPoint (𝓡 3) f x) ∧
      (∀ x, IsLowCritical f' x ↔ IsLowCritical f x) ∧
      IsMorseChart f' (K 1) 0 ψ₀ ∧ IsMorseChart f' (K (-1)) 3 ψ₁ ∧
      (∀ x ∈ ψ₀.source, x ∈ range K ↔ perp (ψ₀ x) = 0) ∧
      (∀ x ∈ ψ₁.source, x ∈ range K ↔ perp (ψ₁ x) = 0) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i φ, IsMorseChart (n := 3) f' p i φ := by
  have hKr := isCompact_range hK.isEmbedding.continuous
  set Z := {p | IsCriticalPoint (𝓡 3) f p ∧ p ∉ range K}
  have hZ : Z.Finite := hm.finite_setOf_isCriticalPoint.subset fun p hp => hp.1
  obtain ⟨N, hNc, hN, hNZ⟩ := exists_compact_between hKr hZ.isClosed.isOpen_compl
    fun x hx h => h.2 hx
  obtain ⟨f₁, hm₁, hf₁C, hH₁, hiff₁, hch₁⟩ :=
    exists_isMorseFunction_forall_isMorseChart hm (hC.union hNc.isClosed)
  have hf₁ : IsKnotHeight K f₁ := hf.congr_germ hK.isEmbedding.continuous hm₁.1 fun z =>
    eventually_of_mem (isOpen_interior.mem_nhds (hN ⟨z, rfl⟩)) fun y hy =>
      hf₁C (Or.inr (interior_subset hy))
  -- near the two ends
  have hcl : ∀ q : Circle, IsClosed (C ∪ Z ∪ {K (-q)}) := fun q =>
    (hC.union hZ.isClosed).union isClosed_singleton
  have hend : ∀ q : Circle, (q = 1 ∨ q = -1) → K q ∈ (C ∪ Z ∪ {K (-q)})ᶜ := by
    intro q hq
    have hc : IsCriticalPoint (𝓡 3) f (K q) := by
      rcases hq with rfl | rfl
      exacts [hf.source_critical, hf.sink_critical]
    rintro ((h | h) | h)
    · exact hCc _ hc h
    · exact h.2 ⟨q, rfl⟩
    · have := congrArg (fun z : Circle => (z : ℂ).re) (hK.isEmbedding.injective h)
      rcases hq with rfl | rfl <;> norm_num at this
  obtain ⟨f₂, hm₂, hf₂, hfar₂, hiff₂, ψ₀, hψ₀, hax₀⟩ := exists_isMorseChart_axis_at_end hK hf₁
    hm₁ (Or.inl ⟨rfl, rfl⟩) (hcl 1).isOpen_compl (hend 1 (Or.inl rfl))
    (fun h => h (Or.inr rfl))
  obtain ⟨f₃, hm₃, hf₃, hfar₃, hiff₃, ψ₁, hψ₁, hax₁⟩ := exists_isMorseChart_axis_at_end hK hf₂
    hm₂ (Or.inr ⟨rfl, rfl⟩) (hcl (-1)).isOpen_compl (hend (-1) (Or.inr rfl))
    (fun h => h (Or.inr rfl))
  have hgerm : ∀ x ∈ C ∪ Z, f₃ =ᶠ[𝓝 x] f₁ := fun x hx =>
    (hfar₃ x fun h => h (Or.inl hx)).trans (hfar₂ x fun h => h (Or.inl hx))
  have h1 : f₃ =ᶠ[𝓝 (K 1)] f₂ := hfar₃ _ fun h => h (Or.inr (by simp))
  obtain ⟨W, hW, hWo, h1W⟩ := eventually_nhds_iff.1 h1
  have hiff : ∀ x, IsCriticalPoint (𝓡 3) f₃ x ↔ IsCriticalPoint (𝓡 3) f x := fun x =>
    (hiff₃ x).trans ((hiff₂ x).trans (hiff₁ x))
  have hcase : ∀ {p}, IsCriticalPoint (𝓡 3) f p → p = K 1 ∨ p = K (-1) ∨ p ∈ Z := fun {p} hp => by
    by_cases hpK : p ∈ range K
    · obtain ⟨z, rfl⟩ := hpK
      rcases hf.eq_or_eq_of_isCriticalPoint hK.isImmersion.contMDiff hp with rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl)]
    · exact .inr (.inr ⟨hp, hpK⟩)
  refine ⟨f₃, _, ψ₁, hm₃, hf₃, fun x hx => (hgerm x (Or.inl hx)).eq_of_nhds.trans
    (hf₁C (Or.inl hx)), hiff, fun x => ?_, hψ₀.restr hWo h1W hW, hψ₁, fun x hx => ?_, hax₁,
    fun p hp => ?_⟩
  · by_cases hx : IsCriticalPoint (𝓡 3) f x
    swap
    · exact iff_of_false (fun h => hx ((hiff x).1 h.1)) (fun h => hx h.1)
    rcases hcase hx with rfl | rfl | hxZ
    · exact iff_of_true hf₃.low_one hf.low_one
    · exact iff_of_false hf₃.not_low_neg_one hf.not_low_neg_one
    · simp only [IsLowCritical, hiff,
        chartHessian_congr_of_eventuallyEq (hgerm x (Or.inr hxZ)), hH₁ x hx]
  · rw [ψ₀.restr_source' _ hWo] at hx
    exact hax₀ x hx.1
  · rcases hcase hp with rfl | rfl | hpZ
    · exact ⟨_, _, hψ₀.restr hWo h1W hW⟩
    · exact ⟨_, _, hψ₁⟩
    · obtain ⟨i, φ, hφ⟩ := hch₁ p hp fun h => h.elim (hCc p hp) fun h => hNZ h hpZ
      obtain ⟨W', hW', hW'o, hpW⟩ := eventually_nhds_iff.1 (hgerm p (Or.inr hpZ))
      exact ⟨i, _, hφ.restr hW'o hpW hW'⟩

end FloerAnalysis.KnotSplit

end
