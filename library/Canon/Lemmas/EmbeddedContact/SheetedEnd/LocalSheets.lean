/-
The sheets of a holomorphic disc over the base of a fibred tube.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Root
import Canon.Lemmas.EmbeddedContact.SheetedEnd.BaseStructure

/-!
# Local sheets

A holomorphic disc that does not lie in one of the planes across the cylinder over a closed orbit is
near each of its points the graph of a function with several values, like a root.

## Main results

* `EmbeddedContact.Ends.exists_rootBranches`: the branches of a root near a point.
* `EmbeddedContact.Ends.IsFibredTube.isCurveAt`: the base part of a disc is a holomorphic curve.
* `EmbeddedContact.Ends.IsFibredTube.exists_localSheets`: the sheets of a disc.
-/

open Complex Filter Topology Function Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- **The branches of a root** near a point. -/
theorem exists_rootBranches {l : ℕ} (hl : 0 < l) {c : ℂ} (hc : c ≠ 0 ∨ l = 1) :
    ∃ R : Fin l → ℂ → ℂ, Injective (fun i => R i c) ∧
      (∀ i, ContDiffAt ℝ ∞ (R i) c ∧ ‖fderiv ℝ (R i) c‖ ≤ ‖c‖ ^ ((l : ℝ)⁻¹ - 1)) ∧
      ∀ᶠ c' in 𝓝 c, ∀ w, w ^ l = c' ↔ ∃ i, R i c' = w := by
  rcases eq_or_ne l 1 with rfl | hl1
  · refine ⟨fun _ c => c, injective_of_subsingleton _, fun i => ⟨contDiffAt_id, ?_⟩,
      .of_forall fun c' w => ?_⟩
    · simp [fderiv_fun_id]
    · simp [eq_comm]
  have hc : c ≠ 0 := hc.resolve_right hl1
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have : NeZero l := ⟨hl.ne'⟩
  have hη := Complex.isPrimitiveRoot_exp l hl.ne'
  set η := exp (2 * Real.pi * I / l)
  set w₀ : ℂ := c ^ ((l : ℂ)⁻¹) with hw₀
  have hw : w₀ ^ l = c := cpow_nat_inv_pow c hl.ne'
  have hw0 : w₀ ≠ 0 := fun h => hc (by rw [← hw, h, zero_pow hl.ne'])
  let R (i : Fin l) (c' : ℂ) : ℂ := w₀ * exp (log (c' / c) / l) * η ^ (i : ℕ)
  have hη1 : ‖η‖ = 1 := hη.norm'_eq_one hl.ne'
  have hd (i : Fin l) : HasDerivAt (R i) (w₀ * (1 / c / l) * η ^ (i : ℕ)) c := by
    have h1 : HasDerivAt (fun c' : ℂ => c' / c) (1 / c) c := (hasDerivAt_id c).div_const c
    have h2 : c / c ∈ slitPlane := by rw [div_self hc]; exact one_mem_slitPlane
    have h3 := (((h1.clog h2).div_const (l : ℂ)).cexp.const_mul w₀).mul_const (η ^ (i : ℕ))
    exact h3.congr_deriv (by rw [div_self hc]; simp)
  refine ⟨R, fun i j hij => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · have h1 : η ^ (i : ℕ) = η ^ (j : ℕ) := by
      simpa [R, div_self hc, hw0] using hij
    exact Fin.ext (hη.pow_inj i.2 j.2 h1)
  · have h2 : c / c ∈ slitPlane := by rw [div_self hc]; exact one_mem_slitPlane
    have h3 : ContDiffAt ℝ ∞ (fun c' : ℂ => log (c' / c)) c :=
      ContDiffAt.comp (f := fun c' => c' / c) c ((contDiffAt_log h2).restrict_scalars ℝ)
        (contDiffAt_id.div_const c)
    exact (contDiffAt_const.mul (h3.div_const _).cexp).mul contDiffAt_const
  · have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    have h1 : fderiv ℝ (R i) c = ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (w₀ * (1 / c / l) * η ^ (i : ℕ))) :=
      ((hd i).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h1, ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
      norm_mul, norm_mul, norm_pow, hη1, one_pow, mul_one, norm_div, norm_div, norm_one,
      Complex.norm_natCast, hw₀, norm_cpow_inv_nat, Real.rpow_sub_one hcn]
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc ‖c‖ ^ (l : ℝ)⁻¹ * (1 / ‖c‖ / l) ≤ ‖c‖ ^ (l : ℝ)⁻¹ * (1 / ‖c‖) :=
          mul_le_mul_of_nonneg_left (div_le_self (by positivity) hl1) (by positivity)
      _ = _ := by ring
  · have h1 : ∀ᶠ c' in 𝓝 c, c' / c ∈ slitPlane :=
      (continuousAt_id.div_const c).eventually (isOpen_slitPlane.mem_nhds (by
        simp [div_self hc]))
    filter_upwards [h1] with c' h2 w
    set ρ := w₀ * exp (log (c' / c) / l) with hρ
    have h3 : ρ ^ l = c' := by
      rw [hρ, mul_pow, hw, ← exp_nat_mul, mul_div_cancel₀ _ hl0, exp_log (slitPlane_ne_zero h2),
        mul_div_cancel₀ _ hc]
    have hρ0 : ρ ≠ 0 := mul_ne_zero hw0 (exp_ne_zero _)
    refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨i, hi, h4⟩ := hη.eq_pow_of_pow_eq_one (ξ := w / ρ) (by
        rw [div_pow, h, h3, div_self]
        rw [← h3]
        exact pow_ne_zero _ hρ0)
      exact ⟨⟨i, hi⟩, show ρ * η ^ i = w by rw [h4, mul_div_cancel₀ _ hρ0]⟩
    · rw [← hi, show R i c' = ρ * η ^ (i : ℕ) from rfl, mul_pow, h3, ← pow_mul, mul_comm (i : ℕ),
        pow_mul, hη.pow_eq_one, one_pow, mul_one]

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The tangent planes of a holomorphic disc are complex lines. -/
theorem IsTubeStructure.isComplexSlope (hK : IsTubeStructure K) {φ : ℂ → ℝ × ℝ × ℂ}
    {g : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) (hφ : DifferentiableAt ℝ φ (g x))
    (hJ : fderiv ℝ φ (g x) I = K (φ (g x)).2 (fderiv ℝ φ (g x) 1))
    (h : ∀ᶠ x' in 𝓝 x, ((φ (g x')).1, (φ (g x')).2.1) = x') :
    IsComplexSlope K (x.2, (φ (g x)).2.2) (fderiv ℝ (fun x' => (φ (g x')).2.2) x) := by
  set f : ℝ × ℝ → ℂ := fun x' => (φ (g x')).2.2
  set D := fderiv ℝ φ (g x)
  set G := fderiv ℝ g x
  have h1 : HasFDerivAt (fun x' => φ (g x')) (D.comp G) x := hφ.hasFDerivAt.comp x hg.hasFDerivAt
  have h2 (v : ℝ × ℝ) : D (G v) = (v.1, v.2, fderiv ℝ f x v) := by
    have h3 : HasFDerivAt f ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (D.comp G))) x := h1.snd.snd
    have h4 : HasFDerivAt (fun x' => ((φ (g x')).1, (φ (g x')).2.1))
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp (D.comp G)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (D.comp G)))) x :=
      h1.fst.prodMk h1.snd.fst
    have h5 : ((D (G v)).1, (D (G v)).2.1) = v :=
      DFunLike.congr_fun (h4.unique ((hasFDerivAt_id x).congr_of_eventuallyEq h)) v
    have h6 := congrArg Prod.fst h5
    have h7 := congrArg Prod.snd h5
    rw [h3.fderiv]
    exact Prod.ext h6 (Prod.ext h7 rfl)
  have hG : Surjective G := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := G.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 fun v w hvw => ?_
    have h3 : D (G v) = D (G w) := congrArg D hvw
    rw [h2, h2] at h3
    exact Prod.ext (congrArg (·.1) h3) (congrArg (·.2.1) h3)
  have h3 (a : ℂ) : K (φ (g x)).2 (D a) = D (I * a) := by
    have h4 (w : ℂ) : D w = w.re • D 1 + w.im • D I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [re_add_im]
    rw [h4 (I * a), h4 a, map_add, map_smul, map_smul, ← hJ, hJ, hK.apply_apply]
    simp
    abel
  have h4 : (φ (g x)).2 = (x.2, (φ (g x)).2.2) :=
    Prod.ext (congrArg Prod.snd h.self_of_nhds) rfl
  intro v
  obtain ⟨w, hw⟩ := hG (I * G v)
  exact ⟨w, by rw [← h4, ← h2 v, h3, ← hw, h2]⟩

/-- The structure on the base keeps the orientation. -/
theorem IsFibredTube.baseStructure_im_pos (hK : IsFibredTube K) (p : ℝ × ℂ) {a : ℂ} (ha : a ≠ 0) :
    0 < (conj a * baseStructure K p a).im := by
  have h1 := hK.baseStructure_one_im_pos p
  set J := baseStructure K p
  have hJ (a : ℂ) : J a = a.re • J 1 + a.im • J I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [re_add_im]
  have h2 : J (J 1) = -1 := hK.baseStructure_apply_apply p 1
  rw [hJ (J 1)] at h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [add_re, add_im, smul_re, smul_im, neg_re, neg_im, one_re, one_im, smul_eq_mul,
    neg_zero] at h3 h4
  have h5 : (J I).im = -(J 1).re := by
    have : (J 1).im * ((J I).im + (J 1).re) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h1.ne']
  have h6 : (J 1).im * (conj a * J a).im = (a.re * (J 1).im - a.im * (J 1).re) ^ 2 + a.im ^ 2 := by
    rw [hJ a]
    simp only [mul_im, conj_re, conj_im, add_re, add_im, smul_re, smul_im, smul_eq_mul, h5]
    linear_combination -a.im ^ 2 * h3
  refine (mul_pos_iff_of_pos_left h1).1 (h6 ▸ ?_)
  by_contra h7
  have h8 : a.im = 0 := by nlinarith [sq_nonneg (a.re * (J 1).im - a.im * (J 1).re), sq_nonneg a.im]
  have h9 : a.re * (J 1).im = 0 := by
    rw [h8] at h7
    nlinarith [sq_nonneg (a.re * (J 1).im)]
  exact ha (Complex.ext ((mul_eq_zero.1 h9).resolve_right h1.ne') h8)

/-- The base part of a holomorphic disc is holomorphic for a structure that depends on the point. -/
theorem IsFibredTube.isCurveAt (hK : IsFibredTube K) {φ : ℂ → ℝ × ℝ × ℂ} {ζ₀ : ℂ}
    (hφ : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ ∞ φ ζ)
    (hJ : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ φ ζ I = K (φ ζ).2 (fderiv ℝ φ ζ 1)) :
    CauchyTransform.IsCurveAt (fun p => baseStructure K (φ p.1).2)
      (fun ζ => equivRealProdCLM.symm ((φ ζ).1, (φ ζ).2.1)) ζ₀ where
  smooth := (equivRealProdCLM.symm.contDiff.contDiffAt.comp (f := fun ζ => ((φ ζ).1, (φ ζ).2.1)) ζ₀
    (hφ.self_of_nhds.fst.prodMk hφ.self_of_nhds.snd.fst)).of_le ENat.LEInfty.out
  field := (hK.contDiff_baseStructure.contDiffAt.comp (f := fun p : ℂ × ℂ => (φ p.1).2) (ζ₀, _)
    (ContDiffAt.comp (g := fun ζ => (φ ζ).2) (ζ₀, _) hφ.self_of_nhds.snd contDiffAt_fst)).of_le
      ENat.LEInfty.out
  sq := .of_forall fun _ => hK.baseStructure_apply_apply _
  positive _ := hK.baseStructure_im_pos _
  equation := by
    filter_upwards [hφ, hJ] with ζ h1 h2
    have h3 := (h1.differentiableAt (by simp)).hasFDerivAt
    have h4 (a : ℂ) : fderiv ℝ (fun ζ => equivRealProdCLM.symm ((φ ζ).1, (φ ζ).2.1)) ζ a =
        (fderiv ℝ φ ζ a).1 + (fderiv ℝ φ ζ a).2.1 * I :=
      (DFunLike.congr_fun (equivRealProdCLM.symm.hasFDerivAt.comp ζ
        (h3.fst.prodMk h3.snd.fst)).fderiv a).trans (equivRealProd_symm_apply (_, _))
    rw [h4, h4, h2, hK.base_eq]

/-- **A holomorphic disc over the base** of a fibred tube has `l` sheets near each of its points. -/
theorem IsFibredTube.exists_localSheets (hK : IsFibredTube K) {φ : ℂ → ℝ × ℝ × ℂ}
    (hφ : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ φ ζ)
    (hJ : ∀ᶠ ζ in 𝓝 (0 : ℂ), fderiv ℝ φ ζ I = K (φ ζ).2 (fderiv ℝ φ ζ 1))
    {x₀ : ℝ × ℝ} (hx : ((φ 0).1, (φ 0).2.1) = x₀) {N : Set ℂ} (hN : N ∈ 𝓝 (0 : ℂ))
    (hi : InjOn φ N) (hv : ∃ᶠ ζ in 𝓝 (0 : ℂ), ((φ ζ).1, (φ ζ).2.1) ≠ x₀) :
    ∃ (l : ℕ) (B : ℝ), 0 < l ∧ ∀ U ∈ 𝓝 (0 : ℂ), ∃ V ∈ 𝓝 (0 : ℂ), V ⊆ U ∧ ∀ᶠ x in 𝓝 x₀,
      x ≠ x₀ ∨ l = 1 → ∃ f : Fin l → ℝ × ℝ → ℂ, Injective (fun i => f i x) ∧
        (∀ i, ContDiffAt ℝ ∞ (f i) x ∧ IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x) ∧
          ‖fderiv ℝ (f i) x‖ ≤ B * ‖x - x₀‖ ^ ((l : ℝ)⁻¹ - 1)) ∧
        ∀ᶠ x' in 𝓝 x, ∀ z, (∃ ζ ∈ V, φ ζ = (x'.1, x'.2, z)) ↔ ∃ i, f i x' = z := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm
  let Q (ζ : ℂ) : ℂ := e ((φ ζ).1, (φ ζ).2.1)
  have hQ {ζ : ℂ} (h : ContDiffAt ℝ ∞ φ ζ) : ContDiffAt ℝ ∞ Q ζ :=
    e.contDiff.contDiffAt.comp (f := fun ζ => ((φ ζ).1, (φ ζ).2.1)) ζ (h.fst.prodMk h.snd.fst)
  obtain h0 | ⟨l, ψ, L, hl, hψ0, hψ, hψ1, hψ2, -, hψ3, hψ4⟩ :=
    (hK.isCurveAt hφ hJ).eventually_eq_or_exists_root (hφ.mono fun ζ => hQ)
  · exact absurd hv (not_frequently.2 (h0.mono fun ζ hζ => not_not.2 (by
      rw [← hx]
      exact e.injective hζ)))
  -- the equation of the points over the point `x` of the base
  let T : (ℝ × ℝ) ≃L[ℝ] ℂ := e.trans L.symm
  have hT {ζ : ℂ} (hζ : ζ ∈ ψ.source) (x : ℝ × ℝ) :
      ((φ ζ).1, (φ ζ).2.1) = x ↔ ψ ζ ^ l = T (x - x₀) := by
    have h1 : L (ψ ζ ^ l) = e (((φ ζ).1, (φ ζ).2.1) - x₀) := by
      rw [map_sub, ← hx]
      exact (sub_eq_iff_eq_add'.2 (hψ4 ζ hζ)).symm
    rw [show T (x - x₀) = L.symm (e (x - x₀)) from rfl, L.eq_symm_apply, h1, e.injective.eq_iff,
      sub_left_inj]
  -- the inverse of the coordinate is smooth where it is used
  have hψt : (0 : ℂ) ∈ ψ.target := hψ ▸ ψ.map_source hψ0
  have hψs0 : ψ.symm 0 = 0 := by simpa only [hψ] using ψ.left_inv hψ0
  have hsm {w : ℂ} (hw : w ∈ ψ.target) (h : w ≠ 0 ∨ l = 1) : ContDiffAt ℝ ∞ ψ.symm w := by
    rcases eq_or_ne w 0 with rfl | hw0
    · obtain rfl : l = 1 := h.resolve_left (not_not.2 rfl)
      have h1 := ((hψ1.contDiffAt (ψ.open_source.mem_nhds hψ0)).differentiableAt
        one_ne_zero).hasFDerivAt
      have h2 := ((hψ2.contDiffAt (ψ.open_target.mem_nhds hψt)).differentiableAt
        one_ne_zero).hasFDerivAt
      have h1' : HasFDerivAt ψ (fderiv ℝ ψ 0) (ψ.symm 0) := by rwa [hψs0]
      have h2' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm 0) (ψ 0) := by rwa [hψ]
      have h3 := HasFDerivAt.comp (g := ψ.symm) (0 : ℂ) h2' h1
      have h4 := HasFDerivAt.comp (g := ψ) (0 : ℂ) h1' h2
      refine ψ.contDiffAt_symm hψt (f₀' := .equivOfInverse (fderiv ℝ ψ 0) (fderiv ℝ ψ.symm 0)
        (DFunLike.congr_fun (h3.unique ((hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
          (ψ.eventually_left_inverse hψ0))))
        (DFunLike.congr_fun (h4.unique ((hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
          (ψ.eventually_right_inverse hψt))))) h1' ?_
      rw [hψs0]
      refine (L.symm.contDiff.contDiffAt.comp (0 : ℂ)
        ((hQ hφ.self_of_nhds).sub contDiffAt_const)).congr_of_eventuallyEq
          (f := fun ζ => L.symm (Q ζ - Q 0)) ?_
      filter_upwards [ψ.open_source.mem_nhds hψ0] with ζ hζ
      rw [show Q ζ = Q 0 + L (ψ ζ ^ 1) from hψ4 ζ hζ, add_sub_cancel_left, L.symm_apply_apply,
        pow_one]
    · exact hψ3.contDiffAt ((ψ.open_target.sdiff isClosed_singleton).mem_nhds ⟨hw, hw0⟩)
  -- bounds for the derivatives
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖fderiv ℝ φ ζ‖ ≤ C :=
    ⟨_, ((hφ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt
      continuousAt_const (lt_add_one _)).mono fun ζ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ ψ.symm w‖ ≤ C :=
    ⟨_, (((hψ2.contDiffAt (ψ.open_target.mem_nhds hψt)).fderiv_right (m := 0)
      (by simp)).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).mono
        fun ζ h => h.le⟩
  set κ := ‖(T.symm : ℂ →L[ℝ] ℝ × ℝ)‖ + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨l, C₁ * (C₂ * (κ ^ (1 - (l : ℝ)⁻¹) * ‖(T : ℝ × ℝ →L[ℝ] ℂ)‖)), hl, fun U hU => ?_⟩
  have hsc : Tendsto ψ.symm (𝓝 0) (𝓝 0) := by
    have h1 := (ψ.continuousAt_symm hψt).tendsto
    rwa [hψs0] at h1
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.eventually_nhds_iff_ball.1 ((ψ.open_target.eventually_mem hψt).and
    (hC₂.and (hsc.eventually
      ((eventually_mem_set.2 hU).and ((eventually_mem_set.2 hN).and (hφ.and (hJ.and hC₁)))))))
  let V : Set ℂ := {ζ | ζ ∈ ψ.source ∧ ‖ψ ζ‖ < ρ}
  have hV1 {w : ℂ} (hw : ‖w‖ < ρ) : w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 hw
  have hV2 {ζ : ℂ} (hζ : ζ ∈ V) : ζ ∈ U := by
    have h1 := (hρ1 _ (hV1 hζ.2)).2.2.1
    rwa [ψ.left_inv hζ.1] at h1
  refine ⟨V, ?_, fun ζ => hV2, ?_⟩
  · refine inter_mem (ψ.open_source.mem_nhds hψ0) ((ψ.continuousAt hψ0).norm.eventually_lt
      continuousAt_const ?_)
    simpa [hψ] using hρ
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖T (x - x₀)‖ < ρ ^ l := by
    refine Tendsto.eventually_lt_const (pow_pos hρ l) ?_
    have h2 : Continuous fun x => ‖T (x - x₀)‖ :=
      (T.continuous.comp (continuous_id.sub continuous_const)).norm
    simpa using h2.tendsto x₀
  filter_upwards [h1.eventually_nhds] with x hx1 hx2
  have hc : T (x - x₀) ≠ 0 ∨ l = 1 := hx2.imp_left fun h => by simpa [sub_eq_zero] using h
  obtain ⟨R, hR, hR1, hR2⟩ := exists_rootBranches hl hc
  have hTc : ContDiff ℝ ∞ fun x' => T (x' - x₀) := T.contDiff.comp (contDiff_id.sub contDiff_const)
  let g (i : Fin l) (x' : ℝ × ℝ) : ℂ := ψ.symm (R i (T (x' - x₀)))
  have h2 : ∀ᶠ x' in 𝓝 x, (∀ w, w ^ l = T (x' - x₀) ↔ ∃ i, R i (T (x' - x₀)) = w) ∧
      ‖T (x' - x₀)‖ < ρ ^ l := (hTc.continuous.continuousAt.eventually hR2).and hx1
  have h3 {x' : ℝ × ℝ} (h : (∀ w, w ^ l = T (x' - x₀) ↔ ∃ i, R i (T (x' - x₀)) = w) ∧
      ‖T (x' - x₀)‖ < ρ ^ l) (i : Fin l) : R i (T (x' - x₀)) ^ l = T (x' - x₀) ∧
        ‖R i (T (x' - x₀))‖ < ρ := by
    have h4 := (h.1 _).2 ⟨i, rfl⟩
    refine ⟨h4, lt_of_pow_lt_pow_left₀ l hρ.le ?_⟩
    rw [← norm_pow, h4]
    exact h.2
  have h4 {x' : ℝ × ℝ} (h : (∀ w, w ^ l = T (x' - x₀) ↔ ∃ i, R i (T (x' - x₀)) = w) ∧
      ‖T (x' - x₀)‖ < ρ ^ l) (i : Fin l) : g i x' ∈ V ∧
        ((φ (g i x')).1, (φ (g i x')).2.1) = x' := by
    obtain ⟨h5, h6⟩ := h3 h i
    have h7 := (hρ1 _ (hV1 h6)).1
    have h8 : ψ (g i x') = R i (T (x' - x₀)) := ψ.right_inv h7
    exact ⟨⟨ψ.map_target h7, by rwa [h8]⟩, (hT (ψ.map_target h7) x').2 (by rw [h8, h5])⟩
  have hx0 := h2.self_of_nhds
  have hgs (i : Fin l) : ContDiffAt ℝ ∞ (g i) x := by
    obtain ⟨h5, h6⟩ := h3 hx0 i
    refine ContDiffAt.comp (g := ψ.symm) x (hsm (hρ1 _ (hV1 h6)).1 (hc.imp_left fun h h7 => h ?_))
      (ContDiffAt.comp (g := R i) x (hR1 i).1 hTc.contDiffAt)
    rw [← h5, h7, zero_pow hl.ne']
  refine ⟨fun i x' => (φ (g i x')).2.2, fun i j hij => hR ?_, fun i => ?_, ?_⟩
  · obtain ⟨h5, h5'⟩ := hρ1 _ (hV1 (h3 hx0 i).2)
    obtain ⟨h6, h6'⟩ := hρ1 _ (hV1 (h3 hx0 j).2)
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 ((h4 hx0 i).2.trans (h4 hx0 j).2.symm)
    exact ψ.symm.injOn h5 h6 (hi h5'.2.2.1 h6'.2.2.1 (Prod.ext h7 (Prod.ext h8 hij)))
  · obtain ⟨h5, h6, -, -, h7, h8, h9⟩ := hρ1 _ (hV1 (h3 hx0 i).2)
    refine ⟨(ContDiffAt.comp (g := φ) x h7 (hgs i)).snd.snd, ?_, ?_⟩
    · exact hK.isComplexSlope ((hgs i).differentiableAt (by simp)) (h7.differentiableAt (by simp))
        h8 (h2.mono fun x' hx' => (h4 hx' i).2)
    · have hc1 : ‖T (x - x₀)‖ ^ ((l : ℝ)⁻¹ - 1) ≤
          κ ^ (1 - (l : ℝ)⁻¹) * ‖x - x₀‖ ^ ((l : ℝ)⁻¹ - 1) := by
        rcases eq_or_ne x x₀ with rfl | hxx
        · obtain rfl : l = 1 := hx2.resolve_left (not_not.2 rfl)
          simp
        · have e1 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
          have e2 : ‖x - x₀‖ / κ ≤ ‖T (x - x₀)‖ := by
            rw [div_le_iff₀' hκ0]
            calc ‖x - x₀‖ = ‖T.symm (T (x - x₀))‖ := by rw [T.symm_apply_apply]
              _ ≤ ‖(T.symm : ℂ →L[ℝ] ℝ × ℝ)‖ * ‖T (x - x₀)‖ :=
                (T.symm : ℂ →L[ℝ] ℝ × ℝ).le_opNorm _
              _ ≤ κ * ‖T (x - x₀)‖ :=
                mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)
          refine (Real.rpow_le_rpow_of_nonpos (div_pos e1 hκ0) e2 (sub_nonpos.2
            (inv_le_one_of_one_le₀ (by exact_mod_cast hl)))).trans_eq ?_
          rw [Real.div_rpow e1.le hκ0.le, ← neg_sub (l : ℝ)⁻¹ 1, Real.rpow_neg hκ0.le,
            div_eq_inv_mul]
      set c := T (x - x₀)
      have e1 : HasFDerivAt (fun x' => T (x' - x₀)) (T : ℝ × ℝ →L[ℝ] ℂ) x :=
        T.hasFDerivAt.comp x (hasFDerivAt_sub_const x₀)
      have e2 := HasFDerivAt.comp (g := φ) x (h7.differentiableAt (by simp)).hasFDerivAt
        (HasFDerivAt.comp (g := ψ.symm) x ((hψ2.contDiffAt (ψ.open_target.mem_nhds
          h5)).differentiableAt one_ne_zero).hasFDerivAt (HasFDerivAt.comp (g := R i) x
            ((hR1 i).1.differentiableAt (by simp)).hasFDerivAt e1))
      have e3 : HasFDerivAt (fun x' => (φ (g i x')).2.2) _ x := e2.snd.snd
      have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans h9
      have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans h6
      rw [e3.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine ((norm_snd_le _).trans (norm_snd_le _)).trans
        ((ContinuousLinearMap.le_of_opNorm_le _ h9 _).trans ?_)
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ h6 _).trans ?_) hC₁0
      rw [mul_assoc C₂]
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _
        ((hR1 i).2.trans hc1) _).trans ?_) hC₂0
      refine (mul_le_mul_of_nonneg_left ((T : ℝ × ℝ →L[ℝ] ℂ).le_opNorm v)
        (by positivity)).trans_eq (by ring)
  · filter_upwards [h2] with x' hx' z
    refine ⟨fun ⟨ζ, hζ, h5⟩ => ?_, fun ⟨i, h5⟩ => ⟨g i x', (h4 hx' i).1, ?_⟩⟩
    · obtain ⟨i, h6⟩ := (hx'.1 _).1 ((hT hζ.1 x').1 (by rw [h5]))
      refine ⟨i, ?_⟩
      rw [show g i x' = ζ by rw [← ψ.left_inv hζ.1, ← h6], h5]
    · obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (h4 hx' i).2
      exact Prod.ext h6 (Prod.ext h7 h5)

end EmbeddedContact.Ends
