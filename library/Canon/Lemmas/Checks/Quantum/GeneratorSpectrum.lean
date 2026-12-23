/-
The gap of a positive generator, by its quadratic form and by its spectrum.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Lemmas.FurtherTheory.HallConductance.SpectralSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The spectrum of a positive generator with a gap

Let `T` be the generator of a unitary group, an unbounded self-adjoint operator, and let it be
positive.  A number `z` is outside the spectrum of `T` when `T - z` maps the domain bijectively onto
the space.  The spectrum lies in `{0} ∪ [γ, ∞)` exactly when `γ ⟨x, T x⟩ ≤ ‖T x‖²` on the domain.

* `Checks.Quantum.bijective_generator_sub`: the quadratic inequality keeps the gap free.
* `Checks.Quantum.mul_re_inner_le_of_bijective`: a free gap gives the quadratic inequality.
-/

open Complex Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

namespace Checks.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H} {γ : ℝ}

omit [CompleteSpace H] in
/-- An eigenvalue of a positive generator with `γ ⟨x, T x⟩ ≤ ‖T x‖²` is `0` or at least `γ`. -/
theorem eigenvalue_eq_zero_or_le (hU : UnitaryGroup U)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hgap : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2)
    {x : H} (hx : x ≠ 0) {z : ℂ} (hz : HasDerivAt (fun t => U t x) (I • z • x) 0) :
    z = 0 ∨ ∃ r : ℝ, γ ≤ r ∧ z = r := by
  have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hsym := hU.inner_deriv_symm hz hz
  rw [inner_smul_left, inner_smul_right] at hsym
  have him : (starRingEnd ℂ) z = z := mul_right_cancel₀ (inner_self_ne_zero.2 hx) hsym
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 him
  have hre : (⟪x, (r : ℂ) • x⟫_ℂ).re = r * ‖x‖ ^ 2 := by
    rw [inner_smul_right, re_ofReal_mul, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  have h1 := hnn _ _ hz
  have h2 := hgap _ _ hz
  rw [hre] at h1 h2
  rw [norm_smul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  have h3 : 0 ≤ r := nonneg_of_mul_nonneg_left h1 hpos
  rcases h3.eq_or_lt with h0 | h0
  · exact .inl (by rw [← h0, ofReal_zero])
  · refine .inr ⟨r, le_of_mul_le_mul_right ?_ (mul_pos h0 hpos), rfl⟩
    linarith

/-- A number off `0` and `[γ, ∞)` has a distance from them. -/
theorem exists_le_norm_sub {z : ℂ} (h0 : z ≠ 0) (hz : ∀ r : ℝ, γ ≤ r → z ≠ r) :
    ∃ δ > 0, ∀ x : ℝ, x = 0 ∨ γ ≤ x → δ ≤ ‖(x : ℂ) - z‖ := by
  have hK : IsClosed (ofReal '' ({0} ∪ Set.Ici γ)) :=
    isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_singleton.union isClosed_Ici)
  have hzK : z ∈ (ofReal '' ({0} ∪ Set.Ici γ))ᶜ := by
    rintro ⟨r, hr | hr, rfl⟩
    · exact h0 (by rw [hr, ofReal_zero])
    · exact hz r hr rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl z hzK
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_contra! h
  exact hball (by rwa [Metric.mem_ball, dist_eq_norm]) ⟨x, hx, rfl⟩

/-- **The quadratic inequality keeps the gap free.** If the generator `T` is positive with
`γ ⟨x, T x⟩ ≤ ‖T x‖²`, then `T - z` maps its domain bijectively onto the space for every `z` off `0`
and `[γ, ∞)`. -/
theorem bijective_generator_sub (hU : UnitaryGroup U) (hγ : 0 ≤ γ)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hgap : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2)
    {z : ℂ} (h0 : z ≠ 0) (hz : ∀ r : ℝ, γ ≤ r → z ≠ r) :
    Function.Bijective fun x : (UnitaryGroup.generator U).domain =>
      UnitaryGroup.generator U x - z • (x : H) := by
  constructor
  · intro x y hxy
    by_contra hne
    have hd := UnitaryGroup.hasDerivAt_generator (x - y)
    have hv : UnitaryGroup.generator U (x - y) =
        z • ((x - y : (UnitaryGroup.generator U).domain) : H) := by
      rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 hxy
    rw [hv] at hd
    rcases eigenvalue_eq_zero_or_le hU hnn hgap (fun h => hne (sub_eq_zero.1 (Subtype.ext h))) hd
      with h | ⟨r, hr, h⟩
    · exact h0 h
    · exact hz r hr h
  · intro w
    obtain ⟨δ, hδ, hdist⟩ := exists_le_norm_sub h0 hz
    set m : ℝ → ℝ := fun x => max (‖(x : ℂ) - z‖ ^ 2) (δ ^ 2) with hm
    have hm0 : ∀ x, 0 < m x := fun x => lt_max_of_lt_right (pow_pos hδ 2)
    set f : ℝ → ℂ := fun x => (starRingEnd ℂ) ((x : ℂ) - z) / (m x : ℂ) with hf
    have hfc : Continuous f := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
      exact_mod_cast (hm0 x).ne'
    have hfn : ∀ x, ‖f x‖ ≤ δ⁻¹ := fun x => by
      rw [hf, norm_div, RCLike.norm_conj, norm_real, Real.norm_of_nonneg (hm0 x).le,
        div_le_iff₀ (hm0 x), ← div_eq_inv_mul, le_div_iff₀ hδ]
      rcases le_total δ ‖(x : ℂ) - z‖ with h | h
      · refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
        rw [← sq]
        exact le_max_left _ _
      · refine (mul_le_mul_of_nonneg_right h hδ.le).trans ?_
        rw [← sq]
        exact le_max_right _ _
    have hprod : ∀ x : ℝ, ((x : ℂ) - z) * f x = ((‖(x : ℂ) - z‖ ^ 2 / m x : ℝ) : ℂ) := fun x => by
      rw [hf, ← mul_div_assoc, mul_conj, ofReal_div, normSq_eq_norm_sq]
    have hxf : ∀ x : ℝ, ‖(x : ℂ) * f x‖ ≤ 1 + ‖z‖ * δ⁻¹ := fun x => by
      have h1 : (x : ℂ) * f x = ((x : ℂ) - z) * f x + z * f x := by ring
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hprod, norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hm0 x).le),
          div_le_one (hm0 x)]
        exact le_max_left _ _
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hfn x) (norm_nonneg z)
    let g : ℝ →ᵇ ℂ := .ofNormedAddCommGroup f hfc _ hfn
    let xg : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => (x : ℂ) * f x) (by fun_prop) _ hxf
    have hd := hU.hasDerivAt_apply_calculus (g := g) (xg := xg) (fun x => rfl) w
    have hmem := (UnitaryGroup.mem_graph_generator _ _).2 hd
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 hmem
    refine ⟨x, ?_⟩
    simp only at hx1 hx2
    show UnitaryGroup.generator U x - z • (x : H) = w
    rw [hx1, hx2, ← smul_apply, ← sub_apply, ← map_smul, ← map_sub]
    conv_rhs => rw [show w = hU.calculus 1 w by rw [map_one]; rfl]
    refine hU.calculus_apply_congr ((hU.ae_eq_zero_or_le hγ hnn hgap w).mono fun x hx => ?_)
    have hle := hdist x hx
    show (x : ℂ) * f x - z * f x = 1
    rw [← sub_mul, hprod, hm]
    simp only
    rw [max_eq_left (pow_le_pow_left₀ hδ.le hle 2), div_self (pow_pos (hδ.trans_le hle) 2).ne',
      ofReal_one]

/-- **A free gap gives the quadratic inequality.** If the generator `T` is positive and `T - z` maps
its domain bijectively onto the space for every `z` off `0` and `[γ, ∞)`, then
`γ ⟨x, T x⟩ ≤ ‖T x‖²` on the domain. -/
theorem mul_re_inner_le_of_bijective (hU : UnitaryGroup U) (hγ : 0 < γ)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hb : ∀ z : ℂ, z ≠ 0 → (∀ r : ℝ, γ ≤ r → z ≠ r) →
      Function.Bijective fun x : (UnitaryGroup.generator U).domain =>
        UnitaryGroup.generator U x - z • (x : H))
    {x y : H} (h : HasDerivAt (fun t => U t x) (I • y) 0) : γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2 := by
  set T := UnitaryGroup.generator U with hT
  let S : ℂ → T.domain →ₗ[ℂ] H := fun z => T.toFun - z • T.domain.subtype
  have hS : ∀ z (x : T.domain), S z x = T x - z • (x : H) := fun z x => rfl
  -- the inverse of `T + 1`
  let e : T.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective (S (-1)) <|
    hb (-1) (by norm_num) fun r hr h => by
      have := congrArg Complex.re h
      simp only [neg_re, one_re, ofReal_re] at this
      linarith
  have he : ∀ x, e x = T x + x := fun x => by
    show T x - (-1 : ℂ) • (x : H) = _
    rw [neg_smul, one_smul, sub_neg_eq_add]
  have hbound : ∀ w, ‖(T.domain.subtype ∘ₗ e.symm.toLinearMap) w‖ ≤ 1 * ‖w‖ := fun w => by
    obtain ⟨x, rfl⟩ := e.surjective w
    show ‖((e.symm (e x) : T.domain) : H)‖ ≤ _
    rw [e.symm_apply_apply, he, one_mul]
    rcases eq_or_ne (x : H) 0 with h0 | h0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 h0)
      refine le_trans ?_ ((RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (x : H) _))
      rw [inner_add_right, map_add, inner_self_eq_norm_sq, ← sq]
      exact le_add_of_nonneg_left (hnn _ _ (UnitaryGroup.hasDerivAt_generator x))
  let R : H →L[ℂ] H := (T.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous 1 hbound
  have hR : ∀ x : T.domain, R (T x + x) = x := fun x => by
    rw [← he]
    exact congrArg Subtype.val (e.symm_apply_apply x)
  have hsa : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    obtain ⟨x, rfl⟩ := e.surjective v
    obtain ⟨y, rfl⟩ := e.surjective w
    show ⟪R (e x), e y⟫_ℂ = ⟪e x, R (e y)⟫_ℂ
    rw [he, he, hR, hR, inner_add_right, inner_add_left,
      hU.inner_deriv_symm (UnitaryGroup.hasDerivAt_generator x)
        (UnitaryGroup.hasDerivAt_generator y)]
  -- its spectrum
  have hspec : ∀ m ∈ spectrum ℝ R, 0 ≤ (1 - m) * ((1 + γ)⁻¹ - m) := fun m hm => by
    have hc : (0 : ℝ) < 1 + γ := by linarith
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hc.le
    have hz : ¬ ((m : ℂ)⁻¹ - 1 ≠ 0 ∧ ∀ r : ℝ, γ ≤ r → (m : ℂ)⁻¹ - 1 ≠ r) := fun ⟨h0, hr⟩ => by
      refine (spectrum.algebraMap_mem_iff ℂ).2 hm ?_
      show IsUnit (algebraMap ℂ (H →L[ℂ] H) m - R)
      rw [ContinuousLinearMap.isUnit_iff_bijective]
      have hcomp : ⇑(algebraMap ℂ (H →L[ℂ] H) m - R) =
          (fun v => (m : ℂ) • v) ∘ (S ((m : ℂ)⁻¹ - 1)) ∘ e.symm := by
        funext w
        obtain ⟨x, rfl⟩ := e.surjective w
        show (m : ℂ) • e x - R (e x) = (m : ℂ) • S _ (e.symm (e x))
        rw [e.symm_apply_apply, hS, he, hR, sub_smul, one_smul, smul_sub, smul_sub, smul_smul,
          mul_inv_cancel₀ (by exact_mod_cast hm0), one_smul, smul_add]
        abel
      rw [hcomp]
      exact (MulAction.bijective₀ (by exact_mod_cast hm0)).comp
        ((hb _ h0 hr).comp e.symm.bijective)
    by_cases h0 : (m : ℂ)⁻¹ - 1 = 0
    · have h1 : m = 1 := by
        rw [sub_eq_zero, inv_eq_one] at h0
        exact_mod_cast h0
      rw [h1, sub_self, zero_mul]
    · obtain ⟨r, hr, hmr⟩ : ∃ r : ℝ, γ ≤ r ∧ (m : ℂ)⁻¹ - 1 = r := by
        by_contra! hcon
        exact hz ⟨h0, hcon⟩
      have hm1 : m = (1 + r)⁻¹ := by
        have h1 : (m : ℂ)⁻¹ = ((1 + r : ℝ) : ℂ) := by
          push_cast
          linear_combination hmr
        rw [← inv_inv m]
        exact congrArg _ (by exact_mod_cast h1)
      rw [hm1]
      refine mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith)))
        (sub_nonneg.2 (inv_anti₀ hc (by linarith)))
  -- the quadratic inequality for the inverse
  have hcfc : cfc (fun m : ℝ => (1 - m) * ((1 + γ)⁻¹ - m)) R =
      (1 - R) * (algebraMap ℝ (H →L[ℂ] H) (1 + γ)⁻¹ - R) := by
    rw [cfc_mul (fun m : ℝ => 1 - m) (fun m : ℝ => (1 + γ)⁻¹ - m) R,
      cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun m : ℝ => m) R,
      cfc_sub (fun _ : ℝ => (1 + γ)⁻¹) (fun m : ℝ => m) R, cfc_const_one ℝ R, cfc_id' ℝ R,
      cfc_const _ R]
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive _).1 (hcfc ▸ cfc_nonneg hspec)
  obtain ⟨v, hv, hy⟩ := (LinearPMap.mem_graph_iff _).1 ((UnitaryGroup.mem_graph_generator _ _).2 h)
  simp only at hv hy
  have hc : (0 : ℝ) < (1 + γ)⁻¹ := inv_pos.2 (by linarith)
  have h1 : (algebraMap ℝ (H →L[ℂ] H) (1 + γ)⁻¹ - R) (y + x) = (1 + γ)⁻¹ • (y - γ • x) := by
    rw [← hv, ← hy, sub_apply, hR, hy, hv]
    show (1 + γ)⁻¹ • (y + x) - x = _
    have h2 : (1 + γ)⁻¹ * γ = 1 - (1 + γ)⁻¹ := by field_simp; ring
    rw [smul_sub, smul_smul, h2]
    module
  have h2 : (1 - R) (y + x) = y := by
    rw [← hv, ← hy, sub_apply, hR, one_apply_eq_self, add_sub_cancel_right]
  have h3 := hpos.re_inner_nonneg_right (y + x)
  have hsym : ∀ a b, ⟪a, (1 - R) b⟫_ℂ = ⟪(1 - R) a, b⟫_ℂ := fun a b => by
    have h4 : IsSelfAdjoint (1 - R) := (IsSelfAdjoint.one _).sub hsa
    exact (((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 h4) a b).symm
  rw [mul_apply_eq_comp, h1, hsym, h2, inner_smul_right_eq_smul, inner_sub_right,
    inner_smul_right_eq_smul, RCLike.smul_re, map_sub, inner_self_eq_norm_sq, RCLike.smul_re,
    inner_re_symm] at h3
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 hc)

end Checks.Quantum
