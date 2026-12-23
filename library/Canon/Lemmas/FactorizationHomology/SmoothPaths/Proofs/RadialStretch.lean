/-
Radial diffeomorphisms of the plane that grow fast.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarTurns
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Pair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial diffeomorphisms of the plane that grow fast

A monotone sequence is interpolated by a monotone smooth function. So there are radial
diffeomorphisms of the plane that grow as fast as desired, in the coordinates of which a given
proper map of the plane moves the radius by a bounded amount.

## Main definitions

* `FactorizationHomology.Bridge.stretch`: the radial map with a given factor.

## Main results

* `FactorizationHomology.Bridge.exists_contDiff_monotone_eq`
* `FactorizationHomology.Bridge.exists_stretch`
-/

open Filter Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

theorem IsPlaneEmbedding.isOpenEmbedding {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) :
    IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hg.contDiff.continuous hg.injective fun _ hU =>
    Canon.isOpen_image_of_continuousOn_injOn hU hg.contDiff.continuous.continuousOn
      hg.injective.injOn

/-- A map that becomes an embedding after an embedding is one. -/
theorem IsPlaneEmbedding.of_comp_eq {f g k : ℂ → ℂ} (hf : IsPlaneEmbedding f)
    (hg : IsPlaneEmbedding g) (h : ∀ z, g (k z) = f z) : IsPlaneEmbedding k := by
  have e : g ∘ k = f := funext h
  have hk : Continuous k :=
    hg.isOpenEmbedding.isInducing.continuous_iff.2 (e ▸ hf.contDiff.continuous)
  refine hg.of_comp (contDiff_iff_contDiffAt.2 fun z => ?_) (e ▸ hf)
  have h1 : HasFDerivAt g ((LinearMap.equivOfDetNeZero _
      (hg.det_pos (k z)).ne').toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) (k z) :=
    (hg.differentiable _).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  have h2 := hg.contDiff.contDiffAt (x := k z)
  have h3 := h2.to_localInverse h1 (by simp)
  rw [h z] at h3
  refine (h3.comp z hf.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hk.continuousAt.eventually
    (h2.hasStrictFDerivAt' h1 (by simp)).eventually_left_inverse] with y hy
  rw [Function.comp_apply, ← h]
  exact hy.symm

/-- A monotone sequence is interpolated by a monotone smooth function. -/
theorem exists_contDiff_monotone_eq {c : ℕ → ℝ} (hc : Monotone c) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ Monotone l ∧ ∀ n : ℕ, l n = c n := by
  let S : ℕ → ℝ → ℝ := fun N x =>
    c 0 + ∑ n ∈ Finset.range N, (c (n + 1) - c n) * Real.smoothTransition (x - n)
  have hS : ∀ (N : ℕ) (x : ℝ), x ≤ N → ∀ N', N ≤ N' → S N' x = S N x := fun N x hx N' h => by
    refine congrArg _ (Finset.sum_subset (Finset.range_mono h) fun n _ hn => ?_).symm
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    have : (N : ℝ) ≤ n := Nat.cast_le.2 (not_lt.1 fun h => hn (Finset.mem_range.2 h))
    linarith
  have hSs : ∀ N, ContDiff ℝ ∞ (S N) := fun N => contDiff_const.add (ContDiff.sum fun n _ =>
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hSm : ∀ N, Monotone (S N) := fun N x y hxy => by
    refine add_le_add_right (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.2 (hc n.le_succ))) _
    exact Real.smoothTransition.monotone (by linarith)
  have hl : ∀ (N : ℕ) (x : ℝ), x ≤ N → S ⌈x⌉₊ x = S N x := fun N x hx =>
    (hS _ x (Nat.le_ceil x) N (Nat.ceil_le.2 hx)).symm
  refine ⟨fun x => S ⌈x⌉₊ x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x y hxy => ?_, fun n => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt x
    exact (hSs N).contDiffAt.congr_of_eventuallyEq
      ((eventually_lt_nhds hN).mono fun y hy => hl N y hy.le)
  · have hy := Nat.le_ceil y
    show S ⌈x⌉₊ x ≤ S ⌈y⌉₊ y
    rw [hl _ x (hxy.trans hy)]
    exact hSm _ hxy
  · have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (c (k + 1) - c k) = c m - c 0 := Finset.sum_range_sub c
    show S _ _ = _
    rw [Nat.ceil_natCast]
    have h2 : ∀ k ∈ Finset.range n, (c (k + 1) - c k) * Real.smoothTransition ((n : ℝ) - k) =
        c (k + 1) - c k := fun k hk => by
      rw [Real.smoothTransition.one_of_one_le, mul_one]
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
      linarith
    show c 0 + _ = _
    rw [Finset.sum_congr rfl h2, h1]
    ring

/-- The radial map of the plane with the factor `1 + l (‖w‖ ^ 2)`. -/
def stretch (l : ℝ → ℝ) (w : ℂ) : ℂ :=
  (1 + l (‖w‖ ^ 2)) • w

variable {l : ℝ → ℝ}

theorem isPlaneEmbedding_stretch (hl : ContDiff ℝ ∞ l) (hm : Monotone l) (h0 : 0 ≤ l 0) :
    IsPlaneEmbedding (stretch l) := by
  refine .of_fderiv_eq_realLinear ((contDiff_const.add (hl.comp (contDiff_id.norm_sq ℝ))).smul
    contDiff_id) fun w => ⟨1 + l (‖w‖ ^ 2) + deriv l (‖w‖ ^ 2) * ‖w‖ ^ 2, deriv l (‖w‖ ^ 2) * w ^ 2,
      ?_, ?_⟩
  · have h1 : 0 ≤ l (‖w‖ ^ 2) := h0.trans (hm (sq_nonneg _))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.deriv_nonneg]
    linarith
  · have h1 : HasFDerivAt (fun w : ℂ => 1 + l (‖w‖ ^ 2)) _ w :=
      ((hl.differentiable (by simp) (‖w‖ ^ 2)).hasDerivAt.comp_hasFDerivAt w
        (hasFDerivAt_id w).norm_sq).const_add 1
    refine (h1.smul (hasFDerivAt_id w)).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    have e : ((inner ℝ w v : ℝ) : ℂ) = (conj w * v + w * conj v) / 2 := by
      rw [Complex.inner, Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
      ring
    have e' : ((‖w‖ : ℂ)) ^ 2 = w * conj w := (Complex.mul_conj' w).symm
    simp only [id_eq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, realLinear_apply, Complex.real_smul, nsmul_eq_mul]
    push_cast
    rw [e, e']
    ring

theorem surjective_stretch (hl : ContDiff ℝ ∞ l) (h0 : ∀ x, 0 ≤ x → 0 ≤ l x) :
    Function.Surjective (stretch l) := fun v => by
  have hc : Continuous fun s : ℝ => (1 + l (‖s • v‖ ^ 2)) * s :=
    (continuous_const.add (hl.continuous.comp (by fun_prop))).mul continuous_id
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 : ℝ) ∈ _ from ⟨by simp, by
      rw [mul_one]
      linarith [h0 (‖(1 : ℝ) • v‖ ^ 2) (sq_nonneg _)]⟩)
  exact ⟨s • v, (smul_smul _ _ _).trans ((congrArg (· • v) hs).trans (one_smul ℝ v))⟩

theorem norm_stretch (h0 : ∀ x, 0 ≤ x → 0 ≤ l x) (w : ℂ) :
    ‖stretch l w‖ = (1 + l (‖w‖ ^ 2)) * ‖w‖ := by
  rw [stretch, norm_smul, Real.norm_of_nonneg (by linarith [h0 (‖w‖ ^ 2) (sq_nonneg _)])]

/-- In a suitable radial coordinate maps of the plane that are proper together move the radius by a
bounded amount. -/
theorem exists_stretch {T : Type*} {k : T → ℂ → ℂ}
    (hk : ∀ R : ℝ, ∃ R' : ℝ, ∀ t v, ‖v‖ ≤ R → ‖k t v‖ ≤ R')
    (hk' : ∀ R : ℝ, ∃ R' : ℝ, ∀ t v, ‖k t v‖ ≤ R → ‖v‖ ≤ R') :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ Monotone l ∧ 0 ≤ l 0 ∧ ∀ t w w',
      stretch l w' = k t (stretch l w) → |‖w'‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 := by
  choose M hM using hk
  choose M' hM' using hk'
  let c : ℕ → ℝ := fun n => n.rec 0 fun m a =>
    max a (max (M ((1 + a) * √m)) (M' ((1 + a) * √m)))
  have hcm : Monotone c := monotone_nat_of_le_succ fun n => le_max_left _ _
  obtain ⟨l, hl, hlm, hlc⟩ := exists_contDiff_monotone_eq hcm
  have h0 : 0 ≤ l 0 := by simpa [c] using (hlc 0).ge
  have h0' : ∀ x, 0 ≤ x → 0 ≤ l x := fun x hx => h0.trans (hlm hx)
  have h1 : ∀ (n : ℕ) (w : ℂ), ‖w‖ ^ 2 ≤ n → ‖stretch l w‖ ≤ (1 + c n) * √n := fun n w hw => by
    rw [norm_stretch h0', ← hlc]
    exact mul_le_mul (add_le_add_right (hlm hw) _) (Real.le_sqrt_of_sq_le hw) (norm_nonneg _)
      (by linarith [h0' n n.cast_nonneg])
  have h2 : ∀ (n : ℕ) (w : ℂ), ‖stretch l w‖ ≤ c (n + 1) → ‖w‖ ^ 2 ≤ (n + 1 : ℕ) := fun n w hw => by
    by_contra! h
    have h3 : (1 : ℝ) < ‖w‖ := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by simp
      nlinarith [norm_nonneg w]
    have h4 : c (n + 1) ≤ l (‖w‖ ^ 2) := (hlc _).ge.trans (hlm h.le)
    rw [norm_stretch h0'] at hw
    nlinarith [h0' _ (sq_nonneg ‖w‖)]
  have key : ∀ a b : ℂ, (∀ n : ℕ, ‖a‖ ^ 2 ≤ n → ‖b‖ ^ 2 ≤ (n + 1 : ℕ)) → ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 :=
    fun a b h => by
    have h3 := h _ (Nat.le_ceil _)
    have h4 := Nat.ceil_lt_add_one (sq_nonneg ‖a‖)
    push_cast at h3
    linarith
  refine ⟨l, hl, hlm, h0, fun t w w' h => abs_le.2 ⟨?_, ?_⟩⟩
  · have := key w' w fun n hn => h2 n w ((hM' _ t _ (h ▸ h1 n w' hn)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  · have := key w w' fun n hn => h2 n w' (h ▸ (hM _ t _ (h1 n w hn)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    linarith

end FactorizationHomology.Bridge

end
