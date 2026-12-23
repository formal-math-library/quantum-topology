/-
Smooth extensions across the boundary of a half-space that keep bounds.
-/
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds for Seeley's extension

Seeley's operator extends a smooth function across the boundary of a half-space. The values of the
extension and of all its derivatives depend only on those at points with the same parameters. So
bounds that depend on the parameters are kept.

## Main results

* `SeeleyExtension.exists_norm_iteratedFDeriv_seeley_le`: the bounds for Seeley's operator.
* `SeeleyExtension.exists_contDiff_extension_of_norm_le`: an extension with bounds.
-/

open Set
open scoped ContDiff Topology

noncomputable section

universe u

namespace SeeleyExtension

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {W : P → ℝ}

/-- Seeley's operator keeps bounds for all derivatives that depend on the parameters. -/
theorem exists_norm_iteratedFDeriv_seeley_le (n : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {c : ℕ → ℝ}
      {h : P × ℝ → V}, IsSeeleySeq c → IsSeeleyData univ h →
      (∀ k, ∃ C, ∀ p, ∀ t ≤ 0,
        ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Iic (0 : ℝ)) (p, t)‖ ≤ C * W p) →
      ∃ C, ∀ p t, ‖iteratedFDeriv ℝ n (seeley c h) (p, t)‖ ≤ C * W p := by
  have hS : Convex ℝ (univ : Set P) := convex_univ
  have hSi : (interior (univ : Set P)).Nonempty := by simp
  induction n with
  | zero =>
    intro V _ _ _ c h hc hh hW
    obtain ⟨C, hC⟩ := hW 0
    simp only [norm_iteratedFDerivWithin_zero] at hC
    refine ⟨(1 + ∑' k, |c k|) * C, fun p t => ?_⟩
    have h0 : 0 ≤ C * W p := (norm_nonneg _).trans (hC p 0 le_rfl)
    have h1 : 0 ≤ ∑' k, |c k| := tsum_nonneg fun k => abs_nonneg _
    rw [norm_iteratedFDeriv_zero, mul_assoc]
    rcases le_or_gt t 0 with ht | ht
    · rw [seeley_of_nonpos c h ht]
      nlinarith [hC p t ht]
    · rw [seeley_of_pos c h ht]
      refine (tsum_of_norm_bounded (hc.summable_abs.hasSum.mul_right (C * W p)) fun k => ?_).trans
        (by nlinarith)
      rw [norm_smul, Real.norm_eq_abs]
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      exact mul_le_mul_of_nonneg_left (hC p _ (by nlinarith)) (abs_nonneg _)
  | succ n ih =>
    intro V _ _ _ c h hc hh hW
    have hu := uniqueDiffOn_prod_Iic hS hSi
    have key (A : P × ℝ →L[ℝ] P × ℝ) (k : ℕ) : ∃ C, ∀ p, ∀ t ≤ 0, ‖iteratedFDerivWithin ℝ k
        (fun y => (fderivWithin ℝ h (univ ×ˢ Iic (0 : ℝ)) y).comp A) (univ ×ˢ Iic (0 : ℝ))
          (p, t)‖ ≤ C * W p := by
      obtain ⟨C, hC⟩ := hW (k + 1)
      let L : (P × ℝ →L[ℝ] V) →L[ℝ] (P × ℝ →L[ℝ] V) := (ContinuousLinearMap.compL ℝ _ _ _).flip A
      refine ⟨‖L‖ * C, fun p t ht => ?_⟩
      have hp : (p, t) ∈ (univ : Set P) ×ˢ Iic (0 : ℝ) := ⟨trivial, ht⟩
      have h1 := L.norm_iteratedFDerivWithin_comp_left (n := k) (N := ∞)
        (hh.contDiffOn.fderivWithin hu (by simp) _ hp) hu hp (by exact_mod_cast le_top)
      rw [norm_iteratedFDerivWithin_fderivWithin hu hp] at h1
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (hC p t ht) (norm_nonneg _))
    obtain ⟨C₁, hC₁⟩ := ih hc (hh.fderivWithin_comp hS hSi (scaleSnd 0)) (key _)
    obtain ⟨C₂, hC₂⟩ := ih hc.shift (hh.fderivWithin_comp hS hSi (scaleSnd 1 - scaleSnd 0)) (key _)
    refine ⟨C₁ + C₂, fun p t => ?_⟩
    have h1 : fderiv ℝ (seeley c h) = seeleyDeriv univ c h := by
      ext1 x
      have h1 := hasFDerivWithinAt_seeley hc hS hSi isClosed_univ hh (mem_univ x.1)
      rw [univ_prod_univ, hasFDerivWithinAt_univ] at h1
      exact h1.fderiv
    have h2 {c : ℕ → ℝ} (hc : IsSeeleySeq c) (A : P × ℝ →L[ℝ] P × ℝ) :
        ContDiff ℝ n (seeley c fun y => (fderivWithin ℝ h (univ ×ˢ Iic (0 : ℝ)) y).comp A) := by
      have h2 := contDiffOn_seeley_nat hS hSi isClosed_univ n hc (hh.fderivWithin_comp hS hSi A)
      rwa [univ_prod_univ, contDiffOn_univ] at h2
    rw [← norm_iteratedFDeriv_fderiv, h1, add_mul]
    refine le_of_eq_of_le ?_ ((norm_add_le _ _).trans (add_le_add (hC₁ p t) (hC₂ p t)))
    congr 1
    exact iteratedFDeriv_add_apply (h2 hc _).contDiffAt (h2 hc.shift _).contDiffAt

/-- The reflection in the boundary of the half-space. -/
private def reflection : P × ℝ ≃ₗᵢ[ℝ] P × ℝ where
  toLinearEquiv := (LinearEquiv.refl ℝ P).prodCongr (LinearEquiv.neg ℝ)
  norm_map' x := by simp [Prod.norm_def]

/-- **Extension with bounds.** A smooth function on a strip extends across one of its edges so that
bounds for all derivatives that depend on the parameters are kept. -/
theorem exists_contDiff_extension_of_norm_le {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {ℓ : ℝ} (hℓ : 0 < ℓ) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 ℓ)) (hW : ∀ k, ∃ C, ∀ p, ∀ t ∈ Icc 0 ℓ,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc 0 ℓ) (p, t)‖ ≤ C * W p) :
    ∃ g : P × ℝ → V, ContDiff ℝ ∞ g ∧ (∃ ε, 0 < ε ∧ ∀ p, ∀ t ∈ Icc 0 ε, g (p, t) = f (p, t)) ∧
      ∀ k, ∃ C, ∀ p t, ‖iteratedFDeriv ℝ k g (p, t)‖ ≤ C * W p := by
  obtain ⟨c, hc⟩ := exists_isSeeleySeq
  set m := min (ℓ / 2) 1
  have hm : 0 < m := lt_min (half_pos hℓ) one_pos
  have hmℓ : m < ℓ := (min_le_left _ _).trans_lt (half_lt_self hℓ)
  have hm1 : m ≤ 1 := min_le_right _ _
  clear_value m
  let χ (t : ℝ) : ℝ := Real.smoothTransition (2 + 2 * t / m)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 (t : ℝ) (ht : t ≤ -m) : χ t = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 2 * t / m ≤ -2 := by
      rw [div_le_iff₀ hm]
      linarith
    linarith
  have hχ1 (t : ℝ) (ht : -m / 2 ≤ t) : χ t = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : -1 ≤ 2 * t / m := by
      rw [le_div_iff₀ hm]
      linarith
    linarith
  let h (x : P × ℝ) : V := χ x.2 • f (reflection x)
  let S : Set (P × ℝ) := univ ×ˢ Icc (-ℓ) 0
  have hS : S = reflection ⁻¹' (univ ×ˢ Icc 0 ℓ) := by
    ext x
    simp [S, reflection, and_comm, neg_le]
  have hS' : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))
  have hfS : ContDiffOn ℝ ∞ (f ∘ reflection) S :=
    hf.comp (reflection (P := P)).contDiff.contDiffOn hS.subset
  have hχS : ContDiff ℝ ∞ fun x : P × ℝ => χ x.2 := hχ.comp contDiff_snd
  have hh : IsSeeleyData univ h := by
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun p _ t ht => ?_⟩
    · rcases lt_or_ge (-ℓ) x.2 with h1 | h1
      · exact ⟨{y | -ℓ < y.2}, isOpen_lt continuous_const continuous_snd, h1,
          (hχS.contDiffOn.smul hfS).mono fun y hy => ⟨trivial, le_of_lt hy.2, hy.1.2⟩⟩
      · refine ⟨{y | y.2 < -m}, isOpen_lt continuous_snd continuous_const,
          show x.2 < -m by linarith, (contDiffOn_const (c := (0 : V))).congr fun y hy => ?_⟩
        simp only [h]
        rw [hχ0 _ (le_of_lt hy.2), zero_smul]
    · simp only [h]
      rw [hχ0 _ (by linarith), zero_smul]
  have hb (k : ℕ) : ∃ C, ∀ p, ∀ t ≤ 0,
      ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Iic (0 : ℝ)) (p, t)‖ ≤ C * W p := by
    choose C hC using hW
    have hA (i : ℕ) : ∃ A, ∀ p, ∀ t ∈ Icc (-ℓ) 0,
        ‖iteratedFDerivWithin ℝ i (fun x : P × ℝ => χ x.2) S (p, t)‖ ≤ A := by
      obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-ℓ) 0)
        (hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
      refine ⟨A, fun p t ht => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hS'
        (hχS.contDiffAt.of_le (by exact_mod_cast le_top)) ⟨trivial, ht⟩]
      have h1 := (ContinuousLinearMap.snd ℝ P ℝ).iteratedFDeriv_comp_right hχ (p, t) (i := i)
        (by exact_mod_cast le_top)
      have h2 := (iteratedFDeriv ℝ i χ t).norm_compContinuousLinearMap_le
        fun _ => ContinuousLinearMap.snd ℝ P ℝ
      have h3 : ∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ P ℝ‖ ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x
      refine (congrArg norm h1).trans_le (h2.trans ?_)
      exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans (hA t ht)
    choose A hA using hA
    set D := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * C (k - i)
    have h1 (p : P) (t : ℝ) (ht : t ∈ Icc (-ℓ) 0) :
        ‖iteratedFDerivWithin ℝ k h (univ ×ˢ Iic (0 : ℝ)) (p, t)‖ ≤ D * W p := by
      have hp : (p, t) ∈ S := ⟨trivial, ht⟩
      have hST : S ⊆ univ ×ˢ Iic (0 : ℝ) := fun y hy => ⟨trivial, hy.2.2⟩
      rw [← iteratedFDerivWithin_subset hST hS'
        (uniqueDiffOn_prod_Iic convex_univ (by simp))
        (hh.contDiffOn.of_le (by exact_mod_cast le_top)) hp]
      refine (norm_iteratedFDerivWithin_smul_le hχS.contDiffOn hfS hS' hp
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc _ (C _)]
      have h2 : ‖iteratedFDerivWithin ℝ (k - i) (f ∘ reflection) S (p, t)‖ ≤ C (k - i) * W p := by
        rw [hS, reflection.norm_iteratedFDerivWithin_comp_right f
          (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hℓ)) (hS.subset hp)]
        exact hC _ p (-t) ⟨neg_nonneg.2 ht.2, neg_le.1 ht.1⟩
      have h3 := hA i p t ht
      have h4 : 0 ≤ A i := (norm_nonneg _).trans h3
      gcongr
    refine ⟨D, fun p t ht => ?_⟩
    rcases le_or_gt (-ℓ) t with h2 | h2
    · exact h1 p t ⟨h2, ht⟩
    · have h3 : h =ᶠ[𝓝[univ ×ˢ Iic (0 : ℝ)] (p, t)] fun _ => 0 := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (p, t).2 < -m by simp only; linarith)] with y hy
        simp only [h]
        rw [hχ0 _ (le_of_lt hy), zero_smul]
      rw [h3.iteratedFDerivWithin_eq (h3.eq_of_nhdsWithin ⟨trivial, ht⟩),
        iteratedFDerivWithin_fun_zero]
      exact norm_zero.trans_le ((norm_nonneg _).trans (h1 p 0 ⟨by linarith, le_rfl⟩))
  have hg (n : ℕ) := exists_norm_iteratedFDeriv_seeley_le n hc hh hb
  have hsm : ContDiff ℝ ∞ (seeley c h) := by
    rw [← contDiffOn_univ, ← univ_prod_univ]
    exact contDiffOn_infty.2 fun n =>
      contDiffOn_seeley_nat convex_univ (by simp) isClosed_univ n hc hh
  refine ⟨seeley c h ∘ reflection, hsm.comp (reflection (P := P)).contDiff, ⟨m / 2, half_pos hm,
    fun p t ht => ?_⟩, fun k => ?_⟩
  · have h1 : seeley c h (p, -t) = χ (-t) • f (p, - -t) :=
      seeley_of_nonpos c h (by simpa using ht.1)
    rw [hχ1 _ (by linarith [ht.2]), one_smul, neg_neg] at h1
    exact h1
  · obtain ⟨C, hC⟩ := hg k
    refine ⟨C, fun p t => ?_⟩
    rw [(reflection (P := P)).norm_iteratedFDeriv_comp_right (seeley c h) (p, t) k]
    exact hC p (-t)

end SeeleyExtension
