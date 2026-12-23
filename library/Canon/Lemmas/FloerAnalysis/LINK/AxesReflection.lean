/-
Functions holomorphic off the axes, and functions on the plane with finitely many poles.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Polynomial.Monic

/-!
# Reflected functions are rational

A continuous function on an open set of the plane that is holomorphic off the two coordinate axes
and a countable set is holomorphic.  A function that is holomorphic off finitely many poles and
behaves like `l z ^ n` at infinity is a quotient of two polynomials without common zeros.

## Main results

* `FloerAnalysis.Link.differentiableOn_of_off_axes`: the first statement.
* `FloerAnalysis.Link.exists_polynomial_quotient`: the second.
-/

open Complex Filter Topology Set MeasureTheory Bornology
open scoped Interval

noncomputable section

namespace FloerAnalysis.Link

/-- The integral round the rectangle with the sides `z.re`, `w.re`, `a`, `b`. -/
private def rectSum (f : ℂ → ℂ) (x y a b : ℝ) : ℂ :=
  (∫ s : ℝ in x..y, f (s + a * I)) - (∫ s : ℝ in x..y, f (s + b * I)) +
    I • (∫ t : ℝ in a..b, f (y + t * I)) - I • (∫ t : ℝ in a..b, f (x + t * I))

/-- A continuous function that is holomorphic off the real axis and a countable set is
holomorphic. -/
theorem differentiableOn_of_off_real {f : ℂ → ℂ} {U C : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hC : C.Countable)
    (hd : ∀ z ∈ U, z.im ≠ 0 → z ∉ C → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have hbox : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := hzw
  have key : ∀ a b, [[a, b]] ⊆ [[z.im, w.im]] → (0 : ℝ) ∉ Ioo (min a b) (max a b) →
      rectSum f z.re w.re a b = 0 := fun a b hab h0 => by
    have := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f ⟨z.re, a⟩
      ⟨w.re, b⟩ C hC (hc.mono fun s hs => hbox ⟨hs.1, hab hs.2⟩) fun s hs =>
        hd s (hbox ⟨Ioo_subset_Icc_self hs.1.1, hab (Ioo_subset_Icc_self hs.1.2)⟩)
          (fun h => h0 (h ▸ hs.1.2)) hs.2
    exact this
  show rectSum f z.re w.re z.im w.im = 0
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have hm : (0 : ℝ) ∈ [[z.im, w.im]] := Ioo_subset_Icc_self h0
    have hl : [[z.im, (0 : ℝ)]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc_left hm
    have hr : [[(0 : ℝ), w.im]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc_right hm
    have e₁ := key z.im 0 hl (by rcases le_total z.im 0 with h | h <;> simp [h])
    have e₂ := key 0 w.im hr (by rcases le_total w.im 0 with h | h <;> simp [h])
    have hv : ∀ x ∈ [[z.re, w.re]],
        ContinuousOn (fun t : ℝ => f (x + t * I)) [[z.im, w.im]] := fun x hx =>
      hc.comp (by fun_prop) fun t ht => hbox (by simp [mem_reProdIm, hx, ht])
    have hi : ∀ x ∈ [[z.re, w.re]], (∫ t : ℝ in z.im..w.im, f (x + t * I)) =
        (∫ t : ℝ in z.im..0, f (x + t * I)) + ∫ t : ℝ in (0 : ℝ)..w.im, f (x + t * I) := fun x hx =>
      (intervalIntegral.integral_add_adjacent_intervals
        ((hv x hx).mono hl).intervalIntegrable ((hv x hx).mono hr).intervalIntegrable).symm
    unfold rectSum at e₁ e₂ ⊢
    rw [hi _ right_mem_uIcc, hi _ left_mem_uIcc, smul_add, smul_add]
    linear_combination e₁ + e₂
  · exact key _ _ subset_rfl h0

/-- **Off the axes suffices.**  A continuous function that is holomorphic off the two axes and a
countable set is holomorphic. -/
theorem differentiableOn_of_off_axes {f : ℂ → ℂ} {U C : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hC : C.Countable)
    (hd : ∀ z ∈ U, z.re ≠ 0 → z.im ≠ 0 → z ∉ C → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  have h1 : DifferentiableOn ℂ f (U ∩ {z | z.re ≠ 0}) :=
    differentiableOn_of_off_real (hU.inter (isOpen_ne_fun Complex.continuous_re continuous_const))
      (hc.mono inter_subset_left) hC fun z hz him hzC => hd z hz.1 hz.2 him hzC
  have hrot : Continuous fun z : ℂ => I * z := by fun_prop
  have h2 : DifferentiableOn ℂ (fun z => f (I * z)) ((fun z => I * z) ⁻¹' U) := by
    refine differentiableOn_of_off_real (hU.preimage hrot)
      (hc.comp hrot.continuousOn fun z hz => hz) countable_empty fun z hz him _ => ?_
    refine DifferentiableAt.comp (f := fun z : ℂ => I * z) z ?_ (by fun_prop)
    exact h1.differentiableAt ((hU.inter (isOpen_ne_fun Complex.continuous_re
      continuous_const)).mem_nhds ⟨hz, by simpa using him⟩)
  have e : ∀ z : ℂ, I * (-I * z) = z := fun z => by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h3 : DifferentiableOn ℂ (fun z => f (I * (-I * z))) U :=
    h2.comp ((differentiable_id.const_mul (-I)).differentiableOn) fun z hz => by
      show I * (-I * z) ∈ U
      rw [e]
      exact hz
  exact h3.congr fun z _ => by rw [e]

/-- An entire function that behaves like `l z ^ n` at infinity is a polynomial of degree `n`
with leading coefficient `l`. -/
theorem exists_polynomial_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} {l : ℂ}
    (hl : l ≠ 0) (hlim : Tendsto (fun z => f z / z ^ n) (cocompact ℂ) (𝓝 l)) :
    ∃ T : Polynomial ℂ, T.natDegree = n ∧ T.leadingCoeff = l ∧ ∀ z, f z = T.eval z := by
  induction n generalizing f with
  | zero =>
    refine ⟨Polynomial.C l, Polynomial.natDegree_C l, Polynomial.leadingCoeff_C l, fun z => ?_⟩
    rw [Polynomial.eval_C]
    exact hf.apply_eq_of_tendsto_cocompact z (by simpa using hlim)
  | succ n ih =>
    have hne : ∀ᶠ z in cocompact ℂ, z ≠ 0 :=
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    have hg : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
    have hinv : Tendsto (fun z : ℂ => (z ^ (n + 1))⁻¹) (cocompact ℂ) (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact ((tendsto_pow_atTop n.succ_ne_zero).comp
        (tendsto_norm_cocompact_atTop (E := ℂ))).congr fun z => (norm_pow z (n + 1)).symm
    have hglim : Tendsto (fun z => dslope f 0 z / z ^ n) (cocompact ℂ) (𝓝 l) := by
      have := hlim.sub (tendsto_const_nhds (x := f 0) |>.mul hinv)
      rw [mul_zero, sub_zero] at this
      refine this.congr' (hne.mono fun z hz => ?_)
      dsimp only
      rw [dslope_of_ne _ hz, slope_def_field]
      field_simp
      ring
    obtain ⟨T, hT, hTl, hTe⟩ := ih hg hglim
    have hT0 : T ≠ 0 := fun h => hl (by rw [← hTl, h, Polynomial.leadingCoeff_zero])
    have hXT : (Polynomial.X * T).natDegree = n + 1 := by
      rw [Polynomial.natDegree_X_mul hT0, hT]
    have hdeg : (Polynomial.C (f 0)).degree < (Polynomial.X * T).degree := by
      refine Polynomial.degree_C_le.trans_lt ?_
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hT0), hXT]
      exact WithBot.coe_lt_coe.2 n.succ_pos
    refine ⟨Polynomial.C (f 0) + Polynomial.X * T, ?_, ?_, fun z => ?_⟩
    · rw [Polynomial.natDegree_add_eq_right_of_degree_lt hdeg, hXT]
    · rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_X, one_mul, hTl]
    · rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ← hTe]
      have := sub_smul_dslope f 0 z
      rw [sub_zero, smul_eq_mul] at this
      rw [this]
      ring

/-- At a pole the product with a power of the distance has a non-zero limit. -/
theorem exists_pow_mul_eq_of_pole {f : ℂ → ℂ} {a : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) (hpole : Tendsto f (𝓝[≠] a) (cobounded ℂ)) :
    ∃ (k : ℕ) (v : ℂ → ℂ), k ≠ 0 ∧ AnalyticAt ℂ v a ∧ v a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, (z - a) ^ k * f z = v z := by
  classical
  have hne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 :=
    hpole.eventually (eventually_ne_cobounded 0)
  set g := Function.update (fun z => (f z)⁻¹) a 0 with hg
  have hga : ∀ z, z ≠ a → g z = (f z)⁻¹ := fun z hz => Function.update_of_ne hz _ _
  have hgan : AnalyticAt ℂ g a := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [hd, hne, self_mem_nhdsWithin] with z hz hz0 hza
      exact (hz.inv hz0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hza) hga)
    · rw [continuousAt_iff_punctured_nhds, show g a = 0 from Function.update_self a _ _]
      exact (tendsto_inv₀_cobounded.comp hpole).congr'
        (eventually_mem_nhdsWithin.mono fun z hz => (hga z hz).symm)
  have hnz : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := fun h => by
    obtain ⟨z, ⟨hz, hza⟩, hz0⟩ :=
      ((hne.and self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds h)).exists
    exact inv_ne_zero hz ((hga z hza).symm.trans hz0)
  obtain ⟨k, u, hu, hua, heq⟩ := hgan.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  refine ⟨k, fun z => (u z)⁻¹, fun hk => hua ?_, hu.inv hua, inv_ne_zero hua, ?_⟩
  · have := heq.self_of_nhds
    rw [show g a = 0 from Function.update_self a _ _, hk] at this
    simpa using this.symm
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds heq,
      eventually_nhdsWithin_of_eventually_nhds (hu.continuousAt.eventually_ne hua), hne,
      self_mem_nhdsWithin] with z hz huz hfz hza
    rw [hga z hza, smul_eq_mul] at hz
    have : f z = ((z - a) ^ k * u z)⁻¹ := by rw [← hz, inv_inv]
    rw [this, mul_inv_rev, mul_comm ((u z)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hza)), one_mul]

/-- **Functions with finitely many poles and a polynomial growth.**  A function holomorphic off a
finite set of poles that behaves like `l z ^ n` at infinity is a quotient of polynomials without
common zeros, the denominator monic with zeros exactly the poles. -/
theorem exists_polynomial_quotient (F : Finset ℂ) {f : ℂ → ℂ} {n : ℕ} {l : ℂ} (hl : l ≠ 0)
    (hd : ∀ z ∉ F, DifferentiableAt ℂ f z)
    (hpole : ∀ a ∈ F, Tendsto f (𝓝[≠] a) (cobounded ℂ))
    (hlim : Tendsto (fun z => f z / z ^ n) (cocompact ℂ) (𝓝 l)) :
    ∃ W T : Polynomial ℂ, W.Monic ∧ (∀ z, W.IsRoot z ↔ z ∈ F) ∧ (∀ a ∈ F, ¬ T.IsRoot a) ∧
      T.natDegree = W.natDegree + n ∧ T.leadingCoeff = l ∧
      ∀ z ∉ F, f z * W.eval z = T.eval z := by
  classical
  induction F using Finset.induction generalizing f n with
  | empty =>
    obtain ⟨T, h1, h2, h3⟩ := exists_polynomial_of_entire (fun z => hd z (by simp)) hl hlim
    exact ⟨1, T, Polynomial.monic_one, by simp, by simp, by simpa using h1, h2,
      fun z _ => by simp [h3]⟩
  | insert a F haF ih =>
    have hnear : ∀ᶠ z in 𝓝[≠] a, z ∉ (insert a F : Finset ℂ) :=
      (eventually_nhdsWithin_of_eventually_nhds
        (F.finite_toSet.isClosed.isOpen_compl.mem_nhds (x := a) (by simpa using haF))).and
        self_mem_nhdsWithin |>.mono fun z hz => by simpa [not_or] using And.intro hz.2 hz.1
    obtain ⟨k, v, hk, hv, hva, hev⟩ := exists_pow_mul_eq_of_pole
      (hnear.mono fun z hz => hd z hz) (hpole a (Finset.mem_insert_self a F))
    set f' := Function.update (fun z => (z - a) ^ k * f z) a (v a) with hf'
    have hfa : ∀ z, z ≠ a → f' z = (z - a) ^ k * f z := fun z hz => Function.update_of_ne hz _ _
    have hfa' : f' a = v a := Function.update_self a _ _
    have hd' : ∀ z ∉ F, DifferentiableAt ℂ f' z := fun z hz => by
      by_cases hza : z = a
      · subst hza
        refine hv.differentiableAt.congr_of_eventuallyEq ?_
        refine (eventually_nhdsWithin_iff.1 hev).mono fun y hy => ?_
        rcases eq_or_ne y z with rfl | hyz
        · exact hfa'
        · rw [hfa y hyz, hy hyz]
      · refine ((((differentiableAt_id.sub_const a).pow k).mul
          (hd z (by simp [hza, hz]))).congr_of_eventuallyEq ?_)
        exact Filter.eventually_of_mem (isOpen_ne.mem_nhds hza) hfa
    have hpole' : ∀ b ∈ F, Tendsto f' (𝓝[≠] b) (cobounded ℂ) := fun b hb => by
      have hba : b ≠ a := fun h => haF (h ▸ hb)
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine Tendsto.congr' (f₁ := fun z => ‖z - a‖ ^ k * ‖f z‖) ?_ ?_
      · exact (eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hba)).mono
          fun z hz => by simp [hfa z hz]
      · refine Tendsto.pos_mul_atTop (C := ‖b - a‖ ^ k)
          (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hba)) k) ?_
          (tendsto_norm_atTop_iff_cobounded.2 (hpole b (Finset.mem_insert_of_mem hb)))
        exact (((continuous_id.sub continuous_const).norm.pow k).tendsto b).mono_left
          nhdsWithin_le_nhds
    have hlim' : Tendsto (fun z => f' z / z ^ (n + k)) (cocompact ℂ) (𝓝 l) := by
      have h1 : Tendsto (fun z : ℂ => (1 - a * z⁻¹) ^ k) (cocompact ℂ) (𝓝 1) := by
        have h0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) :=
          tendsto_inv₀_cobounded.mono_left (le_of_eq Metric.cobounded_eq_cocompact.symm)
        simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := a)).mul h0)).pow k
      have := hlim.mul h1
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
        (isCompact_singleton (x := a)).compl_mem_cocompact] with z hz0 hza
      have hz0' : z ≠ 0 := hz0
      rw [hfa z hza, show (1 : ℂ) - a * z⁻¹ = (z - a) / z by field_simp, div_pow, pow_add]
      field_simp
    obtain ⟨W, T, hW, hroot, hT, hdeg, hlead, hfT⟩ := ih hd' hpole' hlim'
    refine ⟨(Polynomial.X - Polynomial.C a) ^ k * W, T,
      ((Polynomial.monic_X_sub_C a).pow k).mul hW, fun z => ?_, fun b hb => ?_, ?_, hlead,
      fun z hz => ?_⟩
    · simp [Polynomial.IsRoot, hk, sub_eq_zero, ← hroot z]
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · intro h
        have h' := hfT b haF
        rw [hfa', h.eq_zero] at h'
        exact mul_ne_zero hva (fun h0 => haF ((hroot b).1 h0)) h'
      · exact hT b hb
    · rw [hdeg, ((Polynomial.monic_X_sub_C a).pow k).natDegree_mul hW,
        (Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
      ring
    · simp only [Finset.mem_insert, not_or] at hz
      rw [← hfT z hz.2, hfa z hz.1]
      simp
      ring

end FloerAnalysis.Link
