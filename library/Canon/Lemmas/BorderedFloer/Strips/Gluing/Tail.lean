/-
The pregluing tends to zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Pregluing
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Strips

/-!
# The tail of a level

A section of the neck, cut off by functions of bounded value and slope that live later and later,
tends to zero in norm, because its jet is in `L^p`.  So the pregluing of two levels tends to zero
as the neck grows.

## Main results

* `BorderedFloer.Strips.Gluing.tendsto_jetMul_tail`: one strip.
* `BorderedFloer.Strips.Gluing.tendsto_pregluing`: the pregluing.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

/-- Inserting at a moved end a moved section that is cut off. -/
theorem inn_moved_cut {A : Type*} [CommRing A] [Algebra ℝ A] {W X : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : A →ₐ[ℝ] W →L[ℝ] W}
    {U U' : Ideal A} (e : End ρ U X) {θ : A →ₐ[ℝ] A} {S : W ≃ₗᵢ[ℝ] W}
    (hS : ∀ a w, ρ a (S w) = S (ρ (θ a) w)) (hU : ∀ a ∈ U', θ a ∈ U) (a : A) (w : W) :
    (e.moved θ S hS hU).inn (ρ a (S w)) = e.inn (ρ (θ a) w) := by
  simp only [End.moved, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hS, LinearIsometryEquiv.symm_apply_apply]

/-- The pregluing in the coordinates of the two levels. -/
theorem pregluing_moved {W X₁ X₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {S : ℝ → W ≃ₗᵢ[ℝ] W} (hρ : IsNeck ρ S) {r R : ℝ}
    (e₁ : End ρ (supportedIn (Ici r)) X₁) (e₂ : End ρ (supportedIn (Iic (-r))) X₂)
    (hR : 2 * r ≤ R) (c₁ c₂ : W) :
    pregluing (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR) (hρ.rightEnd e₂ hR) (S R c₁)
        (S (-R) c₂) =
      (-e₁.inn (ρ (timeTranslate (-R) (neckRight R)) c₁),
        -e₂.inn (ρ (timeTranslate (-(-R)) (neckLeft R)) c₂)) := by
  rw [pregluing, IsNeck.leftEnd, IsNeck.rightEnd, inn_moved_cut, inn_moved_cut]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ] {K : ℝ}
  (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)

/-- A section cut off by functions with bounded values and slopes, supported in sets of times
that eventually exclude each time, tends to zero. -/
theorem tendsto_jetMul_tail (hp : p ≠ ⊤) {f : ℝ → slowFunctions} {I : ℝ → Set ℝ}
    (hI : ∀ R, MeasurableSet (I R)) (hout : ∀ t, ∀ᶠ R in atTop, t ∉ I R) {C : ℝ}
    (hf : ∀ᶠ R in atTop, f R ∈ supportedIn (I R) ∧
      ∀ t, |(f R : ℝ → ℝ) t| ≤ C ∧ |deriv (f R : ℝ → ℝ) t| ≤ C)
    (hder : ∀ᶠ R in atTop, ∀ t ∉ I R, deriv (f R : ℝ → ℝ) t = 0)
    (ξ : TR.StripSections d p) : Tendsto (fun R => jetMul hW (f R) ξ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hmem⟩ := GLUA.exists_tail hp (CR.jet ξ) hI hout
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hu).const_mul (C + C)))
  filter_upwards [hf, hder] with R hR hd
  rw [Submodule.coe_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_jetMul hW (f R) ξ, hmem R] with x h hu'
  rw [h]
  by_cases hx : x.2 ∈ I R
  · rw [hu' hx]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_cutField_le_of_bound (fun t => (hR.2 t).1) (fun t => (hR.2 t).2) x)
        (norm_nonneg _)))
  · rw [GLUA.cutField_apply, hR.1 x.2 hx, hd x.2 hx]
    simp only [zero_smul, add_zero]
    rw [Prod.norm_def]
    simp only [norm_zero]
    refine le_trans (le_of_eq (by simp)) (mul_nonneg (add_nonneg ((abs_nonneg _).trans (hR.2 0).1)
      ((abs_nonneg _).trans (hR.2 0).1)) (norm_nonneg _))

/-- A function supported in a closed set of times has slope zero outside it. -/
theorem deriv_eq_zero_of_mem_supportedIn {f : slowFunctions} {I : Set ℝ} (hI : IsClosed I)
    (hf : f ∈ supportedIn I) {t : ℝ} (ht : t ∉ I) : deriv (f : ℝ → ℝ) t = 0 := by
  have h : (f : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hI.isOpen_compl.mem_nhds ht] with u hu using hf u hu
  rw [h.deriv_eq, deriv_const]

/-- The two cut-offs of the pregluing live, in the coordinates of the levels, later and later. -/
theorem exists_pregluing_cutoff :
    ∃ R₁ : ℝ, ∀ R > R₁, timeTranslate (-R) (neckRight R) ∈ supportedIn (Ici (R / 2)) ∧
      timeTranslate (-(-R)) (neckLeft R) ∈ supportedIn (Iic (-(R / 2))) ∧
      ∀ a ∈ ({neckRight R, neckLeft R} : Set slowFunctions), ∀ t,
        |(a : ℝ → ℝ) t| ≤ 1 ∧ |deriv (a : ℝ → ℝ) t| ≤ 1 := by
  obtain ⟨C, hC₀, hC⟩ := GLUA.exists_slope_upperCut
  refine ⟨C, fun R hR => ?_⟩
  have hpos : 0 < R := hC₀.trans_lt hR
  have hCR : C / |R| ≤ 1 := by rw [abs_of_pos hpos, div_le_one hpos]; exact hR.le
  refine ⟨timeTranslate_mem_Ici (r := R / 2) (by linarith) _ (isSplit_neck hpos).right_mem,
    timeTranslate_mem_Iic (r := R / 2) (by linarith) _ (isSplit_neck hpos).left_mem, ?_⟩
  rintro a (rfl | rfl) t
  · exact ⟨GLUA.abs_upperCut_le _ R t, (hC _ R t).trans hCR⟩
  · refine ⟨GLUA.abs_lowerCut_le (-1 / 2) R t, ?_⟩
    show |deriv (GLUA.lowerCut (-1 / 2) R) t| ≤ 1
    rw [GLUA.deriv_lowerCut, abs_neg]
    exact (hC _ R t).trans hCR

/-- **The pregluing tends to zero** as the neck grows. -/
theorem tendsto_pregluing (hp : p ≠ ⊤) {r : ℝ} {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (e₁ : End (W := γ → TR.StripSections d p) (neckMul γ hW) (supportedIn (Ici r)) X₁)
    (e₂ : End (W := γ → TR.StripSections d p) (neckMul γ hW) (supportedIn (Iic (-r))) X₂)
    (c₁ c₂ : γ → TR.StripSections d p) {P : ℝ → X₁ × X₂}
    (hP : ∀ R (hR : 2 * r ≤ R), P R = pregluing (neckLeft R) (neckRight R)
      ((isNeck_neckMul hW).leftEnd e₁ hR) ((isNeck_neckMul hW).rightEnd e₂ hR)
      (piIsometry γ (hW.shiftEquiv R) c₁) (piIsometry γ (hW.shiftEquiv (-R)) c₂)) :
    Tendsto P atTop (𝓝 0) := by
  obtain ⟨R₁, hR₁⟩ := exists_pregluing_cutoff
  set f₁ : ℝ → slowFunctions := fun R => timeTranslate (-R) (neckRight R)
  set f₂ : ℝ → slowFunctions := fun R => timeTranslate (-(-R)) (neckLeft R)
  have htr : ∀ (c : ℝ) {a : slowFunctions}, (∀ t, |(a : ℝ → ℝ) t| ≤ 1 ∧ |deriv (a : ℝ → ℝ) t| ≤ 1) →
      ∀ t, |(timeTranslate c a : ℝ → ℝ) t| ≤ 1 ∧ |deriv (timeTranslate c a : ℝ → ℝ) t| ≤ 1 :=
    fun c a h t => ⟨(h (t + c)).1, by
      show |deriv (fun t => (a : ℝ → ℝ) (t + c)) t| ≤ 1
      rw [deriv_comp_add_const]
      exact (h (t + c)).2⟩
  have h₁ : ∀ m, Tendsto (fun R => jetMul hW (f₁ R) (c₁ m)) atTop (𝓝 0) := fun m => by
    refine tendsto_jetMul_tail hW hp (I := fun R => Ici (R / 2)) (fun R => measurableSet_Ici)
      (fun t => (eventually_gt_atTop (2 * t)).mono fun R hR => by rw [mem_Ici, not_le]; linarith)
      ((eventually_gt_atTop R₁).mono fun R hR =>
        ⟨(hR₁ R hR).1, htr _ ((hR₁ R hR).2.2 _ (Or.inl rfl))⟩)
      ((eventually_gt_atTop R₁).mono fun R hR t =>
        deriv_eq_zero_of_mem_supportedIn isClosed_Ici (hR₁ R hR).1) _
  have h₂ : ∀ m, Tendsto (fun R => jetMul hW (f₂ R) (c₂ m)) atTop (𝓝 0) := fun m => by
    refine tendsto_jetMul_tail hW hp (I := fun R => Iic (-(R / 2))) (fun R => measurableSet_Iic)
      (fun t => (eventually_gt_atTop (-(2 * t))).mono fun R hR => by
        rw [mem_Iic, not_le]; linarith)
      ((eventually_gt_atTop R₁).mono fun R hR =>
        ⟨(hR₁ R hR).2.1, htr _ ((hR₁ R hR).2.2 _ (Or.inr rfl))⟩)
      ((eventually_gt_atTop R₁).mono fun R hR t =>
        deriv_eq_zero_of_mem_supportedIn isClosed_Iic (hR₁ R hR).2.1) _
  have hw₁ : Tendsto (fun R => neckMul γ hW (f₁ R) c₁) atTop (𝓝 0) := tendsto_pi_nhds.2 h₁
  have hw₂ : Tendsto (fun R => neckMul γ hW (f₂ R) c₂) atTop (𝓝 0) := tendsto_pi_nhds.2 h₂
  have hlim := ((e₁.inn.continuous.tendsto 0).comp hw₁).neg.prodMk_nhds
    ((e₂.inn.continuous.tendsto 0).comp hw₂).neg
  simp only [map_zero, neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * r)] with R hR
  exact ((hP R hR).trans (pregluing_moved (W := γ → TR.StripSections d p)
    (isNeck_neckMul hW) e₁ e₂ hR c₁ c₂)).symm

end BorderedFloer.Strips.Gluing
