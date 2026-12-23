/-
Multiplication by powers of the distance to the punctures between the two Sobolev spaces.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DensityMultiplication
import Canon.Lemmas.FloerAnalysis.TRI.PunctureTransfer
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace

/-!
# The weight of the punctured strip

`puncturePower a C` is `|e_c - 1|^{a / π}` near each puncture `c i` and one away from them.  For
`0 < a` multiplication by it carries sections of class `W^{1,p}` of the strip to such sections of
the punctured strip; for `π (1 - 2 / p) ≤ a` it carries those of the punctured strip back to the
strip, where they vanish at the punctures.  The data of class `L^p` follow with dense range.

## Main definitions

* `FloerAnalysis.Punctured.puncturePower`: the weight.

## Main results

* `FloerAnalysis.Punctured.exists_weight_push`: from the strip to the punctured strip.
* `FloerAnalysis.Punctured.exists_weight_pull`: from the punctured strip to the strip.
-/

open MeasureTheory Set Filter Topology HeegaardFloer Complex
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A change of variable with cutoff after another one, when the product of the cutoffs is `f`
near the point. -/
theorem jetPull_comp_holoMap {θ H f : ℝ × ℝ → ℝ} {T : ℂ → ℂ} {t : ℂ} {x : ℝ × ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hH : DifferentiableAt ℝ H (holoMap T x))
    (hT : HasDerivAt T t (equivRealProdCLM.symm x))
    (hev : f =ᶠ[𝓝 x] fun y => θ y * H (holoMap T y)) (σ : ℝ) (k : ℂ) :
    (jetPull (V := V) (θ x) (σ • fderiv ℝ θ x) (σ * t)).comp
        (jetPull (H (holoMap T x)) (fderiv ℝ H (holoMap T x)) k) =
      jetPull (f x) (σ • fderiv ℝ f x) (σ * t * k) := by
  rw [jetPull_comp, ((hθ.hasFDerivAt.fun_mul (hH.hasFDerivAt.comp x
    (hasFDerivAt_holoMap hT))).congr_of_eventuallyEq hev).fderiv, hev.eq_of_nhds]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : planeMul ((σ : ℂ) * t) v = σ • planeMul t v := by
    ext <;> simp <;> ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    smul_eq_mul, hv, map_smul]
  ring

/-- The sum of changes of variable with the same derivative has the summed cutoff. -/
theorem sum_jetPull {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (σ : ℝ) (c : ℂ) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    jetPull (V := V) (g x) (σ • fderiv ℝ g x) c +
        ∑ i ∈ s, jetPull (f i x) (σ • fderiv ℝ (f i) x) c =
      jetPull (g x + ∑ i ∈ s, f i x) (σ • fderiv ℝ (fun y => g y + ∑ i ∈ s, f i y) x) c := by
  rw [fderiv_fun_add hg (DifferentiableAt.fun_sum hf), fderiv_fun_sum hf]
  clear hf hg
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, add_left_comm, ih, jetPull_add, Finset.sum_cons, Finset.sum_cons,
      smul_add, smul_add, smul_add]
    congr 1 <;> abel

namespace Punctured

/-- A profile that is one where the other profiles do not vanish. -/
def wide : ℝ → ℝ := profile (5 / 64) (2 / 25)

/-- The weight: `|e_c - 1|^{a / π}` near each puncture, one away from them. -/
def puncturePower (a : ℝ) (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  ∏ c ∈ C, (cornerWeight wide c (a / (2 * π)) x + (1 - punctureCut wide c x))

variable {C : Finset ℝ} {a : ℝ}

/-- The factor of a puncture is one where the modulus there is at least `2/25`. -/
theorem weightFactor_eq_one {c : ℝ} {x : ℝ × ℝ} (q : ℝ)
    (h : 2 / 25 ≤ cornerSize c (equivRealProdCLM.symm x)) :
    cornerWeight wide c q x + (1 - punctureCut wide c x) = 1 := by
  simp [cornerWeight, punctureCut, wide,
    profile_of_ge (show (5 / 64 : ℝ) < 2 / 25 by norm_num) h]

/-- Near a puncture the weight is the power of the modulus there. -/
theorem puncturePower_eq (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ}
    (h : cornerSize c (equivRealProdCLM.symm x) ≤ 5 / 64) :
    puncturePower a C x = cornerSize c (equivRealProdCLM.symm x) ^ (a / (2 * π)) := by
  rw [puncturePower, Finset.prod_eq_single_of_mem c hc fun d hd hne =>
    weightFactor_eq_one _ (le_trans (by norm_num)
      (hC.le_cornerSize hc hd hne.symm (h.trans_lt (by norm_num))))]
  simp [cornerWeight, punctureCut, wide,
    profile_of_le (show (5 / 64 : ℝ) < 2 / 25 by norm_num) h]

/-- The weight has values in `[0, 1]`. -/
theorem puncturePower_mem_Icc (ha : 0 ≤ a) (x : ℝ × ℝ) :
    puncturePower a C x ∈ Icc (0 : ℝ) 1 := by
  have hfac : ∀ c ∈ C,
      cornerWeight wide c (a / (2 * π)) x + (1 - punctureCut wide c x) ∈ Icc (0 : ℝ) 1 := by
    intro c _
    set r := cornerSize c (equivRealProdCLM.symm x)
    by_cases h : 2 / 25 ≤ r
    · rw [weightFactor_eq_one _ h]
      exact right_mem_Icc.2 zero_le_one
    · have hr : 0 ≤ r := normSq_nonneg _
      have hw : 0 ≤ r ^ (a / (2 * π)) ∧ r ^ (a / (2 * π)) ≤ 1 :=
        ⟨Real.rpow_nonneg hr _, Real.rpow_le_one hr (by linarith [not_le.1 h]) (by positivity)⟩
      have hp := profile_mem_Icc (5 / 64) (2 / 25) r
      simp only [cornerWeight, punctureCut, wide]
      constructor <;> nlinarith [hw.1, hw.2, hp.1, hp.2]
  exact ⟨Finset.prod_nonneg fun c hc => (hfac c hc).1,
    Finset.prod_le_one (fun c hc => (hfac c hc).1) fun c hc => (hfac c hc).2⟩

/-- The weight is continuous. -/
theorem continuous_puncturePower (ha : 0 ≤ a) : Continuous (puncturePower a C) :=
  continuous_finsetProd C fun c _ => (continuous_cornerWeight (contDiff_profile _ _)
    (by positivity)).add (continuous_const.sub
      (contDiff_punctureCut (contDiff_profile _ _) c).continuous)

/-- The weight is smooth off the zeros of the moduli. -/
theorem contDiffAt_puncturePower {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0) :
    ContDiffAt ℝ ∞ (puncturePower a C) x :=
  contDiffAt_prod fun c hc =>
    (((contDiff_punctureCut (contDiff_profile _ _) c).contDiffAt).mul
      ((contDiff_cornerSize c).contDiffAt.rpow_const_of_ne (hx c hc))).add
      (contDiffAt_const.sub (contDiff_punctureCut (contDiff_profile _ _) c).contDiffAt)

/-- The moduli do not vanish inside the strip. -/
theorem cornerSize_ne_zero_of_mem {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    cornerSize c (equivRealProdCLM.symm x) ≠ 0 :=
  (cornerSize_pos (mem_interior_strip_iff.1 hx)).ne'

/-- The weight is positive where no modulus vanishes. -/
theorem puncturePower_pos_of_ne {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0) : 0 < puncturePower a C x := by
  refine Finset.prod_pos fun c hc => ?_
  have hr : 0 < cornerSize c (equivRealProdCLM.symm x) :=
    (normSq_nonneg _).lt_of_ne (hx c hc).symm
  have hw := Real.rpow_pos_of_pos hr (a / (2 * π))
  have hp := profile_mem_Icc (5 / 64) (2 / 25) (cornerSize c (equivRealProdCLM.symm x))
  simp only [cornerWeight, punctureCut, wide]
  rcases lt_or_eq_of_le hp.2 with h | h
  · nlinarith [hp.1]
  · rw [h]
    linarith

/-- The weight is positive inside the strip. -/
theorem puncturePower_pos {x : ℝ × ℝ} (hx : x ∈ interior strip) : 0 < puncturePower a C x :=
  puncturePower_pos_of_ne fun _ _ => cornerSize_ne_zero_of_mem hx

/-- The partition of the strip. -/
theorem mainCut_add_sum (P : ℝ → ℝ) (C : Finset ℝ) (x : ℝ × ℝ) :
    mainCut P C x + ∑ c : C, punctureCut P c x = 1 := by
  rw [mainCut, Finset.sum_coe_sort C fun c => punctureCut P c x, sub_add_cancel]

/-- Away from the punctures the weighted cutoff is smooth with bounded differential. -/
theorem exists_smooth_weighted_mainCut (hC : IsSpaced C) (ha : 0 ≤ a) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hb : b₀ < b₁) (hb₁ : b₁ < 1 / 12) :
    ContDiff ℝ ∞ (fun x => mainCut (profile b₀ b₁) C x * puncturePower a C x) ∧
      ∃ M, ∀ x ∈ strip, |mainCut (profile b₀ b₁) C x * puncturePower a C x| ≤ M ∧
        ‖fderiv ℝ (fun y => mainCut (profile b₀ b₁) C y * puncturePower a C y) x‖ ≤ M := by
  set H := fun x => mainCut (profile b₀ b₁) C x * puncturePower a C x
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases h : ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0
    · exact (contDiff_mainCut (contDiff_profile _ _) C).contDiffAt.mul (contDiffAt_puncturePower h)
    · push Not at h
      obtain ⟨c, hc, h0⟩ := h
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [mainCut_eventually_eq_zero hC hb hb₁.le hc (h0.trans_lt hb₀)] with y hy
      simp only [H, hy, zero_mul]
  refine ⟨hH, ?_⟩
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c|).bddAbove
  have hzero : ∀ x ∈ strip, x.2 ∉ Icc (-(R + 1)) (R + 1) → fderiv ℝ H x = 0 := fun x _ hx => by
    have hopen : ∀ c ∈ C, ∀ᶠ y in 𝓝 x,
        2 / 25 ≤ cornerSize c (equivRealProdCLM.symm y) ∧
          b₁ ≤ cornerSize c (equivRealProdCLM.symm y) := fun c hc => by
      have hfar : max (2 / 25) b₁ < cornerSize c (equivRealProdCLM.symm x) := by
        refine (max_lt (by norm_num) hb₁).trans_le (not_lt.1 fun hlt => hx ?_)
        have h1 := abs_lt.1 (abs_sub_lt_of_cornerSize_lt (hlt.trans (by norm_num)))
        have h2 := abs_le.1 (hR ⟨c, hc, rfl⟩)
        simp only [equivRealProdCLM_symm_apply] at h1
        simp at h1
        exact ⟨by linarith, by linarith⟩
      filter_upwards [(isOpen_lt continuous_const (contDiff_cornerSize c).continuous).mem_nhds hfar]
        with y hy
      exact ⟨(le_max_left _ _).trans hy.le, (le_max_right _ _).trans hy.le⟩
    have h1 : H =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [C.eventually_all.2 hopen] with y hy
      simp only [H, mainCut, puncturePower]
      rw [Finset.sum_eq_zero fun c hc => show punctureCut (profile b₀ b₁) c y = 0 from
          profile_of_ge hb (hy c hc).2,
        Finset.prod_eq_one fun c hc => weightFactor_eq_one _ (hy c hc).1, sub_zero, one_mul]
    rw [h1.fderiv_eq, fderiv_fun_const]
    rfl
  obtain ⟨M, hM⟩ := exists_bound_of_eq_zero_off_band (hH.continuous_fderiv (by simp)) hzero
  refine ⟨max M (C.card + 1), fun x hx => ⟨?_, (hM x hx).trans (le_max_left _ _)⟩⟩
  obtain ⟨hw0, hw1⟩ := puncturePower_mem_Icc (C := C) ha x
  refine le_trans ?_ (le_max_right _ _)
  have h0 : ∀ c ∈ C, punctureCut (profile b₀ b₁) c x ∈ Icc (0 : ℝ) 1 := fun c _ =>
    profile_mem_Icc _ _ _
  have h1 : ∑ c ∈ C, punctureCut (profile b₀ b₁) c x ≤ C.card := by
    simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
  have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
  rw [abs_mul, abs_of_nonneg hw0, mainCut]
  refine (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (abs_le.2 ?_)
  constructor <;> linarith

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication by a smooth function that is bounded with its differential, on the sections of
the strip. -/
theorem exists_chart_multiplication [CompleteSpace V] (R : Submodule ℝ V) {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) {M : ℝ} (hb : ∀ x ∈ strip, |H x| ≤ M ∧ ‖fderiv ℝ H x‖ ≤ M) :
    ∃ T : chartSpace R p →L[ℝ] chartSpace R p, ∀ ξ, ∀ᵐ x ∂volume.restrict strip,
      (T ξ : Lp (V × V × V) p (volume.restrict strip)) x =
        jetPull (H x) (fderiv ℝ H x) 1 ((ξ : Lp (V × V × V) p (volume.restrict strip)) x) := by
  have h : IsSubstitution (volume.restrict strip) (volume.restrict strip) strip id
      (fun x => jetPull (V := V) (H x) (fderiv ℝ H x) 1) 1 (4 * M).toNNReal := by
    refine ⟨measurableSet_Icc.prod .univ, aemeasurable_id, ?_,
      (stronglyMeasurable_jetPull hH.continuous.measurable (fun v =>
        ((hH.continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
        measurable_const).aestronglyMeasurable, ?_⟩
    · rw [Measure.map_id, ENNReal.coe_one, one_smul]
      exact Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx
      rw [← norm_toNNReal]
      refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
      rw [norm_one, mul_one]
      linarith [(hb x hx).1, (hb x hx).2]
  have he : ∀ ξ : chartSpace R p, ∀ᵐ x ∂volume.restrict strip,
      substitution h (ξ : Lp (V × V × V) p (volume.restrict strip)) x =
        jetPull (H x) (fderiv ℝ H x) 1 ((ξ : Lp (V × V × V) p (volume.restrict strip)) x) :=
    fun ξ => by
      filter_upwards [coeFn_substitution h (ξ : Lp (V × V × V) p (volume.restrict strip)),
        ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx hs
      exact hx.trans (indicator_of_mem hs _)
  refine ⟨((substitution h).comp (chartSpace R p).subtypeL).codRestrict _ fun ξ => ?_,
    fun ξ => he ξ⟩
  refine mem_stripBoundarySpace_transfer ξ.2 (T := id) (S := id) differentiableOn_id
    differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
    (O := univ) isOpen_univ ?_ ?_ ?_ hH (subset_univ _) ?_
  · rw [holoMap_id]; exact continuousOn_id
  · rw [holoMap_id]; exact fun x hx => hx.2
  · rw [holoMap_id]; exact fun x _ h => h
  · filter_upwards [he ξ] with x hx
    simpa [holoMap_id, deriv_id] using! hx

variable {d : ℕ} {R : Submodule ℝ (Fin d → ℂ)}

/-- Inside the strip the weight in the coordinate is the weight at the puncture, wherever the
partition profile does not vanish. -/
theorem inner_mul_puncturePower (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ}
    (hx : x ∈ interior strip) :
    punctureCut inner c x * puncturePower a C x =
      punctureCut outer c x * endWeight inner a (holoMap (cornerMap c) x) ∧
    punctureCut inner c x * puncturePower a C x =
      cornerWeight outer c (a / (2 * π)) x * endCut inner (holoMap (cornerMap c) x) := by
  have hs := exp_holoMap_cornerMap (c := c) hx
  have hin : endCut inner (holoMap (cornerMap c) x) = punctureCut inner c x := by
    rw [endCut, hs]
    rfl
  rw [endWeight, cornerWeight, hin]
  by_cases h : 1 / 16 ≤ cornerSize c (equivRealProdCLM.symm x)
  · have h0 : punctureCut inner c x = 0 := profile_of_ge (by norm_num) h
    simp [h0]
  · have hlt := not_le.1 h
    have h1 : punctureCut outer c x = 1 := profile_of_le (by norm_num) (by linarith)
    have he : Real.exp (a * (holoMap (cornerMap c) x).2) =
        cornerSize c (equivRealProdCLM.symm x) ^ (a / (2 * π)) := by
      rw [← hs, ← Real.exp_mul]
      congr 1
      field_simp
    rw [puncturePower_eq hC hc (by linarith), he, h1, one_mul, one_mul]
    exact ⟨rfl, mul_comm _ _⟩

/-- The pieces of the weight are differentiable inside the strip and add up to it. -/
theorem sum_weight_pieces {x : ℝ × ℝ} (hx : x ∈ interior strip) (σ : ℝ) (k : ℂ) :
    jetPull (V := V) (mainCut inner C x * puncturePower a C x)
        (σ • fderiv ℝ (fun y => mainCut inner C y * puncturePower a C y) x) k +
      ∑ c : C, jetPull (punctureCut inner c x * puncturePower a C x)
        (σ • fderiv ℝ (fun y => punctureCut inner c y * puncturePower a C y) x) k =
      jetPull (puncturePower a C x) (σ • fderiv ℝ (puncturePower a C) x) k := by
  have hρ : DifferentiableAt ℝ (puncturePower a C) x :=
    (contDiffAt_puncturePower fun c _ => cornerSize_ne_zero_of_mem hx).differentiableAt (by simp)
  have hχ : DifferentiableAt ℝ (mainCut inner C) x :=
    (contDiff_mainCut (contDiff_profile _ _) C).differentiable (by simp) x
  rw [sum_jetPull Finset.univ (f := fun (c : C) y => punctureCut inner c y * puncturePower a C y)
    (g := fun y => mainCut inner C y * puncturePower a C y) (fun c _ =>
    (((contDiff_punctureCut (contDiff_profile _ _) (c : ℝ)).differentiable (by simp)) x).mul hρ)
    σ k (hχ.mul hρ)]
  have hfun : (fun y => mainCut inner C y * puncturePower a C y +
      ∑ c : C, punctureCut inner c y * puncturePower a C y) = puncturePower a C :=
    funext fun y => by
    rw [← Finset.sum_mul, ← add_mul, mainCut_add_sum, one_mul]
  rw [show (mainCut inner C x * puncturePower a C x +
      ∑ c : C, punctureCut inner c x * puncturePower a C x) = puncturePower a C x from
    congrFun hfun x, show fderiv ℝ (fun y => mainCut inner C y * puncturePower a C y +
      ∑ c : C, punctureCut inner c y * puncturePower a C y) x = fderiv ℝ (puncturePower a C) x by
        rw [hfun]]

/-- The plain measure of the strip as a measure with density one. -/
theorem restrict_strip_eq_withDensity :
    (volume.restrict strip : Measure (ℝ × ℝ)).withDensity (fun _ => ENNReal.ofReal 1) =
      volume.restrict strip := by
  simp [withDensity_const]

/-- Data of the strip times the scaled weight are data of the punctured strip, with dense range. -/
theorem exists_target_push (hp : 2 < p) (hp' : p ≠ ⊤) (C : Finset ℝ) (ha : 0 ≤ a) :
    ∃ M' : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C),
      (∀ f, ∀ᵐ x ∂puncturedMeasure C, M' f x = (scale C x * puncturePower a C x) • f x) ∧
        DenseRange M' := by
  have hp2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp.le
  have h := exists_mul_withDensity (F := Fin d → ℂ) (μ := volume.restrict strip) (p := p)
    (m := fun x => scale C x * puncturePower a C x) (u := fun _ => (1 : ℝ))
    (v := puncturedDensity C) hp'
    ((measurable_scale C).1.mul (continuous_puncturePower ha).measurable) measurable_const
    (measurable_puncturedDensity C) (fun _ => one_pos)
    (fun x => zero_lt_one.trans_le (one_le_puncturedDensity C x)) (C := 1) (.of_forall fun x => by
      obtain ⟨hs, hs1, -⟩ := scale_spec C x
      obtain ⟨hw0, hw1⟩ := puncturePower_mem_Icc (C := C) ha x
      have hle : |scale C x * puncturePower a C x| ≤ scale C x := by
        rw [abs_of_nonneg (mul_nonneg hs.le hw0)]
        exact mul_le_of_le_one_right hs.le hw1
      have hD := zero_lt_one.trans_le (one_le_puncturedDensity C x)
      calc |scale C x * puncturePower a C x| ^ p.toReal * puncturedDensity C x
          ≤ scale C x ^ (2 : ℝ) * puncturedDensity C x :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_ge hs hs1 hp2)) hD.le
        _ = 1 * 1 := by
            rw [Real.rpow_two, scale, unscale, inv_pow, Real.sq_sqrt hD.le,
              inv_mul_cancel₀ hD.ne', one_mul])
  rw [restrict_strip_eq_withDensity] at h
  obtain ⟨T, hT, hd⟩ := h
  exact ⟨T, hT, hd (ae_restrict_mem_interior.mono fun x hx =>
    (mul_pos (scale_spec C x).1 (puncturePower_pos hx)).ne')⟩

/-- Data of the punctured strip times the weight and the inverse scale are data of the strip, with
dense range. -/
theorem exists_target_pull (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (ha : π * (1 - 2 / p.toReal) ≤ a) :
    ∃ M' : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict strip),
      (∀ f, ∀ᵐ x ∂volume.restrict strip, M' f x = (puncturePower a C x * unscale C x) • f x) ∧
        DenseRange M' := by
  have hp2 : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hq : 1 / 2 - 1 / p.toReal ≤ a / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ha
    field_simp
  have hq0 : 0 < a / (2 * π) := lt_of_lt_of_le (by
    rw [sub_pos, div_lt_div_iff₀ (by linarith) two_pos]; linarith) hq
  have ha0 : 0 ≤ a := (pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hq0)
    (by positivity)).le
  obtain ⟨M, hM⟩ := exists_density_le_mul_corner hC
  obtain ⟨D, hD0, hD⟩ := exists_density_le C (δ := 1 / 16) (by norm_num)
  choose K hK using fun c : C => exists_bound_cornerWeight (ψ := wide) (contDiff_profile _ _) hq0
    (by linarith : 0 < p.toReal) hq (c : ℝ)
  set P := p.toReal
  have h := exists_mul_withDensity (F := Fin d → ℂ) (μ := volume.restrict strip) (p := p)
    (m := fun x => puncturePower a C x * unscale C x) (u := puncturedDensity C)
    (v := fun _ => (1 : ℝ)) hp'
    ((continuous_puncturePower ha0).measurable.mul (measurable_scale C).2)
    (measurable_puncturedDensity C) measurable_const
    (fun x => zero_lt_one.trans_le (one_le_puncturedDensity C x)) (fun _ => one_pos)
    (C := √D ^ P + √(M : ℝ) ^ P * ∑ c : C, |K c|) (ae_restrict_mem_interior.mono fun x hx => by
      have hDx := one_le_puncturedDensity C x
      obtain ⟨hw0, hw1⟩ := puncturePower_mem_Icc (C := C) ha0 x
      have hu : 0 ≤ unscale C x := Real.sqrt_nonneg _
      rw [mul_one, abs_of_nonneg (mul_nonneg hw0 hu)]
      by_cases hfar : ∀ c ∈ C, 1 / 256 ≤ cornerSize c (equivRealProdCLM.symm x)
      · have hle : puncturePower a C x * unscale C x ≤ √D :=
          (mul_le_of_le_one_left hu hw1).trans (Real.sqrt_le_sqrt (hD x fun c hc => by
            norm_num; exact hfar c hc))
        refine ((Real.rpow_le_rpow (mul_nonneg hw0 hu) hle (by linarith)).trans ?_)
        refine le_trans (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right
          (by positivity) hDx)
      · push Not at hfar
        obtain ⟨c, hc, hlt⟩ := hfar
        have hreg : x ∈ punctureRegion c := ⟨hx, hlt.trans (by norm_num)⟩
        have hw : puncturePower a C x = |cornerWeight wide c (a / (2 * π)) x| := by
          rw [puncturePower_eq hC hc (by linarith), cornerWeight, punctureCut, wide,
            profile_of_le (by norm_num) (by linarith), one_mul,
            abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ cornerSize c _ from normSq_nonneg _) _)]
        have hr : unscale C x ≤ √(M : ℝ) * ‖cornerDeriv c (equivRealProdCLM.symm x)‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (cornerDeriv c (equivRealProdCLM.symm x))),
            ← Real.sqrt_mul M.coe_nonneg]
          exact Real.sqrt_le_sqrt (hM c hc x hreg.2 (cornerSize_ne_zero_of_mem hx))
        set k := ‖cornerDeriv c (equivRealProdCLM.symm x)‖
        have hk2 : k ^ 2 ≤ puncturedDensity C x :=
          le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
            (f := fun d => ‖cornerDeriv d (equivRealProdCLM.symm x)‖ ^ 2)
            (fun d _ => by positivity) hc)
        have hb := hK ⟨c, hc⟩ x hreg
        rw [det_planeMul, ← hw, abs_of_nonneg (sq_nonneg k)] at hb
        have hwk' : puncturePower a C x * k ≤ puncturePower a C x * (1 + 2 * k) +
            ‖fderiv ℝ (cornerWeight wide c (a / (2 * π))) x‖ := by
          have h0 := norm_nonneg (fderiv ℝ (cornerWeight wide c (a / (2 * π))) x)
          have hk0 : 0 ≤ puncturePower a C x * k := by positivity
          linarith
        have hwk : (puncturePower a C x * k) ^ P ≤ |K ⟨c, hc⟩| * puncturedDensity C x :=
          ((Real.rpow_le_rpow (by positivity) hwk' (by linarith)).trans hb).trans
            ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hk2 (abs_nonneg _)))
        have hsum : |K ⟨c, hc⟩| ≤ ∑ c : C, |K c| :=
          Finset.single_le_sum (f := fun c : C => |K c|) (fun c _ => abs_nonneg _)
            (Finset.mem_univ _)
        calc (puncturePower a C x * unscale C x) ^ P
            ≤ (√(M : ℝ) * (puncturePower a C x * k)) ^ P :=
              Real.rpow_le_rpow (mul_nonneg hw0 hu)
                ((mul_le_mul_of_nonneg_left hr hw0).trans_eq (by ring)) (by linarith)
          _ = √(M : ℝ) ^ P * (puncturePower a C x * k) ^ P :=
              Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
          _ ≤ √(M : ℝ) ^ P * ((∑ c : C, |K c|) * puncturedDensity C x) := by
              gcongr
              exact hwk.trans (mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hDx))
          _ ≤ _ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
                (zero_le_one.trans hDx))
  rw [restrict_strip_eq_withDensity] at h
  obtain ⟨T, hT, hd⟩ := h
  exact ⟨T, hT, hd (ae_restrict_mem_interior.mono fun x hx => (mul_pos (puncturePower_pos hx)
    (zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x)))).ne')⟩

/-- Where the partition function of the strip does not vanish, the extension cutoff is one. -/
theorem mainCut_hole_mul (hC : IsSpaced C) (x : ℝ × ℝ) :
    mainCut hole C x * mainCut inner C x = mainCut inner C x := by
  by_cases h : mainCut inner C x = 0
  · simp [h]
  · rw [show mainCut hole C x = 1 from ?_, one_mul]
    rw [mainCut, Finset.sum_eq_zero fun c hc => show punctureCut hole c x = 0 from
      profile_of_ge (by norm_num) (not_lt.1 fun hlt => h ((mainCut_eventually_eq_zero hC
        (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) hc
        (hlt.trans (by norm_num))).eq_of_nhds)), sub_zero]

/-- A section in the coordinate at a puncture with the weight, extended, is the weighted piece of
the section of the strip. -/
theorem cornerExtend_endWeight (hC : IsSpaced C) (c : C) (ξ η : chartSpace R p)
    (h : ∀ᵐ y ∂volume.restrict strip, chartJet η y = jetPull (endWeight inner a y)
      (fderiv ℝ (endWeight inner a) y) (deriv (cornerInv c) (equivRealProdCLM.symm y))
      (chartJet ξ (holoMap (cornerInv c) y))) :
    ∀ᵐ x ∂puncturedMeasure C, cornerExtend hC c (chartJet η) x =
      jetPull (punctureCut inner c x * puncturePower a C x)
        (scale C x • fderiv ℝ (fun y => punctureCut inner c y * puncturePower a C y) x)
        ((scale C x : ℂ) * 1) (chartJet ξ x) := by
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  filter_upwards [coeFn_cornerExtend hC c (chartJet η), ae_mem_interior C,
    hac.ae_le (ae_comp_holoMap (f := fun y => chartJet η y)
      (g := fun y => jetPull (endWeight inner a y) (fderiv ℝ (endWeight inner a) y)
        (deriv (cornerInv c) (equivRealProdCLM.symm y))
        (chartJet ξ (holoMap (cornerInv c) y)))
      (fun z hz => (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt)
      mapsTo_cornerMap cornerInv_cornerMap h)] with x hx hs hx'
  rw [hx, hx', holoMap_cornerInv_cornerMap hs, cornerExtendField,
    ← ContinuousLinearMap.comp_apply, jetPull_comp_holoMap
      (θ := punctureCut outer c) (H := endWeight inner a)
      (f := fun y => punctureCut inner c y * puncturePower a C y)
      ((contDiff_punctureCut (contDiff_profile _ _) _).differentiable (by simp) x)
      ((contDiff_endWeight (contDiff_profile _ _)).differentiable (by simp) _)
      (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hs))
      (eventually_of_mem (isOpen_interior.mem_nhds hs) fun y hy =>
        (inner_mul_puncturePower hC c.2 hy).1),
    mul_assoc, mul_comm (cornerDeriv _ _), deriv_cornerInv_holoMap_mul hs]

/-- A section of the punctured strip, read at a puncture and moved back with the weight, is the
weighted piece of the section. -/
theorem cornerWeight_cornerRestrict (hC : IsSpaced C) (c : C)
    (j : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
    (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
    (h : ∀ᵐ x ∂volume.restrict strip, η x = jetPull (cornerWeight outer c (a / (2 * π)) x)
      (fderiv ℝ (cornerWeight outer c (a / (2 * π))) x)
      (cornerDeriv c (equivRealProdCLM.symm x))
      (cornerRestrict hC c j (holoMap (cornerMap c) x))) :
    ∀ᵐ x ∂volume.restrict strip, η x =
      jetPull (punctureCut inner c x * puncturePower a C x)
        ((1 : ℝ) • fderiv ℝ (fun y => punctureCut inner c y * puncturePower a C y) x)
        ((1 : ℂ) * unscale C x) (j x) := by
  filter_upwards [h, ae_restrict_mem_interior,
    ae_comp_holoMap (f := fun y => cornerRestrict hC c j y)
      (g := fun y => cornerRestrictField C c y (j (holoMap (cornerInv c) y)))
      (fun z hz => (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt)
      mapsTo_cornerMap cornerInv_cornerMap (coeFn_cornerRestrict hC c j)] with x hx hs hx'
  have he := jetPull_comp_holoMap (V := Fin d → ℂ) (θ := cornerWeight outer c (a / (2 * π)))
    (f := fun y => punctureCut inner c y * puncturePower a C y) (H := endCut inner)
    (((contDiffOn_cornerWeight (contDiff_profile _ _)).contDiffAt
      (isOpen_interior.mem_nhds hs)).differentiableAt (by simp))
    ((contDiff_endCut (contDiff_profile _ _)).differentiable (by simp) _)
    (hasDerivAt_cornerMap (c := (c : ℝ)) (mem_interior_strip_iff.1 hs))
    (eventually_of_mem (isOpen_interior.mem_nhds hs) fun y hy =>
      (inner_mul_puncturePower hC c.2 hy).2) 1
    (deriv (cornerInv c) (equivRealProdCLM.symm (holoMap (cornerMap c) x)) * unscale C x)
  simp only [one_smul, ofReal_one, one_mul] at he
  rw [← mul_assoc, mul_comm (cornerDeriv _ _), deriv_cornerInv_holoMap_mul hs, one_mul] at he
  rw [hx, hx', cornerRestrictField, holoMap_cornerInv_cornerMap hs, one_smul, one_mul]
  exact congrArg (fun T => T (j x)) he

/-- The piece on the strip of a weighted extension. -/
theorem jetPull_comp_mainExtend (hC : IsSpaced C) (ha : 0 ≤ a) (x : ℝ × ℝ) :
    (mainExtendField C x).comp (jetPull (V := V) (mainCut inner C x * puncturePower a C x)
        (fderiv ℝ (fun y => mainCut inner C y * puncturePower a C y) x) 1) =
      jetPull (mainCut inner C x * puncturePower a C x)
        (scale C x • fderiv ℝ (fun y => mainCut inner C y * puncturePower a C y) x)
        ((scale C x : ℂ) * 1) := by
  have hH := (exists_smooth_weighted_mainCut (a := a) hC ha (b₀ := 1 / 32) (b₁ := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h := jetPull_comp_holoMap (V := V) (T := id) (t := 1) (x := x)
    (H := fun y => mainCut inner C y * puncturePower a C y)
    (f := fun y => mainCut inner C y * puncturePower a C y)
    ((contDiff_mainCut (P := hole) (contDiff_profile _ _) C).differentiable (by simp) x)
    (hH.differentiable (by simp) _) (hasDerivAt_id _)
    (.of_forall fun y => by simp only [holoMap_id, id, ← mul_assoc, mainCut_hole_mul hC])
    (scale C x) 1
  simpa only [mainExtendField, holoMap_id, id, mul_one] using! h

/-- The piece on the strip of a weighted restriction. -/
theorem jetPull_comp_mainRestrict (hC : IsSpaced C) (ha : 0 ≤ a) (x : ℝ × ℝ) :
    (jetPull (V := V) (mainCut hole C x * puncturePower a C x)
        (fderiv ℝ (fun y => mainCut hole C y * puncturePower a C y) x) 1).comp
      (mainRestrictField C x) =
      jetPull (mainCut inner C x * puncturePower a C x)
        ((1 : ℝ) • fderiv ℝ (fun y => mainCut inner C y * puncturePower a C y) x)
        ((1 : ℂ) * unscale C x) := by
  have hH := (exists_smooth_weighted_mainCut (a := a) hC ha (b₀ := 1 / 128) (b₁ := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h := jetPull_comp_holoMap (V := V) (T := id) (t := 1) (x := x)
    (θ := fun y => mainCut hole C y * puncturePower a C y) (H := mainCut inner C)
    (f := fun y => mainCut inner C y * puncturePower a C y)
    (hH.differentiable (by simp) x)
    ((contDiff_mainCut (contDiff_profile _ _) C).differentiable (by simp) _) (hasDerivAt_id _)
    (.of_forall fun y => by
      simp only [holoMap_id, id]
      rw [mul_right_comm, mainCut_hole_mul hC]) 1 ((1 : ℂ) * unscale C x)
  simp only [holoMap_id, id, one_smul, ofReal_one, one_mul] at h
  rw [mainRestrictField, one_smul, one_mul]
  exact h

/-- **From the strip to the punctured strip.**  For `0 < a` multiplication by the weight carries
the sections of the strip to those of the punctured strip, and the data with dense range. -/
theorem exists_weight_push (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C) (ha : 0 < a) :
    ∃ (M : chartSpace R p →L[ℝ] puncturedSpace R hC p)
      (M' : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C)),
      (∀ ξ, ∀ᵐ x ∂puncturedMeasure C,
        (M ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x =
          jetPull (puncturePower a C x) (scale C x • fderiv ℝ (puncturePower a C) x)
            ((scale C x : ℂ) * 1) (chartJet ξ x)) ∧
      (∀ f, ∀ᵐ x ∂puncturedMeasure C, M' f x = (scale C x * puncturePower a C x) • f x) ∧
      DenseRange M' := by
  obtain ⟨M', hM', hd⟩ := exists_target_push (d := d) hp hp' C ha.le
  obtain ⟨hH, B, hB⟩ := exists_smooth_weighted_mainCut (a := a) hC ha.le (b₀ := 1 / 32)
    (b₁ := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Tm, hTm⟩ := exists_chart_multiplication (p := p) R hH hB
  choose Te hTe using fun c : C => exists_endWeight_transfer (R := R) (ψ := inner) hp hp' (c : ℝ)
    (contDiff_profile _ _) (δ := 1 / 16) (by norm_num)
    (fun r hr => profile_of_ge (by norm_num) hr) ha
  set L : chartSpace R p →L[ℝ]
      Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (mainExtend C).comp ((chartSpace R p).subtypeL.comp Tm) +
      ∑ c : C, (cornerExtend hC c).comp ((chartSpace R p).subtypeL.comp (Te c))
  have hL : ∀ ξ, L ξ = mainExtend C (chartJet (Tm ξ)) +
      ∑ c : C, cornerExtend hC c (chartJet (Te c ξ)) := fun ξ => by
    simp only [L, add_apply, sum_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have hmem : ∀ ξ, L ξ ∈ puncturedSpace R hC p := fun ξ => by
    rw [hL]
    exact add_mem (mainExtend_mem hC (Tm ξ).2)
      (sum_mem fun c _ => cornerExtend_mem hC c (Te c ξ).2)
  refine ⟨L.codRestrict _ hmem, M', fun ξ => ?_, hM', hd⟩
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  show ∀ᵐ x ∂puncturedMeasure C, L ξ x = _
  rw [hL]
  filter_upwards [Lp.coeFn_add (mainExtend C (chartJet (Tm ξ)))
      (∑ c : C, cornerExtend hC c (chartJet (Te c ξ))),
    Lp.coeFn_finsetSum Finset.univ fun c : C => cornerExtend hC c (chartJet (Te c ξ)),
    coeFn_mainExtend hC (chartJet (Tm ξ)), hac.ae_le (hTm ξ),
    ae_all_iff.2 fun c : C => cornerExtend_endWeight hC c ξ (Te c ξ) (hTe c ξ),
    ae_mem_interior C] with x h₁ h₂ h₃ h₄ h₅ hs
  rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, h₃, h₄, Finset.sum_congr rfl fun c _ => h₅ c,
    ← sum_weight_pieces hs (scale C x) ((scale C x : ℂ) * 1), add_apply, sum_apply,
    ← ContinuousLinearMap.comp_apply]
  exact congrArg₂ (· + ·) (congrArg (fun T => T (chartJet ξ x))
    (jetPull_comp_mainExtend hC ha.le x)) rfl

/-- The values of a section of the strip at a puncture vanish if they are dominated by the
weight. -/
theorem rep_eq_zero_of_jet_eq (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C) (ha : 0 < a) {c : ℝ}
    (hc : c ∈ C) (ξ : puncturedSpace R hC p) (η : chartSpace R p)
    (h : ∀ᵐ x ∂volume.restrict strip, (chartJet η x).1 = puncturePower a C x •
      ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1) :
    CR.rep η (0, c) = 0 := by
  obtain ⟨K, hK0, hK⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  obtain ⟨K', -, hK'⟩ := exists_sup_bound (R := R) hC hK0 fun ζ hζ => by
    filter_upwards [CR.rep_ae_eq (⟨ζ, hζ⟩ : chartSpace R p), CR.ae_mem_strip] with x hx hxs
    rw [show (ζ x).1 = _ from hx]
    exact (hK ζ hζ.1 _ (CR.continuousOn_rep (⟨ζ, hζ⟩ : chartSpace R p))
      (CR.rep_ae_eq (⟨ζ, hζ⟩ : chartSpace R p))).1 x hxs
  set j := ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)))
  have hz : EqOn (fun x => max (‖CR.rep η x‖ - puncturePower a C x * (K' * ‖j‖)) 0)
      (fun _ => 0) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine CR.eqOn_strip ?_ ((((CR.continuousOn_rep η).norm).sub
      ((continuous_puncturePower ha.le).continuousOn.mul continuousOn_const)).sup
        continuousOn_const) continuousOn_const
    filter_upwards [h, CR.rep_ae_eq η,
      (restrict_strip_absolutelyContinuous C).ae_le (hK' j ξ.2)] with x h₁ h₂ h₃
    refine max_eq_right (sub_nonpos.2 ?_)
    rw [← h₂, show (CR.jet η x).1 = (chartJet η x).1 from rfl, h₁, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (puncturePower_mem_Icc ha.le x).1]
    exact mul_le_mul_of_nonneg_left h₃ (puncturePower_mem_Icc ha.le x).1
  have h0 := hz (show ((0 : ℝ), c) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from
    ⟨left_mem_Icc.2 zero_le_one, trivial⟩)
  have hs : cornerSize c (equivRealProdCLM.symm ((0 : ℝ), c)) = 0 := by
    simp [cornerSize, cornerExp, equivRealProdCLM_symm_apply]
  have hρ : puncturePower a C (0, c) = 0 := by
    rw [puncturePower_eq hC hc (hs.trans_le (by norm_num)), hs,
      Real.zero_rpow (by positivity)]
  simp only [hρ, zero_mul, sub_zero, max_eq_left (norm_nonneg _)] at h0
  exact norm_eq_zero.1 h0

omit [Fact (1 ≤ p)] in
/-- A class of the punctured strip whose product with the weight vanishes is zero. -/
theorem eq_zero_of_weight_jet_eq_zero
    (j : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
    (h : ∀ᵐ x ∂volume.restrict strip, jetPull (puncturePower a C x)
      (fderiv ℝ (puncturePower a C) x) ((1 : ℂ) * unscale C x) (j x) = 0) : j = 0 := by
  refine Lp.ext (Filter.EventuallyEq.trans ((withDensity_absolutelyContinuous _ _).ae_le ?_)
    (Lp.coeFn_zero _ p (puncturedMeasure C)).symm)
  filter_upwards [h, ae_restrict_mem_interior] with x h₁ hs
  have hρ := (puncturePower_pos (a := a) (C := C) hs).ne'
  have hr : unscale C x ≠ 0 :=
    (zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))).ne'
  simp only [jetPull_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, one_mul, ofReal_re,
    ofReal_im, mul_zero, zero_smul, neg_zero, add_zero, zero_add] at h₁
  obtain ⟨h1, h2, h3⟩ := h₁
  have hv := (smul_eq_zero.1 h1).resolve_left hρ
  rw [hv, smul_zero, add_zero] at h2 h3
  exact Prod.ext hv (Prod.ext ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero hρ hr))
    ((smul_eq_zero.1 h3).resolve_left (mul_ne_zero hρ hr)))

/-- **From the punctured strip to the strip.**  For `π (1 - 2 / p) ≤ a` multiplication by the
weight carries the sections of the punctured strip injectively to those of the strip that vanish
at the punctures, and the data with dense range. -/
theorem exists_weight_pull (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (ha : π * (1 - 2 / p.toReal) ≤ a) :
    ∃ (M : puncturedSpace R hC p →L[ℝ] chartSpace R p)
      (M' : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict strip)),
      (∀ ξ, ∀ᵐ x ∂volume.restrict strip, chartJet (M ξ) x =
        jetPull (puncturePower a C x) (fderiv ℝ (puncturePower a C) x)
          ((1 : ℂ) * unscale C x)
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x)) ∧
      (∀ f, ∀ᵐ x ∂volume.restrict strip, M' f x = (puncturePower a C x * unscale C x) • f x) ∧
      DenseRange M' ∧ (∀ ξ, ∀ c ∈ C, CR.rep (M ξ) (0, c) = 0) ∧ Function.Injective M := by
  have hp2 : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos Real.pi_pos (sub_pos.2
    ((div_lt_one (by linarith)).2 hp2))) ha
  obtain ⟨M', hM', hd⟩ := exists_target_pull (d := d) hp hp' hC ha
  obtain ⟨hH, B, hB⟩ := exists_smooth_weighted_mainCut (a := a) hC ha0.le (b₀ := 1 / 128)
    (b₁ := 1 / 64) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Tm, hTm⟩ := exists_chart_multiplication (p := p) R hH hB
  choose Tc hTc using fun c : C => exists_cornerWeight_transfer (R := R) (ψ := outer) hp hp' (c : ℝ)
    (contDiff_profile _ _) (δ := 9 / 128) (by norm_num)
    (fun r hr => profile_of_ge (by norm_num) hr) ha
  set Rm : puncturedSpace R hC p →L[ℝ] chartSpace R p :=
    ((mainRestrict hC).comp (puncturedSpace R hC p).subtypeL).codRestrict _
      fun ξ => (mem_puncturedSpace.1 ξ.2).1
  set Rc : C → puncturedSpace R hC p →L[ℝ] chartSpace R p := fun c =>
    ((cornerRestrict hC c).comp (puncturedSpace R hC p).subtypeL).codRestrict _
      fun ξ => (mem_puncturedSpace.1 ξ.2).2 c
  set M : puncturedSpace R hC p →L[ℝ] chartSpace R p := Tm.comp Rm + ∑ c : C, (Tc c).comp (Rc c)
  have hM : ∀ ξ, ∀ᵐ x ∂volume.restrict strip, chartJet (M ξ) x =
      jetPull (puncturePower a C x) (fderiv ℝ (puncturePower a C) x) ((1 : ℂ) * unscale C x)
        ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x) := by
    intro ξ
    set j := ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)))
    have hMξ : chartJet (M ξ) = chartJet (Tm (Rm ξ)) + ∑ c : C, chartJet (Tc c (Rc c ξ)) := by
      simp only [M, chartJet, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
        Submodule.coe_add, Submodule.coe_sum]
    rw [hMξ]
    filter_upwards [Lp.coeFn_add (chartJet (Tm (Rm ξ))) (∑ c : C, chartJet (Tc c (Rc c ξ))),
      Lp.coeFn_finsetSum Finset.univ fun c : C => chartJet (Tc c (Rc c ξ)), hTm (Rm ξ),
      coeFn_mainRestrict hC j,
      ae_all_iff.2 fun c : C => cornerWeight_cornerRestrict hC c j (chartJet (Tc c (Rc c ξ)))
        (hTc c (Rc c ξ)),
      ae_restrict_mem_interior] with x h₁ h₂ h₃ h₄ h₅ hs
    rw [h₁, Pi.add_apply, h₂, Finset.sum_apply,
      show chartJet (Tm (Rm ξ)) x = jetPull _ _ 1 (mainRestrict hC j x) from h₃, h₄,
      Finset.sum_congr rfl fun c _ => h₅ c,
      ← one_smul ℝ (fderiv ℝ (puncturePower a C) x),
      ← sum_weight_pieces hs 1 ((1 : ℂ) * unscale C x), add_apply, sum_apply,
      ← ContinuousLinearMap.comp_apply]
    exact congrArg₂ (· + ·) (congrArg (fun T => T (j x))
      (jetPull_comp_mainRestrict hC ha0.le x)) rfl
  refine ⟨M, M', hM, hM', hd, fun ξ c hc => rep_eq_zero_of_jet_eq hp hp' hC ha0 hc ξ (M ξ)
    ((hM ξ).mono fun x hx => by rw [hx, jetPull_apply]), ?_⟩
  refine (injective_iff_map_eq_zero M).2 fun ξ hξ => Subtype.ext ?_
  refine eq_zero_of_weight_jet_eq_zero (a := a) _ ?_
  filter_upwards [hM ξ, Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
    (volume.restrict strip)] with x hx hx'
  rw [← hx, show chartJet (M ξ) = 0 from congrArg Subtype.val hξ, hx']
  rfl

end Punctured

end FloerAnalysis
