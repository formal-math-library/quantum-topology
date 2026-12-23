/-
The bounds on the index of the two models of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularModel
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedModel

/-!
# The index of the models of the punctured strip

For `κ` outside `π ℤ` the operator of the strip with term `i κ` is bijective.  The weight carries
it to the model with value `-a` at the punctures, whose range is therefore dense, and the model
with value `+a` back to it, with the sections that vanish at the punctures as values: that model
is injective and its range misses at least `d` directions for every puncture.

## Main results

* `FloerAnalysis.Punctured.denseRange_puncturedOperator_model`,
  `FloerAnalysis.Punctured.injective_puncturedOperator_model`.
* `FloerAnalysis.Punctured.index_model_nonneg`, `FloerAnalysis.Punctured.index_model_le`.
* `FloerAnalysis.Punctured.exists_modelCorner_end`: the value at a puncture.
-/

open MeasureTheory Set Filter Topology HeegaardFloer Complex
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {κ a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Deep at a puncture the chart term of the model tends to `i σ a`. -/
theorem exists_modelCorner_end (d : ℕ) (σ κ a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x ∈ strip, x.2 ≤ R →
      ‖modelCorner d σ κ a x - CR.diagTerm (fun _ _ => σ * a) (0, 0)‖ ≤ ε := by
  obtain ⟨R, hR⟩ := exists_modelCorner_sub_le (d := d) σ κ a hε
  exact ⟨-|R|, fun x _ hx => hR x (le_abs'.2 (Or.inl (by linarith [le_abs_self R])))⟩

/-- The operator of the strip with the constant term `i κ`. -/
abbrev stripModel (d : ℕ) (κ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    chartSpace (CR.realSubspace d) p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  CR.crOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (CR.diagTerm fun _ _ => κ)

/-- The values of the operator of the strip with the constant term. -/
theorem coeFn_stripModel (ξ : chartSpace (CR.realSubspace d) p) :
    stripModel d κ p ξ =ᵐ[volume.restrict strip] fun x =>
      (chartJet ξ x).2.1 + I • (chartJet ξ x).2.2 + ((κ : ℂ) * I) • (chartJet ξ x).1 := by
  obtain ⟨hc, hb⟩ := CR.diagTerm_props (d := d) (κ := fun _ _ => κ) (a := fun _ => κ)
    (b := fun _ => κ) (T := 0)
    fun _ => ⟨continuous_const, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (CR.isCauchyRiemannOperator_crOperator hc hb ξ).trans (.of_forall fun x => ?_)
  funext k
  simp [chartJet]
  rfl

/-- The operator of the strip with a constant term outside `π ℤ` is bijective. -/
theorem bijective_stripModel (hp : 2 < p) (hp' : p ≠ ⊤) (hκ : ∀ n : ℤ, κ ≠ n * π) :
    Function.Bijective (stripModel d κ p) := by
  obtain ⟨K, hK⟩ := CR.exists_norm_le_crOperator_const (d := d) hp hp' (fun _ => κ) fun _ => hκ
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => norm_le_zero_iff.1 ?_,
    Stab.surjective_crOperator_const hp hp' (fun _ => κ) fun _ => hκ⟩
  have h := hK ξ
  rw [show CR.crOperator _ ξ = 0 from hξ, norm_zero, mul_zero] at h
  exact h

/-- The values at finitely many spaced points of the left edge are arbitrary real vectors. -/
theorem exists_rep_eq_at (hC : IsSpaced C) (v : C → Fin d → ℝ) :
    ∃ ξ : chartSpace (CR.realSubspace d) p, ∀ (c : C) (k : Fin d),
      (CR.rep ξ (0, (c : ℝ)) k).re = v c k := by
  set φ : ℝ → ℝ := fun t => profile (1 / 256) (1 / 25) (t ^ 2)
  set u : ℝ × ℝ → Fin d → ℂ := fun x k => ((∑ c : C, φ (x.2 - c) * v c k : ℝ) : ℂ)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_profile _ _).comp (contDiff_id.pow 2)
  have hu : ContDiff ℝ 1 u := contDiff_pi.2 fun k => ofRealCLM.contDiff.comp
    (ContDiff.sum fun c _ => ((hφ.of_le (by simp)).comp
      (contDiff_snd.sub contDiff_const)).mul contDiff_const)
  have hφ0 : ∀ t : ℝ, 1 / 5 ≤ |t| → φ t = 0 := fun t ht =>
    profile_of_ge (by norm_num) (by nlinarith [sq_abs t])
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c|).bddAbove
  have hout : ∀ x : ℝ × ℝ, R + 1 < |x.2| → u x = 0 := fun x hx => funext fun k => by
    simp only [u, Pi.zero_apply, ofReal_eq_zero]
    refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left (hφ0 _ ?_) _
    have h1 := abs_sub_abs_le_abs_sub x.2 c
    have h2 : |(c : ℝ)| ≤ R := hR ⟨c, c.2, rfl⟩
    linarith
  have hd0 : ∀ x : ℝ × ℝ, R + 1 < |x.2| → fderiv ℝ u x = 0 := fun x hx => by
    have h : u =ᶠ[𝓝 x] fun _ => 0 := eventually_of_mem
      ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds hx) hout
    simp [h.fderiv_eq]
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(R + 1))
    (b := R + 1))).exists_bound_of_continuousOn
      ((hu.continuous.norm.add (hu.continuous_fderiv one_ne_zero).norm).continuousOn)
  obtain ⟨ξ, hξ⟩ := exists_section_of_decay (p := p) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hu (δ := 1) (C := max B 0 * Real.exp (R + 1)) one_pos
    (fun x hx => by
      by_cases h : R + 1 < |x.2|
      · simp [hout x h, hd0 x h]
        positivity
      · have hb := hB x ⟨hx.1, abs_le.1 (not_lt.1 h)⟩
        simp only [Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hb
        have he : max B 0 ≤ max B 0 * Real.exp (R + 1) * Real.exp (-1 * |x.2|) := by
          rw [mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp ?_)
          linarith [not_lt.1 h]
        have := le_max_left B 0
        exact ⟨by linarith [norm_nonneg (fderiv ℝ u x)], by linarith [norm_nonneg (u x)]⟩)
    (fun t => ⟨fun k => by simp [u], fun k => by simp [u]⟩)
  refine ⟨ξ, fun c k => ?_⟩
  rw [CR.rep_eqOn ξ hu.continuous.continuousOn (hξ.mono fun x hx => by
    simp only [CR.jet]; rw [hx]) (show ((0 : ℝ), (c : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ univ from
      ⟨left_mem_Icc.2 zero_le_one, trivial⟩)]
  simp only [u, ofReal_re]
  rw [Finset.sum_eq_single c]
  · rw [sub_self, show φ 0 = 1 from profile_of_le (by norm_num) (by norm_num), one_mul]
  · intro b _ hb
    refine mul_eq_zero_of_left (hφ0 _ ?_) _
    linarith [hC c c.2 b b.2 (fun h => hb (Subtype.ext h.symm))]
  · exact fun h => absurd (Finset.mem_univ c) h

/-- Evaluation at the punctures is a continuous map onto the real vectors there. -/
theorem exists_surjective_evaluation (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C) :
    ∃ ev : chartSpace (CR.realSubspace d) p →L[ℝ] C → Fin d → ℝ,
      Function.Surjective ev ∧ ∀ ξ, (∀ c ∈ C, CR.rep ξ (0, c) = 0) → ev ξ = 0 := by
  obtain ⟨⟨K, hK⟩, -⟩ := CR.hasEquicontinuousReps (d := d) hp hp' (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d)
  set f : chartSpace (CR.realSubspace d) p →ₗ[ℝ] C → Fin d → ℝ :=
    LinearMap.pi fun c => LinearMap.pi fun k => reCLM.toLinearMap ∘ₗ
      (LinearMap.proj k ∘ₗ (LinearMap.proj ((0 : ℝ), (c : ℝ)) ∘ₗ
        CR.rep (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)))
  refine ⟨f.mkContinuous |K| fun ξ => ?_, fun v => ?_, fun ξ hξ => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    exact (abs_re_le_norm _).trans ((norm_le_pi_norm (CR.rep ξ (0, (c : ℝ))) k).trans
      ((hK ξ _ ⟨left_mem_Icc.2 zero_le_one, trivial⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))))
  · obtain ⟨ξ, hξ⟩ := exists_rep_eq_at (p := p) hC v
    exact ⟨ξ, funext fun c => funext fun k => hξ c k⟩
  · funext c k
    show (CR.rep ξ (0, (c : ℝ)) k).re = 0
    rw [hξ c c.2]
    rfl

/-- A range killed by a map with dense range onto a finite-dimensional space has at least that
codimension. -/
theorem finrank_le_finrank_quotient_of_denseRange {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E →L[ℝ] F} (hΦ : DenseRange Φ) {W : Submodule ℝ E} (hW : W ≤ Φ.ker)
    [FiniteDimensional ℝ (E ⧸ W)] : Module.finrank ℝ F ≤ Module.finrank ℝ (E ⧸ W) := by
  have htop : Φ.range = ⊤ := SetLike.coe_injective <| by
    rw [Submodule.top_coe, ← (Submodule.closed_of_finiteDimensional Φ.range).closure_eq]
    exact hΦ.closure_eq
  have h := LinearMap.finrank_range_le (W.liftQ Φ.toLinearMap hW)
  rwa [Submodule.range_liftQ, htop, finrank_top] at h

/-- The model with value `-a` at the punctures has dense range. -/
theorem denseRange_puncturedOperator_model (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (hκ : ∀ n : ℤ, κ ≠ n * π) (ha : 0 < a) :
    DenseRange (puncturedOperator (p := p)
      (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ) (a := a) hC) hC) := by
  obtain ⟨M, M', hM, hM', hd⟩ :=
    exists_weight_push (R := CR.realSubspace d) hp hp' hC (a := a) ha
  set P := puncturedOperator (p := p)
    (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ) (a := a) hC) hC
  have hcomm : ∀ ξ, P (M ξ) = M' (stripModel d κ p ξ) := fun ξ => by
    refine Lp.ext ?_
    filter_upwards [coeFn_puncturedOperator (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ)
      (a := a) hC) hC (M ξ), hM ξ, hM' (stripModel d κ p ξ),
      (withDensity_absolutelyContinuous _ _).ae_le (coeFn_stripModel (κ := κ) ξ),
      ae_mem_interior C] with x e₁ e₂ e₃ e₄ hs
    rw [e₁, e₂, e₃, e₄]
    have hρ : (puncturePower a C x : ℂ) ≠ 0 := ofReal_ne_zero.2 (puncturePower_pos hs).ne'
    funext k
    simp only [modelTerm, weightRate, jetPull_apply, Pi.add_apply, Pi.smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im, smul_add]
    push_cast
    field_simp
    simp
    ring
  refine Dense.mono (range_subset_iff.2 fun f => ?_) hd
  obtain ⟨ξ, rfl⟩ := (bijective_stripModel hp hp' hκ).2 f
  exact ⟨M ξ, hcomm ξ⟩

/-- The model with value `a` at the punctures is injective and its range misses at least `d`
directions for each puncture. -/
theorem injective_puncturedOperator_model (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (hκ : ∀ n : ℤ, κ ≠ n * π) (ha : π * (1 - 2 / p.toReal) ≤ a) :
    Function.Injective (puncturedOperator (p := p)
        (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC) ∧
      (FiniteDimensional ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C) ⧸
          (puncturedOperator (p := p)
            (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC).range) →
        C.card * d ≤ Module.finrank ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C) ⧸
          (puncturedOperator (p := p)
            (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC).range)) := by
  obtain ⟨M, M', hM, hM', hd, hzero, hinj⟩ :=
    exists_weight_pull (R := CR.realSubspace d) hp hp' hC ha
  set P := puncturedOperator (p := p)
    (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC
  have hcomm : ∀ ξ, stripModel d κ p (M ξ) = M' (P ξ) := fun ξ => by
    refine Lp.ext ?_
    filter_upwards [coeFn_stripModel (κ := κ) (M ξ), hM ξ, hM' (P ξ),
      (restrict_strip_absolutelyContinuous C).ae_le (coeFn_puncturedOperator
        (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC ξ),
      ae_restrict_mem_interior] with x e₁ e₂ e₃ e₄ hs
    rw [e₁, e₂, e₃, e₄]
    have hρ : (puncturePower a C x : ℂ) ≠ 0 := ofReal_ne_zero.2 (puncturePower_pos hs).ne'
    have hs' : (scale C x : ℂ) * unscale C x = 1 := by exact_mod_cast (scale_spec C x).2.2
    funext k
    simp only [modelTerm, weightRate, jetPull_apply, Pi.add_apply, Pi.smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im, smul_add]
    push_cast
    field_simp
    simp
    set v := ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1 k
    linear_combination (-((puncturePower a C x : ℂ) * v * I * κ +
      (fderiv ℝ (puncturePower a C) x (1, 0) : ℂ) * v +
      v * I * (fderiv ℝ (puncturePower a C) x (0, 1) : ℂ))) * hs'
  have hD := bijective_stripModel (d := d) hp hp' hκ
  refine ⟨(injective_iff_map_eq_zero P).2 fun ξ hξ => hinj ?_, fun hfin => ?_⟩
  · rw [map_zero]
    apply hD.1
    rw [hcomm, hξ, map_zero, map_zero]
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp' (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d)
  have : CompleteSpace (chartSpace (CR.realSubspace d) p) := this
  set e := ContinuousLinearEquiv.ofBijective (stripModel d κ p)
    (LinearMap.ker_eq_bot.2 hD.1) (LinearMap.range_eq_top.2 hD.2)
  obtain ⟨ev, hev, hev0⟩ := exists_surjective_evaluation (d := d) hp hp' hC
  have hd' : DenseRange ((ev.comp (e.symm : _ →L[ℝ] _)).comp M') :=
    ((hev.comp e.symm.surjective).denseRange).comp hd (ev.continuous.comp e.symm.continuous)
  have hle : P.range ≤ ((ev.comp (e.symm : _ →L[ℝ] _)).comp M').ker := by
    rintro _ ⟨ξ, rfl⟩
    show ev (e.symm (M' (P ξ))) = 0
    rw [← hcomm, show stripModel d κ p (M ξ) = e (M ξ) from rfl, e.symm_apply_apply]
    exact hev0 _ (hzero ξ)
  have := finrank_le_finrank_quotient_of_denseRange hd' hle
  simpa [Module.finrank_pi_fintype] using this

/-- If the model with value `-a` at the punctures is Fredholm, its index is nonnegative. -/
theorem index_model_nonneg (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (hκ : ∀ n : ℤ, κ ≠ n * π) (ha : 0 < a)
    (hF : (puncturedOperator (p := p)
      (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ) (a := a) hC) hC).IsFredholm) :
    0 ≤ (puncturedOperator (p := p)
      (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ) (a := a) hC) hC).toLinearMap.index := by
  set P := puncturedOperator (p := p)
    (isPuncturedTerm_model (d := d) (σ := -1) (κ := κ) (a := a) hC) hC
  have htop : P.range = ⊤ := SetLike.coe_injective <| by
    rw [Submodule.top_coe, ← hF.isClosed_range.closure_eq]
    exact (denseRange_puncturedOperator_model hp hp' hC hκ ha).closure_eq
  have := Submodule.Quotient.subsingleton_iff.2 htop
  rw [LinearMap.index_eq_finrank_sub,
    show Module.finrank ℝ (_ ⧸ P.toLinearMap.range) = 0 from Module.finrank_zero_of_subsingleton]
  simp

/-- If the model with value `a` at the punctures is Fredholm, its index is at most minus `d` for
each puncture. -/
theorem index_model_le (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (hκ : ∀ n : ℤ, κ ≠ n * π) (ha : π * (1 - 2 / p.toReal) ≤ a)
    (hF : (puncturedOperator (p := p)
      (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC).IsFredholm) :
    (puncturedOperator (p := p)
      (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC).toLinearMap.index ≤
      -((C.card * d : ℕ) : ℤ) := by
  obtain ⟨hinj, hq⟩ := injective_puncturedOperator_model (d := d) hp hp' hC hκ ha
  set P := puncturedOperator (p := p)
    (isPuncturedTerm_model (d := d) (σ := 1) (κ := κ) (a := a) hC) hC
  have := hF.finite_coker
  rw [LinearMap.index_eq_finrank_sub,
    show P.toLinearMap.ker = ⊥ from LinearMap.ker_eq_bot.2 hinj, finrank_bot]
  have := hq inferInstance
  omega

end FloerAnalysis.Punctured
