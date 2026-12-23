/-
Tests for the Cauchy-Riemann operators on the strip.
-/
import Canon.FloerAnalysis.CauchyRiemann
import Canon.Lemmas.FloerAnalysis.StripModel.StripJets
import Canon.FloerAnalysis.SobolevStrip.Sanity
import Canon.FloerAnalysis.TotallyReal.Sanity

/-!
# Tests for the Cauchy-Riemann operators on the strip

The operator is determined by its formula and exists for every constant term of order zero; on
differentiable maps with compact support it is the classical one.  It kills the holomorphic
coordinate `s + i t` where it is not cut off, and adds the term of order zero with a plus sign.  It
exists for every bounded continuous term of order zero, takes the value of that term at the
point, and the zero map is not such an operator, and there are boundary paths with the
hypotheses of the index theorem for which the predicted index is any given integer.
-/

noncomputable section

namespace FloerAnalysis.CauchyRiemannSanity

open scoped ContDiff ENNReal
open MeasureTheory Set StripModel SobolevStripSanity

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- There is at most one operator with a given term of order zero. -/
theorem isCauchyRiemannOperator_unique
    {D D' : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)}
    (h : IsCauchyRiemannOperator A D) (h' : IsCauchyRiemannOperator A D') : D = D' :=
  ContinuousLinearMap.ext fun ξ => Lp.ext ((h ξ).trans (h' ξ).symm)

variable (F₀ F₁) in
/-- For every constant term of order zero the operator exists. -/
theorem exists_isCauchyRiemannOperator (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ∃ D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip),
      IsCauchyRiemannOperator (fun _ => L) D := by
  let T : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
      Complex.I • (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
      L.comp (ContinuousLinearMap.fst ℝ _ _)
  refine ⟨(T.compLpL p (volume.restrict strip)).comp (Submodule.subtypeL _), fun ξ => ?_⟩
  filter_upwards [T.coeFn_compLp ξ.1] with x hx
  refine hx.trans ?_
  simp [T]

/-- On a differentiable map with compact support the operator is the classical one. -/
theorem apply_jet
    {D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)}
    (h : IsCauchyRiemannOperator A D) (ξ : stripBoundarySpace F₀ F₁ p) {f : ℝ × ℝ → Fin d → ℂ}
    (hξ : ⇑(ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
      =ᵐ[volume.restrict strip] jet f) :
    ⇑(D ξ) =ᵐ[volume.restrict strip] fun x =>
      fderiv ℝ f x (1, 0) + Complex.I • fderiv ℝ f x (0, 1) + A x (f x) := by
  filter_upwards [h ξ, hξ] with x hx hx'
  rw [hx, hx', jet]

/-- For full boundary values every differentiable map with compact support, with every constant
term of order zero, gives a value of the operator on it. -/
theorem exists_value (f : ℝ × ℝ → Fin 1 → ℂ) (hf : ContDiff ℝ ∞ f)
    (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) [Fact ((1 : ℝ≥0∞) ≤ 3)] :
    ∃ (ξ : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3)
      (D : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3 →L[ℝ]
        Lp (Fin 1 → ℂ) 3 (volume.restrict strip)),
      ⇑(ξ : Lp ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) 3 (volume.restrict strip))
          =ᵐ[volume.restrict strip] jet (fun x => bump 0 x • f x) ∧
        IsCauchyRiemannOperator (fun _ => L) D ∧
        ⇑(D ξ) =ᵐ[volume.restrict box]
          fun x => fderiv ℝ f x (1, 0) + Complex.I • fderiv ℝ f x (0, 1) + L (f x) := by
  obtain ⟨hg, hc⟩ := contDiff_bump_smul 0 hf
  obtain ⟨ξ, hξ, he⟩ := exists_mem_stripBoundarySpace_of_contDiff
    (F₀ := fun _ => ⊤) (F₁ := fun _ => ⊤) hg hc (fun _ => ⟨trivial, trivial⟩) 3
  obtain ⟨D, hD⟩ := exists_isCauchyRiemannOperator (p := 3) (fun _ => ⊤) (fun _ => ⊤) L
  refine ⟨⟨ξ, hξ⟩, D, he, hD, ?_⟩
  have h := ae_restrict_of_ae_restrict_of_subset
    (box_subset_interior_strip.trans interior_subset) (apply_jet hD ⟨ξ, hξ⟩ he)
  filter_upwards [h, ae_restrict_mem isOpen_box.measurableSet] with x hx hm
  rw [hx, fderiv_bump_smul f hm, bump_eq_one hm, one_smul]

/-- The coordinate `s + i t` is killed. -/
theorem exists_coordinate :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ (ξ : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3)
      (D : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3 →L[ℝ]
        Lp (Fin 1 → ℂ) 3 (volume.restrict strip)),
      ⇑(ξ : Lp ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) 3 (volume.restrict strip))
          =ᵐ[volume.restrict strip] jet (fun x => bump 0 x • fun _ => Complex.equivRealProdCLM.symm x) ∧
        IsCauchyRiemannOperator 0 D ∧ ⇑(D ξ) =ᵐ[volume.restrict box] 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let T : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  obtain ⟨ξ, D, hξ, hD, h⟩ := exists_value T T.contDiff 0
  refine ⟨ξ, D, hξ, hD, h.trans (Filter.Eventually.of_forall fun x => ?_)⟩
  funext i
  have hT : fderiv ℝ (⇑T) x = T := T.fderiv
  simp only [hT]
  simp [T, Complex.equivRealProdCLM_symm_apply]

/-- The term of order zero is added to the derivatives. -/
theorem exists_potential :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ (ξ : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3)
      (D : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3 →L[ℝ]
        Lp (Fin 1 → ℂ) 3 (volume.restrict strip)),
      ⇑(ξ : Lp ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) 3 (volume.restrict strip))
          =ᵐ[volume.restrict strip] jet (fun x => bump 0 x • fun _ => (1 : ℂ)) ∧
        IsCauchyRiemannOperator (fun _ => ContinuousLinearMap.id ℝ _) D ∧
        ⇑(D ξ) =ᵐ[volume.restrict box] fun _ _ => (1 : ℂ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨ξ, D, hξ, hD, h⟩ := exists_value (fun _ _ => (1 : ℂ)) contDiff_const
    (ContinuousLinearMap.id ℝ _)
  exact ⟨ξ, D, hξ, hD, h.trans (Filter.Eventually.of_forall fun x => by simp)⟩

/-- With real values on both edges the cut off coordinate `t` is a member, and the operator takes
the value `i` on it where it is not cut off. -/
theorem exists_value_real_edges :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ (ξ : stripBoundarySpace (fun _ => TotallyRealSanity.line 0)
        (fun _ => TotallyRealSanity.line 0) 3)
      (D : stripBoundarySpace (fun _ => TotallyRealSanity.line 0)
        (fun _ => TotallyRealSanity.line 0) 3 →L[ℝ] Lp (Fin 1 → ℂ) 3 (volume.restrict strip)),
      IsCauchyRiemannOperator 0 D ∧
        ⇑(D ξ) =ᵐ[volume.restrict box] fun _ _ => Complex.I := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let f : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hg, hc⟩ := contDiff_bump_smul 0 (f.contDiff (n := ∞))
  have hmem : ∀ x, bump 0 x • f x ∈ TotallyRealSanity.line 0 := fun x =>
    Submodule.smul_mem _ _ (TotallyRealSanity.mem_line.2 ⟨x.2, by simp [f]⟩)
  obtain ⟨ξ, hξ, he⟩ := exists_mem_stripBoundarySpace_of_contDiff hg hc
    (F₀ := fun _ => TotallyRealSanity.line 0) (F₁ := fun _ => TotallyRealSanity.line 0)
    (fun t => ⟨hmem _, hmem _⟩) 3
  obtain ⟨D, hD⟩ := exists_isCauchyRiemannOperator (p := 3)
    (fun _ => TotallyRealSanity.line 0) (fun _ => TotallyRealSanity.line 0)
    (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
  refine ⟨⟨ξ, hξ⟩, D, hD, ?_⟩
  have h := ae_restrict_of_ae_restrict_of_subset
    (box_subset_interior_strip.trans interior_subset) (apply_jet hD ⟨ξ, hξ⟩ he)
  filter_upwards [h, ae_restrict_mem isOpen_box.measurableSet] with x hx hm
  have hf : fderiv ℝ (⇑f) x = f := f.fderiv
  rw [hx, fderiv_bump_smul _ hm, hf]
  funext i
  simp [f]

/-- The operator exists for every term of order zero which is continuous and bounded on the
strip. -/
theorem exists_isCauchyRiemannOperator_of_bounded (hA : ContinuousOn A strip) {C : ℝ}
    (hC : ∀ x ∈ strip, ‖A x‖ ≤ C) (F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip),
      IsCauchyRiemannOperator A D := by
  obtain ⟨D₀, hD₀⟩ := exists_isCauchyRiemannOperator (p := p) F₀ F₁ 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩)
  have hmeas : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  have key : ∀ f : Lp (Fin d → ℂ) p (volume.restrict strip),
      MemLp (fun x => A x (f x)) p (volume.restrict strip) := fun f =>
    (Lp.memLp f).of_le_mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hA.aestronglyMeasurable hmeas).prodMk (Lp.memLp f).aestronglyMeasurable))
      (c := C) (by
        filter_upwards [ae_restrict_mem hmeas] with x hx
        exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)))
  let M : Lp (Fin d → ℂ) p (volume.restrict strip) →ₗ[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
    { toFun := fun f => (key f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]
        exact map_add (A x) _ _
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx]
        exact map_smul (A x) c _ }
  have hM : ∀ f, ‖M f‖ ≤ C * ‖f‖ := fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [(key f).coeFn_toLp, ae_restrict_mem hmeas] with x hx hm
    change ‖((key f).toLp _ : ℝ × ℝ → Fin d → ℂ) x‖ ≤ _
    rw [hx]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hm) (norm_nonneg _)))
  let P := ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLpL p
    (volume.restrict strip)).comp (Submodule.subtypeL (stripBoundarySpace F₀ F₁ p))
  refine ⟨D₀ + (M.mkContinuous C hM).comp P, fun ξ => ?_⟩
  filter_upwards [Lp.coeFn_add (D₀ ξ) (M (P ξ)), hD₀ ξ, (key (P ξ)).coeFn_toLp,
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).coeFn_compLp ξ.1]
    with x h₁ h₂ h₃ h₄
  rw [_root_.add_apply]
  refine h₁.trans ?_
  simp only [Pi.add_apply, h₂, show ((M (P ξ)) : ℝ × ℝ → Fin d → ℂ) x = _ from h₃,
    _root_.zero_apply, add_zero]
  congr 2

/-- A term of order zero that varies with the point is evaluated at that point, `(s, t)` in this
order: with the factor `sin s` a cut off constant is sent to `sin s` where it is not cut off. -/
theorem exists_variable_potential :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ (ξ : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3)
      (D : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3 →L[ℝ]
        Lp (Fin 1 → ℂ) 3 (volume.restrict strip)),
      ⇑(ξ : Lp ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) 3 (volume.restrict strip))
          =ᵐ[volume.restrict strip] jet (fun x => bump 0 x • fun _ => (1 : ℂ)) ∧
        IsCauchyRiemannOperator (fun x => Real.sin x.1 • ContinuousLinearMap.id ℝ _) D ∧
        ⇑(D ξ) =ᵐ[volume.restrict box] fun x _ => (Real.sin x.1 : ℂ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨hg, hc⟩ := contDiff_bump_smul 0 (contDiff_const (c := fun _ : Fin 1 => (1 : ℂ)))
  obtain ⟨ξ, hξ, he⟩ := exists_mem_stripBoundarySpace_of_contDiff
    (F₀ := fun _ => ⊤) (F₁ := fun _ => ⊤) hg hc (fun _ => ⟨trivial, trivial⟩) 3
  obtain ⟨D, hD⟩ := exists_isCauchyRiemannOperator_of_bounded (p := 3) (C := 1)
    (A := fun x : ℝ × ℝ => Real.sin x.1 • ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
    (Continuous.continuousOn ((Real.continuous_sin.comp continuous_fst).smul continuous_const))
    (fun x _ => by
      rw [norm_smul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    (fun _ => ⊤) (fun _ => ⊤)
  refine ⟨⟨ξ, hξ⟩, D, he, hD, ?_⟩
  have h := ae_restrict_of_ae_restrict_of_subset
    (box_subset_interior_strip.trans interior_subset) (apply_jet hD ⟨ξ, hξ⟩ he)
  filter_upwards [h, ae_restrict_mem isOpen_box.measurableSet] with x hx hm
  rw [hx, fderiv_bump_smul _ hm, bump_eq_one hm, one_smul]
  funext i
  simp

/-- The zero map is not the operator with the term `id`. -/
theorem not_isCauchyRiemannOperator_zero :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ IsCauchyRiemannOperator (fun _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
      (0 : stripBoundarySpace (fun _ => (⊤ : Submodule ℝ (Fin 1 → ℂ))) (fun _ => ⊤) 3 →L[ℝ]
        Lp (Fin 1 → ℂ) 3 (volume.restrict strip)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  intro h₀
  obtain ⟨ξ, D, -, hD, h⟩ := exists_potential
  rw [isCauchyRiemannOperator_unique hD h₀, _root_.zero_apply] at h
  have hpos : (volume : Measure (ℝ × ℝ)) box ≠ 0 :=
    (isOpen_box.measure_pos volume ⟨(1 / 8, 0), by norm_num [box]⟩).ne'
  refine hpos (Measure.restrict_eq_zero.1 (ae_eq_bot.1 (Filter.empty_mem_iff_bot.1 ?_)))
  filter_upwards [h, ae_restrict_of_ae_restrict_of_subset
    (box_subset_interior_strip.trans interior_subset)
    (Lp.coeFn_zero (Fin 1 → ℂ) 3 (volume.restrict strip))] with x hx hx'
  rw [hx', Pi.zero_apply] at hx
  exact zero_ne_one (congrFun hx 0)

open TotallyRealSanity Filter in
/-- For every integer `k` the real line and a line that makes `k` half turns on its way from
`iℝ` to `iℝ` satisfy the hypotheses on the boundary paths, and the predicted index is `k`. -/
theorem exists_boundary_data (k : ℤ) :
    ∃ (F₀ F₁ : ℝ → Submodule ℝ (Fin 1 → ℂ)) (θp θm : Fin 1 → ℝ) (a₀ a₁ : ℝ),
      IsTotallyRealPath F₀ ∧ IsTotallyRealPath F₁ ∧ HasEndAngles F₀ F₁ atTop θp ∧
        HasEndAngles F₀ F₁ atBot θm ∧ IsArgumentChange F₀ a₀ ∧ IsArgumentChange F₁ a₁ ∧
        (a₁ - a₀ - ∑ i, θp i + ∑ i, θm i) / Real.pi = k := by
  have hπ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
  have hend : ∀ t, 1 ≤ t → line (Real.pi / 2 + turn k t) = line (Real.pi / 2) := fun t ht => by
    simp only [line, turn, Real.smoothTransition.one_of_one_le ht, mul_one]
    have hu : Complex.exp (((Real.pi / 2 + k * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((-1 : ℝ) ^ k : ℝ) • Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I,
        Complex.real_smul]
      push_cast
      ring
    rw [hu, range_const, range_const]
    exact Submodule.span_singleton_smul_eq (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
      (fun _ : Fin 1 => Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I))
  have hsm : ContDiff ℝ ∞ (turn k) := contDiff_const.mul Real.smoothTransition.contDiff
  obtain ⟨-, e, he⟩ := hasEndAngles_iff.1 (hasEndAngles_line hπ)
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  have hb := hR R le_rfl
  refine ⟨fun _ => line 0, fun t => line (Real.pi / 2 + turn k t), fun _ => Real.pi / 2,
    fun _ => Real.pi / 2, 0, k * Real.pi, isTotallyRealPath_line contDiff_const,
    isTotallyRealPath_line (contDiff_const.add hsm), hasEndAngles_iff.2 ⟨fun _ => hπ, e, ?_⟩,
    hasEndAngles_iff.2 ⟨fun _ => hπ, e, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact ⟨hb.1, (hend t ht).trans hb.2⟩
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    refine ⟨hb.1, ?_⟩
    simp only [turn, Real.smoothTransition.zero_of_nonpos ht, mul_zero, add_zero]
    exact hb.2
  · simpa [turn] using (isArgumentChange_turn 0 0).2 (by simp)
  · refine ⟨fun t _ _ => Complex.exp ((Real.pi / 2 + turn k t : ℝ) * Complex.I),
      fun t => Real.pi / 2 + turn k t, ?_, continuous_const.add hsm.continuous,
      fun t => ⟨rfl, 1, one_pos, by simp⟩, Real.pi / 2 + k * Real.pi, Real.pi / 2 + 0,
      tendsto_const_nhds.add (tendsto_turn_atTop k), tendsto_const_nhds.add (tendsto_turn_atBot k),
      by ring⟩
    exact continuous_pi fun _ => continuous_pi fun _ => Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.add hsm.continuous)).mul continuous_const)
  · field_simp [Real.pi_ne_zero]
    ring

end FloerAnalysis.CauchyRiemannSanity

end
