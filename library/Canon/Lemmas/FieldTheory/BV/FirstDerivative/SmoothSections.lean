/-
Functionals whose derivative takes values in the smooth sections.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Limit
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Differential
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.InteractionDerivative
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional

/-!
# Smooth first derivatives and smooth sections

With arguments fixed in its other places a functional is linear in the field in the first place:
its derivative is a distribution. The functional has a smooth first derivative exactly when these
distributions are smooth sections. They then depend continuously on the fixed arguments.

## Main results

* `BVTheory.exists_isFirstDerivative_iff`: the derivatives are smooth sections.
* `BVTheory.exists_isFirstDerivative_of_forall_firstTensor`: one index at a time.
* `BVTheory.IsFirstDerivative.contMDiff_family`: continuity in the other arguments.
* `BVTheory.isFirstDerivative_of_forall_firstTensor`: products suffice, for any supports.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k : ℕ}

/-- Some test functions concentrate at a given point. -/
theorem exists_tendsto_integral_mul (hμ : IsSmoothPositiveDensity n μ) (x : M) :
    ∃ ρ : ℕ → M → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ρ j) ∧ HasCompactSupport (ρ j)) ∧
      ∀ g : M → ℝ, Continuous g → Tendsto (fun j => ∫ y, ρ j y * g y ∂μ) atTop (𝓝 (g x)) := by
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  have hx : (𝓝 x).IsCountablyGenerated := by
    rw [← (chartAt (EuclideanSpace ℝ (Fin n)) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  choose χ hχ hχc hχV hχ1 using fun j => exists_bump_eq_one (n := n) (isOpen_interior (s := V j))
    (finite_singleton x) (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hV.mem j)))
  have hsq : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => χ j y * χ j y := fun j => (hχ j).mul (hχ j)
  have hsqc : ∀ j, HasCompactSupport fun y => χ j y * χ j y := fun j =>
    HasCompactSupport.mul_right (hχc j)
  have hpos : ∀ j, 0 < ∫ y, χ j y * χ j y ∂μ := fun j =>
    (hsq j).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hsqc j)
      (fun y => mul_self_nonneg _) (x := x) (by simp [(hχ1 j x rfl).self_of_nhds])
  refine ⟨fun j y => (∫ z, χ j z * χ j z ∂μ)⁻¹ * (χ j y * χ j y), fun j =>
    ⟨contMDiff_const.mul (hsq j), (hsqc j).mul_left⟩, fun g hg => ?_⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, -, hN⟩ := hV.1.mem_iff.1
    (hg.continuousAt (Metric.ball_mem_nhds (g x) (half_pos hε)))
  refine ⟨N, fun j hj => ?_⟩
  have hi : ∀ h : M → ℝ, Continuous h → Integrable (fun y => χ j y * χ j y * h y) μ := fun h hh =>
    ((hsq j).continuous.mul hh).integrable_of_hasCompactSupport (hsqc j).mul_right
  have hle : |∫ y, χ j y * χ j y * (g y - g x) ∂μ| ≤ ε / 2 * ∫ y, χ j y * χ j y ∂μ := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi _ (hg.sub continuous_const)).abs
      (((hsq j).continuous.integrable_of_hasCompactSupport (hsqc j)).const_mul _) fun y => ?_)
    show |χ j y * χ j y * (g y - g x)| ≤ ε / 2 * (χ j y * χ j y)
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg _), mul_comm]
    by_cases hy : χ j y = 0
    · simp [hy]
    · refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (mul_self_nonneg _)
      have := hN (hV.2 hj (interior_subset (hχV j (subset_tsupport _ hy))))
      rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  have e : ∫ y, (∫ z, χ j z * χ j z ∂μ)⁻¹ * (χ j y * χ j y) * g y ∂μ - g x =
      (∫ z, χ j z * χ j z ∂μ)⁻¹ * ∫ y, χ j y * χ j y * (g y - g x) ∂μ := by
    simp only [mul_sub, mul_assoc, integral_const_mul]
    rw [integral_sub (by simpa only [mul_assoc] using hi g hg)
      (by simpa only [mul_assoc] using hi _ (continuous_const (y := g x)))]
    simp only [← mul_assoc, integral_mul_const]
    rw [mul_sub, inv_mul_cancel_left₀ (hpos j).ne']
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (inv_pos.2 (hpos j)), inv_mul_lt_iff₀ (hpos j)]
  exact hle.trans_lt (by nlinarith [hpos j])

/-! ### Families with any supports -/

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The value of a functional that is cut off in every place and multiplied by a constant. -/
theorem mulFunctional_smul_powerCutoff {G : Functional E k} (hG : IsDistribution G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (a : ℝ) {w : Kernel E k} (hw : IsTestKernel w) :
    mulFunctional (a • powerCutoff χ k) G w = a * G (powerCutoff χ k • w) := by
  rw [mulFunctional_apply hw.1, smul_assoc,
    hG.map_smul _ _ ((hw.mul_fun (contMDiff_powerCutoff hχ k)).isAdmissible _)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth family of functionals, cut off in every place, has compact supports. -/
theorem isSmoothFamily_cutoff {δ : M → Fin E.size → Functional E k}
    (hδ : ∀ x c, IsDistribution (δ x c))
    (hs : ∀ c w, IsTestKernel w → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c w)
    {χ : M → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
    IsSmoothFamily (tsupport χ) fun x c => mulFunctional (χ x • powerCutoff χ k) (δ x c) := by
  have hp := contMDiff_powerCutoff (n := n) hχ k
  have hpc := isCompact_tsupport_powerCutoff hχc k
  have hsub : ∀ x, tsupport (χ x • powerCutoff χ k) ⊆ tsupport (powerCutoff χ k) := fun x =>
    tsupport_smul_subset_right (fun _ => χ x) _
  have hspec := fun x c => (hδ x c).cutoff_spec (φ := χ x • powerCutoff χ k)
    (contMDiff_const.mul hp) (hpc.of_isClosed_subset (isClosed_tsupport _) (hsub x))
  refine ⟨fun x c => (hspec x c).1, fun c w hw => ?_, fun x c => (hspec x c).2.trans
    (inter_subset_right.trans ((hsub x).trans (tsupport_powerCutoff_subset χ k))),
    fun x hx c => funext fun s => ?_⟩
  · exact (hχ.mul (hs c _ (hw.mul_fun hp))).congr fun x =>
      mulFunctional_smul_powerCutoff (hδ x c) hχ _ hw
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    by_cases h : IsSmoothKernel s
    · rw [mulFunctional_apply h, zero_smul]
      exact (hδ x c).map_zero
    · exact if_neg h

/-- **A smooth family of functionals that represents a functional on products is its first
derivative.** -/
theorem isFirstDerivative_of_forall_firstTensor (hμ : IsSmoothPositiveDensity n μ)
    {F : Functional E (1 + k)} (hF : IsDistribution F) {δ : M → Fin E.size → Functional E k}
    (hδ : ∀ x c, IsDistribution (δ x c))
    (hs : ∀ c w, IsTestKernel w → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c w)
    (h : ∀ (f : M → ℝ) (c : Fin E.size) (w : Kernel E k), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → IsTestKernel w → F (firstTensor f c w) = ∫ x, f x * δ x c w ∂μ) :
    IsFirstDerivative μ F δ := by
  refine ⟨hδ, hs, fun s hst => ?_⟩
  let C : Set M := ⋃ i, (fun y : Fin (1 + k) → M => y i) '' tsupport s
  have hC : IsCompact C := isCompact_iUnion fun i => hst.2.image (continuous_apply i)
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff (n := n) hC
  have hp := contMDiff_powerCutoff (n := n) hχ
  have hFd := hF.cutoff_spec (hp (1 + k)) (isCompact_tsupport_powerCutoff hχc _)
  have h1 : ∀ y ∈ tsupport s, ∀ i, χ (y i) = 1 := fun y hy i =>
    (hχ1 _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)).self_of_nhds
  have hd := (isSmoothFamily_cutoff hδ hs hχ hχc).isFirstDerivative hχc hμ hFd.1
    (hFd.2.trans (inter_subset_right.trans (tsupport_powerCutoff_subset χ _)))
    fun f c w hf hfc hw => by
      have hw' := hw.mul_fun (hp k)
      have e : powerCutoff χ (1 + k) • firstTensor f c w =
          firstTensor (fun x => χ x * f x) c (powerCutoff χ k • w) := by
        funext y α
        by_cases hα : α (Fin.castAdd k 0) = c
        · simp [firstTensor, hα, powerCutoff_one_add]
          ring
        · simp [firstTensor, hα]
      rw [mulFunctional_apply (isSmoothKernel_firstTensor hf c hw.1), e,
        h (fun x => χ x * f x) c _ (hχ.mul hf) hfc.mul_left hw']
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [mulFunctional_smul_powerCutoff (hδ x c) hχ _ hw]
      ring
  have e : powerCutoff χ (1 + k) • s = s := by
    funext y
    by_cases hy : y ∈ tsupport s
    · simp [powerCutoff, h1 y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [show F s = mulFunctional (powerCutoff χ (1 + k)) F s by rw [mulFunctional_apply hst.1, e],
    hd.apply_eq s hst]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
  rw [mulFunctional_apply (hst.1.sliceFirst x c)]
  congr 1
  funext z β
  by_cases hz : Fin.append ![x] z ∈ tsupport s
  · have hx : χ x = 1 := by simpa using h1 _ hz (Fin.castAdd k 0)
    have hz' : ∀ i, χ (z i) = 1 := fun i => by simpa using h1 _ hz (Fin.natAdd 1 i)
    simp [powerCutoff, hx, hz']
  · simp [sliceFirst, image_eq_zero_of_notMem_tsupport hz]

/-! ### Sections -/

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The field that is a function in one index. -/
theorem insertField_ite [DecidableEq (Fin E.size)] (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) :
    insertField (fun x a => if a = c then f x else 0) w = firstTensor f c w := by
  funext y α
  by_cases h : α (Fin.castAdd k 0) = c <;> simp [insertField, firstTensor, h]

variable {F : Functional E (1 + k)} {g : Kernel E k → M → Fin E.size → ℝ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- With a test function in the first place a functional is a linear form in the others. -/
theorem isTestFunctional_firstTensor [T2Space M] (hF : IsDistribution F) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (c : Fin E.size) :
    IsTestFunctional fun w => F (firstTensor f c w) := by
  classical
  have hadm : ∀ {w : Kernel E k}, IsTestKernel w → IsAdmissible F (firstTensor f c w) :=
    fun hw => (isTestKernel_firstTensor hf hfc c hw).isAdmissible F
  refine ⟨fun s t hs ht => ?_, fun a s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · rw [← hF.map_add _ _ (hadm hs) (hadm ht)]
    congr 1
    funext y α
    by_cases hα : α (Fin.castAdd k 0) = c <;> simp [firstTensor, hα, mul_add]
  · rw [← hF.map_smul a _ (hadm hs)]
    congr 1
    funext y α
    by_cases hα : α (Fin.castAdd k 0) = c <;> simp [firstTensor, hα, mul_left_comm]
  · rw [← hF.apply_projectKernel _ (hadm hs.projectKernel), ← hF.apply_projectKernel _ (hadm hs),
      ← insertField_ite, ← insertField_ite, projectKernel_insertField, projectKernel_insertField,
      projectKernel_projectKernel]
  · refine hF.contDiff_family m (fun t => firstTensor f c (σ t)) (contMDiff_pi_space.2 fun α => ?_)
      fun t₀ => ?_
    · by_cases hα : α (Fin.castAdd k 0) = c
      · simp only [firstTensor, if_pos hα]
        exact (hf.comp ((contMDiff_pow_apply _).comp contMDiff_snd)).mul
          ((contMDiff_pi_space.1 hσ _).comp
            (contMDiff_fst.prodMk ((contMDiff_pow_comp _).comp contMDiff_snd)))
      · simp only [firstTensor, if_neg hα]
        exact contMDiff_const
    · obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
      refine ⟨V, hV, _, ((isCompact_univ_pi fun _ : Fin 1 => hfc).prod hC).image
        (contMDiff_append (n := n)).continuous, fun t ht y hy => ?_⟩
      obtain ⟨h0, h1⟩ := tsupport_firstTensor_subset f c (σ t) hy.1
      exact ⟨(y ∘ Fin.castAdd k, y ∘ Fin.natAdd 1), ⟨fun i _ => by
        rw [Subsingleton.elim i 0]; exact h0, hVC t ht h1⟩, Fin.append_castAdd_natAdd⟩

/-- If the derivatives of a functional are smooth sections, the values of these sections at a point
are a linear form in the other arguments, continuous as a limit of such forms. -/
theorem isTestFunctional_section (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (hg : ∀ w, IsTestKernel w → ∀ c, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => g w x c)
    (h : ∀ w, IsTestKernel w → ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ c, F (firstTensor f c w) = ∫ x, f x * g w x c ∂μ) (x : M) (c : Fin E.size) :
    IsTestFunctional fun w => g w x c := by
  obtain ⟨ρ, hρ, hlim⟩ := exists_tendsto_integral_mul hμ x
  have hH := fun j => isTestFunctional_firstTensor hF (hρ j).1 (hρ j).2 c
  have hw : ∀ w, IsTestKernel w →
      Tendsto (fun j => F (firstTensor (ρ j) c w)) atTop (𝓝 (g w x c)) := fun w hw =>
    (hlim _ (hg w hw c).continuous).congr fun j => (h w hw _ (hρ j).1 (hρ j).2 c).symm
  refine ⟨fun s t hs ht => tendsto_nhds_unique (hw _ (hs.add ht))
      (((hw s hs).add (hw t ht)).congr fun j => ((hH j).map_add s t hs ht).symm),
    fun a s hs => tendsto_nhds_unique (hw _ (hs.const_smul a))
      (((hw s hs).const_mul a).congr fun j => ((hH j).map_smul a s hs).symm),
    fun s hs => tendsto_nhds_unique (hw _ hs.projectKernel)
      ((hw s hs).congr fun j => ((hH j).apply_projectKernel s hs).symm),
    fun m σ hσ hloc => contDiff_iff_contDiffAt.2 fun t₀ => ?_⟩
  obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
  have hG := fun j => (hH j).extendTest_spec.1.cutoff_spec hχ hχc
  have hGlim : ∀ s, IsSmoothKernel s →
      Tendsto (fun j => mulFunctional χ (extendTest fun w => F (firstTensor (ρ j) c w)) s) atTop
        (𝓝 (g (χ • s) x c)) := fun s hs =>
    (hw _ (hs.isTestKernel_mul_fun hχ hχc)).congr fun j => by
      rw [mulFunctional_apply hs,
        (hH j).extendTest_apply_testKernel (hs.isTestKernel_mul_fun hχ hχc)]
  obtain ⟨G, hGd, hGs, hGt⟩ := exists_isDistribution_of_tendsto (fun j => (hG j).1) hχc
    (fun j => (hG j).2.trans inter_subset_right) fun s hs => ⟨_, hGlim s hs⟩
  refine (hGd.contDiff_family m σ hσ fun _ => ⟨univ, univ_mem, _, hχc, fun t _ =>
    inter_subset_right.trans hGs⟩).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  have hσt : IsSmoothKernel (σ t) := hσ.comp (contMDiff_const.prodMk contMDiff_id)
  rw [tendsto_nhds_unique (hGt _ hσt) (hGlim _ hσt)]
  congr 2
  funext y
  by_cases hy : y ∈ tsupport (σ t)
  · simp [(hχ1 y (hVC t ht hy)).self_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **A functional has a smooth first derivative as soon as its derivatives are smooth sections**,
one index at a time. -/
theorem exists_isFirstDerivative_of_forall_firstTensor (hμ : IsSmoothPositiveDensity n μ)
    (hF : IsDistribution F) (h : ∀ w : Kernel E k, IsTestKernel w → ∀ c, ∃ g : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
        HasCompactSupport f → F (firstTensor f c w) = ∫ x, f x * g x ∂μ) :
    ∃ δ, IsFirstDerivative μ F δ := by
  choose! g hg hf using h
  have hT := isTestFunctional_section (g := fun w x c => g w c x) hμ hF hg
    fun w hw f hfs hfc c => hf w hw c f hfs hfc
  refine ⟨fun x c => extendTest fun w => g w c x, isFirstDerivative_of_forall_firstTensor hμ hF
    (fun x c => (hT x c).extendTest_spec.1) (fun c w hw => (hg w hw c).congr fun x =>
      (hT x c).extendTest_apply_testKernel hw) fun f c w hfs hfc hw => ?_⟩
  rw [hf w hw c f hfs hfc]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [(hT x c).extendTest_apply_testKernel hw])

/-- **A functional has a smooth first derivative if and only if its derivatives are smooth
sections**: for any arguments `w` in the other places, the derivative, a distribution with the value
`F (u ⊗ w)` in the direction of a field `u`, is the pairing with a smooth section `g` of the dual
bundle and densities. -/
theorem exists_isFirstDerivative_iff (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F) :
    (∃ δ, IsFirstDerivative μ F δ) ↔ ∀ w : Kernel E k, IsTestKernel w →
      ∃ g : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g ∧
        ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
          HasCompactSupport u → F (insertField u w) = ∫ x, u x ⬝ᵥ g x ∂μ := by
  classical
  refine ⟨fun ⟨δ, hδ⟩ w hw => ⟨fun x c => δ x c w,
    contMDiff_pi_space.2 fun c => hδ.contMDiff_apply c w hw, fun u hu huc => ?_⟩, fun h =>
    exists_isFirstDerivative_of_forall_firstTensor hμ hF fun w hw c => ?_⟩
  · rw [hδ.apply_eq _ (isTestKernel_insertField hu huc hw)]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
    have e : sliceFirst x c (insertField u w) = u x c • w := by
      funext z β
      simp [sliceFirst, insertField, Function.comp_def]
    rw [e, (hδ.isDistribution x c).map_smul _ _ (hw.isAdmissible _)]
  · obtain ⟨g, hg, hu⟩ := h w hw
    refine ⟨fun x => g x c, contMDiff_pi_space.1 hg c, fun f hf hfc => ?_⟩
    rw [← insertField_ite, hu _ (contMDiff_pi_space.2 fun a => ?_)
      (hfc.mono fun x hx h0 => hx (funext fun a => by simp [h0]))]
    · simp [dotProduct]
    · by_cases ha : a = c
      · simpa only [if_pos ha] using hf
      · simpa only [if_neg ha] using contMDiff_const

omit [BorelSpace M] in
/-- **The derivative is continuous**: for arguments in a smooth family with locally uniform compact
supports the sections form a smooth family. -/
theorem IsFirstDerivative.contMDiff_family {δ : M → Fin E.size → Functional E k}
    (hδ : IsFirstDerivative μ F δ) {m : ℕ} {σ : EuclideanSpace ℝ (Fin m) → Kernel E k}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2)
    (hloc : ∀ t₀, ∃ V ∈ 𝓝 t₀, ∃ C, IsCompact C ∧ ∀ t ∈ V, tsupport (σ t) ⊆ C) (c : Fin E.size) :
    ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × M => δ p.2 c (σ p.1) := by
  rintro ⟨t₀, x₀⟩
  obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff (n := n) ((isCompact_singleton (x := x₀)).union
    (isCompact_iUnion fun i => hC.image (continuous_apply (A := fun _ : Fin k => M) i)))
  have h := ((isSmoothFamily_cutoff hδ.isDistribution hδ.contMDiff_apply hχ hχc
    ).contMDiff_apply_family hχc c (m := m) (j := 1) 0 (fun t _ => σ t) (hσ.comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))).comp
        (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))
  refine (h (t₀, x₀)).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds hV (hχ1 x₀ (.inl rfl))] with p hp
  have hw : IsTestKernel (σ p.1) := ⟨hσ.comp (contMDiff_const.prodMk contMDiff_id),
    hC.of_isClosed_subset (isClosed_tsupport _) (hVC _ hp.1)⟩
  have h1 : χ p.2 = 1 := hp.2
  show δ p.2 c (σ p.1) = mulFunctional (χ p.2 • powerCutoff χ k) (δ p.2 c) (σ p.1)
  rw [mulFunctional_smul_powerCutoff (hδ.isDistribution _ _) hχ _ hw, h1, one_mul]
  congr 1
  funext y
  by_cases hy : y ∈ tsupport (σ p.1)
  · have hy1 : ∀ i, χ (y i) = 1 := fun i =>
      (hχ1 _ (.inr (mem_iUnion.2 ⟨i, y, hVC _ hp.1 hy, rfl⟩))).self_of_nhds
    simp [powerCutoff, hy1]
  · simp [image_eq_zero_of_notMem_tsupport hy]

end BVTheory
