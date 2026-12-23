/-
The area of a surface against parametrisations that cover it.
-/
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The area bound through parametrisations

When finitely many maps of planar sets with positive pulled-back area form cover a closed surface,
the areas of the pieces of any partition add up to at most the integrals of those forms.  So the
bound on the area density of a map into the symmetric product may use these integrals, which can
be compared between surfaces.

## Main results

* `FloerAnalysis.lintegral_areaDensity_le_of_cover`: the bound.
* `FloerAnalysis.areaJacobian_eq_inner_self`: the pulled-back form of a holomorphic map.
* `FloerAnalysis.areaJacobian_comp`: and that of its composite with a holomorphic map.
* `FloerAnalysis.continuousOn_areaJacobian`: it is continuous for a smooth map.
-/

noncomputable section

open MeasureTheory Set Function Complex
open scoped ENNReal Topology Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- For a holomorphic map the pulled-back area form is the squared length of the image of `1`. -/
theorem areaJacobian_eq_inner_self (hg : IsInvariantI g) {f : ℂ → S} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    areaJacobian g f z = metricAt g (f z) (derivAt f z 1) (derivAt f z 1) := by
  have h : derivAt f z (I * 1) = I * derivAt f z 1 :=
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hf 1
  rw [mul_one] at h
  rw [areaJacobian, h]
  exact hg _ _ _

omit [RiemannSurface S] in
/-- A holomorphic map is differentiable over the reals. -/
theorem mdifferentiableAt_real_of_complex {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    {f : S' → S} {z : S'} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
  ⟨hf.1, hf.2.restrictScalars ℝ⟩

/-- The pulled-back area form of a holomorphic map with injective derivative is positive. -/
theorem areaJacobian_pos (hg : IsInvariantI g) {f : ℂ → S} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) (h : derivAt f z 1 ≠ 0) :
    0 < areaJacobian g f z := by
  rw [areaJacobian_eq_inner_self hg hf]
  exact g.pos _ _ h

/-- The pulled-back area form depends only on the map near the point. -/
theorem areaJacobian_congr {f f' : ℂ → S} {z : ℂ} (h : f =ᶠ[𝓝 z] f') :
    areaJacobian g f z = areaJacobian g f' z := by
  simp only [areaJacobian, derivAt, h.mfderiv_eq]
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' z
  exact congrArg (fun p : S => metricAt g p (I * L 1) (L I)) h.self_of_nhds

omit [RiemannSurface S] in
/-- The derivative of a composite with a map of surfaces. -/
theorem derivAt_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] {φ : S → S'}
    {f : ℂ → S} {z : ℂ} (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (v : ℂ) :
    derivAt (φ ∘ f) z v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (f z) (derivAt f z v) :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (mfderiv_comp z hφ hf)

omit [RiemannSurface S] in
/-- The pulled-back area form of a composite of holomorphic maps. -/
theorem areaJacobian_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S']
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : IsInvariantI g') {φ : S → S'} {f : ℂ → S} {z : ℂ}
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ (f z))
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    areaJacobian g' (φ ∘ f) z = g'.inner (φ (f z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (f z) (derivAt f z 1))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (f z) (derivAt f z 1)) := by
  rw [areaJacobian_eq_inner_self hg' (hφ.comp z hf),
    derivAt_comp (mdifferentiableAt_real_of_complex hφ) (mdifferentiableAt_real_of_complex hf)]
  rfl

omit [RiemannSurface S] in
/-- The piece of a partition read in its chart is measurable. -/
theorem measurableSet_chart_image_sdiff {c : S} {A B : Set S} (hA : IsOpen A) (hB : IsOpen B)
    (hAc : A ⊆ (chartAt ℂ c).source) : MeasurableSet (chartAt ℂ c '' (A \ B)) := by
  rw [← sdiff_inter_self_eq_sdiff, inter_comm,
    ((chartAt ℂ c).injOn.mono hAc).image_sdiff_subset inter_subset_left]
  exact ((chartAt ℂ c).isOpen_image_of_subset_source hA hAc).measurableSet.diff
    ((chartAt ℂ c).isOpen_image_of_subset_source (hA.inter hB)
      (inter_subset_left.trans hAc)).measurableSet

/-- The pulled-back area form of a smooth map is continuous. -/
theorem continuousOn_areaJacobian (hg : IsInvariantI g) {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) : ContinuousOn (areaJacobian g f) U := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  set φ := chartAt ℂ (f z₀) with hφ
  have hsrc : ∀ᶠ z in 𝓝 z₀, f z ∈ φ.source :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hz₀)).eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hd : ContDiffAt ℝ ∞ (fun z => φ (f z)) z₀ :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (f z₀)) (mem_chart_source ℂ _)).comp z₀
        (hf.contMDiffAt (hU.mem_nhds hz₀)))
  have hdet : ContinuousAt (fun z => (fderiv ℝ (fun w => φ (f w)) z).det) z₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hd.fderiv_right (m := 0) (by simp)).continuousAt
  have hρ : ContinuousAt (fun z => chartArea g (f z₀) (φ (f z))) z₀ :=
    ContinuousAt.comp (g := chartArea g (f z₀))
      ((continuousOn_chartArea (g := g) (f z₀)).continuousAt
        (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ _)))) hd.continuousAt
  refine (hρ.mul hdet).congr ?_
  filter_upwards [hsrc, hU.mem_nhds hz₀] with z hz hzU
  exact (areaJacobian_eq_chartArea_mul hg
    ((hf.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)) hz).symm

variable [Nonempty S] [CompactSpace S] {d : ℕ}

/-- **The integral of the area density against a cover.**  Maps `f i` with positive pulled-back
area form on the sets `W i`, whose images cover the surface, bound the integral of the area
density by `M` times the sum of the integrals of those forms, `M` a bound on the signed counts. -/
theorem lintegral_areaDensity_le_of_cover (hg : IsInvariantI g) {ι : Type*} [Fintype ι]
    {f : ι → ℂ → S} {W : ι → Set ℂ} (hW : ∀ i, MeasurableSet (W i))
    (hd : ∀ i, ∀ z ∈ W i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f i) z)
    (hpos : ∀ i, ∀ z ∈ W i, 0 < areaJacobian g (f i) z)
    (hcov : ∀ y, ∃ i, ∃ z ∈ W i, f i z = y) {Ω : Set ℂ} {u : ℂ → SymmetricProductSpace S d}
    (hΩ : IsOpen Ω)
    (hZ : {z ∈ Ω | ¬(SymmetricProductSpace.points (u z)).Nodup}.Countable)
    (hlift : ∀ z ∈ Ω, (SymmetricProductSpace.points (u z)).Nodup →
      ∃ W P, z ∈ W ∧ IsLocalLift u W P)
    (hD : ∀ z ∈ Ω, 0 ≤ areaDensity g u z) {h : ℂ → ℝ≥0∞} (hh : ∫⁻ z in Ω, h z ≠ ⊤)
    (hneg : ∀ z ∈ Ω, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift u z p v w →
      ∑ k, ENNReal.ofReal (-g.inner (p k) (I * v k : ℂ) (w k)) ≤ h z)
    {N : Set S} (hN : IsChartNull N)
    (hcompact : ∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ SymmetricProductSpace.points (u z)})
    {M : ℕ} (hcount : ∀ w ∉ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
      (∀ z, z ∈ Ω ∧ w ∈ SymmetricProductSpace.points (u z) ↔ z ∈ F) →
      (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
        0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
      ∑ z ∈ F, ε z ≤ M) :
    ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z) ≤
      (∑ i, ∫⁻ z in W i, ENNReal.ofReal (areaJacobian g (f i) z)) * M := by
  classical
  obtain ⟨m, c, A, B, hAB, huniq, -⟩ := exists_area_partition g
  refine (lintegral_areaDensity_le_of_partition hg hAB huniq hΩ hZ hlift hD hh hneg hN hcompact
    hcount).trans (mul_le_mul' ?_ le_rfl)
  -- the part of `W i` over one piece
  set s : ι → Fin m → Set ℂ := fun i j => W i ∩ f i ⁻¹' (A j \ B j) with hs
  have hfc : ∀ i, ContinuousOn (f i) (W i) := fun i z hz =>
    (hd i z hz).continuousAt.continuousWithinAt
  have hopen : ∀ i {V : Set S}, IsOpen V → MeasurableSet (W i ∩ f i ⁻¹' V) := by
    intro i V hV
    obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 (hfc i) V hV
    rw [inter_comm, hUe]
    exact hU.measurableSet.inter (hW i)
  have hsm : ∀ i j, MeasurableSet (s i j) := fun i j => by
    have he : s i j = (W i ∩ f i ⁻¹' A j) \ (W i ∩ f i ⁻¹' B j) := by
      ext z
      simp only [hs, mem_inter_iff, mem_preimage, Set.mem_sdiff]
      tauto
    rw [he]
    exact (hopen i (hAB j).1).diff (hopen i (hAB j).2.1)
  have hsd : ∀ i, Pairwise (Disjoint on s i) := fun i j j' hjj' =>
    Set.disjoint_left.2 fun z hz hz' => hjj' ((huniq (f i z)).unique hz.2 hz'.2)
  set T : Fin m → Set ℂ := fun j => chartAt ℂ (c j) '' (A j \ B j) with hT
  set ρ : Fin m → ℂ → ℝ≥0∞ := fun j => (chartAt ℂ (c j)).target.indicator
    fun y => ENNReal.ofReal (chartArea g (c j) y) with hρ
  have hsrc : ∀ i j, ∀ z ∈ s i j, f i z ∈ (chartAt ℂ (c j)).source := fun i j z hz =>
    (hAB j).2.2 hz.2.1
  have hpiece : ∀ j, ∫⁻ y in T j, ENNReal.ofReal (chartArea g (c j) y) ≤
      ∑ i, ∫⁻ z in s i j, ENNReal.ofReal (areaJacobian g (f i) z) := by
    intro j
    have hterm : ∀ i, ∫⁻ z in s i j, ENNReal.ofReal (areaJacobian g (f i) z) =
        ∫⁻ y, ({z | z ∈ s i j ∧ chartAt ℂ (c j) (f i z) = y ∧
          0 < 1 * areaJacobian g (f i) z}.encard : ℝ≥0∞) * ρ j y := fun i => by
      simpa only [one_mul] using lintegral_areaJacobian_eq (σ := 1) hg (hsm i j)
        (fun z hz => hd i z hz.1) (hsrc i j) (Or.inl rfl)
    simp only [hterm]
    rw [← lintegral_finsetSum' _ fun i _ => by
      exact (aemeasurable_encard_areaJacobian hg (hsm i j) (fun z hz => hd i z hz.1)
        (hsrc i j) 1).mul (measurable_indicator_chartArea _).aemeasurable]
    have hTm : MeasurableSet (T j) :=
      measurableSet_chart_image_sdiff (hAB j).1 (hAB j).2.1 (hAB j).2.2
    rw [← lintegral_indicator hTm]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ T j
    · rw [indicator_of_mem hy]
      obtain ⟨w, hw, rfl⟩ := hy
      obtain ⟨i, z, hz, rfl⟩ := hcov w
      refine le_trans ?_ (Finset.single_le_sum (f := fun i' => ({z' | z' ∈ s i' j ∧
          chartAt ℂ (c j) (f i' z') = chartAt ℂ (c j) (f i z) ∧
          0 < 1 * areaJacobian g (f i') z'}.encard : ℝ≥0∞) * ρ j (chartAt ℂ (c j) (f i z)))
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp only [hρ, indicator_of_mem ((chartAt ℂ (c j)).map_source ((hAB j).2.2 hw.1))]
      refine le_mul_of_one_le_left zero_le ?_
      have hne : {z' | z' ∈ s i j ∧ chartAt ℂ (c j) (f i z') = chartAt ℂ (c j) (f i z) ∧
          0 < 1 * areaJacobian g (f i) z'}.Nonempty :=
        ⟨z, ⟨hz, hw⟩, rfl, by rw [one_mul]; exact hpos i z hz⟩
      exact_mod_cast Set.one_le_encard_iff_nonempty.2 hne
    · rw [indicator_of_notMem hy]
      exact zero_le
  calc ∑ j, ∫⁻ y in T j, ENNReal.ofReal (chartArea g (c j) y)
      ≤ ∑ j, ∑ i, ∫⁻ z in s i j, ENNReal.ofReal (areaJacobian g (f i) z) :=
        Finset.sum_le_sum fun j _ => hpiece j
    _ = ∑ i, ∑ j, ∫⁻ z in s i j, ENNReal.ofReal (areaJacobian g (f i) z) := Finset.sum_comm
    _ ≤ ∑ i, ∫⁻ z in W i, ENNReal.ofReal (areaJacobian g (f i) z) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← tsum_fintype (L := SummationFilter.unconditional (Fin m)),
          ← lintegral_iUnion (hsm i) (hsd i)]
        exact lintegral_mono_set (iUnion_subset fun j => inter_subset_left)

end FloerAnalysis
