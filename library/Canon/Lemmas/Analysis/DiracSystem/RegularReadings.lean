/-
Regularity of operators that are read in charts as systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Readings
import Canon.Lemmas.Analysis.DiracSystem.Smooth

/-!
# Regularity of operators read in charts

The weak solutions of the readings of a symmetric operator of Dirac type are smooth, so the
operator is regular in the sense of `SpectralFlow.RegularOperator`.

## Main results

* `DiracSystem.exists_contDiffOn_ae_eq_of_weak`: smoothness in the form the readings use.
* `DiracSystem.Readings.IsDirac.regularOperator`: regularity of the operator.
-/

open MeasureTheory Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- A square integrable weak solution of `∑ i, a i ∂ᵢ + b = k` on an open set is almost
everywhere equal there to a smooth function. -/
theorem exists_contDiffOn_ae_eq_of_weak (v : Basis ι ℝ E) {U : Set E} (hU : IsOpen U)
    {a : ι → E → F →L[ℝ] F} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {G : ι → ι → E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) (k : ℝ) {w : E → F} (hw : MemLp w 2 μ)
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      -(∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ +
          ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) ∂μ) +
        ∫ x, ⟪ψ x, b x (w x) - k • w x⟫ ∂μ = 0) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧ w =ᵐ[μ.restrict U] u := by
  have hda : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (a i) x (v i)) U := fun i =>
    ((ha i).fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (fun x => (∑ i, fderiv ℝ (a i) x (v i)) -
      (b x - k • ContinuousLinearMap.id ℝ F)) U :=
    (ContDiffOn.sum fun i _ => hda i).sub (hb.sub contDiffOn_const)
  obtain ⟨u, hu, hue⟩ := exists_contDiffOn_ae_eq v hU ha hsym hG hpos hd hw fun ψ hψ hψs hψU => by
    obtain ⟨η, hη, -, hηU, -, W, -, hW, hW1⟩ := exists_cutoff hψs.isCompact hU hψU
    set K := tsupport ψ
    have hint : ∀ {A : E → F →L[ℝ] F} {p : E → F}, ContinuousOn A U → Continuous p →
        (∀ x ∉ K, p x = 0) → Integrable (fun x => ⟪p x, A x (w x)⟫) μ := fun {A p} hA hp hp0 => by
      have hA' : Continuous fun x => η x • A x := continuous_iff_continuousAt.2 fun x => by
        by_cases hx : x ∈ U
        · exact hη.continuous.continuousAt.smul (hA.continuousAt (hU.mem_nhds hx))
        · refine (continuousAt_const (y := (0 : F →L[ℝ] F))).congr ?_
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun h => hx (hηU h)]
            with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      refine (integrable_inner_test hp (HasCompactSupport.intro hψs hp0)
        (memLp_clm_apply hψs hA' (hw.indicator (isClosed_tsupport ψ).measurableSet)
          fun x hx => Set.indicator_of_notMem hx w)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · beta_reduce
        rw [Set.indicator_of_mem hx, hW1 x (hW hx), one_smul]
      · simp [hp0 x hx]
    have h0 := h ψ hψ hψs hψU
    have i1 : ∀ i, Integrable (fun x => ⟪fderiv ℝ ψ x (v i), a i x (w x)⟫) μ := fun i =>
      hint (ha i).continuousOn (contDiff_fderiv_apply hψ (v i)).continuous fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx]
    have i2 : ∀ i, Integrable (fun x => ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) μ := fun i =>
      hint (hda i).continuousOn hψ.continuous fun x hx => image_eq_zero_of_notMem_tsupport hx
    have i3 : Integrable (fun x => ⟪ψ x, b x (w x) - k • w x⟫) μ := by
      simpa using hint (A := fun x => b x - k • ContinuousLinearMap.id ℝ F)
        (hb.continuousOn.sub continuousOn_const) hψ.continuous
        fun x hx => image_eq_zero_of_notMem_tsupport hx
    simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_sum]
    simp only [inner_sub_right] at h0 i3
    rw [Finset.sum_congr rfl fun i _ => integral_add (i1 i) (i2 i), Finset.sum_add_distrib] at h0
    rw [integral_sub (integrable_finsetSum Finset.univ fun i _ => i2 i) i3,
      integral_finsetSum Finset.univ fun i _ => i2 i]
    linarith
  exact ⟨u, hu, hue.symm⟩

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {X : Readings F S κ μ} {T : End ℝ S} {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F}

/-- A symmetric operator that is in every reading a system of Dirac type is regular. -/
theorem Readings.IsDirac.regularOperator {bas : Basis ι ℝ E} (h : X.IsDirac bas T a b) :
    SpectralFlow.RegularOperator T :=
  Readings.regularOperator h fun c k W hW hWU w hw hweak => by
    obtain ⟨g, hg, hsym, hpos⟩ := h.exists_gram c
    exact exists_contDiffOn_ae_eq_of_weak bas hW (fun i => (h.contDiffOn_symbol c i).mono hWU)
      (fun i j => (hg i j).mono hWU) (fun i j x hx => hsym i j x (hWU hx))
      (fun x hx => hpos x (hWU hx)) ((h.contDiffOn_zeroOrder c).mono hWU) k hw hweak

end DiracSystem
