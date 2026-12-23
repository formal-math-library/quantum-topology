/-
The pairing of two forms through a kernel is the pairing with the image.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelCoefficient

/-!
# The pairing with the image of a form

If `a` lives in a small ball of interior points, the integral of `π₁*b ∧ η ∧ π₂*a` over the pairs
of points is, up to the sign of a chart, the integral of `b` times the image of `a` under `η`.

## Main results

* `BVBFV.kernelPairing_eq_wedgeIntegral`: this formula.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Filter Manifold
open QuantisationTheory.BVBFV (standardFrame standardFrame_apply)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
variable {η : P.PairForm n} {q r p : ℕ} {b : P.PointForm q} {a : P.PointForm r} {c : P.M} {δ : ℝ}

variable (P η b a) in
/-- The product of the kernel with two forms and a weight of the first point. -/
def weightedKernel (ρ : P.M → ℝ) (x : Fin 2 → P.M) (y : Fin 0 → P.N)
    (w : Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) : ℂ :=
  (ρ (x 0) : ℂ) * (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ)

/-- The weighted product is a form of top degree. -/
theorem isTopForm_weightedKernel (ρ : P.M → ℝ) : IsTopForm (weightedKernel P η b a ρ) :=
  fun x y => ⟨(ρ (x 0) : ℂ) • (Complex.ofRealCLM.compContinuousAlternatingMap (wedgeForm
    (2 * (n + 1) + 0 * n) (valueList (kernelData P η) (kernelFactors P b a) x y))).toAlternatingMap,
    fun w => by
      rw [weightedKernel, ← wedgeForm_apply]
      rfl⟩

/-- The weighted product of smooth forms is integrable. -/
theorem isConfigurationIntegrable_weightedKernel (hη : IsSmoothOnTwoPoints P η)
    (hb : IsSmoothForm (𝓡∂ (n + 1)) b) (ha : IsSmoothForm (𝓡∂ (n + 1)) a) {ρ : P.M → ℝ}
    (hρ : Continuous ρ) : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (weightedKernel P η b a ρ) := by
  have hreg : ∀ j ∈ kernelFactors P b a, j.IsRegular := by
    intro j hj
    simp only [kernelFactors, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hb
    · exact Sum.inl_injective.ne zero_ne_one
    · exact ha
  have hint := IsConfigurationIntegrable.mul_continuous
    (isConfigurationIntegrable_regular (G := kernelData P η) rfl hη (kernelFactors P b a) hreg 1)
    (χ := fun z : (Fin 2 → P.M) × (Fin 0 → P.N) => ρ (z.1 0))
    (hρ.comp ((continuous_apply 0).comp continuous_fst))
  simp only [one_mul] at hint
  exact hint

/-- The integral with a weight of the first point which lives in a chart. -/
theorem configurationIntegral_weightedKernel_chart (h : q + p = n + 1)
    (hη : IsSmoothOnTwoPoints P η) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (ha0 : ∀ y ∉ (extChartAt (𝓡∂ (n + 1)) c).symm '' closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ,
      a y = 0) {s : ℝ}
    (hs : ∀ v ∈ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ, frameSignAt P c v = s) {x₀ : P.M}
    {ρ : P.M → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x ∉ (extChartAt (𝓡∂ (n + 1)) x₀).source, ρ x = 0) :
    configurationIntegral P.orientation P.boundaryOrientation (weightedKernel P η b a ρ) =
      ((s * ∫ u in (extChartAt (𝓡∂ (n + 1)) x₀).target,
        ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm u) * frameSignAt P x₀ u *
          wedgeAt (formInChartB (𝓡∂ (n + 1)) x₀ b u)
            (formInChartB (𝓡∂ (n + 1)) x₀ (kernelImage η p a c δ) u)
            (fun i => EuclideanSpace.single (Fin.cast h i) 1) : ℝ) : ℂ) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c with hφ
  set ψ := extChartAt (𝓡∂ (n + 1)) x₀ with hψ
  have hsub : closedBall (φ c) δ ⊆ φ.target :=
    fun v hv => (hball v (closedBall_subset_ball (by linarith) hv)).1
  have ha0' : ∀ v ∈ φ.target, v ∉ closedBall (φ c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0 := by
    intro v hv hvδ
    ext w
    have h0 : a (φ.symm v) = 0 := ha0 _ fun ⟨v', hv', he⟩ =>
      hvδ (φ.symm.injOn (hsub hv') hv he ▸ hv')
    rw [formInChart_apply, h0]
    rfl
  have hsupp : ∀ v ∈ ball (φ c) (13 * δ), v ∉ closedBall (φ c) δ →
      formInChartB (𝓡∂ (n + 1)) c a v = 0 := fun v hv => ha0' v (hball v hv).1
  let e : Fin 0 → P.N := Fin.elim0
  have hoff : ∀ (x : Fin 2 → P.M) (y : Fin 0 → P.N), ¬IsInCharts (n := n) ![x₀, c] e x y →
      ∀ w, weightedKernel P η b a ρ x y w = 0 := by
    intro x y hxy w
    by_cases h0 : x 0 ∈ ψ.source
    · have h1 : a (x 1) = 0 := ha0 _ fun ⟨v, hv, he⟩ => hxy
        ⟨Fin.forall_fin_two.2 ⟨h0, he ▸ φ.map_target (hsub hv)⟩, fun i => i.elim0⟩
      have h2 : (⟨r, 0⟩ : HomForm (ConfigurationVector n 2 0)) ∈
          valueList (kernelData P η) (kernelFactors P b a) x y := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 ?_))
        show (⟨r, 0⟩ : HomForm (ConfigurationVector n 2 0)) = ⟨r,
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ from
            a (x 1)).compContinuousLinearMap _⟩
        rw [h1]
        rfl
      rw [weightedKernel, wedgeValue_eq_zero_of_mem h2, Complex.ofReal_zero, mul_zero]
    · rw [weightedKernel, hρ0 _ h0, Complex.ofReal_zero, zero_mul]
  obtain ⟨hI, hE⟩ := configurationIntegral_eq_chart (isTopForm_weightedKernel ρ)
    (isConfigurationIntegrable_weightedKernel hη hb ha hρ) ![x₀, c] e hoff
  set F := chartCoefficient P.orientation P.boundaryOrientation (weightedKernel P η b a ρ)
    ![x₀, c] e
  set κ := bulkPairCoordinates n
  set D := κ ⁻¹' configurationTarget (n := n) ![x₀, c] e
  have hD : MeasurableSet D := measurableSet_target.preimage κ.measurable
  have hI' : Integrable (D.indicator fun z => F (κ z)) (volume.prod volume) :=
    (integrable_indicator_iff hD).2
      ((measurePreserving_bulkPairCoordinates.integrableOn_comp_preimage
        κ.measurableEmbedding).2 hI)
  rw [hE, ← measurePreserving_bulkPairCoordinates.setIntegral_preimage_emb κ.measurableEmbedding,
    ← integral_indicator hD, integral_prod _ hI', ← integral_const_mul,
    ← integral_indicator (Manifold.measurableSet_extChartAt_target _ x₀), ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  by_cases hu : u ∈ ψ.target
  swap
  · rw [indicator_of_notMem hu, Complex.ofReal_zero]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun v =>
      indicator_of_notMem (fun hz => hu (hz.1 0)) _)
  rw [indicator_of_mem hu]
  set e₁ : Fin (q + p) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i => EuclideanSpace.single (Fin.cast h i) 1
  set sl := fun v => sliceContraction p
    (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
    (formInChartB (𝓡∂ (n + 1)) c a v)
  have hG : ∀ v ∈ φ.target, F (κ (u, v)) = ((ρ (ψ.symm u) * (frameSignAt P x₀ u *
      frameSignAt P c v * wedgeAt (formInChartB (𝓡∂ (n + 1)) x₀ b u) (sl v) e₁) : ℝ) : ℂ) := by
    intro v hv
    rw [Complex.ofReal_mul, ← chartCoefficient_kernelFactors h e hu hv]
    exact mul_left_comm _ _ _
  obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin (n + 1))) (A := ℝ) (p := q) (q := p)
  have hsl : IntegrableOn sl (closedBall (φ c) δ) :=
    integrableOn_sliceContraction hη ha hδ hball hsupp p hu
  have hinner : (fun v => D.indicator (fun z => F (κ z)) (u, v)) =ᵐ[volume]
      (closedBall (φ c) δ).indicator fun v => ((s * (ρ (ψ.symm u) * frameSignAt P x₀ u *
        wedgeAt (formInChartB (𝓡∂ (n + 1)) x₀ b u) (sl v) e₁) : ℝ) : ℂ) := by
    have hne : ∀ᵐ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ φ (ψ.symm u) := by simp [ae_iff]
    filter_upwards [hne] with v hv
    by_cases hvδ : v ∈ closedBall (φ c) δ
    · have hxy : ψ.symm u ≠ φ.symm v := fun h => hv (h ▸ (φ.right_inv (hsub hvδ)).symm)
      have hmem : (u, v) ∈ D := by
        refine ⟨Fin.forall_fin_two.2 ⟨hu, hsub hvδ⟩, fun i => i.elim0, ?_, fun i => i.elim0⟩
        have : ∀ i j : Fin 2, i ≠ j → (extChartAt (𝓡∂ (n + 1)) (![x₀, c] i)).symm ((κ (u, v)).1 i) ≠
            (extChartAt (𝓡∂ (n + 1)) (![x₀, c] j)).symm ((κ (u, v)).1 j) :=
          Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hxy⟩,
            Fin.forall_fin_two.2 ⟨fun _ => hxy.symm, fun h => absurd rfl h⟩⟩
        exact fun i j hij => by_contra fun h => this i j h hij
      rw [indicator_of_mem hmem, indicator_of_mem hvδ, hG v (hsub hvδ), hs v hvδ]
      push_cast
      ring
    · rw [indicator_of_notMem hvδ]
      by_cases hmem : (u, v) ∈ D
      · have hvt : v ∈ φ.target := hmem.1 1
        have h0 : sl v = 0 := by
          simp only [sl, ha0' v hvt hvδ, sliceContraction_zero]
        rw [indicator_of_mem hmem, hG v hvt, h0, ← hB, map_zero]
        simp
      · exact indicator_of_notMem hmem _
  rw [integral_congr_ae hinner, integral_indicator isClosed_closedBall.measurableSet,
    integral_complex_ofReal, integral_const_mul, integral_const_mul,
    formInChartB_kernelImage η p a c δ hu hsub]
  have hL := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ e₁).comp
    (B (formInChartB (𝓡∂ (n + 1)) x₀ b u))).integral_comp_comm hsl
  simp only [ContinuousLinearMap.comp_apply, hB] at hL
  exact congrArg (fun t : ℝ => ((s * (ρ (ψ.symm u) * frameSignAt P x₀ u * t) : ℝ) : ℂ)) hL

/-- The integral of a product of two forms in charts. -/
theorem wedgeIntegral_eq_finsum (h : q + p = n + 1) (b : P.PointForm q) (a : P.PointForm p) :
    P.wedgeIntegral b a = ∑ᶠ x₀ : P.M, ∫ u in (extChartAt (𝓡∂ (n + 1)) x₀).target,
      (chartPartition (𝓡∂ (n + 1)) P.M).1 x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm u) *
        frameSignAt P x₀ u * wedgeAt (formInChartB (𝓡∂ (n + 1)) x₀ b u)
          (formInChartB (𝓡∂ (n + 1)) x₀ a u) (fun i => EuclideanSpace.single (Fin.cast h i) 1) := by
  have hd : q + p = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    h.trans finrank_euclideanSpace_fin.symm
  have hvol : (standardFrame n).addHaar = volume :=
    (Module.Basis.addHaar_reindex _ _).trans
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).addHaar_eq_volume
  have hR : P.wedgeIntegral b a = chartSum (𝓡∂ (n + 1)) P.orientation (wedgeForms b a) hd
      (standardFrame n) volume (fun c => ⇑((chartPartition (𝓡∂ (n + 1)) P.M).1 c)) id := by
    rw [← hvol, chartSum_basis _ _ _ _ (Module.finBasis ℝ _) (standardFrame n)]
    unfold PolarisedManifold.wedgeIntegral Manifold.integral
    rw [dif_pos hd]
    rfl
  rw [hR]
  refine finsum_congr fun x₀ => integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [standardFrame_apply]
  rw [← WedgeAlgebra.formInChartB_wedgeForms]
  rfl

/-- **The pairing through the kernel is the pairing with the image.** -/
theorem kernelPairing_eq_wedgeIntegral (h : q + p = n + 1)
    (hη : IsSmoothOnTwoPoints P η) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (ha0 : ∀ y ∉ (extChartAt (𝓡∂ (n + 1)) c).symm '' closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ,
      a y = 0) {s : ℝ}
    (hs : ∀ v ∈ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ, frameSignAt P c v = s) :
    kernelPairing P η b a = ((s * P.wedgeIntegral b (kernelImage η p a c δ) : ℝ) : ℂ) := by
  set ρ := (chartPartition (𝓡∂ (n + 1)) P.M).1
  set S := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hS : ∀ l ∉ S, ∀ x, ρ l x = 0 := fun l hl x => by_contra fun h =>
    hl ((Set.Finite.mem_toFinset _).2 ⟨x, h⟩)
  have hS1 : ∀ x, ∑ l ∈ S, ρ l x = 1 := fun x => by
    rw [← finsum_eq_sum_of_support_subset _ fun l hl => by_contra fun h => hl (hS l h x)]
    exact ρ.sum_eq_one (mem_univ x)
  have hsum : (fun x y w =>
      (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ)) =
      fun x y w => ∑ l ∈ S, weightedKernel P η b a (ρ l) x y w := by
    funext x y w
    simp only [weightedKernel, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hS1, Complex.ofReal_one, one_mul]
  have hρ0 : ∀ l, ∀ x ∉ (extChartAt (𝓡∂ (n + 1)) l).source, ρ l x = 0 := fun l x hx => by
    by_contra h
    exact hx (by
      rw [extChartAt_source]
      exact (chartPartition (𝓡∂ (n + 1)) P.M).2 _ (subset_tsupport _ h))
  rw [kernelPairing, hsum, (configurationIntegral_finsetSum S _ fun l _ =>
    isConfigurationIntegrable_weightedKernel hη hb ha (ρ l).contMDiff.continuous).2,
    Finset.sum_congr rfl fun l _ => configurationIntegral_weightedKernel_chart h hη hb ha hδ hball
      ha0 hs (ρ l).contMDiff.continuous (hρ0 l), ← Complex.ofReal_sum, ← Finset.mul_sum,
    wedgeIntegral_eq_finsum h, finsum_eq_sum_of_support_subset]
  intro l hl
  by_contra h
  refine hl (setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_)
  rw [hS l h, zero_mul, zero_mul]

end BVBFV
