/-
Systems of Dirac type whose coefficients are smooth on an open set.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Systems of Dirac type on an open set

In a chart the coefficients `a i` of a system `∑ i, a i ∂ᵢ` of Dirac type are smooth only on an
open set `U`, where `⟪a i p, a j q⟫ + ⟪a j p, a i q⟫ = 2 G i j ⟪p, q⟫`. Cutting them off gives the
a priori inequality for functions supported in a compact subset of `U`.

## Main results

* `DiracSystem.exists_cutoff`: cut-off functions.
* `DiracSystem.contDiff_smul_of_contDiffOn`: cutting off gives a smooth function on the space.
* `DiracSystem.exists_sum_integral_sq_le_on`: the a priori inequality on an open set.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function with values in `[0, 1]` that is one near a compact set and whose support is
a compact subset of a given open set around it. -/
theorem exists_cutoff {A U : Set E} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∃ W, IsOpen W ∧ A ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  obtain ⟨L, hL, hAL, hLU⟩ := exists_compact_between hA hU hAU
  obtain ⟨L', hL', hLL', hL'U⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, E)
    isOpen_interior hL.isClosed hLL'
  have hts : tsupport χ ⊆ L' :=
    closure_minimal (hχs.trans_subset interior_subset) hL'.isClosed
  exact ⟨χ, hχ.contDiff, hL'.of_isClosed_subset (isClosed_tsupport χ) hts,
    hts.trans hL'U, fun x => hχr (mem_range_self x), interior L, isOpen_interior, hAL,
    fun x hx => (hχ1 x).1 (interior_subset hx)⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] in
/-- A function that is smooth on an open set, times a smooth one supported there, is smooth. -/
theorem contDiff_smul_of_contDiffOn {n : WithTop ℕ∞} {U : Set E} (hU : IsOpen U) {χ : E → ℝ}
    (hχ : ContDiff ℝ n χ) (hs : tsupport χ ⊆ U) {f : E → G} (hf : ContDiffOn ℝ n f U) :
    ContDiff ℝ n fun x => χ x • f x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hs h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

variable (F) in
/-- Taking adjoints, as a continuous linear map of operators on `F`. -/
def adjointMap : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A A' => map_add _ A A'
      map_smul' := fun r A => by simp }

/-- An operator moves to the other side of the inner product as its adjoint. -/
theorem inner_adjointMap_comp (A A' : F →L[ℝ] F) (p q : F) :
    ⟪p, (adjointMap F A ∘L A') q⟫ = ⟪A p, A' q⟫ := by
  have := FiniteDimensional.complete ℝ F
  simp [adjointMap, ContinuousLinearMap.adjoint_inner_right]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The a priori inequality for a system of Dirac type with smooth coefficients on an open set,
for functions supported in a compact subset. -/
theorem exists_sum_integral_sq_le_on {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v : ι → E) {a : ι → E → F →L[ℝ] F} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    {g : ι → ι → E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hag : ∀ i j, ∀ x ∈ U, ∀ p q, ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * g i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, g i j x * ⟪p i, p j⟫) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      ∑ i, ∫ x, ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ ≤
        C * (∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ + ∫ x, ‖u x‖ ^ 2 ∂μ) := by
  obtain ⟨χ, hχ, -, hχU, -, W, -, hKW, hW1⟩ := exists_cutoff hK hU hKU
  have hχ1 : ∀ x ∈ K, χ x = 1 := fun x hx => hW1 x (hKW hx)
  set B : ι → ι → E → F →L[ℝ] F := fun i j x =>
    adjointMap F (χ x • a i x) ∘L (χ x • a j x) with hB
  set G : ι → ι → E → ℝ := fun i j x => χ x * (χ x • g i j x) with hG
  have haχ : ∀ i, ContDiff ℝ 1 fun x => χ x • a i x := fun i =>
    (contDiff_smul_of_contDiffOn hU hχ hχU (ha i)).of_le (by simp)
  have hBd : ∀ i j, ContDiff ℝ 1 (B i j) := fun i j =>
    ((adjointMap F).contDiff.comp (haχ i)).clm_comp (haχ j)
  have hGd : ∀ i j, ContDiff ℝ 1 (G i j) := fun i j =>
    (hχ.mul (contDiff_smul_of_contDiffOn hU hχ hχU (hg i j))).of_le (by simp)
  have hab : ∀ i j x p q, ⟪(χ x • a i x) p, (χ x • a j x) q⟫ = ⟪p, B i j x q⟫ :=
    fun i j x p q => (inner_adjointMap_comp _ _ p q).symm
  have hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F := by
    intro i j x
    refine ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => ?_
    rw [add_apply, inner_add_right, ← hab, ← hab]
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right, hG, smul_eq_mul]
    by_cases hx : x ∈ U
    · linear_combination χ x * χ x * hag i j x hx p q
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)]
  obtain ⟨c, hc, hcK⟩ : ∃ c > (0 : ℝ), ∀ x ∈ K, ∀ p : ι → F,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫ := by
    set Q : E × (ι → F) → ℝ := fun z => ∑ i, ∑ j, G i j z.1 * ⟪z.2 i, z.2 j⟫ with hQ
    have hQc : Continuous Q := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hGd i j).continuous.comp continuous_fst).mul
        (((continuous_apply i).comp continuous_snd).inner
          ((continuous_apply j).comp continuous_snd))
    obtain ⟨m, hm, hmb⟩ : ∃ m > (0 : ℝ), ∀ z ∈ K ×ˢ Metric.sphere (0 : ι → F) 1, m ≤ Q z := by
      rcases (K ×ˢ Metric.sphere (0 : ι → F) 1).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨z, hz, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn h hQc.continuousOn
      refine ⟨Q z, ?_, fun y hy => hmin hy⟩
      have h0 : z.2 ≠ 0 := fun h0 => by simp [h0] at hz
      simpa [hQ, hG, hχ1 z.1 hz.1] using hpos z.1 (hKU hz.1) z.2 h0
    refine ⟨m / (Fintype.card ι + 1), by positivity, fun x hx p => ?_⟩
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h1 := hmb (x, ‖p‖⁻¹ • p) ⟨hx, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hp)⟩
    have h2 : Q (x, ‖p‖⁻¹ • p) = (‖p‖ ^ 2)⁻¹ * Q (x, p) := by
      simp only [hQ, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    have h3 : ∑ i, ‖p i‖ ^ 2 ≤ (Fintype.card ι + 1) * ‖p‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm p i) 2).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [sq_nonneg ‖p‖]
    calc m / (Fintype.card ι + 1) * ∑ i, ‖p i‖ ^ 2
        ≤ m / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖p‖ ^ 2) := by gcongr
      _ = m * ‖p‖ ^ 2 := by field_simp
      _ ≤ _ := h1
  obtain ⟨C, hC, hu⟩ := exists_sum_integral_sq_le (μ := μ) hK v hab hBd hGd hBG hc hcK
  refine ⟨2 / c * (1 + C), by positivity, fun u hu2 hs => ?_⟩
  have h := hu u hu2 hs
  have heq : ∀ x, ∑ i, (χ x • a i x) (fderiv ℝ u x (v i)) =
      ∑ i, a i x (fderiv ℝ u x (v i)) := fun x => by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ K
    · simp [hχ1 x hx]
    · simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h)]
  simp only [heq] at h
  set X := ∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ
  set Y := ∫ x, ‖u x‖ ^ 2 ∂μ
  have hX : 0 ≤ X := integral_nonneg fun x => by positivity
  have hY : 0 ≤ Y := integral_nonneg fun x => by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [mul_nonneg hC hX]

end DiracSystem
