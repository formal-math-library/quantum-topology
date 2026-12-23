/-
The a priori inequality for first order systems of Dirac type.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The a priori inequality for systems of Dirac type

Let `L u = ∑ i, a i (∂ᵢ u)` be a first order system on a finite-dimensional space, with values in
an inner product space. It is of Dirac type when the products `B i j = (a i)ᵀ (a j)` have a scalar
symmetric part: `B i j + B j i = 2 G i j`. The square of the norm of `L u` then has the principal
part `∑ G i j ⟪∂ᵢ u, ∂ⱼ u⟫`, since the antisymmetric part of `B` meets only second derivatives,
which are symmetric. This gives the inequality of Gårding without Fourier analysis.

## Main results

* `DiracSystem.integral_norm_sq_eq`: the identity for functions with compact support.
* `DiracSystem.exists_sum_integral_sq_le`: the a priori inequality on a compact set.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A continuously differentiable real function with compact support has derivatives of integral
zero. -/
theorem integral_fderiv_apply_eq_zero {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (v : E) : ∫ x, fderiv ℝ h x v ∂μ = 0 := by
  have hc : Continuous fun x => fderiv ℝ h x v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => fderiv ℝ h x v) μ :=
    hc.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using hi)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) fun x _ => hh.differentiable one_ne_zero x
  simpa using key

/-- Integration by parts in the pairing of two functions through a variable operator. -/
theorem integral_inner_fderiv_eq {u w : E → F} {B : E → F →L[ℝ] F} (hu : ContDiff ℝ 1 u)
    (hw : ContDiff ℝ 1 w) (hB : ContDiff ℝ 1 B) (hs : HasCompactSupport u) (v : E) :
    ∫ x, ⟪fderiv ℝ u x v, B x (w x)⟫ ∂μ =
      -∫ x, (⟪u x, fderiv ℝ B x v (w x)⟫ + ⟪u x, B x (fderiv ℝ w x v)⟫) ∂μ := by
  have hBw : ContDiff ℝ 1 fun x => B x (w x) := hB.clm_apply hw
  have hh : ContDiff ℝ 1 fun x => ⟪u x, B x (w x)⟫ := hu.inner ℝ hBw
  have hsh : HasCompactSupport fun x => ⟪u x, B x (w x)⟫ :=
    hs.mono fun x hx => by
      contrapose! hx
      simp [Function.notMem_support.1 hx]
  have h0 := integral_fderiv_apply_eq_zero (μ := μ) hh hsh v
  have hpt : ∀ x, fderiv ℝ (fun x => ⟪u x, B x (w x)⟫) x v =
      ⟪fderiv ℝ u x v, B x (w x)⟫ +
        (⟪u x, fderiv ℝ B x v (w x)⟫ + ⟪u x, B x (fderiv ℝ w x v)⟫) := by
    intro x
    have d1 := (hu.differentiable one_ne_zero x).hasFDerivAt.inner ℝ
      ((hB.differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hw.differentiable one_ne_zero x).hasFDerivAt)
    rw [d1.fderiv]
    simp [inner_add_right]
    ring
  simp only [hpt] at h0
  have i1 : Integrable (fun x => ⟪fderiv ℝ u x v, B x (w x)⟫) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner hBw.continuous
    · exact (hs.fderiv_apply ℝ v).mono fun x hx => by
        contrapose! hx
        simp [Function.notMem_support.1 hx]
  have i2 : Integrable
      (fun x => ⟪u x, fderiv ℝ B x v (w x)⟫ + ⟪u x, B x (fderiv ℝ w x v)⟫) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hu.continuous.inner (((hB.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply hw.continuous)).add (hu.continuous.inner
          (hB.continuous.clm_apply ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
    · exact hs.mono fun x hx => by
        contrapose! hx
        simp [Function.notMem_support.1 hx]
  rw [integral_add i1 i2] at h0
  linarith

variable {ι : Type*} [Fintype ι]

/-- The double sum of a family against a symmetric family only sees its symmetric part. -/
theorem sum_sum_apply_symm {P : ι → ι → F →L[ℝ] F} {g : ι → ι → ℝ} {d : ι → ι → F}
    (hP : ∀ i j, P i j + P j i = (2 * g i j) • ContinuousLinearMap.id ℝ F)
    (hd : ∀ i j, d i j = d j i) : ∑ i, ∑ j, P i j (d i j) = ∑ i, ∑ j, g i j • d i j := by
  have h2 : ∑ i, ∑ j, (P i j (d i j) + P j i (d j i)) =
      (2 : ℝ) • ∑ i, ∑ j, g i j • d i j := by
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := DFunLike.congr_fun (hP i j) (d i j)
    rw [← hd i j]
    simpa using h
  have h1 : ∑ i, ∑ j, (P i j (d i j) + P j i (d j i)) = (2 : ℝ) • ∑ i, ∑ j, P i j (d i j) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => P j i (d j i)), two_smul]
  exact smul_right_injective F two_ne_zero (h1.symm.trans h2)

/-- For a system of Dirac type the square of the norm of the image of a function with compact
support is the quadratic form of the symbol and a term with one derivative. -/
theorem integral_norm_sq_eq {u : E → F} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (v : ι → E) {a : ι → E → F →L[ℝ] F} {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F) :
    ∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ =
      (∫ x, ∑ i, ∑ j, G i j x * ⟪fderiv ℝ u x (v i), fderiv ℝ u x (v j)⟫ ∂μ) +
        ∫ x, ∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, fderiv ℝ u x (v j)⟫ -
          ⟪u x, fderiv ℝ (B i j) x (v i) (fderiv ℝ u x (v j))⟫) ∂μ := by
  set D : ι → E → F := fun j x => fderiv ℝ u x (v j) with hD
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hD1 : ∀ j, ContDiff ℝ 1 (D j) := fun j =>
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hsymm : ∀ x i j, fderiv ℝ (D j) x (v i) = fderiv ℝ (D i) x (v j) := by
    intro x i j
    have hf : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
    have e : ∀ k l, fderiv ℝ (D k) x (v l) = fderiv ℝ (fderiv ℝ u) x (v l) (v k) := fun k l => by
      rw [hD]
      simp [fderiv_clm_apply hf (differentiableAt_const _)]
    rw [e, e]
    exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hint : ∀ {h : E → ℝ}, Continuous h → (∀ x, u x = 0 → fderiv ℝ u x = 0 → h x = 0) →
      Integrable h μ := fun {h} hc h0 =>
    hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun x hx => h0 x (image_eq_zero_of_notMem_tsupport hx)
        (fderiv_of_notMem_tsupport ℝ hx))
  have cD : ∀ j, Continuous (D j) := fun j => (hD1 j).continuous
  have cD2 : ∀ i j, Continuous fun x => fderiv ℝ (D j) x (v i) := fun i j =>
    ((hD1 j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cdB : ∀ i j, Continuous fun x => fderiv ℝ (B i j) x (v i) (D j x) := fun i j =>
    (((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply (cD j)
  have cdG : ∀ i j, Continuous fun x => fderiv ℝ (G i j) x (v i) := fun i j =>
    ((hG i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDz : ∀ j x, fderiv ℝ u x = 0 → D j x = 0 := fun j x h => by simp [hD, h]
  have iBD : ∀ i j, Integrable (fun x => ⟪D i x, B i j x (D j x)⟫) μ := fun i j =>
    hint ((cD i).inner ((hB i j).continuous.clm_apply (cD j))) fun x _ h => by simp [hDz i x h]
  have iGD : ∀ i j, Integrable (fun x => G i j x * ⟪D i x, D j x⟫) μ := fun i j =>
    hint ((hG i j).continuous.mul ((cD i).inner (cD j))) fun x _ h => by simp [hDz i x h]
  have idB : ∀ i j, Integrable (fun x => ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫) μ :=
    fun i j => hint (hu.continuous.inner (cdB i j)) fun x h _ => by simp [h]
  have idG : ∀ i j, Integrable (fun x => fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫) μ :=
    fun i j => hint ((cdG i j).mul (hu.continuous.inner (cD j))) fun x h _ => by simp [h]
  have iB2 : ∀ i j, Integrable (fun x => ⟪u x, B i j x (fderiv ℝ (D j) x (v i))⟫) μ :=
    fun i j => hint (hu.continuous.inner ((hB i j).continuous.clm_apply (cD2 i j)))
      fun x h _ => by simp [h]
  have iG2 : ∀ i j, Integrable (fun x => G i j x * ⟪u x, fderiv ℝ (D j) x (v i)⟫) μ :=
    fun i j => hint ((hG i j).continuous.mul (hu.continuous.inner (cD2 i j)))
      fun x h _ => by simp [h]
  have hibpB : ∀ i j, ∫ x, ⟪D i x, B i j x (D j x)⟫ ∂μ =
      -(∫ x, ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫ ∂μ) -
        ∫ x, ⟪u x, B i j x (fderiv ℝ (D j) x (v i))⟫ ∂μ := fun i j => by
    rw [integral_inner_fderiv_eq hu1 (hD1 j) (hB i j) hs (v i), integral_add (idB i j) (iB2 i j)]
    ring
  have hibpG : ∀ i j, ∫ x, G i j x * ⟪D i x, D j x⟫ ∂μ =
      -(∫ x, fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫ ∂μ) -
        ∫ x, G i j x * ⟪u x, fderiv ℝ (D j) x (v i)⟫ ∂μ := fun i j => by
    have hGid : ContDiff ℝ 1 fun x => G i j x • ContinuousLinearMap.id ℝ F :=
      (hG i j).smul contDiff_const
    have hd : ∀ x, fderiv ℝ (fun x => G i j x • ContinuousLinearMap.id ℝ F) x (v i) =
        fderiv ℝ (G i j) x (v i) • ContinuousLinearMap.id ℝ F := fun x => by
      exact DFunLike.congr_fun (((hG i j).differentiable one_ne_zero x).hasFDerivAt.smul_const
        (ContinuousLinearMap.id ℝ F)).fderiv (v i)
    have h := integral_inner_fderiv_eq (μ := μ) hu1 (hD1 j) hGid hs (v i)
    simp only [hd, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right] at h
    rw [h, integral_add (idG i j) (iG2 i j)]
    ring
  have hsecond : (∑ i, ∑ j, ∫ x, ⟪u x, B i j x (fderiv ℝ (D j) x (v i))⟫ ∂μ) =
      ∑ i, ∑ j, ∫ x, G i j x * ⟪u x, fderiv ℝ (D j) x (v i)⟫ ∂μ := by
    simp_rw [← integral_finsetSum _ fun j _ => iB2 _ j,
      ← integral_finsetSum _ fun j _ => iG2 _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iB2 i j,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iG2 i j]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp only [← inner_smul_right, ← inner_sum]
    exact congrArg _ (sum_sum_apply_symm (fun i j => hBG i j x) fun i j => hsymm x i j)
  have hlhs : ∀ x, ‖∑ i, a i x (D i x)‖ ^ 2 = ∑ i, ∑ j, ⟪D i x, B i j x (D j x)⟫ := fun x => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, hab]
  change ∫ x, ‖∑ i, a i x (D i x)‖ ^ 2 ∂μ =
    (∫ x, ∑ i, ∑ j, G i j x * ⟪D i x, D j x⟫ ∂μ) +
      ∫ x, ∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫ -
        ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫) ∂μ
  simp only [hlhs]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iBD i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iGD i j,
    integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (idG i j).sub' (idB i j)]
  simp_rw [integral_finsetSum _ fun j _ => iBD _ j, integral_finsetSum _ fun j _ => iGD _ j]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun j _ => (idG i j).sub' (idB i j)]
  simp_rw [integral_sub (idG _ _) (idB _ _), hibpB, hibpG, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  linarith [hsecond]

/-- The a priori inequality of a system of Dirac type on a compact set: the first derivatives of
a function supported there are bounded in square mean by its image and by the function. -/
theorem exists_sum_integral_sq_le {K : Set E} (hK : IsCompact K) (v : ι → E)
    {a : ι → E → F →L[ℝ] F} {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      c / 2 * ∑ i, ∫ x, ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ ≤
        ∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ + C * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  set R : ι → E → ℝ := fun j x =>
    ∑ i, (|fderiv ℝ (G i j) x (v i)| + ‖fderiv ℝ (B i j) x (v i)‖) with hR
  have cR : Continuous fun x => ∑ j, R j x ^ 2 := by
    refine continuous_finsetSum _ fun j _ => (continuous_finsetSum _ fun i _ => ?_).pow 2
    exact (((hG i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.add
      (((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn cR.continuousOn
  refine ⟨max M 0 / (2 * c), div_nonneg (le_max_right _ _) (by positivity),
    fun u hu husupp => ?_⟩
  have hs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport u).trans husupp)
  set D : ι → E → F := fun j x => fderiv ℝ u x (v j) with hD
  have cD : ∀ j, Continuous (D j) := fun j =>
    (hu.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hz : ∀ x, x ∉ K → u x = 0 ∧ ∀ j, D j x = 0 := fun x hx => by
    have hx' : x ∉ tsupport u := fun h => hx (husupp h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx', fun j => by
      simp [hD, fderiv_of_notMem_tsupport ℝ hx']⟩
  have hint : ∀ {h : E → ℝ}, Continuous h → (∀ x, x ∉ K → h x = 0) → Integrable h μ :=
    fun hc h0 => hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have iD : ∀ i, Integrable (fun x => ‖D i x‖ ^ 2) μ := fun i =>
    hint ((cD i).norm.pow 2) fun x hx => by simp [(hz x hx).2]
  have iu : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    hint (hu.continuous.norm.pow 2) fun x hx => by simp [(hz x hx).1]
  have iQ : Integrable (fun x => ∑ i, ∑ j, G i j x * ⟪D i x, D j x⟫) μ :=
    hint (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hG i j).continuous.mul ((cD i).inner (cD j))) fun x hx => by simp [(hz x hx).2]
  have iT : Integrable (fun x => ∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫ -
      ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫)) μ :=
    hint (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((hG i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hu.continuous.inner (cD j))).sub (hu.continuous.inner
          ((((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
            (cD j)))) fun x hx => by simp [(hz x hx).1]
  have hpt : ∀ x, c / 2 * ∑ i, ‖D i x‖ ^ 2 ≤ (∑ i, ∑ j, G i j x * ⟪D i x, D j x⟫) +
      (∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫ -
        ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫)) + max M 0 / (2 * c) * ‖u x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    · have h1 := hpos x hx fun i => D i x
      have h2 : -(∑ j, R j x * (‖u x‖ * ‖D j x‖)) ≤
          ∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫ -
            ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hR, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have e1 : |fderiv ℝ (G i j) x (v i) * ⟪u x, D j x⟫| ≤
            |fderiv ℝ (G i j) x (v i)| * (‖u x‖ * ‖D j x‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        have e2 : |⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫| ≤
            ‖fderiv ℝ (B i j) x (v i)‖ * (‖u x‖ * ‖D j x‖) :=
          (abs_real_inner_le_norm _ _).trans <| le_of_le_of_eq
            (mul_le_mul_of_nonneg_left ((fderiv ℝ (B i j) x (v i)).le_opNorm _) (norm_nonneg _))
            (by ring)
        rw [add_mul]
        linarith [neg_le_of_abs_le e1, le_abs_self ⟪u x, fderiv ℝ (B i j) x (v i) (D j x)⟫]
      have h3 : ∑ j, R j x * (‖u x‖ * ‖D j x‖) ≤
          c / 2 * ∑ j, ‖D j x‖ ^ 2 + (∑ j, R j x ^ 2) / (2 * c) * ‖u x‖ ^ 2 := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have key : 0 ≤ (c * ‖D j x‖ - R j x * ‖u x‖) ^ 2 / (2 * c) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have e : (c * ‖D j x‖ - R j x * ‖u x‖) ^ 2 / (2 * c) =
            c / 2 * ‖D j x‖ ^ 2 + R j x ^ 2 / (2 * c) * ‖u x‖ ^ 2 -
              R j x * (‖u x‖ * ‖D j x‖) := by
          field_simp
          ring
        linarith
      have h4 : (∑ j, R j x ^ 2) / (2 * c) * ‖u x‖ ^ 2 ≤ max M 0 / (2 * c) * ‖u x‖ ^ 2 := by
        gcongr
        exact ((le_abs_self _).trans (hM x hx)).trans (le_max_left _ _)
      linarith
    · simp [(hz x hx).1, (hz x hx).2]
  have key := integral_mono ((integrable_finsetSum _ fun i _ => iD i).const_mul (c / 2))
    ((iQ.add iT).add (iu.const_mul (max M 0 / (2 * c)))) hpt
  simp only [Pi.add_apply] at key
  rw [integral_add (f := fun x => (∑ i, ∑ j, G i j x * ⟪D i x, D j x⟫) + _) (iQ.add iT)
      (iu.const_mul _), integral_add iQ iT, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ => iD i] at key
  rw [integral_norm_sq_eq hu hs v hab hB hG hBG]
  exact key

end DiracSystem
