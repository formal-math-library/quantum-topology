/-
Interior estimates of systems of Dirac type, in local norms.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Canon.Lemmas.Analysis.DiracSystem.StrongImage

/-!
# Interior estimates of systems of Dirac type

Let `∑ i, a i ∂ᵢ` be a system of Dirac type with smooth coefficients on an open set `U`, the
derivatives being taken along vectors `v i`.  A family of smooth functions that is bounded in the
local norm of order `k`, with images bounded likewise, is bounded in the local norm of order
`k + 1`.  For `k = 0` this is the inequality of Gårding for the functions cut off; the step
differentiates the equation.

## Main definitions

* `DiracSystem.IsDiracSystemOn v a g U`: the coefficients are those of a system of Dirac type
  on `U`, with the form `g`.

## Main results

* `DiracSystem.IsDiracSystemOn.isBddSobolev_succ`: the interior estimate.
-/

open MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {α : Type*} {ι : Type*} [Fintype ι] {v : ι → E}
  {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ} {U : Set E}

/-- The coefficients `a i` are smooth on `U` and the symmetric parts of the products of their
transposes with one another are a positive definite smooth form `g` times the identity. -/
structure IsDiracSystemOn (v : ι → E) (a : ι → E → F →L[ℝ] F) (g : ι → ι → E → ℝ)
    (U : Set E) : Prop where
  /-- the set is open -/
  isOpen : IsOpen U
  /-- the coefficients are smooth -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (a i) U
  /-- the form is smooth -/
  contDiffOn_form : ∀ i j, ContDiffOn ℝ ∞ (g i j) U
  /-- the symbol squares to the form -/
  symm : ∀ i j, ∀ x ∈ U, ∀ p q : F,
    ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * g i j x * ⟪p, q⟫
  /-- the form is positive definite -/
  pos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, g i j x * ⟪p i, p j⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The image of a function cut off is the image cut off and a term without derivatives. -/
theorem applySystem_smul (hU : IsOpen U) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (x : E) :
    applySystem v a (fun y => χ y • f y) x =
      χ x • applySystem v a f x + (∑ i, fderiv ℝ χ x (v i) • a i x) (f x) := by
  by_cases hx : x ∈ U
  · simp only [applySystem, FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x)
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))]
    simp [add_comm]
  · have h0 : x ∉ tsupport χ := fun h => hx (hχU h)
    simp [applySystem, image_eq_zero_of_notMem_tsupport h0, fderiv_of_notMem_tsupport ℝ h0,
      fderiv_of_notMem_tsupport ℝ (f := fun y => χ y • f y)
        fun h => h0 (tsupport_smul_subset_left χ f h)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The image of a derivative is the derivative of the image less the differentiated coefficients
applied to the derivatives. -/
theorem applySystem_fderiv (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (w : E) :
    applySystem v a (fun y => fderiv ℝ f y w) x =
      fderiv ℝ (applySystem v a f) x w +
        ∑ i, (-fderiv ℝ (a i) x w) (fderiv ℝ f x (v i)) := by
  have hd := fun i => contDiffOn_fderiv_apply hU hf (v i)
  rw [show applySystem v a f = fun y => ∑ i, a i y (fderiv ℝ f y (v i)) from rfl,
    fderiv_fun_sum fun i _ => ((((ha i).clm_apply (hd i))).differentiableOn
      (by simp)).differentiableAt (hU.mem_nhds hx)]
  simp only [FunLike.coe_sum, Finset.sum_apply, applySystem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_clm_apply_on hU (ha i) (hd i) hx, fderiv_fderiv_apply_comm hU hf hx (v i) w]
  simp

namespace IsDiracSystemOn

variable (h : IsDiracSystemOn v a g U)
include h

/-- The first step: functions and images bounded in square mean give bounded derivatives. -/
theorem isBddSobolev_one {u : α → E → F} (hu : IsBddSobolev μ v U 0 u)
    (hf : IsLocBdd μ 2 U fun n => applySystem v a (u n)) : IsBddSobolev μ v U 1 u := by
  refine ⟨hu, fun i => ⟨fun n => contDiffOn_fderiv_apply h.isOpen (hu.1 n) _,
    fun n => (contDiffOn_fderiv_apply h.isOpen (hu.1 n) _).continuousOn, fun K hK hKU => ?_⟩⟩
  obtain ⟨χ, hχ, hχs, hχU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK h.isOpen hKU
  set K' := tsupport χ
  have hK' : IsCompact K' := hχs
  obtain ⟨C, hC0, hgard⟩ := exists_sum_integral_sq_le_on (μ := μ) h.isOpen hK' hχU v h.contDiffOn
    h.contDiffOn_form h.symm h.pos
  have hzero : IsLocBdd μ 2 U fun n x =>
      χ x • applySystem v a (u n) x + (∑ i, fderiv ℝ χ x (v i) • a i x) (u n x) := by
    refine ((hf.clm_apply (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.continuous.continuousOn.smul continuousOn_const)).congr fun n x _ => by simp).add ?_
    exact hu.2.clm_apply (continuousOn_finsetSum _ fun i _ =>
      (contDiff_fderiv_apply hχ _).continuous.continuousOn.smul (h.contDiffOn i).continuousOn)
  obtain ⟨A, hA⟩ := hzero.2 K' hK' hχU
  obtain ⟨B, hB⟩ := ((hu.2.clm_apply (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
    (hχ.continuous.continuousOn.smul continuousOn_const)).congr (w := fun n x => χ x • u n x)
      fun n x _ => by simp).2 K' hK' hχU
  refine ⟨C * (A + B), fun n => ?_⟩
  have hsm : ContDiff ℝ ∞ fun x => χ x • u n x :=
    contDiff_smul_of_contDiffOn h.isOpen hχ hχU (hu.1 n)
  have hts : tsupport (fun x => χ x • u n x) ⊆ K' := tsupport_smul_subset_left χ (u n)
  have hG := hgard _ (hsm.of_le (WithTop.coe_le_coe.2 le_top)) hts
  have hoff : ∀ x ∉ K', fderiv ℝ (fun y => χ y • u n y) x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun hm => hx (hts hm)
  have hint : ∀ j, Integrable (fun x => ‖fderiv ℝ (fun y => χ y • u n y) x (v j)‖ ^ 2) μ :=
    fun j => ((contDiff_fderiv_apply hsm _).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK' fun x hx => by simp [hoff x hx])
  calc ∫ x in K, ‖fderiv ℝ (u n) x (v i)‖ ^ 2 ∂μ
      = ∫ x in K, ‖fderiv ℝ (fun y => χ y • u n y) x (v i)‖ ^ 2 ∂μ :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by
          have he : (fun y => χ y • u n y) =ᶠ[𝓝 x] u n :=
            Filter.eventually_of_mem (hW.mem_nhds (hKW hx)) fun y hy => by simp [hW1 y hy]
          simp only [he.fderiv_eq]
    _ ≤ ∫ x, ‖fderiv ℝ (fun y => χ y • u n y) x (v i)‖ ^ 2 ∂μ :=
        setIntegral_le_integral (hint i) (ae_of_all _ fun x => by positivity)
    _ ≤ ∑ j, ∫ x, ‖fderiv ℝ (fun y => χ y • u n y) x (v j)‖ ^ 2 ∂μ :=
        Finset.single_le_sum (f := fun j => ∫ x, ‖fderiv ℝ (fun y => χ y • u n y) x (v j)‖ ^ 2 ∂μ)
          (fun j _ => integral_nonneg fun x => by positivity) (Finset.mem_univ i)
    _ ≤ C * (A + B) := by
        refine hG.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC0)
        · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx => by
            simp [hoff x hx]]
          refine le_of_eq_of_le (setIntegral_congr_fun hK'.measurableSet fun x _ => ?_) (hA n)
          simp only [← applySystem_smul h.isOpen hχ hχU (hu.1 n) x]
          rfl
        · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport hx]]
          exact hB n

/-- The interior estimate: a family bounded to order `k` whose images are bounded to order `k`
is bounded to order `k + 1`. -/
theorem isBddSobolev_succ {k : ℕ} {u : α → E → F} (hu : IsBddSobolev μ v U k u)
    (hf : IsBddSobolev μ v U k fun n => applySystem v a (u n)) :
    IsBddSobolev μ v U (k + 1) u := by
  induction k generalizing u with
  | zero => exact h.isBddSobolev_one hu hf.2
  | succ k ih =>
    have h1 := ih hu.of_succ hf.of_succ
    refine ⟨hu.1, fun l => ih (h1.deriv l) ?_⟩
    refine ((hf.deriv l).add h.isOpen (IsBddSobolev.sum h.isOpen Finset.univ fun i _ =>
      (h1.deriv i).clm_apply h.isOpen (contDiffOn_fderiv_apply h.isOpen (h.contDiffOn i) (v l)).neg)
      ).congr h.isOpen fun n x hx => ?_
    exact (applySystem_fderiv h.isOpen h.contDiffOn (hu.contDiffOn n) hx (v l)).symm

end IsDiracSystemOn

end DiracSystem
