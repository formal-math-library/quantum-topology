import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# General position of immersed surfaces under linear perturbations

Let `f : ℝⁿ → W` be smooth and perturb it by the linear map which sends the standard basis to a
tuple `A` of vectors of `W`. If `dim W ≥ 2 n`, almost every perturbation is an immersion; if
`dim W = 2 n`, almost every perturbation crosses itself transversally at every double point, and
then it has only finitely many double points on each compact set. For `n = 2` and `dim W = 4`
this is the general position used for immersed discs and spheres in four-manifolds.
-/

open Set Filter MeasureTheory Function Module
open scoped ContDiff Topology

namespace DiscEmbedding

variable {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- The range of a differentiable map from a space of smaller dimension is null. -/
theorem measure_range_eq_zero_of_finrank_lt [FiniteDimensional ℝ P] [FiniteDimensional ℝ T]
    (μ : Measure T) [μ.IsAddHaarMeasure] {g : P → T} (hg : Differentiable ℝ g)
    (h : finrank ℝ P < finrank ℝ T) : μ (range g) = 0 := by
  obtain ⟨j, hj⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := P) (M' := T)).1 h.le
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hsurj : Surjective L := fun p => ⟨j p, congrArg (fun φ => φ p) hL⟩
  set L' : T →L[ℝ] P := LinearMap.toContinuousLinearMap L with hL'
  obtain ⟨t, ht, ht0⟩ := L.ker.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt h)
  rw [LinearMap.mem_ker] at ht
  rw [← hsurj.range_comp g, ← image_univ]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun x => (fderiv ℝ g (L' x)).comp L')
    (fun x _ => ((hg _).hasFDerivAt.comp x L'.hasFDerivAt).hasFDerivWithinAt) fun x _ => ?_
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 ?_
  rw [Submodule.ne_bot_iff]
  refine ⟨t, ?_, ht0⟩
  rw [LinearMap.mem_ker]
  show fderiv ℝ g (L' x) (L' t) = 0
  rw [show L' t = 0 from ht, map_zero]

/-- Almost every point is a regular value of a map between spaces of equal dimension on an open
set: the differential at each of its preimages is injective. -/
theorem ae_forall_injective_fderiv [FiniteDimensional ℝ P] [FiniteDimensional ℝ T]
    (μ : Measure T) [μ.IsAddHaarMeasure] {Φ : P → T} {S : Set P} (hS : IsOpen S)
    (hΦ : DifferentiableOn ℝ Φ S) (h : finrank ℝ P = finrank ℝ T) :
    ∀ᵐ A ∂μ, ∀ p ∈ S, Φ p = A → Injective (fderiv ℝ Φ p) := by
  set e : T ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq h.symm with he
  have hnull : μ ((Φ ∘ e) '' {x | e x ∈ S ∧ ¬ Injective (fderiv ℝ Φ (e x))}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => (fderiv ℝ Φ (e x)).comp (e : T →L[ℝ] P))
      (fun x hx => (((hΦ.differentiableAt (hS.mem_nhds hx.1)).hasFDerivAt).comp x
        e.hasFDerivAt).hasFDerivWithinAt) fun x hx => ?_
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hbot => hx.2 fun u v huv => ?_
    have := LinearMap.ker_eq_bot.1 hbot (a₁ := e.symm u) (a₂ := e.symm v) (by simpa using huv)
    simpa using this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with A hA p hp hpA
  by_contra hinj
  exact hA ⟨e.symm p, by simp [hp, hinj], by simp [hpA]⟩

variable {k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace (Fin (k + 1) → W)] [BorelSpace (Fin (k + 1) → W)]

/-- The perturbation of `f` by the linear map with columns `A`. -/
def perturb {n : ℕ} (f : (Fin n → ℝ) → W) (A : Fin n → W) (x : Fin n → ℝ) : W :=
  f x + ∑ j, x j • A j

omit [FiniteDimensional ℝ W] [MeasurableSpace (Fin (k + 1) → W)]
  [BorelSpace (Fin (k + 1) → W)] in
/-- The differential of a perturbation. -/
theorem hasFDerivAt_perturb {n : ℕ} {f : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (A : Fin n → W) :
    HasFDerivAt (perturb f A) (fderiv ℝ f x +
      ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight (A j)) x := by
  refine hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ => ?_)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.smul_const
    (A j)

omit [FiniteDimensional ℝ W] [MeasurableSpace (Fin (k + 1) → W)]
  [BorelSpace (Fin (k + 1) → W)] in
/-- The differential of a perturbation, applied to a vector. -/
theorem fderiv_perturb_apply {n : ℕ} {f : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (A : Fin n → W) (v : Fin n → ℝ) :
    fderiv ℝ (perturb f A) x v = fderiv ℝ f x v + ∑ j, v j • A j := by
  simp [(hasFDerivAt_perturb hf A).fderiv]

/-- **Generic immersion.** If `dim W ≥ 2 (k + 1)`, almost every linear perturbation of a smooth
map `ℝ^(k+1) → W` has injective differential at every point. -/
theorem ae_injective_fderiv_perturb (μ : Measure (Fin (k + 1) → W)) [μ.IsAddHaarMeasure]
    {f : (Fin (k + 1) → ℝ) → W} (hf : ContDiff ℝ 2 f) (hdim : 2 * (k + 1) ≤ finrank ℝ W) :
    ∀ᵐ A ∂μ, ∀ x, Injective (fderiv ℝ (perturb f A) x) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  set vec : Fin (k + 1) → (Fin k → ℝ) → Fin (k + 1) → ℝ := fun i v => i.insertNth 1 v with hvec
  have hvecd : ∀ i, Differentiable ℝ (vec i) := fun i => by
    refine differentiable_pi.2 fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · simp [hvec]
    · simpa [hvec] using differentiable_apply l
  set Ψ : Fin (k + 1) → ((Fin (k + 1) → ℝ) × (Fin k → ℝ) × (Fin k → W)) → Fin (k + 1) → W :=
    fun i p => i.insertNth (-(fderiv ℝ f p.1 (vec i p.2.1) + ∑ j, p.2.1 j • p.2.2 j)) p.2.2
    with hΨ
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => by
    refine differentiable_pi.2 fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · simp only [hΨ, Fin.insertNth_apply_same]
      exact ((((hdf.differentiable (by norm_num)).comp differentiable_fst).clm_apply
        ((hvecd _).comp (differentiable_fst.comp differentiable_snd))).add
        (Differentiable.fun_sum fun l _ => by fun_prop)).neg
    · simp only [hΨ, Fin.insertNth_apply_succAbove]
      fun_prop
  have hnull : ∀ i, μ (range (Ψ i)) = 0 := fun i =>
    measure_range_eq_zero_of_finrank_lt μ (hΨd i) (by
      simp only [finrank_prod, finrank_fintype_fun_eq_card, Module.finrank_pi_fintype,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      nlinarith)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hnull)] with A hA x
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine hA (mem_iUnion.2 ⟨i,
    ⟨(x, fun j => v (i.succAbove j) / v i, fun j => A (i.succAbove j)), ?_⟩⟩)
  have hw : vec i (fun j => v (i.succAbove j) / v i) = (v i)⁻¹ • v := by
    simp only [hvec, Fin.insertNth_eq_iff]
    exact ⟨by simp [hi], funext fun j => by simp [Fin.removeNth, div_eq_inv_mul]⟩
  simp only [hΨ, Fin.insertNth_eq_iff]
  refine ⟨?_, funext fun j => rfl⟩
  rw [fderiv_perturb_apply (hf.differentiable (by norm_num) x),
    Fin.sum_univ_succAbove _ i] at hv
  rw [hw, map_smul, neg_eq_iff_add_eq_zero]
  calc (v i)⁻¹ • fderiv ℝ f x v + ∑ j, (v (i.succAbove j) / v i) • A (i.succAbove j) + A i
      = (v i)⁻¹ • (fderiv ℝ f x v +
          (v i • A i + ∑ j, v (i.succAbove j) • A (i.succAbove j))) := by
        simp only [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hi, one_smul,
          div_eq_inv_mul]
        abel
    _ = 0 := by rw [hv, smul_zero]

end DiscEmbedding
