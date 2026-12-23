/-
Spaces of smooth orbifold forms have Sobolev completions of every index.
-/
import Canon.InstantonFloer.DeformationOperator.Witnesses.Estimates
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Existence of the Sobolev completions

If the complement of the surface has finite volume, the squared Sobolev norm of every index is a
quadratic form on the smooth orbifold forms, positive on the nonzero ones.  So every space of
smooth forms has a completion.

## Main results

* `InstantonFloer.ConeBundle.exists_isNormCompletion`: the completions.
* `InstantonFloer.ConeBundle.eq_zero_of_sobolevNormSq_eq_zero`: forms of norm zero vanish.
-/

open Matrix Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

universe u

namespace InstantonFloer

/-- A real vector space with a nonnegative quadratic form has a Hilbert space completion. -/
theorem exists_completion {V : Type u} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (hQ : ∀ v, 0 ≤ Q v) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : V →ₗ[ℝ] H), DenseRange e ∧ ∀ v, ‖e v‖ ^ 2 = Q v := by
  let core : PreInnerProductSpace.Core ℝ V :=
    { inner := fun a b => QuadraticMap.polar Q a b / 2
      conj_inner_symm := fun a b => by simp [QuadraticMap.polar_comm]
      re_inner_nonneg := fun a => by simpa using hQ a
      add_left := fun a b c => by rw [QuadraticMap.polar_add_left, add_div]
      smul_left := fun a b t => by simp [QuadraticMap.polar_smul_left, mul_div_assoc] }
  let _ : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core
  refine ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance,
    UniformSpace.Completion.toComplₗᵢ.toLinearMap, UniformSpace.Completion.denseRange_coe,
    fun v => ?_⟩
  have h : inner ℝ v v = Q v := by
    change QuadraticMap.polar Q v v / 2 = Q v
    simp
  rw [← h, real_inner_self_eq_norm_sq]
  exact congrArg (· ^ 2) (UniformSpace.Completion.norm_coe v)

/-- The squared length of tensors is a quadratic form. -/
def lengthForm {q : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ) :
    QuadraticForm ℝ ((Fin q → Fin 4) → Fin 3 → ℝ) :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ ℝ
    (fun v w : (Fin q → Fin 4) → Fin 3 → ℝ => ∑ idx : Fin q → Fin 4, ∑ idx' : Fin q → Fin 4,
      (∏ s, g⁻¹ (idx s) (idx' s)) * (v idx ⬝ᵥ w idx'))
    (fun _ _ _ => by simp only [Pi.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum, mul_left_comm])
    (fun _ _ _ => by simp only [Pi.add_apply, dotProduct_add, mul_add, Finset.sum_add_distrib])
    fun _ _ _ => by
      simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  {B : ConeBundle X S} {p : ℕ} {N : Submodule ℝ (B.Index → TensorField p)}

/-- The energy density at a point off the surface is a quadratic form. -/
theorem exists_energyForm (hN : N ≤ B.forms p) (l : ℕ) {x : X} (hx : x ∉ S) :
    ∃ Q : QuadraticForm ℝ N, ∀ a : N, Q a = (B.energyDensity l a.1 x).toReal := by
  obtain ⟨i, r, hr, rfl⟩ := B.exists_rep x
  let L : N →ₗ[ℝ] (Fin (p + l) → Fin 4) → Fin 3 → ℝ := linearMapOfAddSMul
    (fun a => iterCovDeriv (B.metric i) (B.connection i) (a.1 i) l r) fun c a b =>
      iterCovDeriv_add_smul (B.isOpen_coverDomain i) (B.contDiffOn_metric i) (B.posDef_metric i)
        (B.contDiffOn_connection i) c (contDiffOn_form (hN a.2) i) (contDiffOn_form (hN b.2) i) l
        r hr
  refine ⟨(p.factorial : ℝ)⁻¹ • (lengthForm (B.metric i r)).comp L, fun a => ?_⟩
  rw [energyDensity_eq (hN a.2) l hr hx, chartEnergy, ENNReal.toReal_ofReal (div_nonneg
    (tensorLengthSq_nonneg (B.posDef_metric i r hr) _) (Nat.cast_nonneg _)), div_eq_inv_mul]
  rfl

/-- The energy density of a smooth form is bounded off the surface. -/
theorem exists_energyDensity_le {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ) :
    ∃ M : ℝ≥0, ∀ x ∉ S, B.energyDensity l a x ≤ M := by
  obtain ⟨F, i, K, hK, hcover⟩ := B.exists_finite_compact_cover
  choose M hM using fun t : F => (hK t t.2).1.exists_bound_of_continuousOn
    ((continuousOn_chartEnergy ha l (i t)).mono (hK t t.2).2)
  refine ⟨∑ t, (M t).toNNReal, fun x hx => ?_⟩
  obtain ⟨t, ht, r, hr, rfl⟩ := hcover x
  rw [energyDensity_eq ha l ((hK t ht).2 hr) hx]
  refine ENNReal.coe_le_coe.2 ((Real.toNNReal_le_toNNReal ((le_abs_self _).trans
    (hM ⟨t, ht⟩ r hr))).trans ?_)
  exact Finset.single_le_sum (f := fun t => (M t).toNNReal) (fun _ _ => zero_le)
    (Finset.mem_univ _)

/-- If the complement of the surface has finite volume, the squared Sobolev norm of every index is
a quadratic form on the smooth forms. -/
theorem exists_sobolevForm (hV : B.volume Sᶜ ≠ ⊤) (hN : N ≤ B.forms p) (k : ℕ) :
    ∃ Q : QuadraticForm ℝ N, (∀ a, 0 ≤ Q a) ∧
      ∀ a : N, ENNReal.ofReal (Q a) = B.sobolevNormSq k a.1 := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hS : MeasurableSet Sᶜ := B.isClosed_surface.measurableSet.compl
  let E : ℕ → N → X → ℝ := fun l a x => (B.energyDensity l a.1 x).toReal
  have hm : ∀ l (a : N), AEMeasurable (B.energyDensity l a.1) (B.volume.restrict Sᶜ) := fun l a =>
    aemeasurable_energyDensity (hN a.2) l
  have hint : ∀ l (a : N), IntegrableOn (E l a) Sᶜ B.volume := fun l a => by
    obtain ⟨M, hM⟩ := exists_energyDensity_le (hN a.2) l
    refine IntegrableOn.of_bound hV.lt_top (hm l a).ennreal_toReal.aestronglyMeasurable M
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe (hM x hx)
  have hpolar : ∀ l (a b : N), QuadraticMap.polar (fun a => ∫ x in Sᶜ, E l a x ∂B.volume) a b =
      ∫ x in Sᶜ, QuadraticMap.polar (fun a => E l a x) a b ∂B.volume := fun l a b =>
    ((integral_sub ((hint l (a + b)).sub (hint l a)) (hint l b)).trans
      (congrArg (· - _) (integral_sub (hint l (a + b)) (hint l a)))).symm
  have hpint : ∀ l (a b : N),
      IntegrableOn (fun x => QuadraticMap.polar (fun a => E l a x) a b) Sᶜ B.volume :=
    fun l a b => ((hint l (a + b)).sub (hint l a)).sub (hint l b)
  have hpt : ∀ l, ∀ x ∈ Sᶜ, ∃ Q : QuadraticForm ℝ N, ⇑Q = fun a => E l a x := fun l x hx =>
    (exists_energyForm hN l hx).imp fun Q hQ => funext hQ
  let Q : ℕ → QuadraticForm ℝ N := fun l => QuadraticMap.ofPolar
    (fun a => ∫ x in Sᶜ, E l a x ∂B.volume)
    (fun c a => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun hS fun x hx => ?_
      obtain ⟨q, hq⟩ := hpt l x hx
      simpa [hq] using q.map_smul c a)
    (fun a b c => by
      rw [hpolar, hpolar, hpolar, ← integral_add (hpint l a c) (hpint l b c)]
      refine setIntegral_congr_fun hS fun x hx => ?_
      obtain ⟨q, hq⟩ := hpt l x hx
      simpa [hq] using q.polar_add_left a b c)
    (fun t a b => by
      rw [hpolar, hpolar, smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun hS fun x hx => ?_
      obtain ⟨q, hq⟩ := hpt l x hx
      simpa [hq] using q.polar_smul_left t a b)
  have hQ : ∀ l a, 0 ≤ Q l a := fun l a => integral_nonneg fun x => ENNReal.toReal_nonneg
  have hsum : ∀ a, (∑ l ∈ Finset.range (k + 1), Q l) a = ∑ l ∈ Finset.range (k + 1), Q l a :=
    fun a => _root_.sum_apply _ _ _
  refine ⟨∑ l ∈ Finset.range (k + 1), Q l, fun a => ?_, fun a => ?_⟩
  · rw [hsum]
    exact Finset.sum_nonneg fun l _ => hQ l a
  · rw [hsum, ENNReal.ofReal_sum_of_nonneg fun l _ => hQ l a]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ENNReal.ofReal (∫ x in Sᶜ, E l a x ∂B.volume) = _
    rw [ofReal_integral_eq_lintegral_ofReal (hint l a)
      (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
    obtain ⟨M, hM⟩ := exists_energyDensity_le (hN a.2) l
    exact setLIntegral_congr_fun hS fun x hx =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x hx))

/-- If the complement of the surface has finite volume, every space of smooth forms has a Sobolev
completion of every index. -/
theorem exists_isNormCompletion (hV : B.volume Sᶜ ≠ ⊤) (hN : N ≤ B.forms p) (k : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : N →ₗ[ℝ] H), B.IsNormCompletion k N H e := by
  obtain ⟨Q, hQ, hQk⟩ := exists_sobolevForm hV hN k
  obtain ⟨H, h₁, h₂, h₃, e, he, h⟩ := exists_completion Q hQ
  exact ⟨H, h₁, h₂, h₃, e, he, fun a => by rw [h, hQk]⟩

/-- A smooth form of norm zero vanishes off the surface. -/
theorem eq_zero_of_sobolevNormSq_eq_zero {k : ℕ} {a : B.Index → TensorField p}
    (ha : a ∈ B.forms p) (h0 : B.sobolevNormSq k a = 0) {i : B.Index} {r : Coord}
    (hr : r ∈ B.coverDomain i) (hS : B.coverChart i r ∉ S) : a i r = 0 := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  by_contra hne
  let D := B.coverDomain i
  let V := (D ∩ B.coverChart i ⁻¹' Sᶜ) ∩ (D ∩ B.chartEnergy 0 a i ⁻¹' Ioi 0)
  have hVo : IsOpen V :=
    ((B.continuousOn_coverChart i).isOpen_inter_preimage (B.isOpen_coverDomain i)
      B.isClosed_surface.isOpen_compl).inter
    ((continuousOn_chartEnergy ha 0 i).isOpen_inter_preimage (B.isOpen_coverDomain i) isOpen_Ioi)
  have hrV : r ∈ V := ⟨⟨hr, hS⟩, hr, div_pos (tensorLengthSq_pos (B.posDef_metric i r hr) hne)
    (Nat.cast_pos.2 (Nat.factorial_pos p))⟩
  have h1 : ∫⁻ x in Sᶜ, B.energyDensity 0 a x ∂B.volume = 0 :=
    Finset.sum_eq_zero_iff.1 h0 0 (Finset.mem_range.2 (Nat.succ_pos k))
  rw [lintegral_eq_zero_iff' (aemeasurable_energyDensity ha 0)] at h1
  have h2 : B.volume (Sᶜ ∩ {x | B.energyDensity 0 a x ≠ 0}) = 0 := by
    have := (ae_restrict_iff' B.isClosed_surface.measurableSet.compl).1 h1
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 this)
    simpa using hx
  have hw : ContinuousOn (fun x => ENNReal.ofReal (√(B.metric i x).det / 2)) D :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((Real.continuous_sqrt.comp_continuousOn (contDiffOn_det (B.contDiffOn_metric i)).continuousOn
        ).div_const 2)
  have hD : MeasurableSet D := (B.isOpen_coverDomain i).measurableSet
  let μ : Measure Coord := MeasureTheory.volume
  have hac := withDensity_absolutelyContinuous (μ.restrict D)
    fun x => ENNReal.ofReal (√(B.metric i x).det / 2)
  have hac' := withDensity_absolutelyContinuous' (hw.aemeasurable (μ := μ) hD)
    ((ae_restrict_iff' hD).2
    (Eventually.of_forall fun x hx => (ENNReal.ofReal_pos.2 (div_pos (Real.sqrt_pos.2
      (B.posDef_metric i x hx).det_pos) two_pos)).ne'))
  have h3 : chartMeasure (B.coverChart i) D (B.metric i) ≤ B.volume :=
    le_iSup (fun i => chartMeasure (B.coverChart i) (B.coverDomain i) (B.metric i)) i
  have h4 := nonpos_iff_eq_zero.1 (((Measure.le_map_apply
    (((B.continuousOn_coverChart i).aemeasurable hD).mono_ac hac) _).trans (h3 _)).trans_eq h2)
  have hsub : V ⊆ B.coverChart i ⁻¹' (Sᶜ ∩ {x | B.energyDensity 0 a x ≠ 0}) := fun y hy => by
    refine ⟨hy.1.2, ?_⟩
    change B.energyDensity 0 a (B.coverChart i y) ≠ 0
    rw [energyDensity_eq ha 0 hy.1.1 hy.1.2]
    exact (ENNReal.ofReal_pos.2 hy.2.2).ne'
  have h5 := hac' (measure_mono_null hsub h4)
  rw [Measure.restrict_apply hVo.measurableSet,
    inter_eq_left.2 (inter_subset_left.trans inter_subset_left)] at h5
  exact (hVo.measure_pos _ ⟨r, hrV⟩).ne' h5

end ConeBundle

end InstantonFloer
