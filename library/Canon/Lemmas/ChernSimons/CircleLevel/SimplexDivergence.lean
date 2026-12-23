/-
The fundamental theorem of calculus along a coordinate of the affine simplex.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.ChernSimons.CircleLevel.AffineFace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The divergence theorem on the affine simplex

In every dimension the integral of a partial derivative over the affine simplex is the difference
of the integrals over the slanted face and over the face where the coordinate vanishes.

## Main results

* `CircleLevel.setIntegral_affMap_perm`: permutations of the vertices keep integrals.
* `CircleLevel.setIntegral_fderiv`: the formula.
-/

open MeasureTheory Set Manifold
open scoped ContDiff Topology

noncomputable section

namespace CircleLevel

variable {n : ℕ}

/-- The affine simplex has positive finite volume. -/
theorem volume_affineSimplex_ne_zero (n : ℕ) :
    volume (affineSimplex n) ≠ 0 ∧ volume (affineSimplex n) ≠ ⊤ :=
  ⟨fun h => ((isOpen_interior.measure_pos volume (AffineSimplex.interior_nonempty n)).trans_le
      (measure_mono interior_subset)).ne' h,
    (AffineSimplex.isCompact n).measure_lt_top.ne⟩

/-- An affine map of a permutation of the vertices maps the simplex onto itself. -/
theorem image_affMap_perm (π : Equiv.Perm (Fin (n + 1))) :
    affMap π '' affineSimplex n = affineSimplex n := by
  refine Subset.antisymm (fun _ ⟨x, hx, e⟩ => e ▸ affMap_mem _ hx) fun y hy =>
    ⟨affMap π.symm y, affMap_mem _ hy, ?_⟩
  rw [affMap_affMap, Equiv.self_comp_symm, affMap, FunOnFinite.linearMap_id]
  simp [bary]

/-- An affine map of a permutation of the vertices is injective. -/
theorem affMap_perm_injective (π : Equiv.Perm (Fin (n + 1))) : Function.Injective (affMap π) :=
  Function.LeftInverse.injective (g := affMap π.symm) fun x => by
    rw [affMap_affMap, Equiv.symm_comp_self, affMap, FunOnFinite.linearMap_id]
    simp [bary]

/-- A permutation of the vertices keeps integrals over the simplex. -/
theorem setIntegral_affMap_perm (π : Equiv.Perm (Fin (n + 1))) (h : (Fin n → ℝ) → ℝ) :
    ∫ a in affineSimplex n, h (affMap π a) = ∫ a in affineSimplex n, h a := by
  have hm : MeasurableSet (affineSimplex n) := (AffineSimplex.isClosed n).measurableSet
  have hd : ∀ x ∈ affineSimplex n,
      HasFDerivWithinAt (affMap π) (affLin (π : Fin (n + 1) → Fin (n + 1))) (affineSimplex n) x :=
    fun x _ => (hasFDerivAt_affMap _ x).hasFDerivWithinAt
  have key := fun F : (Fin n → ℝ) → ℝ => integral_image_eq_integral_abs_det_fderiv_smul volume hm hd
    (affMap_perm_injective π).injOn F
  have h1 := key fun _ => 1
  simp only [image_affMap_perm, setIntegral_const, smul_eq_mul, mul_one] at h1
  obtain ⟨hv, hv'⟩ := volume_affineSimplex_ne_zero n
  have hr : volume.real (affineSimplex n) ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hv, hv'⟩
  have hdet : |(affLin (π : Fin (n + 1) → Fin (n + 1))).det| = 1 :=
    mul_left_cancel₀ hr (h1.symm.trans (mul_one _).symm)
  have h2 := key h
  simp only [image_affMap_perm, hdet, one_smul] at h2
  exact h2.symm

/-- The face map of the `i`-th face inserts a zero in the place `i` of barycentric coordinates. -/
theorem linearMap_succAbove (i : Fin (n + 2)) (y : Fin (n + 1) → ℝ) :
    FunOnFinite.linearMap ℝ ℝ i.succAbove y = i.insertNth 0 y := by
  funext l
  rw [FunOnFinite.linearMap_apply_apply]
  induction l using Fin.succAboveCases i with
  | x => simp [Fin.succAbove_ne]
  | p l => simp [Finset.sum_filter]

/-- The slanted face. -/
theorem affMap_succAbove_zero (a : Fin n → ℝ) :
    affMap (0 : Fin (n + 2)).succAbove a = bary a := by
  rw [affMap, linearMap_succAbove, Fin.insertNth_zero']
  rfl

/-- The face where a coordinate vanishes. -/
theorem affMap_succAbove_succ (j : Fin (n + 1)) (a : Fin n → ℝ) :
    affMap j.succ.succAbove a = j.insertNth 0 a := by
  rw [affMap, linearMap_succAbove]
  funext l
  induction l using Fin.succAboveCases j with
  | x => simp [Fin.tail]
  | p l =>
    rw [Fin.tail, show (j.succAbove l).succ = j.succ.succAbove l.succ from
      (Fin.succ_succAbove_succ j l).symm]
    simp [bary]

/-- The point with coordinate `t` inserted in place `j` lies in the simplex exactly when `a` does
and `t` is between `0` and what is left. -/
theorem insertNth_mem_iff (j : Fin (n + 1)) (t : ℝ) (a : Fin n → ℝ) :
    j.insertNth t a ∈ affineSimplex (n + 1) ↔
      a ∈ affineSimplex n ∧ t ∈ Icc 0 (1 - ∑ l, a l) := by
  simp only [affineSimplex, mem_ofPred_eq, mem_Icc, Fin.sum_univ_succAbove _ j,
    Fin.forall_iff_succAbove j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, by linarith⟩, h1, by linarith⟩
  · rintro ⟨⟨h1, -⟩, h3, h4⟩
    exact ⟨⟨h3, h1⟩, by linarith⟩

/-- Integration over the simplex, one coordinate first. -/
theorem setIntegral_succ_eq (j : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F (affineSimplex (n + 1))) :
    ∫ y in affineSimplex (n + 1), F y =
      ∫ a in affineSimplex n, ∫ t in (0 : ℝ)..(1 - ∑ l, a l), F (j.insertNth t a) := by
  have hint : Integrable ((affineSimplex (n + 1)).indicator F) :=
    (hF.integrableOn_compact (AffineSimplex.isCompact _)).integrable_indicator
      (AffineSimplex.isClosed _).measurableSet
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm
  have hint' : Integrable (fun q : ℝ × (Fin n → ℝ) =>
      (affineSimplex (n + 1)).indicator F (j.insertNth q.1 q.2)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint
  have h0 : ∫ y, (affineSimplex (n + 1)).indicator F y =
      ∫ q : ℝ × (Fin n → ℝ), (affineSimplex (n + 1)).indicator F (j.insertNth q.1 q.2) :=
    (hmp.integral_comp' (fun y => (affineSimplex (n + 1)).indicator F y)).symm
  have hcl : MeasurableSet (affineSimplex n) := (AffineSimplex.isClosed n).measurableSet
  rw [← integral_indicator (s := affineSimplex (n + 1)) (AffineSimplex.isClosed _).measurableSet,
    h0, Measure.volume_eq_prod, integral_prod_symm _ hint', ← integral_indicator hcl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ affineSimplex n
  · have hle : (0 : ℝ) ≤ 1 - ∑ l, a l := by linarith [ha.2]
    have e : (fun t => (affineSimplex (n + 1)).indicator F (j.insertNth t a)) =
        (Icc 0 (1 - ∑ l, a l)).indicator fun t => F (j.insertNth t a) := by
      funext t
      by_cases ht : t ∈ Icc 0 (1 - ∑ l, a l)
      · rw [indicator_of_mem ht, indicator_of_mem ((insertNth_mem_iff j t a).2 ⟨ha, ht⟩)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h => ht ((insertNth_mem_iff j t a).1 h).2]
    rw [indicator_of_mem ha]
    simp only [e]
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hle,
      integral_Icc_eq_integral_Ioc]
  · rw [indicator_of_notMem ha]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    exact indicator_of_notMem (fun h => ha ((insertNth_mem_iff j t a).1 h).1) _

/-- The slanted face read with a coordinate solved for the others. -/
theorem setIntegral_insertNth_slanted (j : Fin (n + 1)) (h : (Fin (n + 1) → ℝ) → ℝ) :
    ∫ a in affineSimplex n, h (j.insertNth (1 - ∑ l, a l) a) =
      ∫ a in affineSimplex n, h (bary a) := by
  let π : Equiv.Perm (Fin (n + 1)) := (finSuccEquiv' 0).trans (finSuccEquiv' j).symm
  have hπ : ∀ a : Fin n → ℝ, bary (affMap π a) = j.insertNth (1 - ∑ l, a l) a := fun a => by
    funext l
    rw [bary_affMap, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
    have h0 : π 0 = j := by simp [π]
    have hs : ∀ i : Fin n, π i.succ = j.succAbove i := fun i => by
      simp [π, finSuccEquiv'_above]
    simp only [h0, hs]
    induction l using Fin.succAboveCases j with
    | x => simp [bary, Fin.succAbove_ne]
    | p l => simp [bary, (Fin.succAbove_ne j l).symm]
  rw [← setIntegral_affMap_perm π fun a => h (bary a)]
  simp only [hπ]

/-- **The fundamental theorem of calculus on the simplex**: the integral of a partial derivative
is the integral over the slanted face less that over the face where the coordinate vanishes. -/
theorem setIntegral_fderiv (j : Fin (n + 1)) {h : (Fin (n + 1) → ℝ) → ℝ} (hh : ContDiff ℝ 1 h) :
    ∫ y in affineSimplex (n + 1), fderiv ℝ h y (Pi.single j 1) =
      (∫ a in affineSimplex n, h (affMap (0 : Fin (n + 2)).succAbove a)) -
        ∫ a in affineSimplex n, h (affMap j.succ.succAbove a) := by
  simp only [affMap_succAbove_zero, affMap_succAbove_succ]
  have hd : Continuous fun y => fderiv ℝ h y (Pi.single j 1) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [setIntegral_succ_eq j hd.continuousOn]
  have hins : ∀ s : (Fin n → ℝ) → ℝ, Continuous s →
      IntegrableOn (fun a => h (j.insertNth (s a) a)) (affineSimplex n) := fun s hs =>
    (hh.continuous.comp (continuous_pi fun i => by
      induction i using Fin.succAboveCases j with
      | x => simpa using hs
      | p l => simpa using continuous_apply l)).continuousOn.integrableOn_compact
        (AffineSimplex.isCompact n)
  have key : ∀ a : Fin n → ℝ, ∫ t in (0 : ℝ)..(1 - ∑ l, a l),
      fderiv ℝ h (j.insertNth t a) (Pi.single j 1) =
        h (j.insertNth (1 - ∑ l, a l) a) - h (j.insertNth 0 a) := by
    intro a
    have hc : ∀ t : ℝ, HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s a)
        (Pi.single j 1) t := fun t => hasDerivAt_pi.2 fun i => by
      induction i using Fin.succAboveCases j with
      | x => simpa using hasDerivAt_id' t
      | p l => simpa [Pi.single_eq_of_ne (Fin.succAbove_ne j l)] using hasDerivAt_const t (a l)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => h (j.insertNth t a))
      (fun t _ => ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hc t)) ?_
    exact (hd.comp (continuous_pi fun i => by
      induction i using Fin.succAboveCases j with
      | x => simpa using continuous_id'
      | p l => simpa using continuous_const)).intervalIntegrable _ _
  rw [setIntegral_congr_fun (s := affineSimplex n) (AffineSimplex.isClosed n).measurableSet fun a
      _ => key a,
    integral_sub (hins (fun a => 1 - ∑ l, a l)
      (continuous_const.sub (continuous_finsetSum _ fun l _ => continuous_apply l)))
    (hins (fun _ => 0) continuous_const), setIntegral_insertNth_slanted]

end CircleLevel
