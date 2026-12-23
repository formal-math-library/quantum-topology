/-
The mixed interval has one propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# The propagator of the mixed interval

The interval with the `A`-representation at `0` and the `B`-representation at `1` has no cohomology,
so a propagator is a closed function of two distinct points.  It is constant on each side of the
diagonal, and the values are those of the step `H (x - y)`.

## Main results

* `BVBFV.IntervalPropagator.eq_of_isClosed`: closed functions of two distinct points.
* `BVBFV.IntervalPropagator.propagator_eq_step`: the propagator.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalPropagator

open Manifold IntervalForms IntervalModel

/-- A point of the segment between two points of the interval. -/
def between (x y t : unitInterval) : unitInterval :=
  ⟨(1 - t) * x + t * y, by
    simpa using (convex_Icc (0 : ℝ) 1) x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩

/-- It depends smoothly on the parameter. -/
theorem contMDiff_between (x y : unitInterval) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (between x y) := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : unitInterval => (1 - (t : ℝ)) * x + t * y :=
    ((contMDiff_const.sub contMDiff_subtypeVal_Icc).mul contMDiff_const).add
      (contMDiff_subtypeVal_Icc.mul contMDiff_const)
  exact contMDiff_iff_comp_subtypeVal_Icc.2 ⟨h.continuous.subtype_mk _, h⟩

/-- **A closed function of two distinct points is constant on each side of the diagonal.** -/
theorem eq_of_isClosed {s : Set Ends} {η : (interval s).PairForm 0}
    (hη : IsSmoothOnTwoPoints (interval s) η)
    (hd : ∀ x : (interval s).M × (interval s).M, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) η x = 0)
    (x y : unitInterval × unitInterval) (h : 0 < ((x.1 : ℝ) - x.2) * (y.1 - y.2)) :
    η x ![] = η y ![] := by
  let γ : unitInterval → (interval s).M × (interval s).M := fun t =>
    (between x.1 y.1 t, between x.2 y.2 t)
  have hγ : ∀ t, (γ t).1 ≠ (γ t).2 := fun t e => by
    have e' : (1 - (t : ℝ)) * x.1 + t * y.1 = (1 - t) * x.2 + t * y.2 := congrArg Subtype.val e
    have e1 : (1 - (t : ℝ)) * (x.1 - x.2) + t * (y.1 - y.2) = 0 := by linarith
    have h0 := t.2.1
    have h1 := sub_nonneg.2 t.2.2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases h0.eq_or_lt with h0 | h0 <;> nlinarith
  have hs : IsSmoothFormOn ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) {z | z.1 ≠ z.2} η := fun z hz =>
    hη.contDiffWithinAt z hz
  have hc : ∀ t ∈ (univ : Set unitInterval),
      ContMDiffAt (𝓡∂ 1) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) ∞ γ t := fun t _ =>
    ((contMDiff_between _ _).prodMk (contMDiff_between _ _)).contMDiffAt
  have h1 := eq_of_extDeriv_eq_zero
    (hs.pullback isOpen_univ hc fun t _ => hγ t).isSmoothForm (funext fun t => by
      rw [hs.extDeriv_pullback isOpen_univ hc (fun t _ => hγ t) (mem_univ t)]
      ext v
      show Manifold.extDeriv _ η (γ t) _ = 0
      rw [hd _ (hγ t)]
      rfl) (0 : unitInterval) 1
  have h2 : η (γ 0) ![] = η (γ 1) ![] := by
    exact (congrArg (η (γ 0)) (Subsingleton.elim _ _)).trans
      (h1.trans (congrArg (η (γ 1)) (Subsingleton.elim _ _)))
  rwa [show γ 0 = x from Prod.ext (Subtype.ext (by simp [γ, between]))
      (Subtype.ext (by simp [γ, between])),
    show γ 1 = y from Prod.ext (Subtype.ext (by simp [γ, between]))
      (Subtype.ext (by simp [γ, between]))] at h2

/-- **The mixed interval has one propagator**, the step at the diagonal. -/
theorem propagator_eq_step (f : GaugeFixing (interval leftEnd))
    (x : (interval leftEnd).M × (interval leftEnd).M) (hx : x.1 ≠ x.2) :
    f.propagator x = mixedGauge.propagator x := by
  obtain ⟨hs, hA, -, ⟨r, eA, eB, -, hd⟩, hlim⟩ := f.isPropagator
  have hd' : ∀ x : (interval leftEnd).M × (interval leftEnd).M, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) f.propagator x = 0 := fun x hx => by
    ext w
    refine (hd x hx w).trans (Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun i _ => ?_))
    exact absurd (@Subsingleton.elim _ (subsingleton_left p).1 (eA p i) 0) ((eA p).ne_zero i)
  have h0 : f.propagator ((0 : unitInterval), (1 : unitInterval)) ![] = 0 :=
    (congrArg (f.propagator ((0 : unitInterval), (1 : unitInterval)))
      (Subsingleton.elim _ _)).trans (hA (Sum.inl 0 : Ends) ⟨0, rfl⟩ (1 : unitInterval)
        (zero_ne_one (α := unitInterval)) ![] ![])
  have hlow : ∀ x : unitInterval × unitInterval, (x.1 : ℝ) < x.2 → f.propagator x ![] = 0 :=
    fun x hx => (eq_of_isClosed hs hd' x (0, 1) (by simpa using hx)).trans h0
  have hhigh : ∀ x : unitInterval × unitInterval, (x.2 : ℝ) < x.1 → f.propagator x ![] = 1 := by
    intro x hx
    let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hm : (0 : ℝ) < m ∧ (m : ℝ) < 1 := by norm_num [m]
    have hy : (𝓡∂ (0 + 1)).IsInteriorPoint (show (interval leftEnd).M from m) :=
      Icc_isInteriorPoint_interior hm
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hlim _ hy)
    filter_upwards [eventually_spherePair hy northPoint, eventually_spherePair hy southPoint,
      self_mem_nhdsWithin] with r hn hs' hr
    have hr0 : (0 : ℝ) < r := hr
    rw [chartSign_eq_one hy, one_mul, integral_sphereZero]
    simp only [northPoint, southPoint, PiLp.single_eq_same, PiLp.neg_apply, mul_one,
      mul_neg] at hn hs'
    have e1 := eq_of_isClosed hs hd' x (spherePair (interval leftEnd) m r northPoint)
      (mul_pos (sub_pos.2 hx) (sub_pos.2 (lt_of_lt_of_eq (lt_add_of_pos_right _ hr0) hn.symm)))
    have e2 := hlow (spherePair (interval leftEnd) m r southPoint)
      (lt_of_eq_of_lt hs' (add_lt_of_neg_right _ (neg_neg_of_pos hr0)))
    refine (e1.trans (sub_zero _).symm).trans (congrArg₂ (· - ·) ?_ (e2.symm.trans ?_))
    · exact congrArg (f.propagator (spherePair (interval leftEnd) m r northPoint))
        (Subsingleton.elim _ _)
    · exact congrArg (f.propagator (spherePair (interval leftEnd) m r southPoint))
        (Subsingleton.elim _ _)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  obtain ⟨a, b⟩ := x
  have hab : ((show unitInterval from a) : ℝ) ≠ (show unitInterval from b) :=
    fun e => hx (Subtype.ext e)
  rcases lt_or_gt_of_ne hab with h | h
  · refine (hlow (a, b) h).trans (Eq.symm ?_)
    show stepAffine 0 0 0 (a, b) = 0
    simp [stepAffine, not_lt.2 h.le]
  · refine (hhigh (a, b) h).trans (Eq.symm ?_)
    show stepAffine 0 0 0 (a, b) = 1
    simp [stepAffine, h]

end BVBFV.IntervalPropagator

end
