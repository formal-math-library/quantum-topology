/-
When the glued equation of a cover vanishes.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers

/-!
# Zeros of the glued equation

The glued equation of a cover is in each chart a weighted sum of the equations of the charts
through that point, moved by the frames of the values.  If each of these moved equations differs
from that of the chart by at most half its length, the sum vanishes exactly where all of them do.

## Main results

* `BorderedFloer.Strips.SourceCover.combineValue_eq_zero_iff`: the criterion for glued values.
* `BorderedFloer.Strips.SourceCover.gluedMap_eq_zero_of_forall`: its unconditional half for
  equations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {d : ℕ}
  (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
  {L L' : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : Fin C.size → TR.LeadCoeff d Q}
  {b : Fin C.size → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : Fin C.size → ℝ}

/-- A weighted sum of vectors that are at most half the length of `e` away from `e` is not zero
unless `e` is. -/
private theorem eq_zero_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ} (h0 : ∀ j, 0 ≤ w j)
    (h1 : ∑ j, w j = 1) {f : Fin n → Fin d → ℂ} {e : Fin d → ℂ}
    (hf : ∀ j, w j ≠ 0 → ‖f j - e‖ ≤ ‖e‖ / 2) (hsum : ∑ j, w j • f j = 0) : e = 0 := by
  have h : ‖∑ j, w j • (f j - e)‖ ≤ ‖e‖ / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖w j • (f j - e)‖ ≤ ∑ j, w j * (‖e‖ / 2) := Finset.sum_le_sum fun j _ => by
          rcases eq_or_ne (w j) 0 with h | h
          · simp [h]
          · rw [norm_smul, Real.norm_of_nonneg (h0 j)]
            exact mul_le_mul_of_nonneg_left (hf j h) (h0 j)
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  have he : ∑ j, w j • (f j - e) = -e := by
    simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, hsum]
  rw [he, norm_neg] at h
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg e])

include hv in
/-- Glued values in a chart are the sum of the moved values of the charts. -/
private theorem SourceCover.combineValue_ae_sum (hL' : C.IsFrame L') (hp' : p ≠ ⊤)
    {F : Fin C.size → Lp (Fin d → ℂ) p (volume.restrict strip)}
    {e : Fin C.size → ℝ × ℝ → Fin d → ℂ} (hF : ∀ j, F j =ᵐ[volume.restrict strip] e j)
    (i : Fin C.size) :
    combineValue (C.gluing hv hL') p F i =ᵐ[volume.restrict strip] fun x =>
      ∑ j, (C.gluing hv hL' i j).mult x (e j (holoMap (C.chartChange i j) x)) := by
  filter_upwards [coeFn_combineValue hp' (C.gluing hv hL') F i,
    ae_all_iff.2 fun j => (C.gluing hv hL' i j).ae_mult_comp (hF j)] with x hx hx'
  refine hx.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hx' j]
  simp only [SourceCover.gluing, C.transfer_map hv hL' C.isWeight_psi C.isWeight_psi]

include hv in
/-- If on every chart the values vanish almost everywhere where the cut-off function is not zero,
the glued values vanish. -/
theorem SourceCover.combineValue_eq_zero_of_forall (hL' : C.IsFrame L') (hp' : p ≠ ⊤)
    {F : Fin C.size → Lp (Fin d → ℂ) p (volume.restrict strip)}
    {e : Fin C.size → ℝ × ℝ → Fin d → ℂ} (hF : ∀ j, F j =ᵐ[volume.restrict strip] e j)
    (hall : ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (C.chart i).target →
      C.psi i ((C.chart i).invFun (toC x)) ≠ 0 → e i x = 0) :
    combineValue (C.gluing hv hL') p F = 0 := by
  classical
  set q := fun (i : Fin C.size) (x : ℝ × ℝ) => (C.chart i).invFun (toC x)
  have hval := fun i => C.combineValue_ae_sum hv hL' hp' hF i
  refine funext fun i => ?_
  have hg : ∀ j, e j =ᵐ[volume.restrict strip] fun y =>
      if toC y ∈ (C.chart j).target ∧ C.psi j (q j y) ≠ 0 then 0 else e j y := fun j => by
    filter_upwards [hall j] with y hy
    split_ifs with hy'
    · exact hy hy'.1 hy'.2
    · rfl
  have hterm : ∀ j, (fun x => (C.gluing hv hL' i j).mult x (e j (holoMap (C.chartChange i j) x)))
      =ᵐ[volume.restrict strip] fun _ => (0 : Fin d → ℂ) := fun j => by
    have h1 := (C.gluing hv hL' i j).ae_mult_comp (hg j)
    simp only [SourceCover.gluing, C.transfer_map hv hL' C.isWeight_psi C.isWeight_psi] at h1 ⊢
    filter_upwards [h1, ae_restrict_mem CR.measurableSet_strip] with x hx hxs
    rw [hx, C.transfer_mult hv hL' C.isWeight_psi C.isWeight_psi i j hxs]
    by_cases hxt : toC x ∈ (C.chart i).target
    · rw [chartField_of_mem _ _ hxt]
      by_cases hψ : C.psi j (q i x) = 0
      · simp only [SourceCover.field]
        rw [show C.psi j ((C.chart i).invFun (toC x)) = 0 from hψ]
        simp
      have hqi : q i x ∈ (C.chart i).source := (C.chart i).map_target' hxt
      have hqj := C.mem_source hqi (C.psi_subset j (subset_tsupport _ hψ))
      have hT : holoMap (C.chartChange i j) x =
          Complex.equivRealProdCLM ((C.chart j).toFun (q i x)) := by
        rw [← C.holoMap_chartChange hqi hqj, (C.chart i).right_inv' hxt]
        simp
      have hback : q j (holoMap (C.chartChange i j) x) = q i x := by
        simp only [q, hT, toC, ContinuousLinearEquiv.symm_apply_apply]
        exact (C.chart j).left_inv' hqj
      rw [if_pos]
      · exact map_zero _
      refine ⟨?_, by rw [hback]; exact hψ⟩
      simp only [hT, toC, ContinuousLinearEquiv.symm_apply_apply]
      exact (C.chart j).map_source' hqj
    · simp [chartField_of_notMem _ _ hxt]
  refine Lp.ext ((hval i).trans ?_)
  filter_upwards [ae_all_iff.2 hterm, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)]
    with x hx h0
  exact (Finset.sum_eq_zero fun j _ => hx j).trans h0.symm

include hv in
/-- **The criterion for values.**  If on the overlaps the values of two charts, moved by the frames
of the values, differ by at most half, the glued values vanish exactly when on every chart the
values vanish almost everywhere where the cut-off function is not zero. -/
theorem SourceCover.combineValue_eq_zero_iff (hL' : C.IsFrame L') (hp' : p ≠ ⊤)
    {F : Fin C.size → Lp (Fin d → ℂ) p (volume.restrict strip)}
    {e : Fin C.size → ℝ × ℝ → Fin d → ℂ} (hF : ∀ j, F j =ᵐ[volume.restrict strip] e j)
    (hnear : ∀ i j, i ≠ j → ∀ᵐ x ∂volume.restrict strip, toC x ∈ (C.chart i).target →
      C.psi i ((C.chart i).invFun (toC x)) ≠ 0 → C.psi j ((C.chart i).invFun (toC x)) ≠ 0 →
      ‖L' i j ((C.chart i).invFun (toC x)) (e j (holoMap (C.chartChange i j) x)) - e i x‖ ≤
        ‖e i x‖ / 2) :
    combineValue (C.gluing hv hL') p F = 0 ↔
      ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (C.chart i).target →
        C.psi i ((C.chart i).invFun (toC x)) ≠ 0 → e i x = 0 := by
  classical
  set q := fun (i : Fin C.size) (x : ℝ × ℝ) => (C.chart i).invFun (toC x)
  have hψsum : ∀ y : X, ∑ j, C.psi j y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]
    exact C.psi.sum_eq_one (mem_univ y)
  have hval := fun i => C.combineValue_ae_sum hv hL' hp' hF i
  refine ⟨fun h0 i => ?_, C.combineValue_eq_zero_of_forall hv hL' hp' hF⟩
  have hzero : combineValue (C.gluing hv hL') p F i =ᵐ[volume.restrict strip]
      fun _ => (0 : Fin d → ℂ) := by
    rw [h0]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hval i, hzero,
    ae_all_iff.2 fun j => ae_all_iff.2 fun hij : i ≠ j => hnear i j hij,
    ae_restrict_mem CR.measurableSet_strip] with x hx hx0 hxn hxs hxt hψ
  rw [hx] at hx0
  simp only [C.transfer_mult hv hL' C.isWeight_psi C.isWeight_psi i _ hxs,
    chartField_of_mem _ _ hxt, SourceCover.field, smul_apply, mul_smul, ← Finset.smul_sum]
    at hx0
  refine eq_zero_of_sum_eq_zero (w := fun j => C.psi j (q i x))
    (f := fun j => L' i j (q i x) (e j (holoMap (C.chartChange i j) x))) (e := e i x)
    (fun j => C.psi.nonneg j (q i x)) (hψsum _) (fun j hj => ?_)
    ((smul_eq_zero_iff_right hψ).1 hx0)
  rcases eq_or_ne i j with rfl | hij
  · have h2 := hL'.self i (q i x) ((C.chart i).map_target' hxt)
    have h3 : holoMap (C.chartChange i i) x = x := by simp [C.chartChange_self, holoMap]
    rw [h2, h3, ContinuousLinearMap.id_apply, sub_self, norm_zero]
    exact div_nonneg (norm_nonneg _) zero_le_two
  · exact hxn j hij hxt hψ hj


include hv in
/-- If on every chart the equation vanishes almost everywhere where the cut-off function is not
zero, the glued equation vanishes. -/
theorem SourceCover.gluedMap_eq_zero_of_forall (hL : C.IsFrame L) (hL' : C.IsFrame L') (hp : 2 < p)
    (hp' : p ≠ ⊤) (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    {z : Q × (Fin C.size → TR.StripSections d p)} (hz : z ∈ gluedDomain (C.reading hv hL) U ρ)
    (hall : ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (C.chart i).target →
      C.psi i ((C.chart i).invFun (toC x)) ≠ 0 →
      TR.jetExpr (a i) (b i) x (z.1, CR.jet (combine (C.reading hv hL) p z.2 i) x) = 0) :
    gluedMap (C.reading hv hL) (C.gluing hv hL') a b z = 0 :=
  C.combineValue_eq_zero_of_forall hv hL' hp' (fun j => (h j).stripMap_ae hp hp' (hz.2 j)) hall

end BorderedFloer.Strips
