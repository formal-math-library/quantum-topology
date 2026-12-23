/-
The rows of finitely many sections of the line of a branched system.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.Factor
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Rows of sections

For each chart `k` and each `l` below the order of the chart the cut-off function times the `l`th
power of the coordinate about the centre is a section of the line of a branched system.  Their
values in a chart form a row, one complex number for each section; they span the line, are real
over the edges and single out the charts at the ends.

## Main definitions and results

* `BorderedFloer.Strips.Index.BranchedCharts.mult`, `BranchedCharts.Column`: the sections.
* `BorderedFloer.Strips.Index.BranchedSystem.row`: their values in a chart.
* `BorderedFloer.Strips.Index.BranchedCharts.card_le_mult`: few points of a chart over a value.
* `BorderedFloer.Strips.Index.BranchedSystem.smooth_row`: rows are smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

open Classical in
/-- The number of sections of a chart. -/
def mult (k : ι) : ℕ := if k ∈ C.branched then C.order k else 1

/-- The sections: a chart and a power below its order. -/
abbrev Column := Σ k : ι, Fin (C.mult k)

/-- The sections of a chart about a branch point. -/
theorem mult_branched {k : ι} (hk : k ∈ C.branched) : C.mult k = C.order k := if_pos hk

/-- The one section of another chart. -/
theorem mult_unbranched {k : ι} (hk : k ∉ C.branched) : C.mult k = 1 := if_neg hk

/-- Every chart has a section. -/
theorem mult_pos (k : ι) : 0 < C.mult k := by
  by_cases hk : k ∈ C.branched
  · rw [C.mult_branched hk]
    exact zero_lt_two.trans_le (C.nondegenerate k hk).1
  · rw [C.mult_unbranched hk]
    exact one_pos

/-- Only the zeroth power is there off the branch points. -/
theorem column_val_eq_zero {n : C.Column} (hn : n.1 ∉ C.branched) : (n.2 : ℕ) = 0 := by
  have := n.2.isLt.trans_eq (C.mult_unbranched hn)
  omega

/-- A chart has no more points over a value than sections. -/
theorem card_le_mult {k : ι} {w : ℂ} {s : Finset ℂ} (hs : ∀ z ∈ s, C.read k z = w) :
    s.card ≤ C.mult k := by
  classical
  by_cases hk : k ∈ C.branched
  · obtain ⟨hm, hc⟩ := C.nondegenerate k hk
    have hm0 : 0 < C.order k := by omega
    set u : ℂ := (w - C.value k) / C.scale k
    calc s.card = (s.image fun z => z - C.center k).card :=
          (Finset.card_image_of_injective s sub_left_injective).symm
      _ ≤ (Polynomial.nthRoots (C.order k) u).toFinset.card :=
          Finset.card_le_card fun y hy => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
            have h := hs z hz
            rw [read, if_pos hk, powerMap] at h
            rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hm0, eq_div_iff hc, ← h]
            ring
      _ ≤ C.order k := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      _ = C.mult k := (C.mult_branched hk).symm
  · rw [C.mult_unbranched hk]
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    have h := (hs z hz).trans (hs z' hz').symm
    simpa [read, hk] using h

/-- A point of a chart over an edge is in no chart about a branch point. -/
theorem notMem_branched_of_edge {k i : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k)
    (he : x.1 = 0 ∨ x.1 = 1) (hi : C.point k x ∈ (C.chart i).source) :
    k ∉ C.branched ∧ i ∉ C.branched := by
  have hno : (C.chart k).toFun (C.point k x) ∉ openStrip := by
    rw [point, (C.chart k).right_inv' hx]
    rcases he with he | he <;> simp [openStrip, Complex.equivRealProdCLM_symm_apply, he]
  refine ⟨fun hk => hno ?_, fun hi' => hno ?_⟩
  · exact (C.region_branched k hk).2.1 ((C.chart k).mem_region (C.point_mem_source hx)).1
  · exact ((C.chart i).mem_openStrip_iff (C.chart k) hi (C.point_mem_source hx)).1
      ((C.region_branched i hi').2.1 ((C.chart i).mem_region hi).1)

/-- The points of a chart depend continuously on the coordinates. -/
theorem continuousOn_point (k : ι) : ContinuousOn (C.point k) (C.dom k) :=
  (C.chart k).continuousOn_invFun.comp equivRealProdCLM.symm.continuous.continuousOn fun _ h => h

/-- The domains are relatively open in the strip. -/
theorem exists_open_dom (k : ι) : ∃ U, IsOpen U ∧ C.dom k = U ∩ strip := by
  refine ⟨equivRealProdCLM.symm ⁻¹' (C.chart k).region,
    (C.chart k).open_region.preimage equivRealProdCLM.symm.continuous, ?_⟩
  ext x
  simp [dom, (C.chart k).target_eq, strip, closedStrip, Complex.equivRealProdCLM_symm_apply]

end BranchedCharts

namespace BranchedSystem

variable {S S' : Linear.GluingSystem ι 1} (D : BranchedSystem X g S S')

open Classical in
/-- The value of a section in its own chart, zero off the chart. -/
def coef (n : D.Column) (q : X) : ℂ :=
  if q ∈ (D.chart n.1).source then
    D.psi n.1 q * ((D.chart n.1).toFun q - D.center n.1) ^ (n.2 : ℕ)
  else 0

/-- **The row of a chart:** the values of the sections in it. -/
def row (k : ι) (x : ℝ × ℝ) (n : D.Column) : ℂ :=
  D.factor k n.1 (D.toBranchedCharts.point k x) * D.coef n (D.toBranchedCharts.point k x)

/-- Off the chart of a section its coefficient vanishes near every point. -/
theorem eventually_coef_eq_zero {n : D.Column} {q : X} (hq : q ∉ D.bot ∪ D.top)
    (hn : q ∉ (D.chart n.1).source) : ∀ᶠ q' in 𝓝 q, D.coef n q' = 0 := by
  have hnt : q ∉ tsupport (D.psi n.1) := fun h => hn ((D.support_subset n.1).1 ⟨h, hq⟩)
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnt] with q' hq'
  simp [coef, image_eq_zero_of_notMem_tsupport hq']

/-- **The rows change by the factors.** -/
theorem row_eq_factor_mul {k i : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hi : D.toBranchedCharts.point k x ∈ (D.chart i).source) (n : D.Column) :
    D.row k x n = D.factor k i (D.toBranchedCharts.point k x) *
      D.row i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)) n := by
  simp only [row, D.toBranchedCharts.point_coords hi]
  by_cases hn : D.toBranchedCharts.point k x ∈ (D.chart n.1).source
  · rw [← mul_assoc, D.factor_mul (D.toBranchedCharts.point_mem_source hx) hi hn]
  · simp [coef, hn]

/-- Over the edges the rows are real. -/
theorem row_im {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (he : x.1 = 0 ∨ x.1 = 1) (n : D.Column) : (D.row k x n).im = 0 := by
  by_cases hn : D.toBranchedCharts.point k x ∈ (D.chart n.1).source
  · obtain ⟨hk, hnb⟩ := D.toBranchedCharts.notMem_branched_of_edge hx he hn
    have hproj : (D.proj (D.toBranchedCharts.point k x)).re = x.1 := by
      rw [D.toBranchedCharts.proj_point hx, BranchedCharts.read, if_neg hk]
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [row, coef, if_pos hn, D.toBranchedCharts.column_val_eq_zero hnb, pow_zero, mul_one,
      Complex.mul_im, D.factor_im (D.toBranchedCharts.point_mem_source hx) hn (by rwa [hproj])]
    simp
  · simp [row, coef, hn]

/-- The rows at the upper ends single out the chart. -/
theorem row_endTop [DecidableEq ι] {j : Fin g} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : D.height ≤ x.2)
    (n : D.Column) :
    x ∈ D.toBranchedCharts.dom (D.endTop j) ∧
      D.row (D.endTop j) x n = if n.1 = D.endTop j then 1 else 0 := by
  obtain ⟨hd, hpsi, hother⟩ := D.end_top j (equivRealProdCLM.symm x)
    (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hH)
  refine ⟨hd, ?_⟩
  split_ifs with hn
  · have hsrc := D.toBranchedCharts.point_mem_source (k := D.endTop j) (x := x) hd
    obtain ⟨k, l⟩ := n
    obtain rfl : k = D.endTop j := hn
    rw [row, coef, if_pos hsrc, D.factor_self hsrc,
      D.toBranchedCharts.column_val_eq_zero (n := ⟨D.endTop j, l⟩)
        (D.end_unbranched j).1, pow_zero, mul_one, one_mul]
    exact congrArg Complex.ofReal hpsi
  · have h := hother n.1 hn
    simp only [mem_union, not_or] at h
    have h0 : D.psi n.1 (D.toBranchedCharts.point (D.endTop j) x) = 0 :=
      image_eq_zero_of_notMem_tsupport h.1
    simp [row, coef, h0]

/-- So at the lower ends. -/
theorem row_endBot [DecidableEq ι] {j : Fin g} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : x.2 ≤ -D.height)
    (n : D.Column) :
    x ∈ D.toBranchedCharts.dom (D.endBot j) ∧
      D.row (D.endBot j) x n = if n.1 = D.endBot j then 1 else 0 := by
  obtain ⟨hd, hpsi, hother⟩ := D.end_bot j (equivRealProdCLM.symm x)
    (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hH)
  refine ⟨hd, ?_⟩
  split_ifs with hn
  · have hsrc := D.toBranchedCharts.point_mem_source (k := D.endBot j) (x := x) hd
    obtain ⟨k, l⟩ := n
    obtain rfl : k = D.endBot j := hn
    rw [row, coef, if_pos hsrc, D.factor_self hsrc,
      D.toBranchedCharts.column_val_eq_zero (n := ⟨D.endBot j, l⟩)
        (D.end_unbranched j).2, pow_zero, mul_one, one_mul]
    exact congrArg Complex.ofReal hpsi
  · have h := hother n.1 hn
    simp only [mem_union, not_or] at h
    have h0 : D.psi n.1 (D.toBranchedCharts.point (D.endBot j) x) = 0 :=
      image_eq_zero_of_notMem_tsupport h.1
    simp [row, coef, h0]

/-- **Rows are smooth.** -/
theorem smooth_row (k : ι) (n : D.Column) :
    ContDiffOn ℝ ∞ (fun x => D.row k x n) (D.toBranchedCharts.dom k) := fun x hx => by
  have hc := D.toBranchedCharts.continuousOn_point k x hx
  by_cases hn : D.toBranchedCharts.point k x ∈ (D.chart n.1).source
  · set O : Set (ℝ × ℝ) := {y | y ∈ D.toBranchedCharts.dom k ∧
      D.toBranchedCharts.point k y ∈ (D.chart n.1).source}
    have hO : O ∈ 𝓝[D.toBranchedCharts.dom k] x :=
      inter_mem self_mem_nhdsWithin
        (hc.preimage_mem_nhdsWithin ((D.chart n.1).open_source.mem_nhds hn))
    set T := (S'.glue k n.1).map
    have hT : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => T (equivRealProdCLM.symm y))
        (equivRealProdCLM.symm ⁻¹' T.source) :=
      (((S'.glue k n.1).differentiableOn.contDiffOn T.open_source).restrict_scalars ℝ).comp
        equivRealProdCLM.symm.contDiff.contDiffOn fun _ h => h
    have hmap : ∀ y ∈ O, equivRealProdCLM.symm y ∈ T.source ∧
        (D.chart n.1).toFun (D.toBranchedCharts.point k y) = T (equivRealProdCLM.symm y) := by
      intro y hy
      obtain ⟨h1, h2⟩ := D.glue_map k n.1 y hy.1 hy.2 (S'.glue k n.1) (by simp)
      exact ⟨h1, (equivRealProdCLM.injective h2).symm⟩
    have hcoef : ContDiffOn ℝ ∞ (fun y => (D.psi n.1 (D.toBranchedCharts.point k y) : ℂ) *
        (T (equivRealProdCLM.symm y) - D.center n.1) ^ (n.2 : ℕ)) O :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((D.smooth_cut n.1 k).1.mono fun y hy => hy.1)).mul
        (((hT.mono fun y hy => (hmap y hy).1).sub contDiffOn_const).pow _)
    refine ((((D.smooth_factor k n.1).mul hcoef).congr fun y hy => ?_) x ⟨hx, hn⟩
      ).mono_of_mem_nhdsWithin hO
    simp [row, coef, hy.2, (hmap y hy).2]
  · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hc.eventually (D.eventually_coef_eq_zero
        (D.toBranchedCharts.point_notMem hx) hn)] with y hy
      simp [row, hy]
    · simp [row, coef, hn]

/-- A vector is in the kernel over a point if all rows over the point kill it. -/
def IsKernel (y : ℝ × ℝ) (v : D.Column → ℂ) : Prop :=
  ∀ k, ∀ x ∈ D.toBranchedCharts.dom k, holoMap (D.toBranchedCharts.read k) x = y →
    ∑ n, D.row k x n * v n = 0

end BranchedSystem

end BorderedFloer.Strips.Index
