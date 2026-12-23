/-
A system of charts over the strip with finitely many branch points.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.System
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Canon.Lemmas.RiemannSurface.StripChart.Change

/-!
# Branched systems of charts

What the index of a linearised operator uses of a surface over the strip: charts in which the
projection is the coordinate, but for one disc about each branch point, in which it is a power;
cut-off functions; changes of frame; complex structures and terms of order zero in the charts,
which do not depend on the height near the punctures.

## Main definitions

* `BorderedFloer.Strips.Index.BranchedCharts`: the charts, cut-offs and ends.
* `BorderedFloer.Strips.Index.BranchedSystem`: with the frames, coefficients and gluing systems.

## Main results

* `BorderedFloer.Strips.Index.BranchedCharts.eventually_fibre_subset`: fibres move continuously.
* `BorderedFloer.Strips.Index.BranchedCharts.exists_sheet`: local sheets off the branch points.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

/-- The map that a chart reads as the projection: a power about the centre, or the identity. -/
def powerMap (m : ℕ) (a b c : ℂ) (z : ℂ) : ℂ := b + c * (z - a) ^ m

/-- Charts of a surface with a `g`-sheeted map `v` to the strip: in each the map is the
coordinate, but for one disc about each branch point; and cut-off functions, one near the
branch points and near the punctures. -/
structure BranchedCharts (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] (ι : Type*) [Fintype ι]
    (g : ℕ) where
  /-- The projection. -/
  proj : X → ℂ
  /-- The punctures at the lower end. -/
  bot : Set X
  /-- The punctures at the upper end. -/
  top : Set X
  /-- It is a map to the strip. -/
  isStripMap : IsStripMap proj bot top
  /-- The charts. -/
  chart : ι → StripChart proj
  /-- They avoid the punctures. -/
  disjoint_punctures : ∀ k, Disjoint (chart k).source (bot ∪ top)
  /-- They cover the rest. -/
  covers : ∀ q ∉ bot ∪ top, ∃ k, q ∈ (chart k).source
  /-- The charts about the branch points. -/
  branched : Finset ι
  /-- Their orders. -/
  order : ι → ℕ
  /-- The branch points in them. -/
  center : ι → ℂ
  /-- The branch values. -/
  value : ι → ℂ
  /-- The factors. -/
  scale : ι → ℂ
  /-- The orders are at least two and the factors are not zero. -/
  nondegenerate : ∀ k ∈ branched, 2 ≤ order k ∧ scale k ≠ 0
  /-- These charts lie in a bounded part of the open strip, about their centres. -/
  region_branched : ∀ k ∈ branched, center k ∈ (chart k).region ∧
    (chart k).region ⊆ openStrip ∧ Bornology.IsBounded (chart k).region
  /-- In them the projection is the power. -/
  proj_branched : ∀ k ∈ branched, ∀ q ∈ (chart k).source,
    proj q = powerMap (order k) (center k) (value k) (scale k) ((chart k).toFun q)
  /-- In the others it is the coordinate. -/
  proj_eq : ∀ k ∉ branched, EqOn (chart k).toFun proj (chart k).source
  /-- The branch values lie in the open strip. -/
  value_mem : ∀ k ∈ branched, value k ∈ openStrip
  /-- Off the branch values there are `g` points over each point of the strip. -/
  ncard_fibre : ∀ w ∈ closedStrip, (∀ k ∈ branched, w ≠ value k) →
    {q | q ∉ bot ∪ top ∧ proj q = w}.ncard = g
  /-- The cut-off functions. -/
  psi : ι → X → ℝ
  /-- The plateaus. -/
  chi : ι → X → ℝ
  /-- The cut-off functions sum to one. -/
  sum_psi : ∀ q ∉ bot ∪ top, ∑ i, psi i q = 1
  /-- The plateaus are one near them. -/
  chi_eq_one : ∀ i, ∀ q ∉ bot ∪ top, q ∈ tsupport (psi i) → chi i q = 1
  /-- They are supported in the charts. -/
  support_subset : ∀ i, tsupport (psi i) \ (bot ∪ top) ⊆ (chart i).source ∧
    tsupport (chi i) \ (bot ∪ top) ⊆ (chart i).source
  /-- Compactly so about the branch points. -/
  support_branched : ∀ k ∈ branched,
    tsupport (psi k) ⊆ (chart k).source ∧ tsupport (chi k) ⊆ (chart k).source
  /-- They are smooth in the coordinates. -/
  smooth_cut : ∀ i k, ContDiffOn ℝ ∞
      (fun x => psi i ((chart k).invFun (equivRealProdCLM.symm x)))
      (equivRealProdCLM.symm ⁻¹' (chart k).target) ∧
    ContDiffOn ℝ ∞ (fun x => chi i ((chart k).invFun (equivRealProdCLM.symm x)))
      (equivRealProdCLM.symm ⁻¹' (chart k).target)
  /-- Near a branch point only its chart is seen. -/
  core : ∀ k ∈ branched, ∀ᶠ q in 𝓝 ((chart k).invFun (center k)),
    psi k q = 1 ∧ ∀ i, i ≠ k → q ∉ (chart i).source
  /-- The charts at the upper end. -/
  endTop : Fin g → ι
  /-- The charts at the lower end. -/
  endBot : Fin g → ι
  /-- They are different. -/
  end_injective : Function.Injective endTop ∧ Function.Injective endBot
  /-- In them the projection is the coordinate. -/
  end_unbranched : ∀ j, endTop j ∉ branched ∧ endBot j ∉ branched
  /-- A height above the branch values. -/
  height : ℝ
  /-- Above it the end charts are whole half strips, with cut-off functions and plateaus one. -/
  end_top : ∀ j, ∀ w ∈ closedStrip, height ≤ w.im → w ∈ (chart (endTop j)).target ∧
    psi (endTop j) ((chart (endTop j)).invFun w) = 1 ∧
    ∀ i, i ≠ endTop j → (chart (endTop j)).invFun w ∉ tsupport (psi i) ∪ tsupport (chi i)
  /-- So below. -/
  end_bot : ∀ j, ∀ w ∈ closedStrip, w.im ≤ -height → w ∈ (chart (endBot j)).target ∧
    psi (endBot j) ((chart (endBot j)).invFun w) = 1 ∧
    ∀ i, i ≠ endBot j → (chart (endBot j)).invFun w ∉ tsupport (psi i) ∪ tsupport (chi i)
  /-- They reach all points over these heights. -/
  end_covers : ∀ q ∉ bot ∪ top,
    (height ≤ (proj q).im → ∃ j, q ∈ (chart (endTop j)).source) ∧
    ((proj q).im ≤ -height → ∃ j, q ∈ (chart (endBot j)).source)
  /-- The branch values are below the height. -/
  value_lt : ∀ k ∈ branched, |(value k).im| < height

namespace BranchedCharts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} (C : BranchedCharts X ι g)

/-- The coordinates of the points of a chart, in pairs. -/
def dom (k : ι) : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (C.chart k).target

/-- The point with given coordinates. -/
def point (k : ι) (x : ℝ × ℝ) : X := (C.chart k).invFun (equivRealProdCLM.symm x)

/-- The coordinates of a point. -/
def coords (k : ι) (q : X) : ℝ × ℝ := equivRealProdCLM ((C.chart k).toFun q)

open Classical in
/-- The projection in a chart. -/
def read (k : ι) : ℂ → ℂ :=
  if k ∈ C.branched then powerMap (C.order k) (C.center k) (C.value k) (C.scale k) else id

/-- The branch values. -/
def sing : Finset (ℝ × ℝ) := C.branched.image fun k => equivRealProdCLM (C.value k)

/-- The fibre over a point of the strip. -/
def fibre (w : ℂ) : Set X := {q | q ∉ C.bot ∪ C.top ∧ C.proj q = w}

/-- The points of a chart are in its source. -/
theorem point_mem_source {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    C.point k x ∈ (C.chart k).source := (C.chart k).map_target' hx

/-- They are no punctures. -/
theorem point_notMem {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    C.point k x ∉ C.bot ∪ C.top :=
  Set.disjoint_left.1 (C.disjoint_punctures k) (C.point_mem_source hx)

/-- Coordinates after points. -/
theorem coords_point {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) : C.coords k (C.point k x) = x := by
  rw [coords, point, (C.chart k).right_inv' hx, ContinuousLinearEquiv.apply_symm_apply]

/-- Points after coordinates. -/
theorem point_coords {k : ι} {q : X} (hq : q ∈ (C.chart k).source) :
    C.point k (C.coords k q) = q := by
  rw [coords, point, ContinuousLinearEquiv.symm_apply_apply, (C.chart k).left_inv' hq]

/-- The coordinates of points of a chart are in its domain. -/
theorem coords_mem_dom {k : ι} {q : X} (hq : q ∈ (C.chart k).source) : C.coords k q ∈ C.dom k := by
  rw [dom, mem_preimage, coords, ContinuousLinearEquiv.symm_apply_apply]
  exact (C.chart k).map_source' hq

/-- The domains lie in the strip. -/
theorem dom_subset (k : ι) : C.dom k ⊆ strip := fun x hx => by
  have h := ((C.chart k).target_eq.subset hx).2
  refine ⟨?_, trivial⟩
  simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using h

/-- The reading is the projection. -/
theorem proj_eq_read {k : ι} {q : X} (hq : q ∈ (C.chart k).source) :
    C.proj q = C.read k ((C.chart k).toFun q) := by
  by_cases hk : k ∈ C.branched
  · rw [read, if_pos hk, C.proj_branched k hk q hq]
  · rw [read, if_neg hk, id, C.proj_eq k hk hq]

/-- The projection of a point of a chart. -/
theorem proj_point {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    C.proj (C.point k x) = C.read k (equivRealProdCLM.symm x) := by
  rw [C.proj_eq_read (C.point_mem_source hx), point, (C.chart k).right_inv' hx]

/-- The readings are entire. -/
theorem differentiable_read (k : ι) : Differentiable ℂ (C.read k) := by
  unfold read powerMap
  split_ifs <;> fun_prop

/-- A reading keeps the domain over the strip. -/
theorem read_mem_closedStrip {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    C.read k (equivRealProdCLM.symm x) ∈ closedStrip :=
  C.proj_point hx ▸ C.isStripMap.strip _ (C.point_notMem hx)

/-- Off the centre a reading is regular. -/
theorem deriv_read_ne_zero {k : ι} {z : ℂ} (hz : k ∈ C.branched → z ≠ C.center k) :
    deriv (C.read k) z ≠ 0 := by
  by_cases hk : k ∈ C.branched
  · obtain ⟨hm, hc⟩ := C.nondegenerate k hk
    rw [read, if_pos hk]
    have hd : HasDerivAt (powerMap (C.order k) (C.center k) (C.value k) (C.scale k))
        (C.scale k * ((C.order k : ℂ) * (z - C.center k) ^ (C.order k - 1) * 1)) z :=
      ((((hasDerivAt_id z).sub_const (C.center k)).pow (C.order k)).const_mul
        (C.scale k)).const_add (C.value k)
    rw [hd.deriv, mul_one]
    exact mul_ne_zero hc (mul_ne_zero (Nat.cast_ne_zero.2 (by omega))
      (pow_ne_zero _ (sub_ne_zero.2 (hz hk))))
  · rw [read, if_neg hk, deriv_id]
    exact one_ne_zero

section Compact

variable [CompactSpace X]

/-- **Fibres move continuously.** -/
theorem eventually_fibre_subset {w : ℂ} (hw : w ∈ closedStrip) {N : Set X} (hN : IsOpen N)
    (hfib : C.fibre w ⊆ N) : ∀ᶠ w' in 𝓝[closedStrip] w, C.fibre w' ⊆ N := by
  have hv := C.isStripMap
  have himg : IsClosed (completion C.proj C.bot C.top '' Nᶜ) :=
    (hN.isClosed_compl.isCompact.image hv.continuous_completion).isClosed
  have hnot : toDisc w ∉ completion C.proj C.bot C.top '' Nᶜ := by
    rintro ⟨q, hq, he⟩
    exact hq (hfib ((hv.completion_fibre hw).subset he))
  have hc : ContinuousAt toDisc w := by
    have h1 : ContinuousAt (fun w : ℂ => Complex.exp (Complex.I * Real.pi * w)) w := by fun_prop
    exact (h1.sub continuousAt_const).div (h1.add continuousAt_const) (exp_add_I_ne_zero hw)
  filter_upwards [(hc.eventually (himg.isOpen_compl.mem_nhds hnot)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with w' hw' hw'S q hq
  by_contra hqN
  exact hw' ⟨q, hqN, (hv.completion_fibre hw'S).symm.subset hq⟩

end Compact

/-- **A sheet** through a regular point of a chart: a holomorphic inverse of the reading on an
open set, whose points are all points near it over the open set. -/
theorem exists_sheet {k : ι} {q : X} (hq : q ∈ (C.chart k).source)
    (hreg : k ∈ C.branched → (C.chart k).toFun q ≠ C.center k) :
    ∃ (W : Set ℂ) (σ : ℂ → ℂ) (N : Set X), IsOpen W ∧ C.proj q ∈ W ∧ IsOpen N ∧ q ∈ N ∧
      N ⊆ (C.chart k).source ∧ DifferentiableOn ℂ σ W ∧
      (∀ w ∈ W ∩ closedStrip, σ w ∈ (C.chart k).target ∧ C.read k (σ w) = w ∧
        (C.chart k).invFun (σ w) ∈ N) ∧
      ∀ p ∈ N, C.proj p ∈ W → p = (C.chart k).invFun (σ (C.proj p)) := by
  set c := C.chart k with hc
  set z₀ := c.toFun q
  have hz₀ : z₀ ∈ c.target := c.map_source' hq
  have hs : HasStrictDerivAt (C.read k) (deriv (C.read k) z₀) z₀ :=
    ((C.differentiable_read k).analyticAt z₀).hasStrictDerivAt
  have hne := C.deriv_read_ne_zero (k := k) (z := z₀) hreg
  let F := (hs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph (C.read k)
  have hF : z₀ ∈ F.source := (hs.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
  have hFe : ⇑F = C.read k := (hs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph_coe
  -- where the reading is regular, inside the region and near the point
  set O : Set ℂ := F.source ∩ c.region ∩ {z | deriv (C.read k) z ≠ 0}
  have hOo : IsOpen O := (F.open_source.inter c.open_region).inter
    (isOpen_ne_fun (((C.differentiable_read k).contDiff (n := 1)).continuous_deriv le_rfl)
      continuous_const)
  have hz₀O : z₀ ∈ O := ⟨⟨hF, (c.target_eq.subset hz₀).1⟩, hne⟩
  have hpre : IsOpen (F '' O) := F.isOpen_image_of_subset_source hOo fun z hz => hz.1.1
  have hw₀ : C.proj q ∈ F '' O := ⟨z₀, hz₀O, by rw [hFe]; exact (C.proj_eq_read hq).symm⟩
  have hsymm : ∀ w ∈ F '' O, F.symm w ∈ O ∧ C.read k (F.symm w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [F.left_inv hz.1.1]
    exact ⟨hz, by rw [hFe]⟩
  have hdiff : DifferentiableOn ℂ F.symm (F '' O) := fun w hw => by
    obtain ⟨h1, -⟩ := hsymm w hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hd : HasDerivAt (C.read k) (deriv (C.read k) (F.symm (F z))) (F.symm (F z)) :=
      (C.differentiable_read k _).hasDerivAt
    exact (F.hasDerivAt_symm (F.map_source hz.1.1) h1.2 (by rw [hFe]; exact hd)
      ).differentiableAt.differentiableWithinAt
  -- a neighbourhood on which the inverse stays over the closed strip
  have hN : IsOpen (c.source ∩ c.toFun ⁻¹' O) :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source hOo
  obtain ⟨W, hWF, hW, hwW, hWS⟩ : ∃ W ⊆ F '' O, IsOpen W ∧ C.proj q ∈ W ∧
      ∀ w ∈ W ∩ closedStrip, F.symm w ∈ closedStrip := by
    by_cases hk : k ∈ C.branched
    · refine ⟨F '' O, subset_rfl, hpre, hw₀, fun w hw => ?_⟩
      exact openStrip_subset_closedStrip ((C.region_branched k hk).2.1 (hsymm w hw.1).1.1.2)
    · refine ⟨F '' O, subset_rfl, hpre, hw₀, fun w hw => ?_⟩
      have h := (hsymm w hw.1).2
      rw [read, if_neg hk, id] at h
      rw [h]
      exact hw.2
  refine ⟨W, F.symm, c.source ∩ c.toFun ⁻¹' O, hW, hwW, hN, ⟨hq, hz₀O⟩, inter_subset_left,
    hdiff.mono hWF, fun w hw => ?_, fun p hp _ => ?_⟩
  · obtain ⟨h1, h2⟩ := hsymm w (hWF hw.1)
    have ht : F.symm w ∈ c.target := c.target_eq.symm.subset ⟨h1.1.2, hWS w hw⟩
    refine ⟨ht, h2, c.map_target' ht, ?_⟩
    rw [mem_preimage, c.right_inv' ht]
    exact h1
  · rw [C.proj_eq_read hp.1, ← congrFun hFe, F.left_inv hp.2.1.1, c.left_inv' hp.1]

end BranchedCharts

/-- Multiplication by a complex number for the complex structure `a`. -/
def cplxSMul {d : ℕ} (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  c.re • ContinuousLinearMap.id ℝ (Fin d → ℂ) + c.im • a

/-- The changes `L` carry functions from the chart `i` to the chart `k` with the cut-off of `k`
and the plateau of `i`, the values multiplied by `w`. -/
def glueField {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} (C : BranchedCharts X ι g)
    (L : ι → ι → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (k i : ι) (x : ℝ × ℝ)
    (w : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  open Classical in
  if x ∈ C.dom k ∧ C.point k x ∈ (C.chart i).source then
    (C.psi k (C.point k x) * C.chi i (C.point k x)) • (L k i (C.point k x)).comp w
  else 0

/-- Branched charts with the changes of frame, the coefficients of an operator of first order in
each chart, and gluing systems for its sections and for its values. -/
structure BranchedSystem (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {ι : Type*} [Fintype ι]
    (g : ℕ) (S S' : Linear.GluingSystem ι 1) extends BranchedCharts X ι g where
  /-- The change of frame from the chart `i` to the chart `k`. -/
  change : ι → ι → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- The complex structures. -/
  lead : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- The terms of order zero. -/
  zeroth : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- A chart to itself. -/
  change_self : ∀ k, ∀ q ∈ (chart k).source, change k k q = ContinuousLinearMap.id ℝ _
  /-- The changes compose. -/
  change_comp : ∀ k i j, ∀ q, q ∈ (chart k).source → q ∈ (chart i).source →
    q ∈ (chart j).source → (change k i q).comp (change i j q) = change k j q
  /-- They are real over the lines. -/
  change_real : ∀ k i, ∀ q, q ∈ (chart k).source → q ∈ (chart i).source →
    (proj q).re = 0 ∨ (proj q).re = 1 →
      ∀ v ∈ CR.realSubspace 1, change k i q v ∈ CR.realSubspace 1
  /-- They intertwine the complex structures. -/
  change_lead : ∀ k i, ∀ q, q ∈ (chart k).source → q ∈ (chart i).source →
    (lead k (toBranchedCharts.coords k q)).comp (change k i q) =
      (change k i q).comp (lead i (toBranchedCharts.coords i q))
  /-- They are smooth in the coordinates. -/
  smooth_change : ∀ k i, ContDiffOn ℝ ∞ (fun x => change k i (toBranchedCharts.point k x))
    {x | x ∈ toBranchedCharts.dom k ∧ toBranchedCharts.point k x ∈ (chart i).source}
  /-- So are the coefficients. -/
  smooth_coeff : ∀ k, ContDiffOn ℝ ∞ (lead k) (toBranchedCharts.dom k) ∧
    ContDiffOn ℝ ∞ (zeroth k) (toBranchedCharts.dom k)
  /-- The complex structures square to minus one. -/
  lead_sq : ∀ k, ∀ x ∈ toBranchedCharts.dom k, ∀ v, lead k x (lead k x v) = -v
  /-- They turn the real vectors to the positive side. -/
  positive : ∀ k, ∀ x ∈ toBranchedCharts.dom k, 0 < (lead k x (fun _ => 1) 0).im
  /-- The speed of the frames at the ends. -/
  angle : ℝ
  /-- It is no multiple of `π`. -/
  angle_ne : ∀ n : ℤ, angle ≠ n * Real.pi
  /-- The complex structures of the upper ends. -/
  leadTop : Fin g → ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- Those of the lower ends. -/
  leadBot : Fin g → ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  /-- Above the height the coefficients are those of the upper ends. -/
  coeff_top : ∀ j, ∀ x ∈ strip, height ≤ x.2 → lead (endTop j) x = leadTop j x.1 ∧
    zeroth (endTop j) x = CR.diagTerm (fun _ _ => angle) (0, 0)
  /-- Below it those of the lower ends. -/
  coeff_bot : ∀ j, ∀ x ∈ strip, x.2 ≤ -height → lead (endBot j) x = leadBot j x.1 ∧
    zeroth (endBot j) x = CR.diagTerm (fun _ _ => angle) (0, 0)
  /-- The sections are glued by the changes of frame. -/
  glue_field : ∀ k i, ∀ x ∈ strip, (S.glue k i).mult x =
    glueField toBranchedCharts change k i x (ContinuousLinearMap.id ℝ _)
  /-- The values also by the derivative of the change of coordinates. -/
  glue_field' : ∀ k i, ∀ x ∈ strip, (S'.glue k i).mult x =
    glueField toBranchedCharts change k i x
      (cplxSMul (lead i (toBranchedCharts.coords i (toBranchedCharts.point k x)))
        (conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x))))
  /-- Both along the changes of coordinates. -/
  glue_map : ∀ k i, ∀ x ∈ toBranchedCharts.dom k,
    toBranchedCharts.point k x ∈ (chart i).source → ∀ T ∈ [S.glue k i, S'.glue k i],
      equivRealProdCLM.symm x ∈ T.map.source ∧
        holoMap T.map x = toBranchedCharts.coords i (toBranchedCharts.point k x)
  /-- Between charts with the projection as coordinate the change is the identity. -/
  glue_map_id : ∀ k i, k ∉ branched → i ∉ branched →
    EqOn (S'.glue k i).map id (S'.glue k i).map.source

end BorderedFloer.Strips.Index
