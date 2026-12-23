/-
The system of transfers of a cover of the source, for a cocycle of frames.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.SystemEnd
import Canon.Lemmas.BorderedFloer.Strips.Linear.Operator
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EndCharts
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SourceCharts
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge

/-!
# The system of a cover of the source

A cover of the source with cut-off functions `ψ` and plateaus `χ`, and frames whose changes `L`
are smooth, real at the boundary and a cocycle, give transfers between the strips of the charts:
`a k · b i · L k i` for two families of weights `a`, `b`, read in the chart `k`.  With `ψ`, `χ`
they form a system of strips; `χ`, `χ` read a glued family on a strip and `ψ`, `ψ` glue values.
Near the punctures at the ends a transfer is the identity or zero.

## Main definitions

* `BorderedFloer.Strips.chartField`: a field on the source read in a chart.
* `BorderedFloer.Strips.SourceCover.IsFrame`, `BorderedFloer.Strips.SourceCover.IsWeight`.
* `BorderedFloer.Strips.SourceCover.chartChange`: the changes of coordinates.
* `BorderedFloer.Strips.SourceCover.transfer`: the transfers.
* `BorderedFloer.Strips.SourceCover.system`: the system.
* `BorderedFloer.Strips.SourceCover.patch`: the values of a family in the frames of the charts.

## Main results

* `BorderedFloer.Strips.SourceCover.transfer_mult`,
  `BorderedFloer.Strips.SourceCover.holoMap_transfer`:
  the fields and the changes in terms of points of the source.
* `BorderedFloer.Strips.SourceCover.isProduct_reading`,
  `BorderedFloer.Strips.SourceCover.isProduct_glue`: the products.
* `BorderedFloer.Strips.SourceCover.exists_transfer_far`: the transfers at the ends.
* `BorderedFloer.Strips.SourceCover.rep_section`, `BorderedFloer.Strips.SourceCover.rep_reading`:
  a section and its readings patch to one field.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis StripCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The linear maps of the fibre. -/
private abbrev Fib (d : ℕ) := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)

section ChartField

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A field on the surface read in a chart, zero outside the image. -/
def chartField (c : StripChart v) (f : X → V) (x : ℝ × ℝ) : V :=
  open Classical in if toC x ∈ c.target then f (c.invFun (toC x)) else 0

omit [NormedSpace ℝ V] in
/-- The value in the image. -/
theorem chartField_of_mem (c : StripChart v) (f : X → V) {x : ℝ × ℝ} (hx : toC x ∈ c.target) :
    chartField c f x = f (c.invFun (toC x)) :=
  if_pos hx

omit [NormedSpace ℝ V] in
/-- The value at the coordinate of a point. -/
theorem chartField_coord (c : StripChart v) (f : X → V) {q : X} (hq : q ∈ c.source) :
    chartField c f (Complex.equivRealProdCLM (c.toFun q)) = f q := by
  have h : toC (Complex.equivRealProdCLM (c.toFun q)) = c.toFun q :=
    Complex.equivRealProdCLM.symm_apply_apply _
  rw [chartField_of_mem c f (by rw [h]; exact c.map_source' hq), h, c.left_inv' hq]

omit [NormedSpace ℝ V] in
/-- The value outside the image. -/
theorem chartField_of_notMem (c : StripChart v) (f : X → V) {x : ℝ × ℝ}
    (hx : toC x ∉ c.target) : chartField c f x = 0 :=
  if_neg hx

/-- A field with closed support in the chart is smooth on the strip up to the edges. -/
theorem contDiffOn_chartField [BorderedRiemannSurface X] {P Q : Set X} (hv : IsStripMap v P Q)
    (c : StripChart v) (hc : Disjoint c.source (P ∪ Q)) {f : X → V} {K : Set X}
    (hK : IsClosed (c.toFun '' (K ∩ c.source))) (h0 : ∀ q ∉ K, f q = 0)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, V) ∞ f c.source) :
    ContDiffOn ℝ ∞ (chartField c f) strip := by
  intro x hx
  by_cases hxt : toC x ∈ c.target
  · have hmem : ∀ y ∈ strip, toC y ∈ c.region → toC y ∈ c.target := fun y hy hr =>
      c.target_eq.symm.subset ⟨hr, by
        simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hy.1⟩
    have hW : toC ⁻¹' c.region ∈ 𝓝 x :=
      (c.open_region.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds
        (c.target_eq.subset hxt).1
    have h1 : ContDiffWithinAt ℝ ∞ (fun y : ℝ × ℝ => f (c.invFun (toC y)))
        (strip ∩ toC ⁻¹' c.region) x := by
      have h2 := ((hf.comp (contMDiffOn_stripChart_symm hv c hc)
        fun w hw => c.map_target' hw).comp
          Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
          (s := strip ∩ toC ⁻¹' c.region) fun y hy => hmem y hy.1 hy.2)
      exact (contMDiffWithinAt_iff_contDiffWithinAt.1 (h2 x ⟨hx, (c.target_eq.subset hxt).1⟩))
    refine (h1.congr (fun y hy => chartField_of_mem c f (hmem y hy.1 hy.2))
      (chartField_of_mem c f hxt)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin strip hW)
  · have hx0 : toC x ∉ c.toFun '' (K ∩ c.source) := by
      rintro ⟨q, hq, he⟩
      exact hxt (he ▸ c.map_source' hq.2)
    refine (contDiffWithinAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      (chartField_of_notMem c f hxt)
    filter_upwards [nhdsWithin_le_nhds ((hK.isOpen_compl.preimage
      Complex.equivRealProdCLM.symm.continuous).mem_nhds hx0)] with y hy
    by_cases hyt : toC y ∈ c.target
    · rw [chartField_of_mem c f hyt]
      exact h0 _ fun h => hy ⟨_, ⟨h, c.map_target' hyt⟩, c.right_inv' hyt⟩
    · exact chartField_of_notMem c f hyt

end ChartField

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {d : ℕ}

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r)

/-- Changes of frame between the charts: smooth off east infinity, real at the boundary, a
cocycle. -/
structure IsFrame (L : Fin C.size → Fin C.size → X → Fib d) : Prop where
  /-- A chart has one frame. -/
  self : ∀ i, ∀ q ∈ (C.chart i).source, L i i q = ContinuousLinearMap.id ℝ _
  /-- The cocycle. -/
  comp : ∀ a b c, ∀ q ∈ ((C.chart a).source ∩ (C.chart b).source ∩ (C.chart c).source) \ E,
    (L a b q).comp (L b c q) = L a c q
  /-- Smoothness. -/
  smooth : ∀ a b, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fib d) ∞ (L a b)
    (((C.chart a).source ∩ (C.chart b).source) \ E)
  /-- Real vectors go to real ones at the boundary. -/
  real : ∀ a b, ∀ q ∈ ((C.chart a).source ∩ (C.chart b).source) \ E, q ∈ (𝓡∂ 2).boundary X →
    ∀ w ∈ CR.realSubspace d, L a b q w ∈ CR.realSubspace d

/-- Smooth functions, one for each chart, carried by its domain and one near a puncture reached
by it. -/
structure IsWeight (a : Fin C.size → X → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i)
  /-- The support. -/
  subset : ∀ i, tsupport (a i) ⊆ C.nbhd i
  /-- The value at the punctures. -/
  one : ∀ q ∈ Pm ∪ Pp ∪ E, ∀ i, q ∈ C.nbhd i → ∀ᶠ p in 𝓝 q, a i p = 1

/-- The cut-off functions are weights. -/
theorem isWeight_psi : C.IsWeight fun i => ⇑(C.psi i) :=
  ⟨fun i => (C.psi i).contMDiff, C.psi_subset, fun _ hq _ hi => C.eventually_psi_eq_one hq hi⟩

/-- The plateaus are weights. -/
theorem isWeight_plateau : C.IsWeight fun i => ⇑(C.plateau i) :=
  ⟨fun i => (C.plateau i).contMDiff, C.plateau_subset, fun q hq i hi =>
    (eventually_nhdsSet_iff_forall.1 (C.plateau_one i) q
      (subset_tsupport _ (by
        rw [Function.mem_support, (C.eventually_psi_eq_one hq hi).self_of_nhds]
        exact one_ne_zero)))⟩

/-- Where a cut-off function is not zero its plateau is one. -/
theorem psi_mul_plateau (i : Fin C.size) (q : X) : C.psi i q * C.plateau i q = C.psi i q := by
  by_cases h : C.psi i q = 0
  · simp [h]
  · rw [(eventually_nhdsSet_iff_forall.1 (C.plateau_one i) q (subset_tsupport _ h)).self_of_nhds,
      mul_one]

/-- The products of the plateaus and the cut-off functions sum to one. -/
theorem sum_plateau_mul_psi (q : X) : ∑ i, C.plateau i q * C.psi i q = 1 := by
  simp only [mul_comm (C.plateau _ q), C.psi_mul_plateau]
  rw [← finsum_eq_sum_of_fintype]
  exact C.psi.sum_eq_one (mem_univ q)

/-- A point of a chart lies in the source of every chart whose domain has it. -/
theorem mem_source {i j : Fin C.size} {q : X} (hq : q ∈ (C.chart i).source) (hj : q ∈ C.nbhd j) :
    q ∈ (C.chart j).source := by
  rw [C.source_eq] at hq ⊢
  exact ⟨hj, hq.2⟩

/-- A chart lies in its domain. -/
theorem mem_nbhd {i : Fin C.size} {q : X} (hq : q ∈ (C.chart i).source) : q ∈ C.nbhd i := by
  rw [C.source_eq] at hq
  exact hq.1

/-- A chart avoids the punctures at the ends. -/
theorem disjoint_source (i : Fin C.size) : Disjoint (C.chart i).source (Pm ∪ Pp) := by
  rw [C.source_eq]
  exact disjoint_sdiff_left

/-- The field between two charts with weights `a`, `b`. -/
def field (L : Fin C.size → Fin C.size → X → Fib d) (a b : Fin C.size → X → ℝ)
    (i j : Fin C.size) (q : X) : Fib d :=
  (a i q * b j q) • L i j q

/-- The change of coordinates between two charts. -/
def chartChange [BorderedRiemannSurface X] (i j : Fin C.size) : OpenPartialHomeomorph ℂ ℂ :=
  if i = j then OpenPartialHomeomorph.refl ℂ else ((C.chart i).exists_change (C.chart j)).choose

variable [BorderedRiemannSurface X]

/-- A chart changes to itself by the identity. -/
theorem chartChange_self (i : Fin C.size) : C.chartChange i i = OpenPartialHomeomorph.refl ℂ :=
  if_pos rfl

/-- The properties of a change of coordinates. -/
theorem chartChange_spec (i j : Fin C.size) :
    DifferentiableOn ℂ (C.chartChange i j) (C.chartChange i j).source ∧
    DifferentiableOn ℂ (C.chartChange i j).symm (C.chartChange i j).target ∧
    (∀ q ∈ (C.chart i).source ∩ (C.chart j).source, (C.chart i).toFun q ∈
      (C.chartChange i j).source ∧ C.chartChange i j ((C.chart i).toFun q) = (C.chart j).toFun q) ∧
    ∀ z ∈ (C.chartChange i j).source, (C.chartChange i j z ∈ openStrip ↔ z ∈ openStrip) ∧
      (C.chartChange i j z ∈ closedStrip ↔ z ∈ closedStrip) := by
  rcases eq_or_ne i j with rfl | h
  · rw [chartChange_self]
    exact ⟨differentiableOn_id, differentiableOn_id, fun q _ => ⟨trivial, rfl⟩,
      fun z _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := ((C.chart i).exists_change (C.chart j)).choose_spec
    rw [chartChange, if_neg h]
    exact ⟨h1, h2, fun q hq => ⟨(h3.symm.subset (mem_image_of_mem _ hq)).1, h4 q hq⟩, h5⟩

/-- The change of coordinates at a common point. -/
theorem holoMap_chartChange {i j : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) :
    holoMap (C.chartChange i j) (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
      Complex.equivRealProdCLM ((C.chart j).toFun q) := by
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [((C.chartChange_spec i j).2.2.1 q ⟨hi, hj⟩).2]

variable [CompactSpace X] (hv : IsStripMap v Pm Pp)
include hv

/-- A closed set in the domain of a chart has a closed image. -/
theorem isClosed_image (i : Fin C.size) {K : Set X} (hK : IsClosed K) (hKi : K ⊆ C.nbhd i) :
    IsClosed ((C.chart i).toFun '' (K ∩ (C.chart i).source)) := by
  by_cases hd : Disjoint (C.nbhd i) (Pm ∪ Pp)
  · have hs : K ∩ (C.chart i).source = K := inter_eq_left.2 fun q hq => by
      rw [C.source_eq]
      exact ⟨hKi hq, disjoint_left.1 hd (hKi hq)⟩
    rw [hs]
    refine (hK.isCompact.image_of_continuousOn
      ((C.chart i).continuousOn_toFun.mono ?_)).isClosed
    rw [← hs]
    exact inter_subset_right
  · obtain ⟨p, hp⟩ := not_disjoint_iff_nonempty_inter.1 hd
    have hcv := C.coord_eq i ⟨p, hp.1, hv.subset_boundary hp.2⟩
    refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => ?_))
    set B := Metric.closedBall w 1
    have hcpt : IsCompact ((C.chart i).toFun '' (K ∩ {q | q ∉ Pm ∪ Pp ∧ v q ∈ B})) := by
      refine ((hK.inter (hv.isClosed_setOf_mem_of_isCompact
        (isCompact_closedBall w 1))).isCompact).image_of_continuousOn
          ((C.chart i).continuousOn_toFun.mono fun q hq => ?_)
      rw [C.source_eq]
      exact ⟨hKi hq.1, hq.2.1⟩
    have hwn : w ∉ (C.chart i).toFun '' (K ∩ {q | q ∉ Pm ∪ Pp ∧ v q ∈ B}) := by
      rintro ⟨q, hq, rfl⟩
      exact hw ⟨q, ⟨hq.1, C.source_eq i ▸ ⟨hKi hq.1, hq.2.1⟩⟩, rfl⟩
    filter_upwards [hcpt.isClosed.isOpen_compl.mem_nhds hwn,
      Metric.closedBall_mem_nhds w one_pos] with z hz hzB
    rintro ⟨q, hq, rfl⟩
    refine hz ⟨q, ⟨hq.1, disjoint_left.1 (C.disjoint_source i) hq.2, ?_⟩, rfl⟩
    rw [← hcv hq.2]
    exact hzB

variable {L : Fin C.size → Fin C.size → X → Fib d} {a b c e : Fin C.size → X → ℝ}

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- A common point of two different charts is not at east infinity. -/
theorem notMem_east {i j : Fin C.size} (hij : i ≠ j) {q : X} (hi : q ∈ C.nbhd i)
    (hj : q ∈ C.nbhd j) : q ∉ E := fun hE =>
  hij (C.puncture_unique q (.inr hE) i j hi hj)

omit [CompactSpace X] hv [BorderedRiemannSurface X] in
/-- The field vanishes off the supports of the weights. -/
theorem field_eq_zero {i j : Fin C.size} {q : X} (h : q ∉ tsupport (a i) ∩ tsupport (b j)) :
    C.field L a b i j q = 0 := by
  ext w l
  rcases not_and_or.1 h with h | h <;> simp [field, image_eq_zero_of_notMem_tsupport h]

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- The field is smooth in the source of the first chart. -/
theorem contMDiffOn_field (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fib d) ∞ (C.field L a b i j) (C.chart i).source := by
  intro q hq
  by_cases hj : q ∈ tsupport (b j)
  · have hab : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => a i p * b j p) (C.chart i).source q :=
      ((ha.smooth i).mul (hb.smooth j)).contMDiffAt.contMDiffWithinAt
    have hqj := C.mem_source hq (hb.subset j hj)
    rcases eq_or_ne i j with rfl | hij
    · exact (hab.smul (contMDiffWithinAt_const (c := ContinuousLinearMap.id ℝ _))).congr
        (fun p hp => by simp [field, hL.self i p hp]) (by simp [field, hL.self i q hq])
    · have hqE : q ∉ E := C.notMem_east hij
        (C.mem_nbhd hq) (hb.subset j hj)
      have hE : (C.nbhd i ∩ C.nbhd j ∩ ((C.chart i).source ∩ (C.chart j).source)) ∈ 𝓝 q :=
        inter_mem (inter_mem ((C.isOpen_nbhd i).mem_nhds (C.mem_nbhd hq))
          ((C.isOpen_nbhd j).mem_nhds (hb.subset j hj)))
          (((C.chart i).open_source.inter (C.chart j).open_source).mem_nhds ⟨hq, hqj⟩)
      refine (hab.smul (((hL.smooth i j).mono fun p hp => ⟨hp.2, C.notMem_east hij hp.1.1 hp.1.2⟩)
        |>.contMDiffAt hE).contMDiffWithinAt).congr (fun p _ => rfl) rfl
  · exact (contMDiffWithinAt_const (c := (0 : Fib d))).congr_of_eventuallyEq
      (nhdsWithin_le_nhds (((isClosed_tsupport _).isOpen_compl.mem_nhds hj)) |>
        eventually_of_mem <| fun p hp => C.field_eq_zero fun h => hp h.2)
      (C.field_eq_zero fun h => hj h.2)

/-- Read in its chart, the field is smooth on the strip up to the edges. -/
theorem contDiffOn_field (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) : ContDiffOn ℝ ∞ (chartField (C.chart i) (C.field L a b i j)) strip :=
  contDiffOn_chartField hv _ (C.disjoint_source i)
    (C.isClosed_image hv i ((isClosed_tsupport (a i)).inter (isClosed_tsupport (b j)))
      fun _ h => ha.subset i h.1)
    (fun _ h => C.field_eq_zero h) (C.contMDiffOn_field hL ha hb i j)

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- The field takes real vectors to real ones on the edges. -/
theorem field_real (hL : C.IsFrame L) (hb : C.IsWeight b) (i j : Fin C.size) {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1) {w : Fin d → ℂ} (hw : w ∈ CR.realSubspace d) :
    chartField (C.chart i) (C.field L a b i j) x w ∈ CR.realSubspace d := by
  by_cases hxt : toC x ∈ (C.chart i).target
  · set q := (C.chart i).invFun (toC x)
    rw [chartField_of_mem _ _ hxt]
    have hq : q ∈ (C.chart i).source := (C.chart i).map_target' hxt
    have hqb : q ∈ (𝓡∂ 2).boundary X := ((C.chart i).symm_mem_boundary_iff hxt).2 fun h => by
      rcases hx with h' | h' <;>
        simp [openStrip, Complex.equivRealProdCLM_symm_apply, h'] at h
    show (a i q * b j q) • L i j q w ∈ _
    rcases eq_or_ne (b j q) 0 with h0 | h0
    · simp [h0]
    refine Submodule.smul_mem _ _ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [hL.self i q hq]
      exact hw
    · have hj : q ∈ C.nbhd j := hb.subset j (subset_tsupport _ h0)
      exact hL.real i j q ⟨⟨hq, C.mem_source hq hj⟩,
        C.notMem_east hij (C.mem_nbhd hq) hj⟩ hqb w hw
  · simp [chartField_of_notMem _ _ hxt]

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- Near a puncture at an end the field is the identity of its chart or zero. -/
theorem eventually_field_eq (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    {i : Fin C.size} (j : Fin C.size) {p : X} (hp : p ∈ Pm ∪ Pp) (hpi : p ∈ C.nbhd i) :
    ∀ᶠ q in 𝓝 p, q ∈ (C.chart i).source →
      C.field L a b i j q = if i = j then ContinuousLinearMap.id ℝ _ else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · filter_upwards [ha.one p (.inl hp) i hpi, hb.one p (.inl hp) i hpi] with q h1 h2 hq
    simp only [field, hL.self i q hq, h1, h2, mul_one, one_smul, if_pos]
  · filter_upwards [(isClosed_tsupport (b j)).isOpen_compl.mem_nhds fun h =>
      hij (C.puncture_unique p (.inl hp) i j hpi (hb.subset j h))] with q hq _
    rw [if_neg hij]
    exact C.field_eq_zero fun h => hq h.2

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- A chart with its puncture is a neighbourhood of it. -/
theorem insert_source_mem_nhds {i : Fin C.size} {p : X} (hp : p ∈ Pm ∪ Pp) (hpi : p ∈ C.nbhd i) :
    insert p (C.chart i).source ∈ 𝓝 p := by
  refine mem_of_superset ((C.isOpen_nbhd i).mem_nhds hpi) fun q hq => ?_
  by_cases hqp : q ∈ Pm ∪ Pp
  · exact .inl (C.puncture_single i ⟨.inl hqp, hq⟩ ⟨.inl hp, hpi⟩)
  · exact .inr (by rw [C.source_eq]; exact ⟨hq, hqp⟩)

omit [CompactSpace X] in
/-- Far up in a chart at the upper end the field is the identity of that chart or zero. -/
theorem exists_field_top (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) {p : X} (hp : p ∈ Pp) (hpi : p ∈ C.nbhd i) :
    ∃ R : ℝ, ∀ x ∈ strip, R < x.2 → chartField (C.chart i) (C.field L a b i j) x =
      if i = j then ContinuousLinearMap.id ℝ _ else 0 := by
  obtain ⟨R, hR⟩ := exists_high_top hv hp (C.chart i) (C.insert_source_mem_nhds (.inr hp) hpi)
    (C.coord_eq i ⟨p, hpi, hv.subset_boundary (.inr hp)⟩)
    (C.eventually_field_eq hL ha hb j (.inr hp) hpi)
  refine ⟨R, fun x hx h => ?_⟩
  obtain ⟨h1, h2⟩ := hR (toC x)
    (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using h)
  rw [chartField_of_mem _ _ h1]
  exact h2 ((C.chart i).map_target' h1)

omit [CompactSpace X] in
/-- Far down in a chart at the lower end the field is the identity of that chart or zero. -/
theorem exists_field_bot (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) {p : X} (hp : p ∈ Pm) (hpi : p ∈ C.nbhd i) :
    ∃ R : ℝ, ∀ x ∈ strip, x.2 < R → chartField (C.chart i) (C.field L a b i j) x =
      if i = j then ContinuousLinearMap.id ℝ _ else 0 := by
  obtain ⟨R, hR⟩ := exists_high_bot hv hp (C.chart i) (C.insert_source_mem_nhds (.inl hp) hpi)
    (C.coord_eq i ⟨p, hpi, hv.subset_boundary (.inl hp)⟩)
    (C.eventually_field_eq hL ha hb j (.inl hp) hpi)
  refine ⟨R, fun x hx h => ?_⟩
  obtain ⟨h1, h2⟩ := hR (toC x)
    (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using h)
  rw [chartField_of_mem _ _ h1]
  exact h2 ((C.chart i).map_target' h1)

omit [CompactSpace X] in
/-- **The fields at the ends**: far up, and far down, a field is the identity or zero, and it is
zero between different charts. -/
theorem exists_field_far (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) : ∃ (R : ℝ) (top bot : Fib d),
      (top = 0 ∨ i = j ∧ top = ContinuousLinearMap.id ℝ _) ∧
      (bot = 0 ∨ i = j ∧ bot = ContinuousLinearMap.id ℝ _) ∧ ∀ x ∈ strip,
        (R < x.2 → chartField (C.chart i) (C.field L a b i j) x = top) ∧
        (x.2 < -R → chartField (C.chart i) (C.field L a b i j) x = bot) := by
  set f := chartField (C.chart i) (C.field L a b i j) with hf
  have hoff : ∀ x, toC x ∉ (C.chart i).region → f x = 0 := fun x hx =>
    chartField_of_notMem _ _ fun h => hx ((C.chart i).target_eq.subset h).1
  have him : ∀ x : ℝ × ℝ, (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hmem : ∀ x ∈ strip, toC x ∈ closedStrip := fun x hx => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1
  by_cases hd : Disjoint (C.nbhd i) (Pm ∪ Pp)
  · obtain ⟨R, hR⟩ := (C.region_bounded i hd).subset_closedBall 0
    refine ⟨|R|, 0, 0, .inl rfl, .inl rfl, fun x _ => ⟨fun h => hoff x fun hr => ?_,
      fun h => hoff x fun hr => ?_⟩⟩
    all_goals
      have h' := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hr))
      rw [him] at h'
      linarith [le_abs_self R, le_abs_self x.2, neg_abs_le x.2]
  obtain ⟨p, hpi, hp⟩ := not_disjoint_iff.1 hd
  have hc₀ : ∀ c₀ : Fib d, c₀ = (if i = j then ContinuousLinearMap.id ℝ _ else 0) →
      c₀ = 0 ∨ i = j ∧ c₀ = ContinuousLinearMap.id ℝ _ := fun c₀ h => by
    split_ifs at h with hij
    exacts [.inr ⟨hij, h⟩, .inl h]
  rcases hp with hp | hp
  · obtain ⟨R₀, hR₀⟩ := C.region_bot i ⟨p, hpi, hp⟩
    obtain ⟨R₁, hR₁⟩ := C.exists_field_bot hv hL ha hb i j hp hpi
    refine ⟨|R₀| + |R₁|, 0, _, .inl rfl, hc₀ _ rfl, fun x hx => ⟨fun h => hoff x fun hr => ?_,
      fun h => hR₁ x hx (by linarith [neg_abs_le R₁, abs_nonneg R₀])⟩⟩
    have hr' : x.2 < R₀ := by rw [hR₀] at hr; simpa [him] using hr
    linarith [le_abs_self R₀, abs_nonneg R₁]
  · obtain ⟨R₀, hR₀⟩ := C.region_top i ⟨p, hpi, hp⟩
    obtain ⟨R₁, hR₁⟩ := C.exists_field_top hv hL ha hb i j hp hpi
    refine ⟨|R₀| + |R₁|, _, 0, hc₀ _ rfl, .inl rfl, fun x hx =>
      ⟨fun h => hR₁ x hx (by linarith [le_abs_self R₁, abs_nonneg R₀]),
        fun h => hoff x fun hr => ?_⟩⟩
    have hr' : R₀ < x.2 := by rw [hR₀] at hr; simpa [him] using hr
    linarith [neg_abs_le R₀, abs_nonneg R₁]

/-- **Transfers exist.** -/
theorem exists_transfer (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (i j : Fin C.size) : ∃ τ : Transfer d, τ.map = C.chartChange i j ∧
      ∀ x ∈ strip, τ.mult x = chartField (C.chart i) (C.field L a b i j) x := by
  set f := chartField (C.chart i) (C.field L a b i j) with hf
  obtain ⟨F, hF, hFf⟩ := TR.exists_extension_strip (C.contDiffOn_field hv hL ha hb i j)
  obtain ⟨hd, hd', hov, hst⟩ := C.chartChange_spec i j
  have hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ CR.realSubspace d,
      f x w ∈ CR.realSubspace d := fun x _ hx w hw => C.field_real hL hb i j hx hw
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨R, top, bot, htop, hbot, hfar⟩ := C.exists_field_far hv hL ha hb i i
    -- the field and its derivative are bounded
    set W : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact W).exists_bound_of_continuousOn
      ((hF.continuous.prodMk (hF.continuous_fderiv (by simp))).continuousOn)
    have hconst : ∀ (c₀ : Fib d) (s : Set (ℝ × ℝ)), IsOpen s →
        (∀ x ∈ strip ∩ s, f x = c₀) → ∀ x ∈ strip ∩ s, fderiv ℝ F x = 0 := fun c₀ s hs h x hx => by
      refine (hFf x hx.1).2.trans ((fderivWithin_inter (hs.mem_nhds hx.2)).symm.trans ?_)
      exact (fderivWithin_congr (f₁ := f) (f := fun _ => c₀) h (h x hx)).trans
        (fderivWithin_const_apply c₀)
    have hn : ∀ {c₀ : Fib d}, (c₀ = 0 ∨ i = i ∧ c₀ = ContinuousLinearMap.id ℝ _) → ‖c₀‖ ≤ 1 := by
      rintro _ (rfl | ⟨-, rfl⟩)
      · simp
      · exact ContinuousLinearMap.norm_id_le
    have hbd : ∀ x ∈ strip, ‖F x‖ ≤ max B 1 ∧ ‖fderiv ℝ F x‖ ≤ max B 1 := by
      intro x hx
      by_cases h1 : |R| + 1 < x.2
      · have hR : R < x.2 := by linarith [le_abs_self R]
        rw [(hFf x hx).1, (hfar x hx).1 hR, hconst top {y | R < y.2}
          (isOpen_lt continuous_const continuous_snd) (fun y hy => (hfar y hy.1).1 hy.2) x ⟨hx, hR⟩]
        exact ⟨(hn htop).trans (le_max_right _ _), ContinuousLinearMap.opNorm_zero.trans_le
          (le_max_of_le_right zero_le_one)⟩
      by_cases h2 : x.2 < -(|R| + 1)
      · have hR : x.2 < -R := by linarith [le_abs_self R]
        rw [(hFf x hx).1, (hfar x hx).2 hR, hconst bot {y | y.2 < -R}
          (isOpen_lt continuous_snd continuous_const) (fun y hy => (hfar y hy.1).2 hy.2) x ⟨hx, hR⟩]
        exact ⟨(hn hbot).trans (le_max_right _ _), ContinuousLinearMap.opNorm_zero.trans_le
          (le_max_of_le_right zero_le_one)⟩
      have h := hB x ⟨hx.1, not_lt.1 h2, not_lt.1 h1⟩
      exact ⟨(norm_fst_le _).trans (h.trans (le_max_left _ _)),
        (norm_snd_le _).trans (h.trans (le_max_left _ _))⟩
    have hone : ∀ z : ℂ, deriv (C.chartChange i i) z = 1 := fun z => by
      rw [C.chartChange_self]
      exact deriv_id z
    refine ⟨
      { map := C.chartChange i i
        differentiableOn := hd
        differentiableOn_symm := hd'
        mem_open_iff := fun z hz => (hst z hz).1
        mem_closed_iff := fun z hz => (hst z hz).2
        mult := F
        smooth := hF
        support_subset := fun x _ => by rw [C.chartChange_self]; trivial
        real := fun x hx he w hw => by rw [(hFf x hx).1]; exact hreal x hx he w hw
        bound := max B 1 + 1
        bounded := fun x hx => ⟨(hbd x hx.2).1.trans (le_add_of_nonneg_right zero_le_one),
          (hbd x hx.2).2.trans (le_add_of_nonneg_right zero_le_one),
          by rw [hone, norm_one]; linarith [le_max_right B 1],
          by rw [hone, norm_one]; linarith [le_max_right B 1]⟩ },
      rfl, fun x hx => (hFf x hx).1⟩
  · -- between different charts the field has compact support
    set K := tsupport (a i) ∩ tsupport (b j)
    have hKs : K ⊆ (C.chart i).source ∩ (C.chart j).source := fun q hq => by
      have hi := ha.subset i hq.1
      have hj := hb.subset j hq.2
      have hnp : q ∉ Pm ∪ Pp := fun hp => hij (C.puncture_unique q (.inl hp) i j hi hj)
      exact ⟨C.source_eq i ▸ ⟨hi, hnp⟩, C.source_eq j ▸ ⟨hj, hnp⟩⟩
    set K' := Complex.equivRealProdCLM '' ((C.chart i).toFun '' K)
    have hK' : IsCompact K' := (((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
      |>.image_of_continuousOn ((C.chart i).continuousOn_toFun.mono fun q hq => (hKs hq).1)).image
        Complex.equivRealProdCLM.continuous
    have hK0 : ∀ x ∉ K', f x = 0 := fun x hx => by
      by_cases hxt : toC x ∈ (C.chart i).target
      · rw [hf, chartField_of_mem _ _ hxt]
        refine C.field_eq_zero fun h => hx ⟨toC x, ⟨_, h, (C.chart i).right_inv' hxt⟩, ?_⟩
        simp
      · exact chartField_of_notMem _ _ hxt
    obtain ⟨τ, hτ, hτK⟩ := Transfer.exists_of_compact (C.chartChange i j) hd hd'
      (fun z hz => (hst z hz).1) (fun z hz => (hst z hz).2) hF hK'
      (fun x hx => by
        obtain ⟨z, ⟨q, hq, rfl⟩, rfl⟩ := hx
        show toC _ ∈ _
        rw [toC, ContinuousLinearEquiv.symm_apply_apply]
        exact (hov q (hKs hq)).1)
      (fun x hx he => by
        rw [(hFf x hx).1]
        exact hreal x hx he)
    refine ⟨τ, hτ, fun x hx => ?_⟩
    by_cases hxK : x ∈ K'
    · rw [hτK.1 x hxK, (hFf x hx).1]
    · rw [hτK.2 ((hFf x hx).1.trans (hK0 x hxK))]
      exact (hK0 x hxK).symm

variable (hL : C.IsFrame L) (ha : C.IsWeight a) (hb : C.IsWeight b) (hc : C.IsWeight c)
  (he : C.IsWeight e)

/-- The transfer between two charts for the weights `a`, `b`. -/
def transfer (i j : Fin C.size) : Transfer d :=
  (C.exists_transfer hv hL ha hb i j).choose

/-- Its change of coordinates depends on the charts alone. -/
theorem transfer_map (i j : Fin C.size) : (C.transfer hv hL ha hb i j).map = C.chartChange i j :=
  (C.exists_transfer hv hL ha hb i j).choose_spec.1

/-- **The field of a transfer**, on the strip. -/
theorem transfer_mult (i j : Fin C.size) {x : ℝ × ℝ} (hx : x ∈ strip) :
    (C.transfer hv hL ha hb i j).mult x = chartField (C.chart i) (C.field L a b i j) x :=
  (C.exists_transfer hv hL ha hb i j).choose_spec.2 x hx

/-- **The change of coordinates of a transfer** at a common point of the charts. -/
theorem holoMap_transfer {i j : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) :
    holoMap (C.transfer hv hL ha hb i j).map (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
      Complex.equivRealProdCLM ((C.chart j).toFun q) := by
  rw [C.transfer_map hv hL ha hb]
  exact C.holoMap_chartChange hi hj

/-- **The transfers at the ends**: far up and far down they are zero or the identity of one chart,
and their derivatives vanish. -/
theorem exists_transfer_far (i j : Fin C.size) : ∃ R : ℝ, ∀ x ∈ strip, R < |x.2| →
    fderiv ℝ (C.transfer hv hL ha hb i j).mult x = 0 ∧
      ((C.transfer hv hL ha hb i j).mult x = 0 ∨
        i = j ∧ (C.transfer hv hL ha hb i j).mult x = ContinuousLinearMap.id ℝ _) := by
  obtain ⟨R, top, bot, htop, hbot, hfar⟩ := C.exists_field_far hv hL ha hb i j
  refine ⟨R, fun x hx hR => ?_⟩
  set τ := C.transfer hv hL ha hb i j
  have hconst : ∀ (c₀ : Fib d) (s : Set (ℝ × ℝ)), IsOpen s →
      (∀ y ∈ strip ∩ s, chartField (C.chart i) (C.field L a b i j) y = c₀) → x ∈ s →
      fderiv ℝ τ.mult x = 0 ∧ τ.mult x = c₀ := fun c₀ s hs h hxs => by
    have hm : ∀ y ∈ strip ∩ s, τ.mult y = c₀ := fun y hy =>
      (C.transfer_mult hv hL ha hb i j hy.1).trans (h y hy)
    refine ⟨?_, hm x ⟨hx, hxs⟩⟩
    refine ((τ.smooth.differentiable (by simp) x).fderivWithin
      (TR.uniqueDiffOn_stripSet x hx)).symm.trans
        ((fderivWithin_inter (hs.mem_nhds hxs)).symm.trans ?_)
    exact (fderivWithin_congr (f₁ := τ.mult) (f := fun _ => c₀) hm (hm x ⟨hx, hxs⟩)).trans
      (fderivWithin_const_apply c₀)
  rcases lt_abs.1 hR with h | h
  · obtain ⟨h0, h1⟩ := hconst top {y | R < y.2} (isOpen_lt continuous_const continuous_snd)
      (fun y hy => (hfar y hy.1).1 hy.2) h
    exact ⟨h0, by rwa [h1]⟩
  · obtain ⟨h0, h1⟩ := hconst bot {y | y.2 < -R} (isOpen_lt continuous_snd continuous_const)
      (fun y hy => (hfar y hy.1).2 hy.2) (show x.2 < -R by linarith)
    exact ⟨h0, by rwa [h1]⟩

omit [CompactSpace X] [BorderedRiemannSurface X] hv ha hb hc he in
/-- The cocycle holds at every common point. -/
theorem frame_comp (hL : C.IsFrame L) {i j l : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) (hl : q ∈ (C.chart l).source) :
    (L i j q).comp (L j l q) = L i l q := by
  by_cases hE : q ∈ E
  · have h := fun m (hm : q ∈ (C.chart m).source) =>
      C.puncture_unique q (.inr hE) m i (C.mem_nbhd hm) (C.mem_nbhd hi)
    rw [h j hj, h l hl, hL.self i q hi]
    rfl
  · exact hL.comp i j l q ⟨⟨⟨hi, hj⟩, hl⟩, hE⟩

/-- **The product of two transfers.** -/
theorem transfer_mult_comp (i j l : Fin C.size) {x : ℝ × ℝ} (hx : x ∈ strip)
    (η : ℝ × ℝ → Fin d → ℂ) :
    (C.transfer hv hL ha hb i j).mult x ((C.transfer hv hL hc he j l).mult
      (holoMap (C.transfer hv hL ha hb i j).map x)
        (η (holoMap (C.transfer hv hL hc he j l).map
          (holoMap (C.transfer hv hL ha hb i j).map x)))) =
      chartField (C.chart i) (fun q => b j q * c j q) x •
        (C.transfer hv hL ha he i l).mult x (η (holoMap (C.transfer hv hL ha he i l).map x)) := by
  rw [C.transfer_mult hv hL ha hb i j hx, C.transfer_mult hv hL ha he i l hx]
  by_cases hxt : toC x ∈ (C.chart i).target
  · obtain ⟨q, hq, hqx⟩ : ∃ q ∈ (C.chart i).source,
        Complex.equivRealProdCLM ((C.chart i).toFun q) = x :=
      ⟨_, (C.chart i).map_target' hxt, by rw [(C.chart i).right_inv' hxt]; simp⟩
    subst hqx
    simp only [chartField_coord _ _ hq]
    rcases eq_or_ne (b j q) 0 with h0 | h0
    · simp [field, h0]
    have hqj := C.mem_source hq (hb.subset j (subset_tsupport _ h0))
    rw [C.holoMap_transfer hv hL ha hb hq hqj,
      C.transfer_mult hv hL hc he j l (by
        simpa [strip, closedStrip] using ((C.chart j).mem_region hqj).2),
      chartField_coord _ _ hqj]
    rcases eq_or_ne (e l q) 0 with h1 | h1
    · simp [field, h1]
    have hql := C.mem_source hq (he.subset l (subset_tsupport _ h1))
    rw [C.holoMap_transfer hv hL hc he hqj hql, C.holoMap_transfer hv hL ha he hq hql]
    simp only [field, smul_apply, map_smul, smul_smul, ← ContinuousLinearMap.comp_apply,
      C.frame_comp hL hq hqj hql]
    congr 1
    ring
  · simp [chartField_of_notMem _ _ hxt]

/-- **The products of the matrices**: if the inner weights sum to one the outer ones remain. -/
theorem isProduct_transfer (hsum : ∀ q, ∑ j, b j q * c j q = 1) :
    IsProduct (C.transfer hv hL ha hb) (C.transfer hv hL hc he) (C.transfer hv hL ha he) := by
  intro i l x hx η
  simp only [C.transfer_mult_comp hv hL ha hb hc he i _ l hx η]
  rw [← Finset.sum_smul]
  by_cases hxt : toC x ∈ (C.chart i).target
  · simp [chartField_of_mem _ _ hxt, hsum]
  · simp [C.transfer_mult hv hL ha he i l hx, chartField_of_notMem _ _ hxt]

omit ha hb hc he

/-- **The system of a cover.** -/
def system : GluingSystem (Fin C.size) d where
  glue := C.transfer hv hL C.isWeight_psi C.isWeight_plateau
  idem := C.isProduct_transfer hv hL C.isWeight_psi C.isWeight_plateau C.isWeight_psi
    C.isWeight_plateau C.sum_plateau_mul_psi

/-- The readings of the system. -/
abbrev reading : Fin C.size → Fin C.size → Transfer d :=
  C.transfer hv hL C.isWeight_plateau C.isWeight_plateau

/-- The cut-offs of the system: the diagonal of its matrix. -/
abbrev cutoff (j : Fin C.size) : Transfer d := C.system hv hL |>.glue j j

/-- The matrix that glues values of the strips. -/
abbrev gluing : Fin C.size → Fin C.size → Transfer d :=
  C.transfer hv hL C.isWeight_psi C.isWeight_psi

/-- A cut-off after a reading is the matrix of the system. -/
theorem isProduct_reading (j : Fin C.size) :
    IsProduct (fun _ _ : Unit => C.cutoff hv hL j) (fun (_ : Unit) i => C.reading hv hL j i)
      fun (_ : Unit) i => (C.system hv hL).glue j i := by
  intro _ l x hx η
  rw [Fintype.sum_unique]
  refine (C.transfer_mult_comp hv hL C.isWeight_psi C.isWeight_plateau C.isWeight_plateau
    C.isWeight_plateau j j l hx η).trans ?_
  show _ • _ = (C.transfer hv hL C.isWeight_psi C.isWeight_plateau j l).mult x _
  rw [C.transfer_mult hv hL C.isWeight_psi C.isWeight_plateau j l hx]
  by_cases hxt : toC x ∈ (C.chart j).target
  · simp only [chartField_of_mem _ _ hxt, field]
    set q := (C.chart j).invFun (toC x)
    by_cases h : C.psi j q = 0
    · simp [h]
    · rw [(eventually_nhdsSet_iff_forall.1 (C.plateau_one j) q
        (subset_tsupport _ h)).self_of_nhds, one_mul, one_smul]
      rfl
  · simp [chartField_of_notMem _ _ hxt]

/-- The system absorbs the gluing of values. -/
theorem isProduct_glue :
    IsProduct (C.system hv hL).glue (C.gluing hv hL) (C.gluing hv hL) :=
  C.isProduct_transfer hv hL C.isWeight_psi C.isWeight_plateau C.isWeight_psi C.isWeight_psi
    C.sum_plateau_mul_psi

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The values of a family in the frame of a chart, summed by the plateaus. -/
def patch (L : Fin C.size → Fin C.size → X → Fib d) (η : Fin C.size → TR.StripSections d p)
    (i : Fin C.size) (q : X) : Fin d → ℂ :=
  ∑ j, C.plateau j q • L i j q
    (CR.rep (η j) (Complex.equivRealProdCLM ((C.chart j).toFun q)))

omit [CompactSpace X] [BorderedRiemannSurface X] hv in
/-- The values in two frames differ by the change of frame. -/
theorem frame_patch (hL : C.IsFrame L) (η : Fin C.size → TR.StripSections d p) {i l : Fin C.size}
    {q : X} (hi : q ∈ (C.chart i).source) (hl : q ∈ (C.chart l).source) :
    L i l q (C.patch L η l q) = C.patch L η i q := by
  simp only [patch, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (C.plateau j q) 0 with h | h
  · simp [h]
  · rw [← ContinuousLinearMap.comp_apply,
      C.frame_comp hL hi hl (C.mem_source hi (C.plateau_subset j (subset_tsupport _ h)))]

/-- A family through transfers whose second weights are the plateaus. -/
theorem rep_combine_transfer (hp : p ≠ ⊤) (η : Fin C.size → TR.StripSections d p)
    (i : Fin C.size) {q : X} (hq : q ∈ (C.chart i).source) (ha : C.IsWeight a) :
    CR.rep (combine (C.transfer hv hL ha C.isWeight_plateau) p η i)
        (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
      a i q • C.patch L η i q := by
  have hx : Complex.equivRealProdCLM ((C.chart i).toFun q) ∈ strip := by
    simpa [strip, closedStrip] using ((C.chart i).mem_region hq).2
  rw [rep_combine hp _ _ _ hx, patch, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.transfer_mult hv hL ha C.isWeight_plateau i j hx, chartField_coord _ _ hq]
  rcases eq_or_ne (C.plateau j q) 0 with h | h
  · simp [field, h]
  · rw [C.holoMap_transfer hv hL ha C.isWeight_plateau hq
      (C.mem_source hq (C.plateau_subset j (subset_tsupport _ h)))]
    simp [field, smul_smul]

/-- **A section is the patched field cut off.** -/
theorem rep_section (hp2 : 2 < p) (hp : p ≠ ⊤) (η : (C.system hv hL).sections p) (i : Fin C.size)
    {q : X} (hq : q ∈ (C.chart i).source) :
    CR.rep (η.1 i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
      C.psi i q • C.patch L η.1 i q := by
  have h := C.rep_combine_transfer hv hL hp η.1 i hq C.isWeight_psi
  rwa [show combine (C.transfer hv hL C.isWeight_psi C.isWeight_plateau) p η.1 = η.1 from
    ((C.system hv hL).mem_sections_iff hp2 hp).1 η.2] at h

/-- **A reading is the patched field on the plateau.** -/
theorem rep_reading (hp : p ≠ ⊤) (η : Fin C.size → TR.StripSections d p) (i : Fin C.size)
    {q : X} (hq : q ∈ (C.chart i).source) :
    CR.rep (combine (C.reading hv hL) p η i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
      C.plateau i q • C.patch L η i q :=
  C.rep_combine_transfer hv hL hp η i hq C.isWeight_plateau

end SourceCover

end BorderedFloer.Strips
