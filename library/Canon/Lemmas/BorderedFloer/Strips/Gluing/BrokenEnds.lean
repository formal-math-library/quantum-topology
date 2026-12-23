/-
The matrices of a cover at the charts of the punctures at an end.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.EndInsertion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers

/-!
# The charts at the ends of a cover

Near a puncture at an end the weights of its chart are one and those of the others vanish.  So far
along that end every transfer of a cover, for whatever weights, is the identity of that chart or
zero, and no other chart reaches there: the charts are the strips of a neck.

## Main results

* `BorderedFloer.Strips.SourceCover.eventually_isIsolatedCharts_top`,
  `BorderedFloer.Strips.SourceCover.eventually_isIsolatedCharts_bot`: the two ends.
* `BorderedFloer.Strips.SourceCover.eventually_weight_eq_zero_top`,
  `BorderedFloer.Strips.SourceCover.eventually_weight_eq_zero_bot`: the other weights there.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.SourceCover

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  [CompactSpace X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {d : ℕ}
  (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
  {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hL : C.IsFrame L) {a b : Fin C.size → X → ℝ} (ha : C.IsWeight a) (hb : C.IsWeight b)
  {γ : Type*} (ch : γ ↪ Fin C.size)

/-- Times where the fields of the charts of an end are the identity or zero and the weights of the
other charts vanish make those charts isolated. -/
theorem isIsolatedCharts_of_field {I : Set ℝ}
    (hfield : ∀ m i, ∀ x ∈ strip, x.2 ∈ I →
      chartField (C.chart (ch m)) (C.field L a b (ch m) i) x =
        if ch m = i then ContinuousLinearMap.id ℝ (Fin d → ℂ) else 0)
    (hzero : ∀ m i, i ≠ ch m → ∀ q ∈ (C.chart (ch m)).source,
      ((C.chart (ch m)).toFun q).im ∈ I → a i q = 0) :
    Gluing.IsIsolatedCharts (C.transfer hv hL ha hb) ch I := by
  refine ⟨fun m x hx hxI => ?_, fun m i x hx hor hI => ?_⟩
  · have h := fun i => (C.transfer_mult hv hL ha hb (ch m) i hx).trans (hfield m i x hx hxI)
    refine ⟨⟨(h (ch m)).trans (if_pos rfl), ?_⟩, fun i hi => (h i).trans (if_neg hi.symm)⟩
    simp [C.transfer_map hv hL ha hb, C.chartChange_self, holoMap]
  rcases eq_or_ne i (ch m) with rfl | hne
  · refine absurd ?_ (hor.resolve_left (not_not.2 rfl))
    simpa [C.transfer_map hv hL ha hb, C.chartChange_self, holoMap] using hI
  rw [C.transfer_mult hv hL ha hb i (ch m) hx]
  by_cases hxt : toC x ∈ (C.chart i).target
  swap
  · exact chartField_of_notMem _ _ hxt
  have hq : (C.chart i).invFun (toC x) ∈ (C.chart i).source := (C.chart i).map_target' hxt
  rw [chartField_of_mem _ _ hxt]
  rcases eq_or_ne (b (ch m) ((C.chart i).invFun (toC x))) 0 with h0 | h0
  · rw [field, h0]
    ext w l
    simp
  have hqm := C.mem_source hq (hb.subset (ch m) (subset_tsupport _ h0))
  have hT := C.holoMap_transfer hv hL ha hb hq hqm
  rw [show Complex.equivRealProdCLM ((C.chart i).toFun ((C.chart i).invFun (toC x))) = x by
    rw [(C.chart i).right_inv' hxt]; simp] at hT
  rw [hT] at hI
  have h1 := hzero m i hne _ hqm (by simpa using hI)
  rw [field, h1]
  ext w l
  simp

variable [Finite γ]

include hv ha in
omit [CompactSpace X] in
/-- Far up the chart of a puncture the weights of the other charts vanish. -/
theorem eventually_weight_eq_zero_top (hch : ∀ m, (C.nbhd (ch m) ∩ Pp).Nonempty) :
    ∀ᶠ R in atTop, ∀ m i, i ≠ ch m → ∀ p ∈ (C.chart (ch m)).source,
      ((C.chart (ch m)).toFun p).im ∈ Ici R → a i p = 0 := by
  choose q hqn hq using hch
  refine eventually_all.2 fun m => eventually_all.2 fun i => eventually_all.2 fun hne => ?_
  have hN : (tsupport (a i))ᶜ ∈ 𝓝 (q m) := (isClosed_tsupport _).isOpen_compl.mem_nhds fun h =>
    hne (C.puncture_unique _ (.inl (.inr (hq m))) i (ch m) (ha.subset i h) (hqn m))
  obtain ⟨R', hR'⟩ := exists_high_top hv (hq m) (C.chart (ch m))
    (C.insert_source_mem_nhds (.inr (hq m)) (hqn m))
    (C.coord_eq (ch m) ⟨q m, hqn m, hv.subset_boundary (.inr (hq m))⟩) hN
  filter_upwards [eventually_gt_atTop R'] with T hT p hp hlt
  refine image_eq_zero_of_notMem_tsupport ?_
  have := (hR' _ ((C.chart (ch m)).mem_region hp).2 (hT.trans_le (mem_Ici.1 hlt))).2
  rwa [(C.chart (ch m)).left_inv' hp, mem_compl_iff] at this

include hv ha in
omit [CompactSpace X] in
/-- Far down the chart of a puncture the weights of the other charts vanish. -/
theorem eventually_weight_eq_zero_bot (hch : ∀ m, (C.nbhd (ch m) ∩ Pm).Nonempty) :
    ∀ᶠ R in atTop, ∀ m i, i ≠ ch m → ∀ p ∈ (C.chart (ch m)).source,
      ((C.chart (ch m)).toFun p).im ∈ Iic (-R) → a i p = 0 := by
  choose q hqn hq using hch
  refine eventually_all.2 fun m => eventually_all.2 fun i => eventually_all.2 fun hne => ?_
  have hN : (tsupport (a i))ᶜ ∈ 𝓝 (q m) := (isClosed_tsupport _).isOpen_compl.mem_nhds fun h =>
    hne (C.puncture_unique _ (.inl (.inl (hq m))) i (ch m) (ha.subset i h) (hqn m))
  obtain ⟨R', hR'⟩ := exists_high_bot hv (hq m) (C.chart (ch m))
    (C.insert_source_mem_nhds (.inl (hq m)) (hqn m))
    (C.coord_eq (ch m) ⟨q m, hqn m, hv.subset_boundary (.inl (hq m))⟩) hN
  filter_upwards [eventually_gt_atTop (-R')] with T hT p hp hlt
  refine image_eq_zero_of_notMem_tsupport ?_
  have := (hR' _ ((C.chart (ch m)).mem_region hp).2
    (lt_of_le_of_lt (mem_Iic.1 hlt) (neg_lt.1 hT))).2
  rwa [(C.chart (ch m)).left_inv' hp, mem_compl_iff] at this

/-- **The upper end**: far up the charts of punctures there are isolated. -/
theorem eventually_isIsolatedCharts_top (hch : ∀ m, (C.nbhd (ch m) ∩ Pp).Nonempty) :
    ∀ᶠ R in atTop, Gluing.IsIsolatedCharts (C.transfer hv hL ha hb) ch (Ici R) := by
  have hzero := C.eventually_weight_eq_zero_top hv ha ch hch
  choose q hqn hq using hch
  choose R hR using fun m i => C.exists_field_top hv hL ha hb (ch m) i (hq m) (hqn m)
  filter_upwards [eventually_all.2 fun m => eventually_all.2 fun i => eventually_gt_atTop (R m i),
    hzero] with T hT hT'
  exact C.isIsolatedCharts_of_field hv hL ha hb ch
    (fun m i x hx hxI => hR m i x hx ((hT m i).trans_le hxI)) hT'

/-- **The lower end**: far down the charts of punctures there are isolated. -/
theorem eventually_isIsolatedCharts_bot (hch : ∀ m, (C.nbhd (ch m) ∩ Pm).Nonempty) :
    ∀ᶠ R in atTop, Gluing.IsIsolatedCharts (C.transfer hv hL ha hb) ch (Iic (-R)) := by
  have hzero := C.eventually_weight_eq_zero_bot hv ha ch hch
  choose q hqn hq using hch
  choose R hR using fun m i => C.exists_field_bot hv hL ha hb (ch m) i (hq m) (hqn m)
  filter_upwards [eventually_all.2 fun m => eventually_all.2 fun i => eventually_gt_atTop (-R m i),
    hzero] with T hT hT'
  exact C.isIsolatedCharts_of_field hv hL ha hb ch
    (fun m i x hx hxI => hR m i x hx (lt_of_le_of_lt (mem_Iic.1 hxI) (neg_lt.1 (hT m i)))) hT'

end BorderedFloer.Strips.SourceCover
