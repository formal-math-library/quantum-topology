/-
The diagram of the connected sum with `S¹ × S²`.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.ModelMarked

/-!
# The diagram of a one-handle

A pointed diagram and a coordinate at a point off its circles and basepoints give the pointed
diagram of the connected sum with `S¹ × S²`: on the sewn surface, the old circles and the two
circles of the torus summand as the last circles of the families.  The half turn of the summand
fixes the disc of the sum up to sign, so it acts on the band.

## Main definitions

* `FloerAnalysis.OneHandle.oneHandleDiagram`: the diagram.
* `FloerAnalysis.OneHandle.summandTop`, `summandBottom`, `summandCore`: the crossings and the band
  in the model.

## Main results

* `FloerAnalysis.OneHandle.summand_inter`: the two crossings of the new circles.
* `FloerAnalysis.OneHandle.halfTurn_mem_coordDisc_iff`: the half turn keeps the discs at the
  puncture.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab BoundaryCoordinates HeegaardFloer

/-- The band misses the coordinate at the puncture, pointwise. -/
theorem notMem_torusCoord_source_of_mem_core {q : AngleTorus} (hq : q ∈ handleCore) :
    q ∉ (torusCoordinates.coord 0).source :=
  fun h => Set.disjoint_left.1 disjoint_torusCoord_source_handleCore h hq

/-- The lower circle lies in the band. -/
theorem torusLower_mem_core (t : Circle) : torusLower t ∈ handleCore :=
  circles_subset_handleCore (Or.inl ⟨t, rfl⟩)

/-- The upper circle lies in the band. -/
theorem handleUpper_mem_core (t : Circle) : handleUpper t ∈ handleCore :=
  circles_subset_handleCore (Or.inr ⟨t, rfl⟩)

/-- The half turn keeps every disc about the puncture. -/
theorem halfTurn_mem_coordDisc_iff (r : ℝ) (hr : r < 4) (q : AngleTorus) :
    halfTurn q ∈ (torusCoordinates.coord 0).symm '' closedBall 0 r ↔
      q ∈ (torusCoordinates.coord 0).symm '' closedBall 0 r := by
  set e := torusCoordinates.coord 0
  suffices h : ∀ q, q ∈ e.symm '' closedBall 0 r → halfTurn q ∈ e.symm '' closedBall 0 r from
    ⟨fun hq => halfTurn_halfTurn q ▸ h _ hq, h q⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv4 : ‖v‖ < 4 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hv) hr
  have ht : v ∈ e.target := by rw [torusCoordinates_target, mem_ball_zero_iff]; exact hv4
  have ht' : -v ∈ e.target := by rw [torusCoordinates_target, mem_ball_zero_iff, norm_neg]; exact hv4
  refine ⟨-v, by simpa using hv, ?_⟩
  obtain ⟨hq, -⟩ := (mem_scaledChart_source _ 0 _ _).1 (e.map_target ht)
  obtain ⟨hq', -⟩ := (mem_scaledChart_source _ 0 _ _).1 (e.map_target ht')
  have h1 : e (e.symm v) = v := e.right_inv ht
  have h2 : e (e.symm (-v)) = -v := e.right_inv ht'
  set p := e.symm v
  set p' := e.symm (-v)
  have hval : ∀ z : AngleTorus, e z = 4 * (AngleTorus.chart torusCenter z) := fun z => by
    show scaledChart _ 0 _ z = _
    rw [scaledChart_apply, sub_zero]
    rfl
  rw [hval] at h1 h2
  have hp := (AngleTorus.chart torusCenter).left_inv hq
  have hp' := (AngleTorus.chart torusCenter).left_inv hq'
  have hw : AngleTorus.chart torusCenter p' = -AngleTorus.chart torusCenter p := by
    linear_combination (h2 + h1) / 4
  rw [← hp, ← hp', hw, AngleTorus.chart_symm_apply, AngleTorus.chart_symm_apply, halfTurn_apply]
  have hc : (Circle.exp π)⁻¹ = Circle.exp π := Circle.ext (by simp [Circle.coe_exp])
  simp only [torusCenter, AngleTorus.mk, mul_inv, hc, Complex.neg_re, Complex.neg_im,
    Circle.exp_neg]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The crossing from which the bigons leave, in the model. -/
def summandTop : ModelSurface c := newMap c handleTop

/-- The crossing at which the bigons arrive, in the model. -/
def summandBottom : ModelSurface c := newMap c handleBottom

/-- The band about the new circles, in the model. -/
def summandCore : Set (ModelSurface c) := newMap c '' handleCore

variable (hc : (c.coord 0).target = ball 0 4)

include hc

omit [RiemannSurface X] in
/-- The band lies in the piece of the torus. -/
theorem handleCore_subset_source : handleCore ⊆ (newMap c).source := fun q hq => by
  rw [newMap_source c hc]
  exact notMem_small_disc torusCoordinates (notMem_torusCoord_source_of_mem_core hq)

omit [RiemannSurface X] in
/-- The band lies in the band of the product piece. -/
theorem summandCore_subset_torusBand : summandCore c ⊆ torusBand c := by
  rintro _ ⟨q, hq, rfl⟩
  exact newMap_mem_torusBand c hc (notMem_torusCoord_source_of_mem_core hq)

omit [RiemannSurface X] in
/-- The band is compact in the model. -/
theorem isCompact_summandCore : IsCompact (summandCore c) :=
  isCompact_handleCore.image_of_continuousOn
    ((newMap c).continuousOn.mono (handleCore_subset_source c hc))

omit [RiemannSurface X] in
/-- The band lies in the interior of the torus core. -/
theorem summandCore_subset_interior : summandCore c ⊆ interior (torusCore c) :=
  image_subset_interior_torusCore c hc disjoint_torusCoord_source_handleCore

omit [RiemannSurface X] hc in
/-- The new circles lie in the band. -/
theorem summandCircles_subset :
    range (newMap c ∘ torusLower) ⊆ summandCore c ∧
      range (newMap c ∘ handleUpper) ⊆ summandCore c :=
  ⟨range_subset_iff.2 fun t => ⟨_, torusLower_mem_core t, rfl⟩,
    range_subset_iff.2 fun t => ⟨_, handleUpper_mem_core t, rfl⟩⟩

omit [RiemannSurface X] in
/-- The two crossings of the new circles. -/
theorem summand_inter :
    range (newMap c ∘ torusLower) ∩ range (newMap c ∘ handleUpper) =
      {summandTop c, summandBottom c} := by
  rw [range_comp (newMap c) torusLower, range_comp (newMap c) handleUpper,
    ← ((newMap c).injOn.mono
      (circles_subset_handleCore.trans (handleCore_subset_source c hc))).image_inter
        subset_union_left subset_union_right,
    range_torusLower_inter_range_handleUpper, image_pair]
  rfl

omit [RiemannSurface X] in
/-- The two crossings are different in the model. -/
theorem summandTop_ne_summandBottom : summandTop c ≠ summandBottom c := fun h =>
  handleTop_ne_handleBottom ((newMap c).injOn
    (handleCore_subset_source c hc (circles_subset_handleCore (Or.inl crossings_mem.1.1)))
    (handleCore_subset_source c hc (circles_subset_handleCore (Or.inl crossings_mem.2.1))) h)

omit hc

variable (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- **The diagram of the connected sum with `S¹ × S²`.** -/
def oneHandleDiagram : PointedDiagram where
  genus := D.genus + 1
  k := D.k
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := Nat.succ_pos _
  Surface := ModelSurface c
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := inferInstance
  isOfType := isOfType_modelSurface c D.isOfType
  lower := modelCircles D c D.lower torusLower
  upper := modelCircles D c D.upper handleUpper
  w := oldMap c ∘ D.w
  lower_isSmoothEmbedding := isSmoothEmbedding_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).1 i t))
    D.lower_isSmoothEmbedding (fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t))
    (fun _ _ h => congrArg Prod.fst h) (AngleTorus.contMDiff_fst 1)
    fun s => by
      rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
      exact one_ne_zero
  upper_isSmoothEmbedding := isSmoothEmbedding_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).2.1 i t))
    D.upper_isSmoothEmbedding
    (fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t))
    (fun _ _ h => congrArg Prod.fst h) contMDiff_handleUpper velocity_handleUpper_ne_zero
  lower_disjoint := disjoint_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).1 i t))
    D.lower_disjoint fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t)
  upper_disjoint := disjoint_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).2.1 i t))
    D.upper_disjoint fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t)
  transverse := transverse_modelCircles hc hdis
    (fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t))
    (fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t))
    fun _ _ h => transverse_handle h
  w_injective := injective_oldMap_w hdis
  w_notMem := oldMap_w_notMem_modelCircles hc hdis
    (fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t))
    fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t)
  lower_component p hp := by
    rw [iUnion_range_modelCircles] at hp ⊢
    exact existsUnique_mem_component c hc
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (hdis.mono_right fun x hx => Or.inl (Or.inl hx)) (notMem_coord_source D c hdis).2.2
      (isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed
      disjoint_torusCoord_source.1 isPreconnected_compl_torusLower.1 D.lower_component hp
  upper_component p hp := by
    rw [iUnion_range_modelCircles] at hp ⊢
    exact existsUnique_mem_component c hc
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      (hdis.mono_right fun x hx => Or.inl (Or.inr hx)) (notMem_coord_source D c hdis).2.2
      (isCompact_range continuous_handleUpper).isClosed
      (Set.disjoint_right.2 (forall_mem_range.2 handleCircle_notMem_torusCoord_source))
      isPreconnected_compl_handleUpper D.upper_component hp

end FloerAnalysis.OneHandle
