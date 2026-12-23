/-
Functions on the regions of a diagram and of its model stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit

/-!
# Functions on the regions of the model

The torus of a model stabilisation, without the new circles and with the neck, lies in one region.
So a function on the regions of the diagram, continued over the torus by its value at the point of
the connected sum, is one on the regions of the model, and every function on the regions of the
model is of this form off the circles.

## Main definitions

* `FloerAnalysis.Stab.modelOff`: the points of the model off its circles.
* `FloerAnalysis.Stab.pushDomain`: the continuation to the model.
* `FloerAnalysis.Stab.pullDomain`: the restriction to the old surface.

## Main results

* `FloerAnalysis.Stab.pushDomain_constant`, `FloerAnalysis.Stab.pullDomain_constant`: both are
  constant on the regions.
-/

open Set Metric Topology Filter HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- A function that is constant near every point of an open set is constant on its components. -/
theorem eq_of_forall_eventually_eq {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℤ}
    (hf : ∀ p ∈ U, ∀ᶠ q in 𝓝 p, f q = f p) {p q : X} (hq : q ∈ connectedComponentIn U p) :
    f q = f p :=
  isPreconnected_connectedComponentIn.constant
    (fun r hr => (continuousAt_const.congr
      ((hf r (connectedComponentIn_subset _ _ hr)).mono fun _ h => h.symm)).continuousWithinAt) hq
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩))

/-- The points of the model off its circles. -/
def modelOff (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1) : Set (ModelSurface c) :=
  offCurves (fun i => range (modelCircles D c D.lower torusLower i))
    fun i => range (modelCircles D c D.upper torusUpper i)

open Classical in
/-- The continuation to the model of a function on the old surface: the value at the point of the
connected sum off the old piece. -/
def pushDomain (c : BoundaryCoordinates D.Surface 1) (f : D.Surface → ℤ) : ModelSurface c → ℤ :=
  fun q => if q ∈ (oldPiece c).target then f ((oldPiece c).symm q) else f (c.point 0)

open Classical in
/-- The restriction to the old surface of a function on the model, continued over the small disc
by its value at one point of the neck. -/
def pullDomain (c : BoundaryCoordinates D.Surface 1) (g : ModelSurface c → ℤ) : D.Surface → ℤ :=
  fun p => if p ∈ (oldPiece c).source then g (oldPiece c p)
    else g (oldPiece c ((c.coord 0).symm 1))

/-- The continuation keeps the values on the old piece. -/
theorem pushDomain_apply (f : D.Surface → ℤ) {p : D.Surface} (hp : p ∈ (oldPiece c).source) :
    pushDomain c f (oldPiece c p) = f p := by
  rw [pushDomain, if_pos ((oldPiece c).map_source hp), (oldPiece c).left_inv hp]

/-- The restriction keeps the values on the old piece. -/
theorem pullDomain_apply (g : ModelSurface c → ℤ) {p : D.Surface}
    (hp : p ∈ (oldPiece c).source) : pullDomain c g p = g (oldPiece c p) :=
  if_pos hp

/-- The neck with the torus, without the new circles. -/
def neckSet (c : BoundaryCoordinates D.Surface 1) : Set (ModelSurface c) :=
  newMap c '' ((newMap c).source \ (range torusLower ∪ range torusUpper))

/-- The neck set is open. -/
theorem isOpen_neckSet : IsOpen (neckSet c) :=
  (newMap c).isOpen_image_of_subset_source ((newMap c).open_source.sdiff
    (isClosed_torusCircles.1.union isClosed_torusCircles.2)) sdiff_subset

include hc in
/-- The neck set is connected. -/
theorem isPreconnected_neckSet : IsPreconnected (neckSet c) := by
  refine IsPreconnected.image ?_ _ ((newMap c).continuousOn.mono sdiff_subset)
  rw [newMap_source c hc,
    show ((torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4))ᶜ \
        (range torusLower ∪ range torusUpper) =
      (range torusLower ∪ range torusUpper)ᶜ \
        (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4) from by
      ext; simp only [Set.mem_sdiff, mem_compl_iff]; tauto]
  exact isPreconnected_sdiff_disc (torusCoordinates.coord 0) torusCoordinates_target
    (by norm_num) (by norm_num) (isClosed_torusCircles.1.union isClosed_torusCircles.2).isOpen_compl
    isPreconnected_compl_torusCircles fun y hy h =>
      h.elim (Set.disjoint_left.1 disjoint_torusCoord_source.1 hy)
        (Set.disjoint_left.1 disjoint_torusCoord_source.2 hy)

/-- The points of the old piece in the neck set are points of the coordinate disc. -/
theorem mem_coord_of_mem_neckSet {p : D.Surface} (hp : p ∈ (oldPiece c).source)
    (h : oldPiece c p ∈ neckSet c) : p ∈ (c.coord 0).source := by
  obtain ⟨y, hy, he⟩ := h
  exact mem_coord_source_of_mem_newMap_target c (oldPiece_source_subset c hp)
    (by rw [← coe_oldPiece, ← he]; exact (newMap c).map_source hy.1)

/-- The old points of the coordinate disc are in the neck set. -/
theorem oldMap_mem_neckSet {p : D.Surface} (hp' : p ∈ (oldMap c).source)
    (hpc : p ∈ (c.coord 0).source) : oldMap c p ∈ neckSet c := by
  have hn := oldMap_mem_newMap_target c hp' hpc
  obtain ⟨-, -, hy, -⟩ := coord_of_oldMap_eq_newMap c hp' ((newMap c).map_target hn)
    ((newMap c).right_inv hn).symm
  exact ⟨_, ⟨(newMap c).map_target hn, fun h => h.elim
    (Set.disjoint_left.1 disjoint_torusCoord_source.1 hy)
    (Set.disjoint_left.1 disjoint_torusCoord_source.2 hy)⟩, (newMap c).right_inv hn⟩

include hc in
/-- The base point of the neck lies in the old piece, in the coordinate disc. -/
theorem neckPoint_mem : (c.coord 0).symm 1 ∈ (oldPiece c).source ∧
    (c.coord 0).symm 1 ∈ (c.coord 0).source := by
  have h1 : (1 : ℂ) ∈ (c.coord 0).target := by rw [hc]; simp
  refine ⟨?_, (c.coord 0).map_target h1⟩
  rw [oldPiece_source]
  rintro ⟨v, hv, he⟩
  rw [(c.coord 0).symm.injOn (show v ∈ (c.coord 0).target by
      rw [hc]; exact closedBall_subset_ball (by norm_num) hv) h1 he,
    mem_closedBall_zero_iff, norm_one] at hv
  norm_num at hv

/-- The circles of the model. -/
theorem modelOff_eq :
    modelOff D c =
      (oldPiece c '' (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper)) ∪
        newMap c '' (range torusLower ∪ range torusUpper))ᶜ := by
  simp only [modelOff, offCurves, curveUnion, iUnion_range_modelCircles, image_union,
    coe_oldPiece, Function.comp_apply]
  rw [union_union_union_comm]

include hc hdis

/-- The old circles lie in the old piece, outside the coordinate disc. -/
theorem circles_subset :
    curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper) ⊆
      (oldPiece c).source \ (c.coord 0).source := by
  obtain ⟨hl, hu, -⟩ := notMem_coord_source D c hdis
  rintro p (h | h) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  exacts [⟨mem_oldPiece_source c hc (hl i t), hl i t⟩,
    ⟨mem_oldPiece_source c hc (hu i t), hu i t⟩]

/-- The old points off the circles of the model are the points off the old circles. -/
theorem oldPiece_mem_offCurves_iff {p : D.Surface} (hp : p ∈ (oldPiece c).source) :
    oldPiece c p ∈ modelOff D c ↔
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  rw [modelOff_eq, offCurves, mem_compl_iff, mem_compl_iff, not_iff_not]
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨p', hp', he⟩ | h)
  · exact (oldPiece c).injOn (circles_subset (hc := hc) (hdis := hdis) hp').1 hp he ▸ hp'
  · exact absurd h (oldMap_notMem_newMap_image c (oldPiece_source_subset c hp)
      (Set.disjoint_union_right.2 disjoint_torusCoord_source) hc)

/-- The neck set lies off the circles of the model. -/
theorem neckSet_subset_offCurves :
    neckSet c ⊆ modelOff D c := by
  intro q hq
  rw [modelOff_eq, mem_compl_iff]
  intro h
  rcases h with ⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩
  · obtain ⟨hps, hpc⟩ := circles_subset (hc := hc) (hdis := hdis) hp
    exact hpc (mem_coord_of_mem_neckSet hps hq)
  · obtain ⟨y', hy', he⟩ := hq
    exact hy'.2 ((newMap c).injOn hy'.1 (torusCircles_subset_source c hc hy) he ▸ hy)

omit hdis in
/-- A point off the circles of the model and off the old piece is in the neck set. -/
theorem mem_neckSet_of_notMem {q : ModelSurface c}
    (hq : q ∈ modelOff D c)
    (hn : q ∉ (oldPiece c).target) : q ∈ neckSet c := by
  rw [modelOff_eq, mem_compl_iff, mem_union, not_or] at hq
  by_cases hb : q ∈ torusBand c
  · obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨y, ⟨hy.1, fun h => hq.2 (mem_image_of_mem _ h)⟩, rfl⟩
  · obtain ⟨y, hy, -, rfl⟩ := exists_newMap_eq c hc (by simp [hn, hb] :
      q ∉ (oldPiece c).target ∪ torusBand c)
    exact ⟨y, ⟨hy, fun h => hq.2 (mem_image_of_mem _ h)⟩, rfl⟩

/-- The coordinate disc lies off the old circles and in one region. -/
theorem eq_point_of_mem_coord {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    {p : D.Surface} (hp : p ∈ (c.coord 0).source) : f p = f (c.point 0) := by
  have hsub : (c.coord 0).source ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun x hx h =>
    (circles_subset (hc := hc) (hdis := hdis) h).2 hx
  refine hf _ (hsub (c.point_mem 0)) _
    ((IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) hsub) hp)
  rw [← (c.coord 0).symm_image_target_eq_source, hc]
  exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)

/-- On the neck set the continuation is the value at the point of the connected sum. -/
theorem pushDomain_of_mem_neckSet {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    {q : ModelSurface c} (hq : q ∈ neckSet c) : pushDomain c f q = f (c.point 0) := by
  unfold pushDomain
  split_ifs with h
  · refine eq_point_of_mem_coord (hc := hc) (hdis := hdis) hf
      (mem_coord_of_mem_neckSet ((oldPiece c).map_target h) ?_)
    rwa [(oldPiece c).right_inv h]
  · rfl

/-- **The continuation of a function on the regions is one on the regions of the model.** -/
theorem pushDomain_constant {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p) :
    ∀ p ∈ modelOff D c,
      ∀ q ∈ connectedComponentIn (modelOff D c) p, pushDomain c f q = pushDomain c f p := by
  refine fun p _ q hq => eq_of_forall_eventually_eq (fun r hr => ?_) hq
  by_cases hn : r ∈ neckSet c
  · filter_upwards [isOpen_neckSet.mem_nhds hn] with s hs
    rw [pushDomain_of_mem_neckSet (hc := hc) (hdis := hdis) hf hs,
      pushDomain_of_mem_neckSet (hc := hc) (hdis := hdis) hf hn]
  · have ht : r ∈ (oldPiece c).target := by
      by_contra h
      exact hn (mem_neckSet_of_notMem (hc := hc) hr h)
    have hx := (oldPiece c).map_target ht
    have hoff := (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hx).1
      (by rwa [(oldPiece c).right_inv ht])
    have hev := DomainBoundary.eventually_eq_of_regions
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2) hf hoff
    filter_upwards [(oldPiece c).open_target.mem_nhds ht,
      ((oldPiece c).continuousAt_symm ht).eventually hev] with s hs hs'
    simp only [pushDomain, if_pos hs, if_pos ht, hs']

/-- A function on the regions of the model is constant on the neck set. -/
theorem eq_of_mem_neckSet {g : ModelSurface c → ℤ}
    (hg : ∀ p ∈ modelOff D c,
      ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p)
    {q r : ModelSurface c} (hq : q ∈ neckSet c) (hr : r ∈ neckSet c) : g q = g r :=
  hg r (neckSet_subset_offCurves (hc := hc) (hdis := hdis) hr) q
    ((isPreconnected_neckSet (hc := hc)).subset_connectedComponentIn hr
      (neckSet_subset_offCurves (hc := hc) (hdis := hdis)) hq)

/-- The restriction takes the value of the neck on the coordinate disc. -/
theorem pullDomain_of_mem_coord {g : ModelSurface c → ℤ}
    (hg : ∀ p ∈ modelOff D c,
      ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p)
    {p : D.Surface} (hp : p ∈ (c.coord 0).source) {r : ModelSurface c} (hr : r ∈ neckSet c) :
    pullDomain c g p = g r := by
  obtain ⟨hm', hmc⟩ := neckPoint_mem (hc := hc)
  have hm := oldPiece_source_subset c hm'
  unfold pullDomain
  split_ifs with h
  · exact eq_of_mem_neckSet (hc := hc) (hdis := hdis) hg
      (oldMap_mem_neckSet (oldPiece_source_subset c h) hp) hr
  · exact eq_of_mem_neckSet (hc := hc) (hdis := hdis) hg (oldMap_mem_neckSet hm hmc) hr

/-- **The restriction of a function on the regions of the model is one on the regions.** -/
theorem pullDomain_constant {g : ModelSurface c → ℤ}
    (hg : ∀ p ∈ modelOff D c,
      ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
        pullDomain c g q = pullDomain c g p := by
  refine fun p _ q hq => eq_of_forall_eventually_eq (fun r hr => ?_) hq
  obtain ⟨hm', hmc⟩ := neckPoint_mem (hc := hc)
  have hm := oldPiece_source_subset c hm'
  by_cases hn : r ∈ (c.coord 0).source
  · filter_upwards [(c.coord 0).open_source.mem_nhds hn] with s hs
    rw [pullDomain_of_mem_coord (hc := hc) (hdis := hdis) hg hs (oldMap_mem_neckSet hm hmc),
      pullDomain_of_mem_coord (hc := hc) (hdis := hdis) hg hn (oldMap_mem_neckSet hm hmc)]
  · have hx := mem_oldPiece_source c hc hn
    have hev := DomainBoundary.eventually_eq_of_regions
      (S := (modelDiagram D c hc hdis).Surface)
      (isClosed_iUnion_of_finite fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) hg
      ((oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hx).2 hr)
    filter_upwards [(oldPiece c).open_source.mem_nhds hx,
      ((oldPiece c).continuousAt hx).eventually hev] with s hs hs'
    simp only [pullDomain, if_pos hs, if_pos hx, hs']

end FloerAnalysis.Stab
