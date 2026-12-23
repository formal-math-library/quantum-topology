import Canon.CobordismProgram.Wall.Proofs.Strands.Graphs
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Labelled graphs as families with frames

A finite list of labelled maps of times and parameters, each with a positive scale, gives a
labelled family of curves whose frame along a graph is the velocity times the scale.  Reindexing
such a family gives the family of the pulled back maps, and a family is unchanged when its maps
are renamed.

## Main definitions

* `CobordismProgram.Strands.Curves m k l`: labelled maps with scales.
* `CobordismProgram.Strands.Curves.family`: their family with frames.
* `CobordismProgram.Strands.Curves.pull`: the pulled back maps.

## Main results

* `CobordismProgram.Strands.Curves.family_congr`, `reindex_family`.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open CobordismLow (Opens.value Opens.basePoint)

noncomputable section

namespace CobordismProgram.Strands

/-- Labelled maps of times and parameters with positive scales, whose graphs form a family. -/
structure Curves (m : ℕ) (k : Fin 1 → ℕ) (l : ℕ) where
  /-- The indices of the maps. -/
  Idx : Type
  finite : Finite Idx
  /-- The grid. -/
  grid : IntervalGrid k l
  /-- The maps. -/
  map : Idx → ℝ × TopologicalSimplex l → ℕ → ℝ
  /-- The scales of the frame. -/
  scale : Idx → ℝ × TopologicalSimplex l → ℝ
  /-- The labels. -/
  label : Idx → Fin m
  isGraphData : IsGraphData grid map
  scale_pos : ∀ i, ∀ q ∈ span grid, 0 < scale i q
  continuousOn_scale : ∀ i, ContinuousOn (scale i) (span grid)

namespace Curves

variable {m m' l : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

instance (C : Curves m k l) : Finite C.Idx :=
  C.finite

section Family

variable (C : Curves m k l)

/-- The labelled family of the graphs. -/
def bordism : BordismFamily 1 m k l where
  intervals := C.grid
  part β := graphs C.grid C.map {i | C.label i = β}
  isBordismFamily _ := C.isGraphData.isBordismFamily_graphs _
  disjoint β β' hne := disjoint_left.2 fun p ⟨hp, i, hi, e⟩ ⟨_, i', hi', e'⟩ ↦ hne (by
    obtain rfl : i = i' := C.isGraphData.eq_of_apply_eq hp e e'
    exact hi.symm.trans hi')

/-- The points of a part. -/
theorem mem_part_iff {β : Fin m} {p : Point 1 l} : p ∈ C.bordism.part β ↔
    (p.1.2 0, p.2) ∈ span C.grid ∧ ∃ i, C.label i = β ∧ C.map i (p.1.2 0, p.2) = p.1.1 :=
  Iff.rfl

/-- The union of the parts is the union of all graphs. -/
theorem total_bordism : C.bordism.total = graphs C.grid C.map univ := by
  ext p
  simp only [BordismFamily.total, bordism, mem_iUnion]
  exact ⟨fun ⟨_, hp, i, _, e⟩ ↦ ⟨hp, i, trivial, e⟩, fun ⟨hp, i, _, e⟩ ↦ ⟨_, hp, i, rfl, e⟩⟩

/-- A point of the family lies over the box. -/
theorem mem_span (p : C.bordism.total) : (p.1.1.2 0, p.1.2) ∈ span C.grid :=
  (C.total_bordism.le p.2).1

/-- The graph through a point. -/
def index (p : C.bordism.total) : C.Idx :=
  (C.total_bordism.le p.2).2.choose

/-- A point lies on its graph. -/
theorem map_index (p : C.bordism.total) :
    C.map (C.index p) (p.1.1.2 0, p.1.2) = p.1.1.1 :=
  (C.total_bordism.le p.2).2.choose_spec.2

/-- A point lies on no other graph. -/
theorem index_eq (p : C.bordism.total) {i : C.Idx}
    (h : C.map i (p.1.1.2 0, p.1.2) = p.1.1.1) : C.index p = i :=
  C.isGraphData.eq_of_apply_eq (C.mem_span p) (C.map_index p) h

/-- The graph through a point is locally constant. -/
theorem isLocallyConstant_index : IsLocallyConstant C.index := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
  rw [nhds_subtype_eq_comap, eventually_comap]
  filter_upwards [C.isGraphData.eventually_eq (C.mem_span p) (C.map_index p)] with x hx q hq
  subst hq
  exact hx.2 _ (C.map_index q)

/-- The frame at a point. -/
def frame (p : C.bordism.total) : Ambient 1 :=
  C.scale (C.index p) (p.1.1.2 0, p.1.2) •
    liftVelocity (C.map (C.index p)) (p.1.1.2 0, p.1.2)

/-- The frame at the point of a graph. -/
theorem frame_eq {p : C.bordism.total} {i : C.Idx}
    (h : C.map i (p.1.1.2 0, p.1.2) = p.1.1.1) :
    C.frame p = C.scale i (p.1.1.2 0, p.1.2) • liftVelocity (C.map i) (p.1.1.2 0, p.1.2) := by
  rw [frame, C.index_eq p h]

/-- The time component of the frame is the scale. -/
theorem frame_time (p : C.bordism.total) :
    (C.frame p).2 0 = C.scale (C.index p) (p.1.1.2 0, p.1.2) := by
  simp [frame, liftVelocity]

/-- The frames vary continuously. -/
theorem continuous_frame : Continuous C.frame := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hc : Continuous fun x : C.bordism.total ↦ (x.1.1.2 0, x.1.2) := by fun_prop
  have hs : span C.grid ∈ 𝓝 (p.1.1.2 0, p.1.2) := (isOpen_span _).mem_nhds (C.mem_span p)
  refine ContinuousAt.congr ?_ ((C.isLocallyConstant_index.eventually_eq p).mono
    fun q hq ↦ show C.scale (C.index p) _ • liftVelocity (C.map (C.index p)) _ = C.frame q by
      rw [frame, hq])
  exact (((C.continuousOn_scale _).continuousAt hs).comp
    (f := fun x : C.bordism.total ↦ (x.1.1.2 0, x.1.2)) hc.continuousAt).smul
      (((C.isGraphData.continuousOn_liftVelocity _).continuousAt hs).comp
        (f := fun x : C.bordism.total ↦ (x.1.1.2 0, x.1.2)) hc.continuousAt)

/-- The frames are tangent. -/
theorem frame_mem (p : C.bordism.total) :
    C.frame p ∈ verticalTangent C.bordism.total p.1 := by
  refine Submodule.smul_mem _ _ ?_
  have h := C.isGraphData.liftVelocity_mem (mem_univ (C.index p)) (C.mem_span p)
  rw [← eq_sheetPoint (C.map_index p)] at h
  rwa [← C.total_bordism] at h

/-- The field of frames. -/
def field : TangentField (frameType 1 1) C.bordism.total where
  value p _ := C.frame p
  continuous_value := continuous_pi fun _ ↦ C.continuous_frame
  isAdmissible p := ⟨linearIndependent_unique_iff.2 fun h ↦
    ((C.scale_pos _ _ (C.mem_span p)).ne' ((C.frame_time p).symm.trans
      (congrFun (congrArg Prod.snd h) 0))), fun _ ↦ C.frame_mem p⟩

end Family

/-- The family with frames of labelled maps. -/
def family (C : Curves m k a.len) : StructuredFamily (fieldStructure (frameType 1 1)) m k a :=
  ⟨C.bordism, C.field⟩

/-- **Renaming the maps does not change the family.** -/
theorem family_congr {C C' : Curves m k a.len} (hgrid : C.grid = C'.grid) (e : C.Idx → C'.Idx)
    (he : Function.Surjective e) (hlabel : ∀ i, C'.label (e i) = C.label i)
    (hmap : ∀ i, ∀ q ∈ span C.grid, C'.map (e i) q = C.map i q)
    (hscale : ∀ i, ∀ q ∈ span C.grid, C'.scale (e i) q = C.scale i q) :
    C.family = C'.family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hgrid
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · constructor
    · rintro ⟨hq, i, hi, hpi⟩
      exact ⟨hgrid ▸ hq, e i, (hlabel i).trans hi, (hmap i _ hq).trans hpi⟩
    · rintro ⟨hq, i', hi, hpi⟩
      obtain ⟨i, rfl⟩ := he i'
      rw [← hgrid] at hq
      exact ⟨hq, i, (hlabel i).symm.trans hi, (hmap i _ hq).symm.trans hpi⟩
  · change C.frame ⟨p, hp⟩ = C'.frame ⟨p, hp'⟩
    set i := C.index ⟨p, hp⟩
    have hq : (p.1.2 0, p.2) ∈ span C.grid := C.mem_span ⟨p, hp⟩
    have hev : ∀ᶠ t in 𝓝 (p.1.2 0), C'.map (e i) (t, p.2) = C.map i (t, p.2) :=
      (((isOpen_span C.grid).preimage (Continuous.prodMk_left p.2)).eventually_mem hq).mono
        fun t ht ↦ hmap i _ ht
    have hv : liftVelocity (C'.map (e i)) (p.1.2 0, p.2) = liftVelocity (C.map i) (p.1.2 0, p.2) :=
      Prod.ext (funext fun j ↦
        Filter.EventuallyEq.deriv_eq (hev.mono fun t ht ↦ congrFun ht j)) rfl
    rw [C'.frame_eq (p := ⟨p, hp'⟩) (i := e i) ((hmap i _ hq).trans (C.map_index ⟨p, hp⟩))]
    change _ = C'.scale (e i) (p.1.2 0, p.2) • _
    rw [hv, hscale i _ hq]
    rfl

section Pull

variable (C : Curves m k b.len) (φ : Fin m → Option (Fin m'))
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)

/-- Points over the reindexed box lie over the box. -/
theorem mapsTo_span_reindex {I : IntervalGrid k b.len} :
    MapsTo (fun q ↦ (q.1, TopologicalSimplex.map f q.2)) (span (I.reindex g f)) (span I) :=
  fun _ hq ↦ ⟨((I 0).monotone_lo _ (Fin.zero_le (g 0 0))).trans_lt hq.1,
    hq.2.trans_le ((I 0).monotone_hi _ (Fin.le_last (g 0 _)))⟩

/-- The maps pulled back along a change of labels, intervals and parameters. -/
def pull : Curves m' k' a.len where
  Idx := {x : C.Idx × Fin m' // φ (C.label x.1) = some x.2}
  finite := Subtype.finite
  grid := C.grid.reindex g f
  map x q := C.map x.1.1 (q.1, TopologicalSimplex.map f q.2)
  scale x q := C.scale x.1.1 (q.1, TopologicalSimplex.map f q.2)
  label x := x.1.2
  isGraphData :=
    { exists_bound := by
        obtain ⟨N, hz, hs⟩ := C.isGraphData.exists_bound
        exact ⟨N, fun x q hq ↦ hz _ _ (mapsTo_span_reindex g f hq), fun x ↦
          ((hs x.1.1).pullback (TopologicalSimplex.map f).continuous).mono
            fun q hq ↦ mapsTo_span_reindex g f hq⟩
      bounded := fun x j ↦ (C.isGraphData.bounded x.1.1 j).subset (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨_, mapsTo_span_reindex g f hq, rfl⟩)
      injective := fun q hq x x' e ↦ by
        have h : x.1.1 = x'.1.1 := C.isGraphData.injective _ (mapsTo_span_reindex g f hq) e
        exact Subtype.ext (Prod.ext h (Option.some_injective _
          (x.2.symm.trans ((congrArg (φ ∘ C.label) h).trans x'.2)))) }
  scale_pos x q hq := C.scale_pos _ _ (mapsTo_span_reindex g f hq)
  continuousOn_scale x := (C.continuousOn_scale _).comp
    (continuous_fst.prodMk ((TopologicalSimplex.map f).continuous.comp
      continuous_snd)).continuousOn (mapsTo_span_reindex g f)

/-- **Reindexing gives the family of the pulled back maps.** -/
theorem reindex_family : C.family.reindex φ g f = (C.pull φ g f).family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · constructor
    · rintro ⟨hbox, γ, hγ, _, i, hi, hpi⟩
      exact ⟨(timeParam_mem_box_iff _ p).1 hbox, ⟨(i, β), (congrArg φ hi).trans hγ⟩, rfl, hpi⟩
    · intro hp
      obtain ⟨hq, x, hx, hpi⟩ := (C.pull φ g f).mem_part_iff.1 hp
      have hpart : (p.1, TopologicalSimplex.map f p.2) ∈ C.bordism.part (C.label x.1.1) :=
        by
          refine C.mem_part_iff.2 ⟨?_, x.1.1, rfl, ?_⟩
          · have h2 := @mapsTo_span_reindex _ _ _ _ g f C.grid (p.1.2 0, p.2)
            have h3 : (p.1.2 0, p.2) ∈ span (C.grid.reindex g f) := hq
            exact h2 h3
          · exact hpi
      exact ⟨(timeParam_mem_box_iff _ p).2 hq, C.label x.1.1, hx ▸ x.2, hpart⟩
  · set x := (C.pull φ g f).index ⟨p, hp'⟩
    set y : C.bordism.total := Opens.basePoint C.family φ g f ⟨p, hp⟩
    have hy : y.1 = (p.1, TopologicalSimplex.map f p.2) := rfl
    have hx : C.map x.1.1 (y.1.1.2 0, y.1.2) = y.1.1.1 := by
      rw [hy]
      exact (C.pull φ g f).map_index ⟨p, hp'⟩
    change C.frame y = (C.pull φ g f).frame ⟨p, hp'⟩
    rw [C.frame_eq hx, hy]
    rfl

end Pull

end Curves

end CobordismProgram.Strands
