import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RelabelIso
import Canon.Lemmas.CobordismLow.Transfer.DisjUnion
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ComponentSplit

/-!
# Splitting a framed 1-bordism along a union of components

An open set of times and positions which meets the curve of a framed 1-bordism in a closed set
cuts it into two parts with the same framings, between the framed points at its ends which lie in
them. The bordism is a relabelling of the disjoint union of the parts, so it is isomorphic to
that union composed with arcs at both ends.

## Main definitions

* `CobordismLow.FramedPoints.restrict X s`: the framed points of `X` in `s`.
* `CobordismLow.FramedBordism.part M U`: the part of `M` in `U`.
* `CobordismLow.FramedBordism.splitRelabelling`: the relabelling onto the union of the two parts.

## Main results

* `CobordismLow.FramedBordism.nonempty_iso_split`: a bordism is the union of its parts between
  arcs.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedPoints

open scoped Classical in
/-- The framed points of `X` in `s`. -/
def restrict (X : FramedPoints) (s : Set Ambient) : FramedPoints where
  carrier := X.carrier.filter (· ∈ s)
  frame u := if u ∈ s then X.frame u else 0
  linearIndependent u hu := by
    rw [Finset.mem_filter] at hu
    rw [if_pos hu.2]
    exact X.linearIndependent u hu.1
  frame_eq_zero u hu := by
    split_ifs with h
    · exact X.frame_eq_zero u fun hX ↦ hu (Finset.mem_filter.2 ⟨hX, h⟩)
    · rfl

/-- The points of a restriction. -/
theorem mem_restrict {X : FramedPoints} {s : Set Ambient} {u : Ambient} :
    u ∈ (X.restrict s).carrier ↔ u ∈ X.carrier ∧ u ∈ s := by
  classical
  exact Finset.mem_filter

/-- A point kept by a restriction keeps its basis. -/
theorem frame_restrict_of_mem {X : FramedPoints} {s : Set Ambient} {u : Ambient} (h : u ∈ s) :
    (X.restrict s).frame u = X.frame u := by
  classical
  exact if_pos h

end FramedPoints

open FramedSurface

namespace FramedBordism

variable {X Y : FramedPoints} (M : FramedBordism X Y) {U : Set (ℝ × Ambient)}

/-- Near either end the membership of a point in an open set which cuts the curve in a closed set
is that of its end point. -/
theorem exists_collar_mem_iff (hU : IsOpen U) (hC : IsClosed (M.curve ∩ U)) :
    ∃ δ > 0, ∀ q ∈ M.toSurface.carrier,
      (q.2.1 < δ → q.2.2 ∈ X.carrier ∧ (q.2 ∈ U ↔ ((0 : ℝ), q.2.2) ∈ U)) ∧
        (M.length - δ < q.2.1 → q.2.2 ∈ Y.carrier ∧ (q.2 ∈ U ↔ (M.length, q.2.2) ∈ U)) :=
  let ⟨δ, hδ, h⟩ := M.oriented.exists_collar_mem_iff hU hC
  ⟨δ, hδ, fun q hq ↦ h q.2 ((M.mem_curve_iff q).2 hq)⟩

open scoped Classical in
/-- The surface of the part of `M` in an open set. -/
def partSurface (U : Set (ℝ × Ambient)) (hU : IsOpen U) : FramedSurface :=
  ofLocal {q | q ∈ M.toSurface.carrier ∧ q.2 ∈ U}
    (fun q ↦ if q.2 ∈ U then M.toSurface.frame q else 0)
    (fun q hq ↦ by
      split_ifs with h
      · exact M.toSurface.frame_eq_zero q fun hm ↦ hq ⟨hm, h⟩
      · rfl)
    fun q hq ↦ ⟨M.toSurface,
      Filter.Eventually.mono ((hU.preimage continuous_snd).mem_nhds hq.2) fun r hr ↦
        ⟨and_iff_left hr, if_pos hr⟩⟩

/-- The part agrees with the bordism over the open set. -/
theorem agreeOn_partSurface (hU : IsOpen U) :
    AgreeOn (Prod.snd ⁻¹' U) (M.partSurface U hU) M.toSurface := fun q hq ↦ by
  classical
  exact ⟨and_iff_left hq, if_pos hq⟩

/-- The source points in `U`. -/
abbrev sourcePart (_M : FramedBordism X Y) (U : Set (ℝ × Ambient)) : FramedPoints :=
  X.restrict ((fun x ↦ ((0 : ℝ), x)) ⁻¹' U)

/-- The target points in `U`. -/
abbrev targetPart (U : Set (ℝ × Ambient)) : FramedPoints :=
  Y.restrict ((fun y ↦ (M.length, y)) ⁻¹' U)

/-- Where a surface is the sheet of `Z`, the part in `U` is the sheet of the points of `Z` over
which `U` lies. -/
theorem agreeOn_partSurface_restrict (hU : IsOpen U) {Z : FramedPoints} {A : Set SurfaceSpace}
    {s : Set Ambient} (hZ : AgreeOn A M.toSurface Z.sheet)
    (hs : ∀ q ∈ A, q ∈ M.toSurface.carrier → (q.2 ∈ U ↔ q.2.2 ∈ s)) :
    AgreeOn A (M.partSurface U hU) (Z.restrict s).sheet := fun q hq ↦ by
  have hiff : q ∈ (M.partSurface U hU).carrier ↔ q ∈ (Z.restrict s).sheet.carrier := by
    refine ⟨fun h ↦ FramedPoints.mem_restrict.2
      ⟨(hZ q hq).1.1 h.1, (hs q hq h.1).1 h.2⟩, fun h ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := FramedPoints.mem_restrict.1 h
    have hm := (hZ q hq).1.2 h₁
    exact ⟨hm, (hs q hq hm).2 h₂⟩
  refine ⟨hiff, ?_⟩
  by_cases h : q ∈ (M.partSurface U hU).carrier
  · rw [(M.agreeOn_partSurface hU q h.2).2, (hZ q hq).2]
    funext i
    change _ = (((Z.restrict s).frame q.2.2 i).1, (((Z.restrict s).frame q.2.2 i).2, (0 : Ambient)))
    rw [FramedPoints.frame_restrict_of_mem ((hs q hq h.1).1 h.2)]
    rfl
  · rw [(M.partSurface U hU).frame_eq_zero q h,
      (Z.restrict s).sheet.frame_eq_zero q fun h' ↦ h (hiff.2 h')]

/-- The part of `M` in an open set which cuts it in a closed set. -/
def part (U : Set (ℝ × Ambient)) (hU : IsOpen U) (hC : IsClosed (M.curve ∩ U)) :
    FramedBordism (M.sourcePart U) (M.targetPart U) where
  length := M.length
  toSurface := M.partSurface U hU
  length_nonneg := M.length_nonneg
  isHeightInvariant a := eq_of_agreeOn_univ fun q _ ↦ by
    classical
    have h := M.isHeightInvariant.mem_iff (q.1 - a) q
    have h' := M.isHeightInvariant.frame_eq (q.1 - a) q
    refine ⟨?_, ?_⟩
    · rw [mem_translate, sub_zero]
      exact and_congr_left' h.symm
    · rw [frame_translate, sub_zero]
      change (if q.2 ∈ U then M.toSurface.frame (q.1 - a, q.2) else 0) =
        if q.2 ∈ U then M.toSurface.frame q else 0
      rw [h']
  isCompact_slab := by
    have he : (M.partSurface U hU).carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc 0 M.length) =
        M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc 0 M.length) ∩
          Prod.snd ⁻¹' (M.curve ∩ U) := by
      ext q
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, (M.mem_curve_iff q).2 h.1.1, h.1.2⟩,
        fun h ↦ ⟨⟨h.1.1, h.2.2⟩, h.1.2⟩⟩
    rw [he]
    exact M.isCompact_slab.inter_right (hC.preimage continuous_snd)
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    obtain ⟨δ', hδ', h⟩ := M.exists_collar_mem_iff hU hC
    refine ⟨min δ δ', lt_min hδ hδ',
      M.agreeOn_partSurface_restrict hU
        (hX.mono fun q (hq : q.2.1 < min δ δ') ↦ hq.trans_le (min_le_left _ _))
        fun q hq hm ↦ ((h q hm).1 (lt_of_lt_of_le hq (min_le_right _ _))).2,
      M.agreeOn_partSurface_restrict hU
        (hY.mono fun q (hq : M.length - min δ δ' < q.2.1) ↦
          show M.length - δ < q.2.1 by linarith [min_le_left δ δ'])
        fun q (hq : M.length - min δ δ' < q.2.1) hm ↦
          ((h q hm).2 (by linarith [min_le_right δ δ'])).2⟩

/-- A part includes into the bordism. -/
theorem isFramedMap_partSurface (hU : IsOpen U) :
    IsFramedMap id (M.partSurface U hU) M.toSurface :=
  ⟨fun _ hp ↦ hp.1, contDiffOn_id, fun p hp i ↦ by
    rw [fderivWithin_apply_of_eventuallyEq_id EventuallyEq.rfl rfl
      (((M.partSurface U hU).isTangentFrame p hp).2.2 i), id_eq,
      (M.agreeOn_partSurface hU p hp.2).2]⟩

variable (hU : IsOpen U) (hC : IsClosed (M.curve ∩ U))

/-- The open set which holds the other points of the curve. -/
abbrev coPart (U : Set (ℝ × Ambient)) : Set (ℝ × Ambient) :=
  (M.curve ∩ U)ᶜ

/-- The other points form a closed set. -/
theorem isClosed_curve_inter_coPart (hU : IsOpen U) : IsClosed (M.curve ∩ M.coPart U) :=
  M.oriented.isClosed_carrier_inter_compl hU

open scoped Classical in
/-- The bijection of points onto the union of the two restrictions by membership. -/
def pointSplit {Z : FramedPoints} (s s' : Set Ambient)
    (h : ∀ u ∈ Z.carrier, u ∈ s' ↔ u ∉ s) :
    Z.Bijection ((Z.restrict s).disjUnion (Z.restrict s')) where
  toEquiv :=
    { toFun := fun u ↦ ⟨if (u : Ambient) ∈ s then pointTag 0 u else pointTag 1 u,
        FramedPoints.mem_carrier_disjUnion.2 (by
          split_ifs with hs
          exacts [.inl ⟨u, FramedPoints.mem_restrict.2 ⟨u.2, hs⟩, rfl⟩,
            .inr ⟨u, FramedPoints.mem_restrict.2 ⟨u.2, (h u u.2).2 hs⟩, rfl⟩])⟩
      invFun := fun x ↦ ⟨unshiftCoords x, by
        rcases FramedPoints.mem_carrier_disjUnion.1 x.2 with ⟨u, hu, e⟩ | ⟨u, hu, e⟩ <;>
          rw [← e, unshiftCoords_pointTag] <;> exact (FramedPoints.mem_restrict.1 hu).1⟩
      left_inv := fun u ↦ Subtype.ext (by
        change unshiftCoords (if (u : Ambient) ∈ s then _ else _) = _
        split_ifs <;> exact unshiftCoords_pointTag _ _)
      right_inv := fun x ↦ Subtype.ext (by
        change (if unshiftCoords (x : Ambient) ∈ s then _ else _) = _
        rcases FramedPoints.mem_carrier_disjUnion.1 x.2 with ⟨u, hu, e⟩ | ⟨u, hu, e⟩ <;>
          rw [← e, unshiftCoords_pointTag] <;>
          obtain ⟨hu, hs⟩ := FramedPoints.mem_restrict.1 hu <;>
          simp only [← e, unshiftCoords_pointTag]
        · rw [if_pos hs]
        · rw [if_neg ((h u hu).1 hs)]) }
  frame_toEquiv u := by
    change ((Z.restrict s).disjUnion (Z.restrict s')).frame
      (if (u : Ambient) ∈ s then _ else _) = _
    split_ifs with hs
    · rw [FramedPoints.frame_disjUnion_pointTag_zero, FramedPoints.frame_restrict_of_mem hs]
    · rw [FramedPoints.frame_disjUnion_pointTag_one,
        FramedPoints.frame_restrict_of_mem ((h u u.2).2 hs)]

/-- The source points are those of the two parts. -/
def splitSource :
    X.Bijection ((M.sourcePart U).disjUnion (M.sourcePart (M.coPart U))) :=
  pointSplit _ _ fun u hu ↦ by
    obtain ⟨δ, hδ, hX, -⟩ := M.exists_collar
    have hm : ((0 : ℝ), u) ∈ M.curve :=
      (hX ((0 : ℝ), ((0 : ℝ), u)) (show (0 : ℝ) < δ from hδ)).1.2 hu
    simp [coPart, hm]

/-- The target points are those of the two parts. -/
def splitTarget :
    Y.Bijection ((M.targetPart U).disjUnion (M.targetPart (M.coPart U))) :=
  pointSplit _ _ fun u hu ↦ by
    obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
    have hm : (M.length, u) ∈ M.curve :=
      (hY ((0 : ℝ), (M.length, u)) (show M.length - δ < M.length by linarith)).1.2 hu
    simp [coPart, hm]

open scoped Classical in
/-- The position of a point of a bordism in the union of its parts. -/
def splitPos (U : Set (ℝ × Ambient)) (x : ℝ × Ambient) : Ambient :=
  if x ∈ U then pointTag 0 x.2 else pointTag 1 x.2

include hU hC in
/-- Near a point of either part the splitting is a tag. -/
theorem exists_eventuallyEq_splitPos (p : SurfaceSpace) :
    ((overPlane fun q ↦ splitPos U q.2) =ᶠ[𝓝[M.toSurface.carrier] p] surfaceTag 0 ∧ p.2 ∈ U) ∨
      ((overPlane fun q ↦ splitPos U q.2) =ᶠ[𝓝[M.toSurface.carrier] p] surfaceTag 1 ∧
        p.2 ∈ M.coPart U) := by
  classical
  by_cases h : p.2 ∈ U
  · refine .inl ⟨eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono ((hU.preimage continuous_snd).mem_nhds h) fun q hq ↦ ?_), h⟩
    change ((q.1, (q.2.1, splitPos U q.2)) : SurfaceSpace) = surfaceTag 0 q
    rw [splitPos, if_pos (show q.2 ∈ U from hq)]
    rfl
  · have hco : p.2 ∈ M.coPart U := fun h' ↦ h h'.2
    refine .inr ⟨?_, hco⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hC.isOpen_compl.preimage continuous_snd).mem_nhds hco)] with q hq hq'
    change ((q.1, (q.2.1, splitPos U q.2)) : SurfaceSpace) = surfaceTag 1 q
    rw [splitPos, if_neg fun hqU ↦ hq' ⟨(M.mem_curve_iff q).2 hq, hqU⟩]
    rfl

/-- The splitting is a framed map. -/
theorem isFramedMap_splitPos :
    IsFramedMap (overPlane fun q ↦ splitPos U q.2) M.toSurface
      ((M.partSurface U hU).disjUnion (M.partSurface (M.coPart U) hC.isOpen_compl)) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp i ↦ ?_⟩
  · rcases M.exists_eventuallyEq_splitPos hU hC _ with ⟨he, h⟩ | ⟨he, h⟩ <;>
      rw [he.self_of_nhdsWithin hp]
    · exact (surfaceTag_mem_disjUnion_left _ _).2 ⟨hp, h⟩
    · exact (surfaceTag_mem_disjUnion_right _ _).2 ⟨hp, h⟩
  · rcases M.exists_eventuallyEq_splitPos hU hC _ with ⟨he, -⟩ | ⟨he, -⟩ <;>
      exact (contDiff_surfaceTag _).contDiffWithinAt.congr_of_eventuallyEq_of_mem he hp
  · rcases M.exists_eventuallyEq_splitPos hU hC _ with ⟨he, h⟩ | ⟨he, h⟩ <;>
      rw [he.fderivWithin_eq (he.self_of_nhdsWithin hp), he.self_of_nhdsWithin hp,
        fderivWithin_apply_of_mem_span (hasFDerivAt_surfaceTag _ p).hasFDerivWithinAt
          ((M.toSurface.isTangentFrame p hp).2.2 i)]
    · rw [frame_disjUnion_left, (M.agreeOn_partSurface hU p h).2]
    · rw [frame_disjUnion_right, (M.agreeOn_partSurface hC.isOpen_compl p h).2]

/-- Cutting a bordism into its two parts, keeping height and time. -/
def splitRelabelling :
    Relabelling (M.splitSource (U := U)) (M.splitTarget (U := U)) M
      ((M.part U hU hC).disjUnion
        (M.part (M.coPart U) hC.isOpen_compl (M.isClosed_curve_inter_coPart hU))) where
  pos := splitPos U
  posInv x := unshiftCoords x.2
  isFramedMap := M.isFramedMap_splitPos hU hC
  isFramedMap_inv := .of_surfaceTag
    ((M.isFramedMap_partSurface hU).congr fun p _ ↦ by
      simp [overPlane, surfaceTag, unshiftCoords_pointTag])
    ((M.isFramedMap_partSurface hC.isOpen_compl).congr fun p _ ↦ by
      simp [overPlane, surfaceTag, unshiftCoords_pointTag])
  left_inv p _ := by
    classical
    simp only [overPlane, splitPos]
    split_ifs <;> rw [unshiftCoords_pointTag]
  right_inv p hp := by
    classical
    rcases (mem_disjUnion _ _).1 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [overPlane, splitPos, surfaceTag, unshiftCoords_pointTag]
      rw [if_pos (show (q.2.1, q.2.2) ∈ U from hq.2)]
    · simp only [overPlane, splitPos, surfaceTag, unshiftCoords_pointTag]
      rw [if_neg fun h : (q.2.1, q.2.2) ∈ U ↦ hq.2 ⟨(M.mem_curve_iff q).2 hq.1, h⟩]
  length_eq := (max_self M.length).symm
  exists_collar := by
    classical
    obtain ⟨δ, hδ, h⟩ := M.exists_collar_mem_iff hU hC
    refine ⟨δ, hδ, fun q hq ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
    · obtain ⟨hX, hi⟩ := (h q hq).1 ht
      rw [FramedPoints.Bijection.toFun_of_mem _ hX]
      exact if_congr hi rfl rfl
    · obtain ⟨hY, hi⟩ := (h q hq).2 ht
      rw [FramedPoints.Bijection.toFun_of_mem _ hY]
      exact if_congr hi rfl rfl

/-- A bordism is isomorphic to the union of its two parts between arcs. -/
theorem nonempty_iso_split :
    Nonempty (M ≅ (arcs (M.splitSource (U := U))).comp
      (((M.part U hU hC).disjUnion
        (M.part (M.coPart U) hC.isOpen_compl (M.isClosed_curve_inter_coPart hU))).comp
          (arcs (M.splitTarget (U := U)).symm))) :=
  (M.splitRelabelling hU hC).nonempty_iso_arcs

end FramedBordism

end CobordismLow
