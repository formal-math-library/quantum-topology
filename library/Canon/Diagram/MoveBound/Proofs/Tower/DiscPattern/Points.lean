/-
The points of a cut piece on the edges of a placed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Cut
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Finset.Sort

/-!
# The points on the edges

The crossed edges of a cut piece on the segment of a dart are numbered from the tail by an affine
parameter.  From the other end they are numbered backwards, and in one region every one of them is
one point only.

## Main definitions

* `LowDimensionalTopology.Tower.param`: the affine parameter of a dart.
* `LowDimensionalTopology.Tower.IsPlacedCut.count`, `LowDimensionalTopology.Tower.IsPlacedCut.node`: the points.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.node_reversePoint`: the numbers from the other end.
-/

open Set Module Canon NormalSurfaces.Knottedness PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- An affine parameter that is zero at the tail and one at the head. -/
def param (Q : PatternedComplex) (pos : Fin Q.size → E) (d : Fin Q.size) : E →ᴬ[ℝ] ℝ :=
  if h : ∃ g : E →ᴬ[ℝ] ℝ, g (pos d) = 0 ∧ g (pos (Q.flip d)) = 1 then h.choose
  else ContinuousAffineMap.const ℝ E 0

variable {Q : PatternedComplex} {pos : Fin Q.size → E} {d e : Fin Q.size}
  {x y : E}

namespace IsPlaced

variable (h : IsPlaced Q pos)
include h

/-- The parameter at the two ends. -/
theorem param_spec (d : Fin Q.size) :
    param Q pos d (pos d) = 0 ∧ param Q pos d (pos (Q.flip d)) = 1 := by
  have hex : ∃ g : E →ᴬ[ℝ] ℝ, g (pos d) = 0 ∧ g (pos (Q.flip d)) = 1 := by
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.2 (h.pos_flip_ne d))
    refine ⟨f.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (f (pos d)), by simp, ?_⟩
    simpa [map_sub] using hf
  simp only [param, dif_pos hex]
  exact hex.choose_spec

/-- The parameter of a combination of the ends. -/
theorem param_combo (d : Fin Q.size) (t : ℝ) :
    param Q pos d ((1 - t) • pos d + t • pos (Q.flip d)) = t := by
  obtain ⟨h0, h1⟩ := h.param_spec d
  rw [show param Q pos d ((1 - t) • pos d + t • pos (Q.flip d)) = _ from
    Convex.combo_affine_apply (f := (param Q pos d).toAffineMap) (by ring)]
  simp [h0, h1]

/-- A point of a segment by its parameter. -/
theorem eq_combo (hx : x ∈ segment ℝ (pos d) (pos (Q.flip d))) :
    x = (1 - param Q pos d x) • pos d + param Q pos d x • pos (Q.flip d) ∧
      param Q pos d x ∈ Icc (0 : ℝ) 1 := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simp only [h.param_combo, ht, and_true]

/-- A point of an open edge has a parameter inside. -/
theorem param_mem_Ioo (hx : x ∈ openEdge Q pos d) : param Q pos d x ∈ Ioo (0 : ℝ) 1 := by
  rw [openEdge, openSegment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simpa only [h.param_combo] using ht

/-- The parameter tells the points of a segment apart. -/
theorem eq_of_param_eq (hx : x ∈ segment ℝ (pos d) (pos (Q.flip d)))
    (hy : y ∈ segment ℝ (pos d) (pos (Q.flip d))) (he : param Q pos d x = param Q pos d y) :
    x = y := by
  rw [(h.eq_combo hx).1, (h.eq_combo hy).1, he]

/-- From the other end the parameter is one less it. -/
theorem param_reverse {d' : Fin Q.size} (h₁ : pos d' = pos (Q.flip d))
    (h₂ : pos (Q.flip d') = pos d) (hx : x ∈ segment ℝ (pos d) (pos (Q.flip d))) :
    param Q pos d' x = 1 - param Q pos d x := by
  rw [segment_eq_image] at hx
  obtain ⟨t, -, rfl⟩ := hx
  rw [h.param_combo]
  have := h.param_combo d' (1 - t)
  rw [h₁, h₂, sub_sub_cancel, add_comm] at this
  exact this

end IsPlaced

/-- An inner point of two points of a segment is no end of it. -/
theorem openSegment_subset_openSegment {p q u v : E} (hu : u ∈ segment ℝ p q)
    (hv : v ∈ segment ℝ p q) (huv : u ≠ v) : openSegment ℝ u v ⊆ openSegment ℝ p q := by
  rw [segment_eq_image] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  rintro z ⟨l, m, hl, hm, hlm, rfl⟩
  refine ⟨l * (1 - a) + m * (1 - b), l * a + m * b, ?_, ?_, by linear_combination hlm, ?_⟩
  · rcases lt_or_eq_of_le ha.2 with h | h
    · nlinarith [mul_pos hl (sub_pos.2 h), mul_nonneg hm.le (sub_nonneg.2 hb.2)]
    · have hb' : b < 1 := lt_of_le_of_ne hb.2 fun e => huv (by simp [h, e])
      nlinarith [mul_pos hm (sub_pos.2 hb'), mul_nonneg hl.le (sub_nonneg.2 ha.2)]
  · rcases lt_or_eq_of_le ha.1 with h | h
    · nlinarith [mul_pos hl h, mul_nonneg hm.le hb.1]
    · have hb' : 0 < b := lt_of_le_of_ne hb.1 fun e => huv (by simp [← h, ← e])
      nlinarith [mul_pos hm hb', mul_nonneg hl.le ha.1]
  · module

namespace IsPlacedCut

variable {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {D : Set E}
  (C : IsPlacedCut Q pos K h D) {a : Finset E}
include C

/-- The zero of a node on a segment is on the open edge. -/
theorem zeroPoint_mem_openEdge (ha : a ∈ C.nodes (segment ℝ (pos d) (pos (Q.flip d)))) :
    zeroPoint K h a ∈ openEdge Q pos d := by
  classical
  obtain ⟨haP, ha₂, haA⟩ := C.mem_nodes.1 ha
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 ha₂
  obtain ⟨w, hw, hw1, hx⟩ := (C.zeroPoint_spec haP).1
  rw [Finset.sum_pair huv] at hw1 hx
  refine openSegment_subset_openSegment (haA (by simp)) (haA (by simp))
    huv ⟨w u, w v, hw u (by simp), hw v (by simp), hw1, hx⟩

/-- The zero of a node on a segment is in the segment. -/
theorem zeroPoint_mem_segment (ha : a ∈ C.nodes (segment ℝ (pos d) (pos (Q.flip d)))) :
    zeroPoint K h a ∈ segment ℝ (pos d) (pos (Q.flip d)) :=
  openSegment_subset_segment ℝ _ _ (C.zeroPoint_mem_openEdge ha)

/-- The parameters of the nodes on a segment. -/
def params (d : Fin Q.size) : Finset ℝ :=
  (C.nodes (segment ℝ (pos d) (pos (Q.flip d)))).image fun a => param Q pos d (zeroPoint K h a)

/-- The number of points on a dart. -/
def count (d : Fin Q.size) : ℕ :=
  (C.params d).card

/-- There are as many points on a dart as nodes on its segment. -/
theorem count_eq_card (d : Fin Q.size) :
    C.count d = (C.nodes (segment ℝ (pos d) (pos (Q.flip d)))).card :=
  Finset.card_image_of_injOn fun _ ha _ hb he =>
    C.eq_of_zeroPoint_eq (C.mem_nodes.1 ha).1 (C.mem_nodes.1 hb).1
      (C.placed.eq_of_param_eq (C.zeroPoint_mem_segment ha) (C.zeroPoint_mem_segment hb) he)

/-- The node of a point. -/
def node (p : Point C.count) : Finset E :=
  (Finset.mem_image.1 ((C.params p.1).orderEmbOfFin_mem rfl p.2)).choose

/-- The node of a point is on the segment, with the parameter of its number. -/
theorem node_spec (p : Point C.count) :
    C.node p ∈ C.nodes (segment ℝ (pos p.1) (pos (Q.flip p.1))) ∧
      param Q pos p.1 (zeroPoint K h (C.node p)) = (C.params p.1).orderEmbOfFin rfl p.2 :=
  (Finset.mem_image.1 ((C.params p.1).orderEmbOfFin_mem rfl p.2)).choose_spec

/-- The node of a point is in its polygon. -/
theorem node_mem (p : Point C.count) (hd : Q.SameRegion d p.1) :
    C.node p ∈ C.nodes (Tower.facet Q pos d) := by
  obtain ⟨h1, h2, h3⟩ := C.mem_nodes.1 (C.node_spec p).1
  exact C.mem_nodes.2 ⟨h1, h2, h3.trans (C.placed.segment_subset_facet hd)⟩

/-- The node of a point is on the rim. -/
theorem isRimNode_node (p : Point C.count) (hd : Q.SameRegion d p.1) :
    IsRimNode Q pos d (C.node p) :=
  ⟨p.1, hd, (C.mem_nodes.1 (C.node_spec p).1).2.2⟩

/-- The numbers keep the order of the parameters. -/
theorem param_node_lt (d : Fin Q.size) {i j : Fin (C.count d)} :
    param Q pos d (zeroPoint K h (C.node ⟨d, i⟩)) < param Q pos d (zeroPoint K h (C.node ⟨d, j⟩)) ↔
      i < j := by
  rw [(C.node_spec ⟨d, i⟩).2, (C.node_spec ⟨d, j⟩).2]
  exact ((C.params d).orderEmbOfFin rfl).lt_iff_lt

/-- The points of a dart are its nodes. -/
theorem node_mk_injective (d : Fin Q.size) :
    Function.Injective fun i : Fin (C.count d) => C.node ⟨d, i⟩ := fun i j e => by
  have h1 := (C.node_spec ⟨d, i⟩).2
  simp only at e h1
  rw [e, (C.node_spec ⟨d, j⟩).2] at h1
  exact ((C.params d).orderEmbOfFin rfl).injective h1.symm

/-- Every node on a segment is a point of the dart. -/
theorem exists_node (ha : a ∈ C.nodes (segment ℝ (pos d) (pos (Q.flip d)))) :
    ∃ i, C.node ⟨d, i⟩ = a := by
  obtain ⟨i, hi⟩ : param Q pos d (zeroPoint K h a) ∈
      range ((C.params d).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ ha
  obtain ⟨h1, h2⟩ := C.node_spec ⟨d, i⟩
  exact ⟨i, C.eq_of_zeroPoint_eq (C.mem_nodes.1 h1).1 (C.mem_nodes.1 ha).1
    (C.placed.eq_of_param_eq (C.zeroPoint_mem_segment h1) (C.zeroPoint_mem_segment ha)
      (h2.trans hi))⟩

/-- In one region a node is one point. -/
theorem eq_of_node_eq {p q : Point C.count} (hpq : Q.SameRegion p.1 q.1)
    (he : C.node p = C.node q) : p = q := by
  have h1 := C.zeroPoint_mem_openEdge (C.node_spec p).1
  have h2 := C.zeroPoint_mem_segment (C.node_spec q).1
  rw [← he] at h2
  obtain ⟨d, i⟩ := p
  obtain ⟨d', j⟩ := q
  obtain rfl : d = d' := C.placed.eq_of_mem_openEdge d d' hpq ⟨_, h1, h2⟩
  exact congrArg (Sigma.mk d) (C.node_mk_injective d he)

/-- A node on the rim is a point of the region. -/
theorem exists_point {A : Set E} (ha : a ∈ C.nodes A) (hr : IsRimNode Q pos d a) :
    ∃ p : Point C.count, Q.SameRegion d p.1 ∧ C.node p = a := by
  obtain ⟨e, hde, hae⟩ := hr
  obtain ⟨h1, h2, -⟩ := C.mem_nodes.1 ha
  obtain ⟨i, hi⟩ := C.exists_node (C.mem_nodes.2 ⟨h1, h2, hae⟩)
  exact ⟨⟨e, i⟩, hde, hi⟩

/-- A dart from head to tail has the same nodes. -/
theorem count_reverse {d' : Fin Q.size} (h₁ : pos d' = pos (Q.flip d))
    (h₂ : pos (Q.flip d') = pos d) : C.count d' = C.count d := by
  rw [C.count_eq_card, C.count_eq_card, h₁, h₂, segment_symm]

/-- The numbers from the other end. -/
theorem node_reverse {d' : Fin Q.size} (h₁ : pos d' = pos (Q.flip d))
    (h₂ : pos (Q.flip d') = pos d) (i : Fin (C.count d)) (j : Fin (C.count d'))
    (hij : j.1 = C.count d - 1 - i.1) : C.node ⟨d', j⟩ = C.node ⟨d, i⟩ := by
  have hc := C.count_reverse h₁ h₂
  have hseg : segment ℝ (pos d') (pos (Q.flip d')) = segment ℝ (pos d) (pos (Q.flip d)) := by
    rw [h₁, h₂, segment_symm]
  let f : Fin (C.count d') → ℝ := fun k =>
    1 - (C.params d).orderEmbOfFin rfl ⟨C.count d - 1 - k.1, by
      have := k.2; show _ < C.count d; omega⟩
  have hf : f = (C.params d').orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun k => ?_) fun k l hkl => ?_
    · obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 ((C.params d).orderEmbOfFin_mem rfl
        (⟨C.count d - 1 - k.1, by have := k.2; show _ < C.count d; omega⟩ : Fin (C.count d)))
      refine Finset.mem_image.2 ⟨a, hseg ▸ ha, ?_⟩
      rw [C.placed.param_reverse h₁ h₂ (C.zeroPoint_mem_segment ha), hav]
      rfl
    · refine sub_lt_sub_left (((C.params d).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 ?_)) 1
      have := l.2
      have : (C.params d').card = C.count d := hc
      have : k.1 < l.1 := hkl
      omega
  obtain ⟨h3, h4⟩ := C.node_spec ⟨d', j⟩
  obtain ⟨h5, h6⟩ := C.node_spec ⟨d, i⟩
  refine C.eq_of_zeroPoint_eq (C.mem_nodes.1 h3).1 (C.mem_nodes.1 h5).1
    (C.placed.eq_of_param_eq (hseg ▸ C.zeroPoint_mem_segment h3) (C.zeroPoint_mem_segment h5) ?_)
  have h7 : 1 - param Q pos d (zeroPoint K h (C.node ⟨d', j⟩)) =
      1 - param Q pos d (zeroPoint K h (C.node ⟨d, i⟩)) := by
    rw [← C.placed.param_reverse h₁ h₂ (hseg ▸ C.zeroPoint_mem_segment h3), h4, ← hf, h6]
    refine congrArg (fun k => 1 - (C.params d).orderEmbOfFin rfl k) (Fin.ext ?_)
    have := i.2
    simp only
    omega
  linarith

/-- A point seen along a reversing permutation has its node. -/
theorem node_reversePoint {f : Equiv.Perm (Fin Q.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, C.count (f d) = C.count d)
    (hrev : ∀ d, f d ≠ d → pos (f d) = pos (Q.flip d) ∧ pos (Q.flip (f d)) = pos d)
    (p : Point C.count) : C.node (reversePoint f hf hc p) = C.node p := by
  by_cases hp : f p.1 = p.1
  · exact congrArg C.node (if_pos hp)
  · exact (congrArg C.node (if_neg hp)).trans (C.node_reverse (hrev _ hp).1 (hrev _ hp).2 p.2 _ rfl)

end IsPlacedCut

end LowDimensionalTopology.Tower
