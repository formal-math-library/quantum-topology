/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.ArcGraph
import Canon.Lemmas.ComplementaryLemmas.HQFT.AnnulusRegion

/-!
# A skeleton of the annulus

The segment of angle `1 / 2` from one end of the annulus to the other and the circle of height
`1 / 2` form a skeleton of the annulus, with two legs and a loop.  Its complement consists of two
half-open discs.

## Main definitions

* `ComplementaryLemmas.AnnulusSkeleton.crossSkeleton`: the skeleton.
* `ComplementaryLemmas.AnnulusSkeleton.incoming`: the directed edges that end at a vertex.
* `ComplementaryLemmas.AnnulusSkeleton.oddSystem`: labels `1` and `-1` on its edges.

## Main results

* `ComplementaryLemmas.AnnulusSkeleton.mem_incoming`, `ComplementaryLemmas.AnnulusSkeleton.incoming_middle`: the
  directed edges that end at the middle vertex are the two legs, directed inwards, and the loop in
  both directions.
* `ComplementaryLemmas.AnnulusSkeleton.prod_oddSystem`: the labels around the middle vertex do not multiply
  to `1`.
-/

open ComplementaryLemmas.AnnulusRegion Bordism.HQFTBridge Canon.Models.Annulus HQFT Metric Set Topology
  Topology.CWComplex

noncomputable section

namespace ComplementaryLemmas.AnnulusSkeleton

/-- The vertices of the cross: the ends of the segment and its middle. -/
inductive Vertex
  | bottom
  | middle
  | top
  deriving DecidableEq

/-- There are three vertices. -/
instance : Fintype Vertex := ⟨{.bottom, .middle, .top}, by rintro (_ | _ | _) <;> simp⟩

/-- The edges of the cross: the two halves of the segment, and the circle. -/
inductive Edge
  | lower
  | upper
  | around
  deriving DecidableEq

/-- There are three edges. -/
instance : Fintype Edge := ⟨{.lower, .upper, .around}, by rintro (_ | _ | _) <;> simp⟩

/-- The points of the vertices. -/
def vertexPoint : Vertex → Ann
  | .bottom => point (1 / 2) 0
  | .middle => point (1 / 2) (1 / 2)
  | .top => point (1 / 2) 1

/-- The edges of the cross as arcs. -/
def edgeArc : Edge → ℝ → Ann
  | .lower, s => point (1 / 2) ((1 + s) / 4)
  | .upper, s => point (1 / 2) ((3 + s) / 4)
  | .around, s => point (1 + s / 2) (1 / 2)

/-- The vertex where a directed edge starts. -/
def start : Edge × Bool → Vertex
  | (.lower, true) => .bottom
  | (.upper, false) => .top
  | _ => .middle

/-- The parameter of a point of an edge. -/
def param : Edge → Ann → ℝ
  | .lower, p => 4 * p.2 - 1
  | .upper, p => 4 * p.2 - 3
  | .around, p => 2 * (angle p - 1)

/-- The vertex or the edge to which a point belongs. -/
def label (p : Ann) : Vertex ⊕ Edge :=
  if angle p ≠ 1 / 2 then .inr .around
  else if (p.2 : ℝ) = 0 then .inl .bottom
  else if (p.2 : ℝ) < 1 / 2 then .inr .lower
  else if (p.2 : ℝ) = 1 / 2 then .inl .middle
  else if (p.2 : ℝ) < 1 then .inr .upper
  else .inl .top

/-- The vertex or the edge to which a point with given coordinates belongs. -/
theorem label_point {u t : ℝ} (hu : u ∈ Ico (1 / 2 : ℝ) (3 / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    label (point u t) = if u ≠ 1 / 2 then .inr .around
      else if t = 0 then .inl .bottom
      else if t < 1 / 2 then .inr .lower
      else if t = 1 / 2 then .inl .middle
      else if t < 1 then .inr .upper
      else .inl .top := by
  rw [label, angle_point hu, snd_point u ht]

/-- The segment of angle `1 / 2` and the circle of height `1 / 2`. -/
def cross : ArcGraph Ann Vertex Edge where
  vertex := vertexPoint
  arc := edgeArc
  start := start
  label := label
  param := param
  continuous_arc e := by cases e <;> unfold edgeArc <;> fun_prop
  continuousOn_param e := by
    cases e
    · exact Continuous.continuousOn (by unfold param; fun_prop)
    · exact Continuous.continuousOn (by unfold param; fun_prop)
    · refine continuousOn_const.mul ((continuousOn_angle.mono ?_).sub continuousOn_const)
      rintro _ ⟨s, hs, rfl⟩
      change angle (point (1 + s / 2) (1 / 2)) ≠ 1 / 2
      rw [angle_point ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      linarith [hs.1]
  arc_neg_one e := by
    cases e <;> simp only [edgeArc, start, vertexPoint] <;> norm_num
  arc_one e := by
    cases e <;> simp only [edgeArc, start, vertexPoint]
    · norm_num
    · norm_num
    · exact (congrArg (point · _) (by norm_num)).trans (point_add_one _ _)
  label_vertex v := by
    cases v <;> exact (label_point (by norm_num) (by norm_num)).trans (by norm_num)
  label_arc e s hs := by
    obtain ⟨h₀, h₁⟩ := hs
    cases e
    · refine (label_point (by norm_num) ⟨by linarith, by linarith⟩).trans ?_
      rw [if_neg (not_not.2 rfl), if_neg (by linarith), if_pos (by linarith)]
    · refine (label_point (by norm_num) ⟨by linarith, by linarith⟩).trans ?_
      rw [if_neg (not_not.2 rfl), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_pos (by linarith)]
    · refine (label_point ⟨by linarith, by linarith⟩ (by norm_num)).trans (if_pos ?_)
      linarith
  param_arc e s hs := by
    obtain ⟨h₀, h₁⟩ := hs
    cases e
    · change 4 * ((point (1 / 2) ((1 + s) / 4)).2 : ℝ) - 1 = s
      rw [snd_point _ ⟨by linarith, by linarith⟩]
      ring
    · change 4 * ((point (1 / 2) ((3 + s) / 4)).2 : ℝ) - 3 = s
      rw [snd_point _ ⟨by linarith, by linarith⟩]
      ring
    · change 2 * (angle (point (1 + s / 2) (1 / 2)) - 1) = s
      rw [angle_point ⟨by linarith, by linarith⟩]
      ring

/-- The cross is the union of the segment and the circle. -/
theorem mem_cross_iff {p : Ann} : p ∈ cross.carrier ↔ angle p = 1 / 2 ∨ (p.2 : ℝ) = 1 / 2 := by
  constructor
  · rintro (⟨v, rfl⟩ | h)
    · refine .inl ?_
      cases v <;> exact angle_point (by norm_num) _
    · obtain ⟨e, s, ⟨h₀, h₁⟩, rfl⟩ := mem_iUnion.1 h
      cases e
      · exact .inl (angle_point (by norm_num) _)
      · exact .inl (angle_point (by norm_num) _)
      · exact .inr (snd_point _ (by norm_num))
  · have hp := point_angle p
    obtain ⟨ht₀, ht₁⟩ := p.2.2
    have hu := angle_mem p
    generalize (p.2 : ℝ) = t at *
    generalize angle p = u at *
    subst hp
    have hv (v : Vertex) (h : vertexPoint v = point u t) : point u t ∈ cross.carrier := .inl ⟨v, h⟩
    have he (e : Edge) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (h : edgeArc e s = point u t) :
        point u t ∈ cross.carrier := .inr (mem_iUnion.2 ⟨e, s, hs, h⟩)
    rintro (rfl | rfl)
    · rcases ht₀.eq_or_lt with rfl | ht₀
      · exact hv .bottom rfl
      rcases ht₁.eq_or_lt with rfl | ht₁
      · exact hv .top rfl
      rcases lt_trichotomy t (1 / 2) with h | rfl | h
      · exact he .lower (4 * t - 1) ⟨by linarith, by linarith⟩ (congrArg (point _) (by ring))
      · exact hv .middle rfl
      · exact he .upper (4 * t - 3) ⟨by linarith, by linarith⟩ (congrArg (point _) (by ring))
    · rcases hu.1.eq_or_lt with rfl | h
      · exact hv .middle rfl
      · exact he .around (2 * (u - 1)) ⟨by linarith, by linarith [hu.2]⟩
          (congrArg (point · _) (by ring))

attribute [local instance] ArcGraph.cwComplex

/-- The boundary of the annulus. -/
theorem mem_boundary_iff {p : Ann} :
    p ∈ oddRowAnnulus.boundary ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 :=
  Set.ext_iff.1 (boundary_ann_eq.symm.trans boundary_ann) p

/-- The rest of the annulus consists of two half-open discs. -/
theorem compl_cross (b : Bool) : cross.carrierᶜ = region 0 b ∪ region 0 !b := by
  have h (b : Bool) (p : Ann) : p ∈ region 0 b ↔ fs b p.2 < 1 / 2 ∧ angle p ≠ 1 / 2 := by
    have := angle_mem p
    change _ ∧ 1 / 2 + 0 < _ ∧ _ < 3 / 2 - 0 ↔ _
    rw [add_zero, sub_zero, and_iff_left this.2, this.1.lt_iff_ne']
  ext p
  have ht : (p.2 : ℝ) ≠ 1 / 2 ↔ fs b p.2 < 1 / 2 ∨ fs (!b) p.2 < 1 / 2 := by
    cases b <;> simp only [fs_false, fs_true, Bool.not_false, Bool.not_true, ne_iff_lt_or_gt]
    · exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩
    · exact or_comm.trans (or_congr_left ⟨fun h => by linarith, fun h => by linarith⟩)
  rw [mem_union, h, h, mem_compl_iff, mem_cross_iff, not_or, and_comm, ← or_and_right, ← ht]

/-- The two half-open discs are disjoint. -/
theorem disjoint_region (w w' : ℝ → ℝ) (b : Bool) : Disjoint (region w b) (region w' !b) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  have h := hp.1
  have h' := hp'.1
  cases b <;> simp only [fs_false, fs_true, Bool.not_false, Bool.not_true] at h h' <;> linarith

/-- The valency of a vertex of the cross. -/
theorem valency_cross (v : Vertex) :
    valency (cross.toVertex v) = Fintype.card {ε : Edge × Bool // start ε = v} :=
  (cross.valency_toVertex v).trans ENat.card_eq_coe_fintype_card

/-- The base points of the annulus are on the boundary, at the angle one. -/
theorem angle_eq_one {p : Ann} (hp : p ∈ oddRowAnnulus.boundaryBasepoints) :
    angle p = 1 ∧ p ∈ oddRowAnnulus.boundary := by
  have h : L (1 / 2) (0 : Circ) = 1 := by
    rw [← AddCircle.coe_period 1]
    exact AddCircle.equivIco_coe_of_mem (by norm_num)
  rcases hp with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨h, .inl (mem_range_self _)⟩
  · exact ⟨h, .inr (mem_range_self _)⟩

/-- The segment of angle `1 / 2` and the circle of height `1 / 2` form a skeleton of the annulus. -/
def crossSkeleton : oddRowAnnulus.Skeleton where
  carrier := cross.carrier
  cwComplex := cross.cwComplex
  isGraph := cross.isGraph
  finite := cross.finite
  valency_ne_zero v := by
    refine ne_of_eq_of_ne (valency_cross v) ?_
    cases v <;> decide
  component p hp := .inr <| by
    have h (b : Bool) (hp : p ∈ region 0 b) := exists_homeo continuous_zero (fun _ => le_rfl)
      (fun _ => one_half_pos) b (compl_cross b) (isOpen_region continuous_zero (fun _ => le_rfl) _)
      (disjoint_region _ _ _) hp
    obtain ⟨h, hh⟩ := ((compl_cross false).subset hp).elim (h false) (h true)
    exact ⟨h, fun q => mem_boundary_iff.trans (hh q)⟩
  boundary_vertex p hp hp' := by
    have hp₁ := mem_cross_iff.1 hp
    have hp₂ := point_angle p
    rcases mem_boundary_iff.1 hp' with h | h
    · rw [h] at hp₁ hp₂
      rw [hp₁.resolve_right (by norm_num)] at hp₂
      exact ⟨cross.toVertex .bottom, hp₂, valency_cross .bottom⟩
    · rw [h] at hp₁ hp₂
      rw [hp₁.resolve_right (by norm_num)] at hp₂
      exact ⟨cross.toVertex .top, hp₂, valency_cross .top⟩
  disjoint_basepoints := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨h, h'⟩ := angle_eq_one hp'
    have hp := mem_cross_iff.1 hp
    rw [h] at hp
    rcases mem_boundary_iff.1 h' with h' | h' <;> rw [h'] at hp <;> norm_num at hp

/-- The directed edges of the cross that end at a vertex. -/
def incoming (v : Vertex) : Finset (OrientedEdge crossSkeleton.carrier) :=
  (Finset.univ.filter fun ε => start (ε.1, !ε.2) = v : Finset (Edge × Bool))

/-- The directed edges that end at a vertex. -/
theorem mem_incoming {v : Vertex} (ε : OrientedEdge crossSkeleton.carrier) :
    ε ∈ incoming v ↔ (ε.tgt : oddRowAnnulus.W) = map 0 (cross.toVertex v) ![] :=
  (Finset.mem_filter_univ (α := Edge × Bool) ε).trans (cross.tgt_eq_iff ε v).symm

/-- The two halves of the segment end at the middle when they are directed inwards, and the circle
ends there in both directions. -/
theorem incoming_middle : incoming .middle =
    ({(.lower, true), (.upper, false), (.around, true), (.around, false)} :
      Finset (Edge × Bool)) := by
  change (Finset.univ.filter fun ε => start (ε.1, !ε.2) = .middle : Finset (Edge × Bool)) = _
  decide

/-- The labels `-1` on the lower half of the segment and `1` on the other edges. -/
def oddLabel : Edge → ℤˣ
  | .lower => -1
  | _ => 1

/-- The labels as a system on the graph. -/
def oddSystem : PiSystem crossSkeleton.carrier ℤˣ where
  toFun ε := oddLabel ε.1
  map_rev _ := (Int.units_inv_eq_self _).symm
  prod_boundary Δ := (show PEmpty from Δ).elim

/-- The labels around the middle vertex do not multiply to one. -/
theorem prod_oddSystem : ∏ ε ∈ incoming .middle, oddSystem ε = -1 := by
  change ∏ ε ∈ (Finset.univ.filter fun ε => start (ε.1, !ε.2) = .middle : Finset (Edge × Bool)),
    oddLabel ε.1 = -1
  decide

end ComplementaryLemmas.AnnulusSkeleton
