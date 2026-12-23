import Canon.Geometry.Manifold.LabeledGraph
import Canon.Geometry.Manifold.SmoothGraph.Sanity
import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Circle
import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Line
import Canon.Lemmas.Geometry.Manifold.LabeledGraph.Component
import Canon.Lemmas.Geometry.Manifold.SmoothGraph.Line

/-!
# Tests for labeled and partially oriented graphs

General facts: the edges and loops of a partially oriented graph are connected, pairwise disjoint
and cover the graph without its vertices; with the identity as involution the label of an edge
does not depend on its orientation, and with an involution without fixed point the two opposite
orientations have different labels; in a partially oriented graph opposite orientations have
opposite labels, a label is `0` for an orientation exactly when it is for the opposite one, and
of two opposite orientations of an edge at most one is its orientation, exactly one if their
labels are not `0`.

On the real line: a segment has a single edge, its interior; the segment labeled in the
increasing direction gives the label to the increasing orientation of its edge and the image of
the label under the involution to the decreasing one; no graph is labeled by a set with a map
which is not an involution; the segment with label `1` is oriented, its orientation being the
increasing one, and the segment with label `0` is unoriented.

In the plane: the tripod has exactly three edges, its open legs, which can carry three different
labels, around a vertex of valency three, for instance the labels `1`, `1` and `2` of a vertex of
a `B₂`-web; no labeled graph lies on two segments which meet at a corner that is not a vertex;
the unit circle has a single loop, the whole circle, and labeled in the counterclockwise direction
it gives the label to the counterclockwise orientation of its loop and the image of the label
under the involution to the clockwise one; the circle with label `1` is oriented, its orientation
being the counterclockwise one, and the loop of any partially oriented circle is oriented one of
the two ways or unoriented. In the strip `ℝ × [0, 1]`: a vertical line has exactly one edge, and
its two vertices are external.
-/

namespace PartiallyOrientedSmoothGraph

open Set Topology
open scoped Manifold ContDiff

open Manifold SmoothManifoldGraph SmoothManifoldGraph.Rep

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Λ : Type*} {τ : Λ → Λ} {C : Set M}

/-- An edge or loop of a partially oriented graph is a connected subset of the graph which
contains no vertex. -/
theorem isConnected_and_subset_of_isComponent (Γ : PartiallyOrientedSmoothGraph I M)
    (h : Γ.graph.IsComponent C) :
    IsConnected C ∧ C ⊆ Γ.graph.carrier ∧ Disjoint C Γ.graph.vertexSet :=
  ⟨h.isConnected, fun _ hx => (h.subset hx).1,
    disjoint_left.2 fun _ hx => (h.subset hx).2⟩

/-- Two different edges or loops of a partially oriented graph are disjoint. -/
theorem disjoint_of_isComponent (Γ : PartiallyOrientedSmoothGraph I M) {C' : Set M}
    (h : Γ.graph.IsComponent C) (h' : Γ.graph.IsComponent C') (hne : C ≠ C') : Disjoint C C' :=
  disjoint_left.2 fun _ hz hz' => hne (h.eq_of_mem h' hz hz')

/-- The edges and loops of a partially oriented graph cover the graph without its vertices. -/
theorem sUnion_isComponent (Γ : PartiallyOrientedSmoothGraph I M) :
    ⋃₀ {C | Γ.graph.IsComponent C} = Γ.graph.carrier \ Γ.graph.vertexSet := by
  refine Subset.antisymm (sUnion_subset fun C hC => hC.subset) fun x hx => ?_
  obtain ⟨C, hC, hxC⟩ := exists_isComponent_mem hx
  exact ⟨C, hC, hxC⟩

/-- With the identity as involution the label of an edge or loop does not depend on its
orientation. -/
theorem label_reverse_of_id (Γ : LabeledSmoothGraph I M Λ id) (hC : Γ.graph.IsComponent C)
    (o : CurveOrientation I C) : Γ.label C hC o.reverse = Γ.label C hC o :=
  Γ.label_reverse hC o

/-- With an involution without fixed point, opposite orientations have different labels. -/
theorem label_reverse_ne_of_forall_ne (Γ : LabeledSmoothGraph I M Λ τ) (hτ : ∀ x, τ x ≠ x)
    (hC : Γ.graph.IsComponent C) (o : CurveOrientation I C) :
    Γ.label C hC o.reverse ≠ Γ.label C hC o := by
  rw [Γ.label_reverse hC o]
  exact hτ _

/-- In a partially oriented graph opposite orientations have opposite labels. -/
theorem label_reverse_eq_neg (Γ : PartiallyOrientedSmoothGraph I M) (hC : Γ.graph.IsComponent C)
    (o : CurveOrientation I C) : Γ.label C hC o.reverse = -Γ.label C hC o :=
  Γ.label_reverse hC o

/-- In a partially oriented graph the label of an orientation is `0` exactly when the label of
the opposite orientation is: being labeled `0` does not depend on the orientation chosen. -/
theorem label_reverse_eq_zero_iff (Γ : PartiallyOrientedSmoothGraph I M)
    (hC : Γ.graph.IsComponent C) (o : CurveOrientation I C) :
    Γ.label C hC o.reverse = 0 ↔ Γ.label C hC o = 0 := by
  rw [label_reverse_eq_neg]
  generalize Γ.label C hC o = x
  cases x <;> decide

/-- The opposite of the orientation of an edge or loop of a partially oriented graph is not its
orientation. -/
theorem not_isOrientation_reverse (Γ : PartiallyOrientedSmoothGraph I M)
    (hC : Γ.graph.IsComponent C) (o : CurveOrientation I C) (h : Γ.IsOrientation hC o) :
    ¬ Γ.IsOrientation hC o.reverse := by
  intro h'
  have h1 : Γ.label C hC o = 1 := h
  have h2 : Γ.label C hC o.reverse = 1 := h'
  rw [label_reverse_eq_neg, h1] at h2
  exact absurd h2 (by decide)

/-- Of two opposite orientations of an edge or loop of a partially oriented graph whose labels
are not `0`, one is the orientation of the edge or loop. -/
theorem isOrientation_or_isOrientation_reverse (Γ : PartiallyOrientedSmoothGraph I M)
    (hC : Γ.graph.IsComponent C) (o : CurveOrientation I C) (h : Γ.label C hC o ≠ 0) :
    Γ.IsOrientation hC o ∨ Γ.IsOrientation hC o.reverse := by
  have h2 : Γ.label C hC o.reverse = -Γ.label C hC o := label_reverse_eq_neg Γ hC o
  change Γ.label C hC o = 1 ∨ Γ.label C hC o.reverse = 1
  rw [h2]
  generalize Γ.label C hC o = x at h
  revert h
  cases x <;> decide

/-- An unoriented edge or loop of a partially oriented graph has no orientation in it. -/
theorem not_isOrientation_of_isUnoriented (Γ : PartiallyOrientedSmoothGraph I M)
    (hC : Γ.graph.IsComponent C) (h : Γ.IsUnoriented C hC) (o : CurveOrientation I C) :
    ¬ Γ.IsOrientation hC o := by
  intro h'
  have h1 : Γ.label C hC o = 1 := h'
  rw [h o] at h1
  exact absurd h1 (by decide)

end General

section Line

open Manifold.RealLine

/-- A segment of the real line has exactly one edge, its interior. -/
theorem isComponent_segment_iff {a b : ℝ} (hab : a < b) (C : Set ℝ) :
    (Rep.segment a b hab).IsComponent C ↔ C = Ioo a b := by
  have h : (Rep.segment a b hab).carrier \ (Rep.segment a b hab).vertexSet = Ioo a b := by
    rw [vertexSet_segment hab]
    exact Icc_sdiff_both
  rw [isComponent_iff_of_isConnected (by rw [h]; exact isConnected_Ioo hab), h]

/-- The segment from `a` to `b` labeled by `ℓ` in the increasing direction: the orientation of
its edge whose charts are increasing gets the label `ℓ`, and any other orientation the label
`τ ℓ`. -/
noncomputable def labeledSegment (a b : ℝ) (hab : a < b) {Λ : Type*} {τ : Λ → Λ}
    (hτ : Function.Involutive τ) (ℓ : Λ) : LabeledSmoothGraph 𝓘(ℝ, ℝ) ℝ Λ τ :=
  open Classical in
  ⟨Rep.segment a b hab, fun _ _ o =>
      if ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s then ℓ else τ ℓ, hτ,
    fun C hC o => by
      obtain rfl := (isComponent_segment_iff hab C).1 hC
      have hrev := forall_deriv_pos_reverse_iff isOpen_Ioo isPreconnected_Ioo
        (nonempty_Ioo.2 hab) o
      beta_reduce
      by_cases h : ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s
      · rw [if_pos h, if_neg fun h' => hrev.1 h' h]
      · rw [if_neg h, if_pos (hrev.2 h), hτ]⟩

/-- In a labeled segment the increasing orientation of the edge has the given label. -/
theorem label_labeledSegment_one {a b : ℝ} (hab : a < b) {Λ : Type*} {τ : Λ → Λ}
    (hτ : Function.Involutive τ) (ℓ : Λ)
    (hC : (labeledSegment a b hab hτ ℓ).graph.IsComponent (Ioo a b)) :
    (labeledSegment a b hab hτ ℓ).label (Ioo a b) hC (dirOrientation 1 one_ne_zero isOpen_Ioo) =
      ℓ :=
  if_pos ((forall_deriv_pos_iff isOpen_Ioo _).2 rfl)

/-- In a labeled segment the decreasing orientation of the edge has the image of the given label
under the involution. -/
theorem label_labeledSegment_neg_one {a b : ℝ} (hab : a < b) {Λ : Type*} {τ : Λ → Λ}
    (hτ : Function.Involutive τ) (ℓ : Λ)
    (hC : (labeledSegment a b hab hτ ℓ).graph.IsComponent (Ioo a b)) :
    (labeledSegment a b hab hτ ℓ).label (Ioo a b) hC
      (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) isOpen_Ioo) = τ ℓ :=
  if_neg fun h => dirOrientation_ne_neg isOpen_Ioo (nonempty_Ioo.2 hab) one_ne_zero
    ((forall_deriv_pos_iff isOpen_Ioo _).1 h).symm

/-- No graph in the real line is labeled by the natural numbers with the successor map, which is
not an involution. -/
theorem not_nonempty_succ : ¬ Nonempty (LabeledSmoothGraph 𝓘(ℝ, ℝ) ℝ ℕ Nat.succ) := by
  rintro ⟨Γ⟩
  have := Γ.involutive 0
  omega

/-- The segment from `a` to `b` oriented from `a` to `b`, as a partially oriented graph. -/
noncomputable def orientedSegment (a b : ℝ) (hab : a < b) :
    PartiallyOrientedSmoothGraph 𝓘(ℝ, ℝ) ℝ :=
  labeledSegment a b hab neg_involutive 1

/-- The segment from `a` to `b` left unoriented, as a partially oriented graph: every
orientation of its edge has the label `0`. -/
noncomputable def unorientedSegment (a b : ℝ) (hab : a < b) :
    PartiallyOrientedSmoothGraph 𝓘(ℝ, ℝ) ℝ :=
  ⟨Rep.segment a b hab, fun _ _ _ => 0, neg_involutive, fun _ _ _ => rfl⟩

/-- The unoriented segment, a graph labeled by the signs, has exactly one edge, the interior of
the segment. -/
theorem isComponent_unorientedSegment_iff {a b : ℝ} (hab : a < b) (C : Set ℝ) :
    (LabeledSmoothGraph.graph (unorientedSegment a b hab)).IsComponent C ↔ C = Ioo a b :=
  isComponent_segment_iff hab C

/-- In a graph in the real line labeled by the signs with the involution `x ↦ -x`, which is a
partially oriented graph, the labels of opposite orientations of an edge are opposite. -/
theorem label_reverse_eq_neg_line (Γ : LabeledSmoothGraph 𝓘(ℝ, ℝ) ℝ SignType fun x => -x)
    (C : Set ℝ) (hC : Γ.graph.IsComponent C) (o : CurveOrientation 𝓘(ℝ, ℝ) C) :
    Γ.label C hC o.reverse = -Γ.label C hC o :=
  Γ.label_reverse hC o

/-- In the oriented segment the increasing orientation of the edge is labeled `1` and the
decreasing one `-1`. -/
theorem label_orientedSegment {a b : ℝ} (hab : a < b)
    (hC : (orientedSegment a b hab).graph.IsComponent (Ioo a b)) :
    (orientedSegment a b hab).label (Ioo a b) hC (dirOrientation 1 one_ne_zero isOpen_Ioo) = 1 ∧
      (orientedSegment a b hab).label (Ioo a b) hC
        (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) isOpen_Ioo) = -1 :=
  ⟨label_labeledSegment_one hab neg_involutive 1 hC,
    label_labeledSegment_neg_one hab neg_involutive 1 hC⟩

/-- The edge of the unoriented segment is unoriented. -/
theorem isUnoriented_unorientedSegment {a b : ℝ} (hab : a < b)
    (hC : (unorientedSegment a b hab).graph.IsComponent (Ioo a b)) :
    (unorientedSegment a b hab).IsUnoriented (Ioo a b) hC :=
  fun _ => rfl

/-- The edge of the oriented segment is not unoriented. -/
theorem not_isUnoriented_orientedSegment {a b : ℝ} (hab : a < b)
    (hC : (orientedSegment a b hab).graph.IsComponent (Ioo a b)) :
    ¬ (orientedSegment a b hab).IsUnoriented (Ioo a b) hC := fun h =>
  absurd ((label_orientedSegment hab hC).1.symm.trans
    (h (dirOrientation 1 one_ne_zero isOpen_Ioo))) (by decide)

/-- The orientation of the edge of the oriented segment is the increasing one, and no other. -/
theorem isOrientation_orientedSegment_iff {a b : ℝ} (hab : a < b)
    (hC : (orientedSegment a b hab).graph.IsComponent (Ioo a b))
    (o : CurveOrientation 𝓘(ℝ, ℝ) (Ioo a b)) :
    (orientedSegment a b hab).IsOrientation hC o ↔
      o = dirOrientation 1 one_ne_zero isOpen_Ioo := by
  constructor
  · intro h
    rcases eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo o with rfl | rfl
    · rfl
    · exact absurd ((label_orientedSegment hab hC).2.symm.trans h) (by decide)
  · rintro rfl
    exact (label_orientedSegment hab hC).1

/-- The edge of a partially oriented segment is unoriented as soon as one of its orientations
has label `0`. -/
theorem isUnoriented_segment_iff_exists (Γ : PartiallyOrientedSmoothGraph 𝓘(ℝ, ℝ) ℝ) {a b : ℝ}
    (hC : Γ.graph.IsComponent (Ioo a b)) :
    Γ.IsUnoriented (Ioo a b) hC ↔ ∃ o, Γ.label (Ioo a b) hC o = 0 := by
  constructor
  · intro h
    exact ⟨dirOrientation 1 one_ne_zero isOpen_Ioo, h _⟩
  · rintro ⟨o, ho⟩ o'
    have ho' := (label_reverse_eq_zero_iff Γ hC o).2 ho
    rcases eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo o with rfl | rfl <;>
      rcases eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo o' with rfl | rfl
    · exact ho
    · rw [reverse_dirOrientation isOpen_Ioo one_ne_zero] at ho'
      exact ho'
    · rw [reverse_dirOrientation_neg_one isOpen_Ioo] at ho'
      exact ho'
    · exact ho

end Line

section Tripod

open Complex ManifoldGraph

/-- What is left of the tripod without its four vertices: its three open legs. -/
theorem carrier_sdiff_vertexSet_yTripod :
    yTripod.carrier \ yTripod.vertexSet = ⋃ i, (fun t : ℝ => t • yDir i) '' Ioo 0 1 := by
  rw [yTripod, vertices_ofManifoldGraph]
  ext x
  simp only [mem_sdiff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨hx, hV⟩
    rcases (mem_support_starGraph _ _).1 hx with rfl | ⟨i, t, ht, rfl⟩
    · exact absurd (mem_insert _ _) hV
    · refine ⟨i, t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl
        exact hV (by rw [zero_smul]; exact mem_insert _ _)
      · rintro rfl
        exact hV (by rw [one_smul]; exact mem_insert_of_mem _ (mem_range_self i))
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨(mem_support_starGraph _ _).2 (Or.inr ⟨i, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩), ?_⟩
    rintro (h | ⟨j, hj⟩)
    · exact ht.1.ne' ((distinctRays_yDir.smul_eq_zero_iff i t).1 h)
    · exact ht.2.ne (distinctRays_yDir i j t 1 ht.1 one_pos (by rw [one_smul]; exact hj.symm)).2

/-- The three open regions of the plane which hold the three open legs of the tripod. -/
def yRegion : Fin 3 → Set ℂ :=
  ![{z | 0 < z.im}, {z | z.re < 0 ∧ z.im < 0}, {z | 0 < z.re ∧ z.im < 0}]

/-- Each open leg of the tripod lies in its region. -/
theorem leg_subset_yRegion (i : Fin 3) : (fun t : ℝ => t • yDir i) '' Ioo 0 1 ⊆ yRegion i := by
  rintro _ ⟨t, ht, rfl⟩
  fin_cases i <;> simp [yRegion, yDir, ht.1]

/-- The three regions are open. -/
theorem isOpen_yRegion (i : Fin 3) : IsOpen (yRegion i) := by
  fin_cases i
  · exact isOpen_lt continuous_const continuous_im
  · exact (isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt continuous_im continuous_const)
  · exact (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_im continuous_const)

/-- A point lies in at most one of the three regions. -/
theorem eq_of_mem_yRegion {i j : Fin 3} {z : ℂ} (hi : z ∈ yRegion i) (hj : z ∈ yRegion j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp [yRegion] at hi hj ⊢ <;> linarith

/-- The tripod has exactly three edges, its three open legs. -/
theorem isComponent_yTripod_iff (C : Set ℂ) :
    yTripod.IsComponent C ↔ ∃ i, C = (fun t : ℝ => t • yDir i) '' Ioo 0 1 := by
  have hleg : ∀ i, ∀ x ∈ (fun t : ℝ => t • yDir i) '' Ioo 0 1,
      connectedComponentIn (yTripod.carrier \ yTripod.vertexSet) x =
        (fun t : ℝ => t • yDir i) '' Ioo 0 1 := by
    intro i x hx
    have hsub : (fun t : ℝ => t • yDir i) '' Ioo 0 1 ⊆ yTripod.carrier \ yTripod.vertexSet := by
      rw [carrier_sdiff_vertexSet_yTripod]
      exact subset_iUnion (fun i => (fun t : ℝ => t • yDir i) '' Ioo 0 1) i
    refine Subset.antisymm (fun y hy => ?_)
      ((isPreconnected_Ioo.image _ (by fun_prop : Continuous fun t : ℝ => t • yDir i).continuousOn
        ).subset_connectedComponentIn hx hsub)
    have hK : connectedComponentIn (yTripod.carrier \ yTripod.vertexSet) x ⊆
        yRegion i ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin 3)), yRegion j := by
      intro z hz
      have hz' := connectedComponentIn_subset _ _ hz
      rw [carrier_sdiff_vertexSet_yTripod] at hz'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
      by_cases hji : j = i
      · exact Or.inl (hji ▸ leg_subset_yRegion j hj)
      · exact Or.inr (mem_biUnion hji (leg_subset_yRegion j hj))
    have hyi : y ∈ yRegion i :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_yRegion i)
        (isOpen_biUnion fun j _ => isOpen_yRegion j)
        (disjoint_left.2 fun z hz hz' => by
          obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz'
          exact hj (eq_of_mem_yRegion hzj hz))
        hK ⟨x, mem_connectedComponentIn (hsub hx), leg_subset_yRegion i hx⟩ hy
    have hy' := connectedComponentIn_subset _ _ hy
    rw [carrier_sdiff_vertexSet_yTripod] at hy'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    rwa [eq_of_mem_yRegion hyi (leg_subset_yRegion j hj)]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := hx
    rw [carrier_sdiff_vertexSet_yTripod] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact ⟨i, hleg i x hi⟩
  · rintro ⟨i, rfl⟩
    have hx : (1 / 2 : ℝ) • yDir i ∈ (fun t : ℝ => t • yDir i) '' Ioo 0 1 :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    refine ⟨_, ?_, (hleg i _ hx).symm⟩
    rw [carrier_sdiff_vertexSet_yTripod]
    exact mem_iUnion.2 ⟨i, hx⟩

/-- The three open legs of the tripod are different subsets of the plane. -/
theorem leg_injective {i j : Fin 3}
    (h : (fun t : ℝ => t • yDir i) '' Ioo 0 1 = (fun t : ℝ => t • yDir j) '' Ioo 0 1) : i = j :=
  have hx : (1 / 2 : ℝ) • yDir i ∈ (fun t : ℝ => t • yDir i) '' Ioo 0 1 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  eq_of_mem_yRegion (leg_subset_yRegion i hx) (leg_subset_yRegion j (h ▸ hx))

/-- The tripod with its three legs labeled by `ℓ 0`, `ℓ 1` and `ℓ 2`, whichever way they are
oriented: a labeled graph for the identity involution, with a vertex of valency three. -/
noncomputable def labeledTripod {Λ : Type*} (ℓ : Fin 3 → Λ) :
    LabeledSmoothGraph 𝓘(ℝ, ℂ) ℂ Λ id :=
  open Classical in
  ⟨yTripod, fun C _ _ => if C = (fun t : ℝ => t • yDir 0) '' Ioo 0 1 then ℓ 0
      else if C = (fun t : ℝ => t • yDir 1) '' Ioo 0 1 then ℓ 1 else ℓ 2,
    fun _ => rfl, fun _ _ _ => rfl⟩

/-- The labeled tripod has exactly three edges, its three open legs. -/
theorem isComponent_labeledTripod_iff {Λ : Type*} (ℓ : Fin 3 → Λ) (C : Set ℂ) :
    (labeledTripod ℓ).graph.IsComponent C ↔ ∃ i, C = (fun t : ℝ => t • yDir i) '' Ioo 0 1 :=
  isComponent_yTripod_iff C

/-- Each leg of the labeled tripod carries its own label, whichever way it is oriented. -/
theorem label_labeledTripod {Λ : Type*} (ℓ : Fin 3 → Λ) (i : Fin 3)
    (hC : (labeledTripod ℓ).graph.IsComponent ((fun t : ℝ => t • yDir i) '' Ioo 0 1))
    (o : CurveOrientation 𝓘(ℝ, ℂ) ((fun t : ℝ => t • yDir i) '' Ioo 0 1)) :
    (labeledTripod ℓ).label _ hC o = ℓ i := by
  classical
  change (if (fun t : ℝ => t • yDir i) '' Ioo 0 1 = (fun t : ℝ => t • yDir 0) '' Ioo 0 1 then ℓ 0
    else if (fun t : ℝ => t • yDir i) '' Ioo 0 1 = (fun t : ℝ => t • yDir 1) '' Ioo 0 1 then ℓ 1
    else ℓ 2) = ℓ i
  fin_cases i
  · exact if_pos rfl
  · rw [if_neg fun h => absurd (leg_injective h) (by decide)]
    exact if_pos rfl
  · rw [if_neg fun h => absurd (leg_injective h) (by decide),
      if_neg fun h => absurd (leg_injective h) (by decide)]
    rfl

/-- The graph under the labeled tripod has a vertex of valency three, at the origin. -/
theorem valencyAt_labeledTripod {Λ : Type*} (ℓ : Fin 3 → Λ) :
    (labeledTripod ℓ).graph.valencyAt 0 = 3 :=
  valency_tripod.1

/-- A vertex of a `B₂`-web in the plane: the tripod with two legs labeled `1` and the third leg
labeled `2`, a graph labeled by the set `{1, 2}` with the identity as involution. -/
noncomputable def b2Vertex : LabeledSmoothGraph 𝓘(ℝ, ℂ) ℂ ({1, 2} : Set ℕ) id :=
  labeledTripod ![⟨1, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]

/-- The three legs of the `B₂` vertex carry the labels `1`, `1` and `2`, whichever way they are
oriented, and they meet at a vertex of valency three. -/
theorem label_b2Vertex (i : Fin 3)
    (hC : b2Vertex.graph.IsComponent ((fun t : ℝ => t • yDir i) '' Ioo 0 1))
    (o : CurveOrientation 𝓘(ℝ, ℂ) ((fun t : ℝ => t • yDir i) '' Ioo 0 1)) :
    (b2Vertex.label _ hC o : ℕ) = ![1, 1, 2] i ∧ b2Vertex.graph.valencyAt 0 = 3 := by
  refine ⟨?_, valency_tripod.1⟩
  rw [show b2Vertex.label _ hC o = _ from label_labeledTripod _ i hC o]
  fin_cases i <;> rfl

/-- No labeled graph lies on two segments which meet at a corner that is not a vertex: the
subspace under a labeled graph is a graph, smooth away from its vertices. -/
theorem not_exists_graph_corner {Λ : Type*} {τ : Λ → Λ} :
    ¬ ∃ Γ : LabeledSmoothGraph 𝓘(ℝ, ℂ) ℂ Λ τ,
      Γ.graph.carrier = segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) I ∧
        Γ.graph.intVertices = {1, I} := by
  rintro ⟨Γ, hc, hv⟩
  exact not_isRep_corner (hc ▸ hv ▸ Γ.graph.2)

end Tripod

section Circle

/-- The unit circle of the plane has exactly one loop, the whole circle. -/
theorem isComponent_circle_iff (C : Set ℂ) :
    (circle 1 one_pos).IsComponent C ↔ C = Metric.sphere 0 1 := by
  have h : (circle 1 one_pos).carrier \ (circle 1 one_pos).vertexSet = Metric.sphere 0 1 := by
    rw [(carrier_circle one_pos).1, (carrier_circle one_pos).2, sdiff_empty]
  rw [isComponent_iff_of_isConnected (by rw [h]; exact PlaneCircle.isConnected_sphere), h]

/-- The unit circle of the plane labeled by `ℓ` in the counterclockwise direction: the
orientation of its loop whose charts turn counterclockwise, their angular speed
`γ.re * γ'.im - γ.im * γ'.re` being positive, gets the label `ℓ`, and any other orientation the
label `τ ℓ`. -/
noncomputable def labeledCircle {Λ : Type*} {τ : Λ → Λ} (hτ : Function.Involutive τ) (ℓ : Λ) :
    LabeledSmoothGraph 𝓘(ℝ, ℂ) ℂ Λ τ :=
  open Classical in
  ⟨circle 1 one_pos, fun _ _ o =>
      if ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re then ℓ else τ ℓ, hτ,
    fun C hC o => by
      obtain rfl := (isComponent_circle_iff C).1 hC
      have hrev := PlaneCircle.forall_turn_pos_reverse_iff o
      beta_reduce
      by_cases h : ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
          0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re
      · rw [if_pos h, if_neg fun h' => hrev.1 h' h]
      · rw [if_neg h, if_pos (hrev.2 h), hτ]⟩

/-- The labeled circle has exactly one loop, the whole circle. -/
theorem isComponent_labeledCircle_iff {Λ : Type*} {τ : Λ → Λ} (hτ : Function.Involutive τ)
    (ℓ : Λ) (C : Set ℂ) :
    (labeledCircle hτ ℓ).graph.IsComponent C ↔ C = Metric.sphere 0 1 :=
  isComponent_circle_iff C

/-- In the labeled circle the counterclockwise orientation of the loop has the given label and
the clockwise one its image under the involution. -/
theorem label_labeledCircle {Λ : Type*} {τ : Λ → Λ} (hτ : Function.Involutive τ) (ℓ : Λ)
    (hC : (labeledCircle hτ ℓ).graph.IsComponent (Metric.sphere 0 1)) :
    (labeledCircle hτ ℓ).label _ hC (PlaneCircle.dirOrientation 1 one_ne_zero) = ℓ ∧
      (labeledCircle hτ ℓ).label _ hC
        (PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)) = τ ℓ :=
  ⟨if_pos ((PlaneCircle.forall_turn_pos_iff _).2 rfl),
    if_neg fun h => PlaneCircle.dirOrientation_ne_neg one_ne_zero
      ((PlaneCircle.forall_turn_pos_iff _).1 h).symm⟩

/-- The unit circle of the plane oriented counterclockwise, as a partially oriented graph. -/
noncomputable def orientedCircle : PartiallyOrientedSmoothGraph 𝓘(ℝ, ℂ) ℂ :=
  labeledCircle neg_involutive 1

/-- The orientation of the loop of the oriented circle is the counterclockwise one, and no
other: the loop is oriented. -/
theorem isOrientation_orientedCircle_iff
    (hC : orientedCircle.graph.IsComponent (Metric.sphere 0 1))
    (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    orientedCircle.IsOrientation hC o ↔ o = PlaneCircle.dirOrientation 1 one_ne_zero := by
  constructor
  · intro h
    rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o with rfl | rfl
    · rfl
    · exact absurd ((label_labeledCircle neg_involutive 1 hC).2.symm.trans h) (by decide)
  · rintro rfl
    exact (label_labeledCircle neg_involutive 1 hC).1

/-- The loop of the oriented circle is not unoriented. -/
theorem not_isUnoriented_orientedCircle
    (hC : orientedCircle.graph.IsComponent (Metric.sphere 0 1)) :
    ¬ orientedCircle.IsUnoriented (Metric.sphere 0 1) hC := fun h =>
  absurd ((label_labeledCircle neg_involutive 1 hC).1.symm.trans
    (h (PlaneCircle.dirOrientation 1 one_ne_zero))) (by decide)

/-- The loop of a partially oriented graph on the unit circle is oriented, by one of its two
orientations, or unoriented. -/
theorem isOrientation_or_isUnoriented_sphere (Γ : PartiallyOrientedSmoothGraph 𝓘(ℝ, ℂ) ℂ)
    (hC : Γ.graph.IsComponent (Metric.sphere 0 1)) :
    Γ.IsOrientation hC (PlaneCircle.dirOrientation 1 one_ne_zero) ∨
      Γ.IsOrientation hC (PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)) ∨
        Γ.IsUnoriented (Metric.sphere 0 1) hC := by
  by_cases h0 : Γ.label _ hC (PlaneCircle.dirOrientation 1 one_ne_zero) = 0
  · refine Or.inr (Or.inr fun o => ?_)
    rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o with rfl | rfl
    · exact h0
    · rw [← PlaneCircle.reverse_dirOrientation one_ne_zero]
      exact (label_reverse_eq_zero_iff Γ hC _).2 h0
  · rcases isOrientation_or_isOrientation_reverse Γ hC _ h0 with h | h
    · exact Or.inl h
    · rw [PlaneCircle.reverse_dirOrientation one_ne_zero] at h
      exact Or.inr (Or.inl h)

end Circle

section Strip

/-- A vertical line of the strip `ℝ × [0, 1]` has exactly one edge: the line without its two ends
on the boundary of the strip, which are its external vertices. -/
theorem isComponent_vline_iff (a : ℝ) (C : Set (ℝ × Icc (0 : ℝ) 1)) :
    (vline a).IsComponent C ↔
      C = ({a} : Set ℝ) ×ˢ {y : Icc (0 : ℝ) 1 | (y : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  have h : (vline a).carrier \ (vline a).vertexSet =
      ({a} : Set ℝ) ×ˢ {y : Icc (0 : ℝ) 1 | (y : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    rw [(vertices_vline a).2, (vertices_vline a).1]
    ext ⟨x, y⟩
    change ((x, y) ∈ ({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ∧ _) ↔ _
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, mem_insert_iff, Prod.mk.injEq,
      mem_ofPred_eq, mem_Ioo, Subtype.ext_iff]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, lt_of_le_of_ne y.2.1 fun h0 => h (Or.inl ⟨rfl, h0.symm⟩),
        lt_of_le_of_ne y.2.2 fun h1 => h (Or.inr ⟨rfl, h1⟩)⟩
    · rintro ⟨rfl, h0, h1⟩
      exact ⟨rfl, fun h => by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith⟩
  have himage : ({a} : Set ℝ) ×ˢ {y : Icc (0 : ℝ) 1 | (y : ℝ) ∈ Ioo (0 : ℝ) 1} =
      (fun t : ℝ => (a, projIcc (0 : ℝ) 1 zero_le_one t)) '' Ioo 0 1 := by
    ext ⟨x, y⟩
    simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, rfl, projIcc_val zero_le_one y⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨rfl, by rwa [projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]⟩
  have hconn : IsConnected (({a} : Set ℝ) ×ˢ {y : Icc (0 : ℝ) 1 | (y : ℝ) ∈ Ioo (0 : ℝ) 1}) := by
    rw [himage]
    exact (isConnected_Ioo zero_lt_one).image _
      (continuous_const.prodMk continuous_projIcc).continuousOn
  rw [isComponent_iff_of_isConnected (h ▸ hconn), h]

/-- A vertical line of the strip `ℝ × [0, 1]` with its edge labeled by `ℓ`, whichever way it is
oriented: a labeled graph for the identity involution whose two vertices are external. -/
noncomputable def labeledVline (a : ℝ) {Λ : Type*} (ℓ : Λ) :
    LabeledSmoothGraph (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1) Λ id :=
  ⟨vline a, fun _ _ _ => ℓ, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The labeled vertical line has exactly one edge: the line without its two ends. -/
theorem isComponent_labeledVline_iff (a : ℝ) {Λ : Type*} (ℓ : Λ) (C : Set (ℝ × Icc (0 : ℝ) 1)) :
    (labeledVline a ℓ).graph.IsComponent C ↔
      C = ({a} : Set ℝ) ×ˢ {y : Icc (0 : ℝ) 1 | (y : ℝ) ∈ Ioo (0 : ℝ) 1} :=
  isComponent_vline_iff a C

/-- The graph under the labeled vertical line has no internal vertex, and its external vertices
are the two ends of the line on the boundary of the strip. -/
theorem vertices_labeledVline (a : ℝ) {Λ : Type*} (ℓ : Λ) :
    (labeledVline a ℓ).graph.intVertices = ∅ ∧ (labeledVline a ℓ).graph.externalVertices =
      {(a, ⟨0, le_rfl, zero_le_one⟩), (a, ⟨1, zero_le_one, le_rfl⟩)} :=
  ⟨rfl, (vertices_vline a).1⟩

end Strip

end PartiallyOrientedSmoothGraph
