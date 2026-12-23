/-
Tests for the operations on knotted trivalent graphs.
-/
import Canon.Knot.TrivalentGraphOperations
import Canon.Knot.TrivalentGraphOperations.Witnesses.Handcuff
import Canon.Knot.TrivalentGraphOperations.Witnesses.Immersed
import Canon.Lemmas.Knot.TrivalentGraph.HalfSpace
import Canon.Lemmas.Knot.TrivalentGraph.Replacement
import Canon.Lemmas.Knot.TrivalentGraph.Separation
import Canon.Lemmas.Knot.TrivalentGraph.SphereCharts
import Canon.Lemmas.Knot.TrivalentGraph.VertexCount
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleSquareRings
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleThetaOperations

/-!
# Tests for the operations on knotted trivalent graphs

* The ribbon: it is compact and contains the vertex discs; it is empty only for the empty graph;
  the union of the vertex discs determines the number of vertices.
* Replacements inside a ball: the ribbon after is the ribbon before with one figure taken out
  and the other put in; a replacement can be undone; figures that differ by a homeomorphism of
  space keeping the box give the same replacements; the library's replacements in any space
  give replacements in the 3-sphere.
* Each operation: what it does to the numbers of vertices, edges and closed components; an
  example carried into the 3-sphere from the library's ribbon graphs (the theta graph and two
  circles, a circle and the theta graph, two rings and the handcuff graph, the flat annulus);
  graphs to which it does not apply; the link with the library's move on ribbon graphs in the
  3-sphere.
* The unzip: the band of the edge goes and two strands come, so neither ribbon contains the
  other; the theta graph of the example has no loop, and neither has the theta graph that
  arises by bubbling a circle.
* The connected sum: the graph before is not connected, and the connected sum of two connected
  graphs is connected.
* The separating sphere of a connected sum: the two graphs before lie in two disjoint open
  balls, and the ribbon after leaves the two balls along one arc.
* The disc of the unknot: the ring that the operation unknot makes lies in an embedded disc.

The tests of the ribbon and of replacements are in the namespace `Knot.KnottedTrivalentGraph`,
those of the four operations in the namespace `KnottedTrivalentGraph` of the operations.
-/

namespace Knot.KnottedTrivalentGraph

open Set Metric Topology

variable {Γ Γ' : KnottedTrivalentGraph}

/-! ### The ribbon -/

/-- Property.  The vertex discs are part of the ribbon. -/
theorem discs_subset_ribbon (Γ : KnottedTrivalentGraph) : Γ.discs ⊆ Γ.ribbon :=
  fun _ h => Or.inl (Or.inl h)

/-- Property.  The ribbon is a compact subset of the 3-sphere. -/
theorem isCompact_ribbon (Γ : KnottedTrivalentGraph) : IsCompact Γ.ribbon := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℝ × ℝ) 1)
  exact ((isCompact_iUnion fun v => isCompact_range (Γ.disc v).continuous).union
    (isCompact_iUnion fun i => isCompact_range (Γ.band i).continuous)).union
    (isCompact_iUnion fun j => KTG.isCompact_range_ring Γ j)

/-- Property.  The ribbon is empty exactly for the empty graph, which has no vertex, no edge
and no closed component. -/
theorem ribbon_eq_empty_iff (Γ : KnottedTrivalentGraph) :
    Γ.ribbon = ∅ ↔ Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hV
      have hmem : Γ.disc ⟨0, Nat.pos_of_ne_zero hV⟩ ⟨0, mem_closedBall_self zero_le_one⟩ ∈
          Γ.ribbon := Or.inl (Or.inl (mem_iUnion.2 ⟨_, mem_range_self _⟩))
      rw [h] at hmem
      exact hmem
    · by_contra hE
      have hmem : Γ.band ⟨0, Nat.pos_of_ne_zero hE⟩ (0, ⟨0, by norm_num⟩) ∈ Γ.ribbon :=
        Or.inl (Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩))
      rw [h] at hmem
      exact hmem
    · by_contra hC
      have hmem : Γ.ring ⟨0, Nat.pos_of_ne_zero hC⟩ (0, ⟨0, by norm_num⟩) ∈ Γ.ribbon :=
        Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)
      rw [h] at hmem
      exact hmem
  · rintro ⟨hV, hE, hC⟩
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      exact (hV ▸ v).elim0
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact (hE ▸ i).elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact (hC ▸ j).elim0

/-- Property.  The union of the vertex discs determines the number of vertices: two graphs with
the same vertex discs, as a subset of the 3-sphere, have the same number of vertices. -/
theorem nV_eq_of_discs_eq (h : Γ'.discs = Γ.discs) : Γ'.nV = Γ.nV :=
  KTG.nV_eq_of_iUnion_eq h

/-- Link.  A ribbon graph in a space `X`, in the library's form `RibbonTrivalentGraph X`,
carried into the 3-sphere by a continuous injective map `f`: its ribbon and its vertex discs are
the images of the library's ribbon and vertex discs. -/
theorem ribbon_ofAmbient {X : Type*} [TopologicalSpace X] (Γ₀ : RibbonTrivalentGraph X)
    (f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hf : Continuous f)
    (hi : Function.Injective f) (hp : IsLocallyPlanar (f '' Γ₀.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ f) :
    (KTG.ofAmbient Γ₀ f hf hi hp hs).ribbon = f '' Γ₀.ribbon ∧
      (KTG.ofAmbient Γ₀ f hf hi hp hs).discs = f '' Γ₀.discs :=
  ⟨KTG.ribbon_ofAmbient Γ₀ f hf hi hp hs, KTG.iUnion_range_ofAmbient_disc Γ₀ f hf hi hp hs⟩

/-! ### Replacements inside a ball -/

/-- Property.  A replacement inside a ball can be undone: the figures change places. -/
theorem ReplacesIn.symm {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {P D P' D' : Set (ℝ × ℝ)} (h : ReplacesIn e P D P' D' Γ Γ') :
    ReplacesIn e P' D' P D Γ' Γ :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩

/-- Property.  After a replacement inside a ball the ribbon is the ribbon before with the figure
`P` taken out and the figure `P'` put in, and the vertex discs are the vertex discs before with
the figure `D` taken out and the figure `D'` put in. -/
theorem ReplacesIn.ribbon_eq {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {P D P' D' : Set (ℝ × ℝ)} (h : ReplacesIn e P D P' D' Γ Γ') :
    Γ'.ribbon = Γ.ribbon \ e '' flat P ∪ e '' flat P' ∧
      Γ'.discs = Γ.discs \ e '' flat D ∪ e '' flat D' := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  constructor
  · rw [← h1, sdiff_self_inter, h5, ← h3, union_comm, inter_union_sdiff]
  · rw [← h2, sdiff_self_inter, h6, ← h4, union_comm, inter_union_sdiff]

/-- Property.  The figures of a replacement matter only up to a homeomorphism of space that
keeps the box: when it carries the figures `Q`, `E`, `Q'`, `E'` to the figures `P`, `D`, `P'`,
`D'`, a replacement with the latter in a chart `e` is a replacement with the former in the
chart `e ∘ φ`.  So two drawings of the figures that differ by such a homeomorphism give the
same operation. -/
theorem ReplacesIn.comp_homeomorph {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {P D P' D' Q E Q' E' : Set (ℝ × ℝ)} (h : ReplacesIn e P D P' D' Γ Γ')
    (φ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (hbox : φ '' box = box) (hP : φ '' flat Q = flat P)
    (hD : φ '' flat E = flat D) (hP' : φ '' flat Q' = flat P') (hD' : φ '' flat E' = flat D') :
    ReplacesIn (e ∘ φ) Q E Q' E' Γ Γ' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h0.comp φ.isOpenEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [image_comp, hbox, hP, hD, hP', hD'] <;> assumption

/-- Link.  A replacement inside a box between two ribbon graphs of the library in a space `X`
is the same as the replacement between the two graphs carried into the 3-sphere by an open
embedding `f` of `X`, with the chart followed by `f`. -/
theorem replacesIn_ofAmbient_iff {X : Type*} [TopologicalSpace X]
    (Γ₀ Γ₀' : RibbonTrivalentGraph X)
    {f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsOpenEmbedding f)
    (hp : IsLocallyPlanar (f '' Γ₀.ribbon)) (hp' : IsLocallyPlanar (f '' Γ₀'.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ f) (hs' : KTG.PiecesImmersed Γ₀' f)
    (e : (ℝ × ℝ) × ℝ → X) (P D P' D' : Set (ℝ × ℝ)) :
    ReplacesIn (f ∘ e) P D P' D' (KTG.ofAmbient Γ₀ f hf.continuous hf.injective hp hs)
        (KTG.ofAmbient Γ₀' f hf.continuous hf.injective hp' hs') ↔
      RibbonTrivalentGraph.ReplacesIn e P D P' D' Γ₀ Γ₀' :=
  KTG.replacesIn_ofAmbient_iff Γ₀ Γ₀' hf hp hp' hs hs' e P D P' D'

end Knot.KnottedTrivalentGraph

namespace KnottedTrivalentGraph

open Set Metric Topology Knot Knot.KnottedTrivalentGraph

variable {Γ Γ' : Knot.KnottedTrivalentGraph}

/-! ### The unknot -/

/-- Property.  The operation unknot leads from the empty graph to a graph without vertices and
edges that has exactly one closed component. -/
theorem IsUnknot.nC_eq (h : IsUnknot Γ Γ') :
    (Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 0) ∧ Γ'.nV = 0 ∧ Γ'.nE = 0 ∧ Γ'.nC = 1 := by
  obtain ⟨h0, e, h⟩ := h
  have hΓ := (ribbon_eq_empty_iff Γ).1 h0
  have hdiscs : Γ.discs = ∅ := subset_empty_iff.1 (h0 ▸ discs_subset_ribbon Γ)
  have hdiscs' : Γ'.discs = ∅ := by
    rw [h.ribbon_eq.2, hdiscs, Knot.KnottedTrivalentGraph.flat, empty_prod, image_empty,
      empty_sdiff, empty_union]
  have hV : Γ'.nV = 0 := (nV_eq_of_discs_eq (hdiscs'.trans hdiscs.symm)).trans hΓ.1
  have hE : Γ'.nE = 0 := by
    have := KTG.two_mul_nE Γ'
    omega
  refine ⟨hΓ, hV, hE, KTG.nC_eq_one_of_isConnected Γ' ?_⟩
  have hribbon : Γ'.ribbon = ⋃ j, range (Γ'.ring j) := by
    refine Subset.antisymm (fun x hx => ?_) subset_union_right
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      exact (hV ▸ v).elim0
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact (hE ▸ i).elim0
    · exact hx
  rw [← hribbon, h.ribbon_eq.1, h0, empty_sdiff, empty_union]
  exact KTG.isConnected_image_annulus h.1.continuous

/-- Example.  The operation unknot leads from the empty graph to the flat annulus: the square
ring of the library in space, carried into the 3-sphere; its closed band closes up without a
half turn. -/
theorem exists_isUnknot :
    ∃ Γ Γ' : Knot.KnottedTrivalentGraph, IsUnknot Γ Γ' ∧ Γ'.nC = 1 ∧ ∀ j, Γ'.twist j = 1 := by
  obtain ⟨f, hf, hfs, hfi⟩ := KTG.exists_isOpenEmbedding_space
  obtain ⟨h0, e, h⟩ := KTGSquareRings.isUnknotMove_emptyGraph_squareUnknot
  have hp : IsLocallyPlanar KTGSquareRings.emptyGraph.ribbon := by
    rw [h0]
    exact fun x hx => hx.elim
  have hp' : IsLocallyPlanar KTGSquareRings.squareUnknot.ribbon := by
    refine isLocallyPlanar_plane.mono ?_
    rintro x ((hx | hx) | hx)
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      exact v.elim0
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
    · obtain ⟨j, q, -, rfl⟩ := mem_iUnion.1 hx
      rfl
  refine ⟨KTG.ofAmbient KTGSquareRings.emptyGraph f hf.continuous hf.injective (hp.image hf)
      (KTGSquareRings.piecesImmersed_emptyGraph hfs hfi),
    KTG.ofAmbient KTGSquareRings.squareUnknot f hf.continuous hf.injective (hp'.image hf)
      (KTGSquareRings.piecesImmersed_squareUnknot hfs hfi),
    ⟨?_, f ∘ e, (replacesIn_ofAmbient_iff _ _ hf _ _ _ _ e _ _ _ _).2 h⟩, rfl, fun j => rfl⟩
  rw [(ribbon_ofAmbient _ f hf.continuous hf.injective _ _).1, h0, image_empty]

/-- Property.  The ring that the operation unknot makes lies in a disc of the 3-sphere: there is
a continuous injective map of the unit square into the 3-sphere whose image contains the ribbon
of the graph after.  In this disc the core of the ring bounds a smaller disc and the ring is a
band around it, which is how a ring is unknotted with framing `0`. -/
theorem IsUnknot.exists_disc (h : IsUnknot Γ Γ') :
    ∃ d : unitInterval × unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous d ∧ Function.Injective d ∧ Γ'.ribbon ⊆ range d := by
  obtain ⟨h0, e, h⟩ := h
  refine ⟨fun q => e ((1 / 8 + 3 / 4 * q.1, 1 / 8 + 3 / 4 * q.2), 0),
    h.1.continuous.comp (by fun_prop), fun q q' hq => ?_, ?_⟩
  · have hq' := h.1.injective hq
    simp only [Prod.mk.injEq, and_true] at hq'
    exact Prod.ext (Subtype.ext (by linarith [hq'.1])) (Subtype.ext (by linarith [hq'.2]))
  · rw [h.ribbon_eq.1, h0, empty_sdiff, empty_union]
    rintro _ ⟨⟨⟨x, y⟩, t⟩, ⟨⟨⟨hx, hy⟩, -⟩, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    refine ⟨(⟨(x - 1 / 8) / (3 / 4), div_nonneg (by linarith [hx.1]) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith [hx.2])⟩,
      ⟨(y - 1 / 8) / (3 / 4), div_nonneg (by linarith [hy.1]) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith [hy.2])⟩), ?_⟩
    show e ((1 / 8 + 3 / 4 * ((x - 1 / 8) / (3 / 4)), 1 / 8 + 3 / 4 * ((y - 1 / 8) / (3 / 4))), 0) =
      e ((x, y), t)
    rw [ht']
    congr 3 <;> ring

/-- Non-example.  The operation unknot does not apply to its own result, nor to any graph that
is not empty. -/
theorem IsUnknot.not_isUnknot (h : IsUnknot Γ Γ') (Γ'' : Knot.KnottedTrivalentGraph) :
    ¬ IsUnknot Γ' Γ'' := fun h' => by
  have h1 := h.nC_eq.2.2.2
  have h2 := h'.nC_eq.1.2.2
  omega

/-- Link.  On the library's ribbon graphs in the 3-sphere the operation unknot is the
library's move `RibbonTrivalentGraph.IsUnknotMove`. -/
theorem isUnknot_ofAmbient_iff (Γ₀ Γ₀' : RibbonTrivalentGraph.Sphere)
    (hp : IsLocallyPlanar (id '' Γ₀.ribbon)) (hp' : IsLocallyPlanar (id '' Γ₀'.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ id) (hs' : KTG.PiecesImmersed Γ₀' id) :
    IsUnknot (KTG.ofAmbient Γ₀ id continuous_id Function.injective_id hp hs)
        (KTG.ofAmbient Γ₀' id continuous_id Function.injective_id hp' hs') ↔ Γ₀.IsUnknotMove Γ₀' := by
  refine and_congr ?_ (exists_congr fun e => replacesIn_ofAmbient_iff Γ₀ Γ₀' IsOpenEmbedding.id hp hp' hs hs'
    e _ _ _ _)
  rw [(ribbon_ofAmbient Γ₀ id continuous_id Function.injective_id hp hs).1, image_id]

/-! ### The unzip -/

/-- Property.  The unzip removes the two end vertices of the edge and three edges: the graph
before has two more vertices and three more edges between vertices than the graph after. -/
theorem IsUnzip.nV_eq (h : IsUnzip Γ Γ') : Γ.nV = Γ'.nV + 2 ∧ Γ.nE = Γ'.nE + 3 := by
  obtain ⟨e, h⟩ := h
  have hV := KTG.nV_eq_add_two_of_replaces_bars h.1 h.2.2.2.2.1 h.2.2.1 h.2.2.2.2.2.2.symm
  have hE := KTG.two_mul_nE Γ
  have hE' := KTG.two_mul_nE Γ'
  exact ⟨hV, by omega⟩

/-- Property.  The unzip takes the band of the edge out and puts two strands in: neither of the
two ribbons contains the other.  Taking the edge out alone, with the two other edges at each
end joined to each other, would leave the ribbon after inside the ribbon before. -/
theorem IsUnzip.not_ribbon_subset (h : IsUnzip Γ Γ') :
    ¬ Γ'.ribbon ⊆ Γ.ribbon ∧ ¬ Γ.ribbon ⊆ Γ'.ribbon := by
  obtain ⟨e, h⟩ := h
  have hP : ∀ x : ℝ, ((x, (1 / 2 : ℝ)), (0 : ℝ)) ∈
      Knot.KnottedTrivalentGraph.flat (stubs ∪ bars ∪ Icc (3 / 8) (5 / 8) ×ˢ Icc (3 / 8) (5 / 8)) ↔
        x ∈ Icc (3 / 8 : ℝ) (5 / 8) := fun x => by
    simp only [Knot.KnottedTrivalentGraph.flat, stubs, bars, mem_prod, mem_union, mem_Icc,
      mem_singleton_iff]
    norm_num
  have hP' : ∀ x : ℝ, ((x, (1 / 2 : ℝ)), (0 : ℝ)) ∈ Knot.KnottedTrivalentGraph.flat strips ↔
      x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (7 / 8) := fun x => by
    simp only [Knot.KnottedTrivalentGraph.flat, strips, mem_prod, mem_union, mem_Icc,
      mem_singleton_iff]
    norm_num
  have hbox : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ((x, (1 / 2 : ℝ)), (0 : ℝ)) ∈ box := fun x hx =>
    ⟨⟨hx, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  constructor
  · intro hsub
    have h1 : e ((1 / 4, 1 / 2), 0) ∈ Γ'.ribbon ∩ e '' box := by
      rw [h.2.2.2.1]
      exact mem_image_of_mem e ((hP' _).2 (Or.inl ⟨by norm_num, by norm_num⟩))
    have h2 : e ((1 / 4, 1 / 2), 0) ∈ Γ.ribbon ∩ e '' box := ⟨hsub h1.1, h1.2⟩
    rw [h.2.1] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    rw [h.1.injective hqe] at hq
    have := (hP _).1 hq
    norm_num at this
  · intro hsub
    have h1 : e ((1 / 2, 1 / 2), 0) ∈ Γ.ribbon ∩ e '' box := by
      rw [h.2.1]
      exact mem_image_of_mem e ((hP _).2 ⟨by norm_num, by norm_num⟩)
    have h2 : e ((1 / 2, 1 / 2), 0) ∈ Γ'.ribbon ∩ e '' box := ⟨hsub h1.1, h1.2⟩
    rw [h.2.2.2.1] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    rw [h.1.injective hqe] at hq
    have := (hP' _).1 hq
    norm_num at this

/-- Example.  The unzip of an edge of the theta graph gives two circles: the library's theta
graph and pair of circles in a thickened annulus, carried into the 3-sphere.  The theta graph
has no loop, each of its three edges joins the two vertices; so each of the two strands joins
an edge at the one vertex to the corresponding edge at the other, and the two circles pass
where the theta graph has no ribbon. -/
theorem exists_isUnzip :
    ∃ Γ Γ' : Knot.KnottedTrivalentGraph, IsUnzip Γ Γ' ∧
      (Γ.nV = 2 ∧ Γ.nE = 3 ∧ Γ.nC = 0 ∧ ∀ i, Γ.ends (i, false) ≠ Γ.ends (i, true)) ∧
      (Γ'.nV = 0 ∧ Γ'.nE = 0 ∧ Γ'.nC = 2) ∧ ¬ Γ'.ribbon ⊆ Γ.ribbon := by
  obtain ⟨f, G, hf, hG, hGi, hfG⟩ := KTG.exists_isOpenEmbedding_annulus_sphere
  obtain ⟨e, h⟩ := KTGOperationPairs.isUnzipMove_theta_twoCircles
  have hp : IsLocallyPlanar KTGOperationPairs.theta.ribbon := by
    refine KTG.isLocallyPlanar_annulusSlice.mono ?_
    rintro x ((hx | hx) | hx) <;> obtain ⟨v, q, -, rfl⟩ := mem_iUnion.1 hx
    · rfl
    · exact KTGOperationPairs.thetaBand_snd v q
    · exact v.elim0
  have hp' : IsLocallyPlanar KTGOperationPairs.twoCircles.ribbon := by
    refine KTG.isLocallyPlanar_annulusSlice.mono ?_
    rintro x ((hx | hx) | hx) <;> obtain ⟨v, q, -, rfl⟩ := mem_iUnion.1 hx
    · exact v.elim0
    · exact v.elim0
    · rfl
  have hU : IsUnzip
      (KTG.ofAmbient KTGOperationPairs.theta f hf.continuous hf.injective (hp.image hf)
        (KTGOperationPairs.piecesImmersed_theta hG hGi hfG))
      (KTG.ofAmbient KTGOperationPairs.twoCircles f hf.continuous hf.injective (hp'.image hf)
        (KTGOperationPairs.piecesImmersed_twoCircles hG hGi hfG)) :=
    ⟨f ∘ e, (replacesIn_ofAmbient_iff _ _ hf _ _ _ _ e _ _ _ _).2 h⟩
  refine ⟨_, _, hU, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl⟩, hU.not_ribbon_subset.1⟩
  show ∀ i : Fin 3, KTGOperationPairs.thetaEnds (i, false) ≠ KTGOperationPairs.thetaEnds (i, true)
  decide

/-- Non-example.  The unzip does not apply to a graph with fewer than two vertices, such as a
circle, which has no edge with two distinct ends; and it cannot be applied backwards. -/
theorem IsUnzip.not_isUnzip (h : IsUnzip Γ Γ') : 2 ≤ Γ.nV ∧ ¬ IsUnzip Γ' Γ := by
  have h1 := h.nV_eq.1
  refine ⟨by omega, fun h' => ?_⟩
  have h2 := h'.nV_eq.1
  omega

/-- Link.  On the library's ribbon graphs in the 3-sphere the unzip is the library's move
`RibbonTrivalentGraph.IsUnzipMove`. -/
theorem isUnzip_ofAmbient_iff (Γ₀ Γ₀' : RibbonTrivalentGraph.Sphere)
    (hp : IsLocallyPlanar (id '' Γ₀.ribbon)) (hp' : IsLocallyPlanar (id '' Γ₀'.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ id) (hs' : KTG.PiecesImmersed Γ₀' id) :
    IsUnzip (KTG.ofAmbient Γ₀ id continuous_id Function.injective_id hp hs)
        (KTG.ofAmbient Γ₀' id continuous_id Function.injective_id hp' hs') ↔ Γ₀.IsUnzipMove Γ₀' :=
  exists_congr fun e => replacesIn_ofAmbient_iff Γ₀ Γ₀' IsOpenEmbedding.id hp hp' hs hs' e _ _ _ _

/-! ### Bubbling -/

/-- Property.  Bubbling adds two vertices and three edges: the two vertices of the bigon, and
its two sides and one more piece of the edge. -/
theorem IsBubbling.nV_eq (h : IsBubbling Γ Γ') : Γ'.nV = Γ.nV + 2 ∧ Γ'.nE = Γ.nE + 3 := by
  obtain ⟨e, h⟩ := h
  have hV := KTG.nV_eq_add_two_of_replaces_bars h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
  have hE := KTG.two_mul_nE Γ
  have hE' := KTG.two_mul_nE Γ'
  exact ⟨hV, by omega⟩

/-- Example.  Bubbling a circle gives a theta graph: the library's circle and theta graph in a
thickened annulus, carried into the 3-sphere.  The graph after has no loop: the two sides of
the bigon and the rest of the circle each join the two new vertices. -/
theorem exists_isBubbling :
    ∃ Γ Γ' : Knot.KnottedTrivalentGraph, IsBubbling Γ Γ' ∧ (Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1) ∧
      Γ'.nV = 2 ∧ Γ'.nE = 3 ∧ Γ'.nC = 0 ∧ ∀ i, Γ'.ends (i, false) ≠ Γ'.ends (i, true) := by
  obtain ⟨f, G, hf, hG, hGi, hfG⟩ := KTG.exists_isOpenEmbedding_annulus_sphere
  obtain ⟨e, h⟩ := KTGOperationPairs.isBubblingMove_coreCircle_theta2
  have hp : IsLocallyPlanar KTGOperationPairs.coreCircle.ribbon := by
    refine KTG.isLocallyPlanar_annulusSlice.mono ?_
    rintro x ((hx | hx) | hx) <;> obtain ⟨v, q, -, rfl⟩ := mem_iUnion.1 hx
    · exact v.elim0
    · exact v.elim0
    · rfl
  have hp' : IsLocallyPlanar KTGOperationPairs.theta2.ribbon := by
    refine KTG.isLocallyPlanar_annulusSlice.mono ?_
    rintro x ((hx | hx) | hx) <;> obtain ⟨v, q, -, rfl⟩ := mem_iUnion.1 hx
    · rfl
    · exact KTGOperationPairs.bubbleBand_snd v q
    · exact v.elim0
  refine ⟨KTG.ofAmbient KTGOperationPairs.coreCircle f hf.continuous hf.injective (hp.image hf)
      (KTGOperationPairs.piecesImmersed_coreCircle hG hGi hfG),
    KTG.ofAmbient KTGOperationPairs.theta2 f hf.continuous hf.injective (hp'.image hf)
      (KTGOperationPairs.piecesImmersed_theta2 hG hGi hfG),
    ⟨f ∘ e, (replacesIn_ofAmbient_iff _ _ hf _ _ _ _ e _ _ _ _).2 h⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  show ∀ i : Fin 3,
    KTGOperationPairs.bubbleEnds (i, false) ≠ KTGOperationPairs.bubbleEnds (i, true)
  decide

/-- Non-example.  Bubbling does not lead from a graph to itself and cannot be applied
backwards; a graph that arises by bubbling has at least two vertices. -/
theorem IsBubbling.not_isBubbling (h : IsBubbling Γ Γ') : 2 ≤ Γ'.nV ∧ ¬ IsBubbling Γ' Γ := by
  have h1 := h.nV_eq.1
  refine ⟨by omega, fun h' => ?_⟩
  have h2 := h'.nV_eq.1
  omega

/-- Link.  On the library's ribbon graphs in the 3-sphere bubbling is the library's move
`RibbonTrivalentGraph.IsBubblingMove`. -/
theorem isBubbling_ofAmbient_iff (Γ₀ Γ₀' : RibbonTrivalentGraph.Sphere)
    (hp : IsLocallyPlanar (id '' Γ₀.ribbon)) (hp' : IsLocallyPlanar (id '' Γ₀'.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ id) (hs' : KTG.PiecesImmersed Γ₀' id) :
    IsBubbling (KTG.ofAmbient Γ₀ id continuous_id Function.injective_id hp hs)
        (KTG.ofAmbient Γ₀' id continuous_id Function.injective_id hp' hs') ↔ Γ₀.IsBubblingMove Γ₀' :=
  exists_congr fun e => replacesIn_ofAmbient_iff Γ₀ Γ₀' IsOpenEmbedding.id hp hp' hs hs' e _ _ _ _

/-! ### The connected sum -/

/-- Property.  The connected sum has two more vertices than the disjoint union of the two
graphs, and three more edges between vertices: the new edge, and one more piece of each of the
two edges. -/
theorem IsConnectedSum.nV_eq (h : IsConnectedSum Γ Γ') :
    Γ'.nV = Γ.nV + 2 ∧ Γ'.nE = Γ.nE + 3 := by
  obtain ⟨e, -, h⟩ := h
  have hV := KTG.nV_eq_add_two_of_replaces_squares h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
  have hE := KTG.two_mul_nE Γ
  have hE' := KTG.two_mul_nE Γ'
  exact ⟨hV, by omega⟩

/-- Property.  The graph before a connected sum is a disjoint union of two graphs: its ribbon
is not connected, the separating plane has a piece of it on either side. -/
theorem IsConnectedSum.not_isPreconnected_ribbon (h : IsConnectedSum Γ Γ') :
    ¬ IsPreconnected Γ.ribbon := by
  obtain ⟨e, hsep, h⟩ := h
  have hmem : ∀ x : ℝ, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (7 / 8) →
      e ((x, 0), 0) ∈ Γ.ribbon := fun x hx =>
    (h.2.1 ▸ mem_image_of_mem e
      (show ((x, (0 : ℝ)), (0 : ℝ)) ∈ Knot.KnottedTrivalentGraph.flat strips from
        ⟨⟨hx, left_mem_Icc.2 zero_le_one⟩, rfl⟩) : e ((x, 0), 0) ∈ Γ.ribbon ∩ e '' box).1
  exact KTG.not_isPreconnected_of_subset_image h.1 hsep
    (hmem (1 / 4) (Or.inl ⟨by norm_num, by norm_num⟩))
    (hmem (3 / 4) (Or.inr ⟨by norm_num, by norm_num⟩)) (by norm_num) (by norm_num)

/-- Property.  The connected sum of two connected graphs is one connected graph: when the ribbon
of the graph before is the union of two connected sets, the ribbon of the connected sum is
connected. -/
theorem IsConnectedSum.isConnected_ribbon (h : IsConnectedSum Γ Γ')
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsConnected A)
    (hB : IsConnected B) (hAB : Γ.ribbon = A ∪ B) : IsConnected Γ'.ribbon := by
  obtain ⟨e, hsep, h⟩ := h
  have hstrips : e '' (strips ×ˢ {0}) ⊆ Γ.ribbon := h.2.1 ▸ inter_subset_left
  have hrib : Γ'.ribbon =
      Γ.ribbon ∪ e '' ((Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16)) ×ˢ {0}) := by
    have := h.ribbon_eq.1
    simp only [Knot.KnottedTrivalentGraph.flat] at this
    rw [this, union_prod, image_union, ← union_assoc, sdiff_union_self, union_eq_left.2 hstrips]
  have hmem : ∀ x : ℝ, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (7 / 8) →
      x ∈ Icc (3 / 8 : ℝ) (5 / 8) → e ((x, 1 / 2), 0) ∈
        Γ.ribbon ∩ e '' ((Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16)) ×ˢ {0}) := fun x hx hx' =>
    ⟨hstrips (mem_image_of_mem e ⟨⟨hx, by norm_num, by norm_num⟩, rfl⟩),
      mem_image_of_mem e ⟨⟨hx', by norm_num, by norm_num⟩, rfl⟩⟩
  rw [hrib]
  exact KTG.isConnected_union_of_subset_image h.1 hsep hA hB hAB
    (KTG.isConnected_image_rectangle h.1.continuous (by norm_num) (by norm_num))
    (hmem (3 / 8) (Or.inl ⟨by norm_num, le_rfl⟩) ⟨le_rfl, by norm_num⟩)
    (hmem (5 / 8) (Or.inr ⟨le_rfl, by norm_num⟩) ⟨by norm_num, le_rfl⟩) (by norm_num)
    (by norm_num)

/-- Property.  The two graphs before a connected sum lie in two disjoint open balls, and the
ribbon of the connected sum passes from the one ball to the other once.  There are two open
embeddings `u` and `v` of space into the 3-sphere with disjoint images; the ribbon of the graph
before lies in the union of the two images and meets each of them; and the part of the ribbon
of the connected sum outside the two images is one arc, the image of the unit interval under a
continuous injective map.  The ribbon before has no point there, so this arc is in the band of
the new edge. -/
theorem IsConnectedSum.exists_disjoint_balls (h : IsConnectedSum Γ Γ') :
    ∃ u v : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding u ∧ IsOpenEmbedding v ∧ Disjoint (range u) (range v) ∧
      Γ.ribbon ⊆ range u ∪ range v ∧ (Γ.ribbon ∩ range u).Nonempty ∧
      (Γ.ribbon ∩ range v).Nonempty ∧
      ∃ γ : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Continuous γ ∧
        Function.Injective γ ∧ Γ'.ribbon \ (range u ∪ range v) = range γ := by
  obtain ⟨e, hsep, h⟩ := h
  obtain ⟨u, v, hu, hv, hdisj, hur, hvr, huv⟩ := KTG.exists_isOpenEmbedding_sides h.1
  obtain ⟨γ, hγ, hγi, hγr⟩ := KTG.exists_arc_image_rectangle_diff h.1 (a := 3 / 8) (b := 5 / 8)
    (c := 7 / 16) (d := 9 / 16) (by norm_num) (by norm_num) (by norm_num)
  have hstrips : e '' (strips ×ˢ {0}) ⊆ Γ.ribbon := h.2.1 ▸ inter_subset_left
  have hmem : ∀ x : ℝ, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (7 / 8) →
      e ((x, 0), 0) ∈ Γ.ribbon := fun x hx =>
    hstrips (mem_image_of_mem e ⟨⟨hx, left_mem_Icc.2 zero_le_one⟩, rfl⟩)
  have hrib : Γ'.ribbon =
      Γ.ribbon ∪ e '' ((Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16)) ×ˢ {0}) := by
    have := h.ribbon_eq.1
    simp only [Knot.KnottedTrivalentGraph.flat] at this
    rw [this, union_prod, image_union, ← union_assoc, sdiff_union_self, union_eq_left.2 hstrips]
  refine ⟨u, v, hu, hv, hdisj, huv ▸ hsep,
    ⟨_, hmem (1 / 4) (Or.inl ⟨by norm_num, by norm_num⟩), ?_⟩,
    ⟨_, hmem (3 / 4) (Or.inr ⟨by norm_num, by norm_num⟩), ?_⟩, γ, hγ, hγi, ?_⟩
  · rw [hur]
    exact ⟨_, show (1 / 4 : ℝ) < 1 / 2 by norm_num, rfl⟩
  · rw [hvr]
    exact ⟨_, show (1 / 2 : ℝ) < 3 / 4 by norm_num, rfl⟩
  · rw [hrib, huv, union_sdiff_distrib, sdiff_eq_empty.2 hsep, empty_union, hγr]

/-- Example.  The connected sum of two rings is the handcuff graph, two loops joined by an
edge: the library's split pair of rings in space and the handcuff graph on them, carried into
the 3-sphere. -/
theorem exists_isConnectedSum :
    ∃ Γ Γ' : Knot.KnottedTrivalentGraph, IsConnectedSum Γ Γ' ∧ (Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 2) ∧
      Γ'.nV = 2 ∧ Γ'.nE = 3 ∧ Γ'.nC = 0 := by
  obtain ⟨f, hf, hfs, hfi⟩ := KTG.exists_isOpenEmbedding_space
  refine ⟨KTG.ofAmbient KTGSquareRings.splitPair f hf.continuous hf.injective
      (KTGSquareRings.isLocallyPlanar_handcuff_ribbon.1.image hf)
      (KTGSquareRings.piecesImmersed_splitPair hfs hfi),
    KTG.ofAmbient KTGSquareRings.handcuff f hf.continuous hf.injective
      (KTGSquareRings.isLocallyPlanar_handcuff_ribbon.2.image hf)
      (KTGSquareRings.piecesImmersed_handcuff hfs hfi),
    ⟨f ∘ id, ?_,
      (replacesIn_ofAmbient_iff _ _ hf _ _ _ _ id _ _ _ _).2 KTGSquareRings.replacesIn_handcuff⟩,
    ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [(ribbon_ofAmbient _ f hf.continuous hf.injective _ _).1, KTGSquareRings.splitPair_ribbon]
  rintro _ ⟨_, ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩, rfl⟩
  refine ⟨_, ?_, rfl⟩
  show x ≠ 1 / 2
  intro hx'
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- Non-example.  A single unknotted circle, or any graph without vertices that has one closed
component, is one graph and not a disjoint union of two: it has no connected sum. -/
theorem not_isConnectedSum_of_nC_eq_one (hV : Γ.nV = 0) (hC : Γ.nC = 1) :
    ¬ IsConnectedSum Γ Γ' := by
  intro h
  have hE : Γ.nE = 0 := by
    have := KTG.two_mul_nE Γ
    omega
  refine h.not_isPreconnected_ribbon ?_
  have hribbon : Γ.ribbon = range (Γ.ring ⟨0, by omega⟩) := by
    refine Subset.antisymm (fun x hx => ?_)
      (fun x hx => Or.inr (mem_iUnion.2 ⟨_, hx⟩))
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      exact (hV ▸ v).elim0
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact (hE ▸ i).elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
      rwa [hj0] at hj
  rw [hribbon]
  exact (KTG.isConnected_range_ring Γ _).isPreconnected

/-- Link.  The library's band sum move `RibbonTrivalentGraph.IsBandSumMove` is another
operation: it cuts the two edges and joins the four ends in pairs, without new vertices, so a
pair of the library's ribbon graphs in the 3-sphere that it relates is not related by the
connected sum. -/
theorem not_isConnectedSum_ofAmbient (Γ₀ Γ₀' : RibbonTrivalentGraph.Sphere)
    (hp : IsLocallyPlanar (id '' Γ₀.ribbon)) (hp' : IsLocallyPlanar (id '' Γ₀'.ribbon))
    (hs : KTG.PiecesImmersed Γ₀ id) (hs' : KTG.PiecesImmersed Γ₀' id)
    (h : Γ₀.IsBandSumMove Γ₀') :
    ¬ IsConnectedSum (KTG.ofAmbient Γ₀ id continuous_id Function.injective_id hp hs)
      (KTG.ofAmbient Γ₀' id continuous_id Function.injective_id hp' hs') := by
  intro h'
  obtain ⟨e, -, h⟩ := h
  have hrep := ((replacesIn_ofAmbient_iff Γ₀ Γ₀' IsOpenEmbedding.id hp hp' hs hs' e _ _ _ _).2 h).ribbon_eq.2
  rw [Knot.KnottedTrivalentGraph.flat, empty_prod, image_empty, sdiff_empty, union_empty]
    at hrep
  have hV := nV_eq_of_discs_eq hrep
  have hV' := h'.nV_eq.1
  omega

end KnottedTrivalentGraph
