/-
The part of a flat tangle that is left when its circles are discarded.
-/
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# The arcs of a flat tangle

A flat tangle is a disjoint union of arcs, which end on the two boundary lines of the strip, and
of circles, which lie inside the strip.  The points of the tangle whose connected component
reaches a boundary line are the points of the arcs, and they form a flat tangle with the same end
points and without circles.  Discarding the circles a second time changes nothing.

## Main statements

* `FlatTangleEmbedding.sep_image_eq_iUnion_arc`: in the picture of a parametrised flat tangle the
  points whose component reaches a boundary line are the points of the arcs.
* `FlatTangle.isFlatTangle_sep_boundary`: these points form a flat tangle with the same ends.
* `FlatTangle.sep_sep_boundary`: for every subset of the plane, the points whose component
  reaches a boundary line form a set that this operation leaves unchanged.
* `FlatTangle.isClopen_setOf_sep_boundary_eq`: the flat tangles without circles form an open and
  closed subset of the space of flat tangles.
-/

open Set Topology

namespace FlatTangleEmbedding

variable {m n : ℕ}

/-- The curve traced by a loop of a parametrised flat tangle is compact: by periodicity it is the
image of the interval `[0, 1]`. -/
theorem isCompact_range_loop (p : FlatTangleEmbedding m n) (j : Fin p.nL) :
    IsCompact (range (p.loop j)) := by
  have h : range (p.loop j) = p.loop j '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    refine ⟨t - ⌊t⌋ * 1, ⟨?_, ?_⟩, (p.periodic j).sub_int_mul_eq ⌊t⌋⟩
    · rw [mul_one]
      exact sub_nonneg.2 (Int.floor_le t)
    · rw [mul_one]
      linarith [Int.lt_floor_add_one t]
  rw [h]
  exact isCompact_Icc.image (p.smooth_loop j).continuous

/-- In the picture of a parametrised flat tangle, the connected component of a point of a loop is
contained in this loop: the loop is closed, and so is the union of the arcs and of the other
loops, which does not meet it. -/
theorem connectedComponentIn_image_loop_subset (p : FlatTangleEmbedding m n) (j : Fin p.nL)
    (s : ℝ) : connectedComponentIn p.image (p.loop j s) ⊆ range (p.loop j) := by
  have hx : p.loop j s ∈ p.image := mem_union_right _ (mem_iUnion.2 ⟨j, mem_range_self s⟩)
  set v : Set (ℝ × ℝ) :=
    (⋃ i, p.arc i '' Icc 0 1) ∪ ⋃ j' ∈ ({j}ᶜ : Set (Fin p.nL)), range (p.loop j')
  have hv : IsClosed v :=
    ((isCompact_iUnion fun i => isCompact_Icc.image (p.smooth_arc i).continuous).union
      ((toFinite _).isCompact_biUnion fun j' _ => p.isCompact_range_loop j')).isClosed
  have hnv : ∀ z ∈ range (p.loop j), z ∉ v := by
    rintro _ ⟨t, rfl⟩ (hz | hz)
    · obtain ⟨i, t', ht', he⟩ := mem_iUnion.1 hz
      exact p.arc_ne_loop i j t' ht' t he
    · obtain ⟨j', hj', t', he⟩ := mem_iUnion₂.1 hz
      exact hj' (p.loop_inj j' j t' t he).1
  have hcover : connectedComponentIn p.image (p.loop j s) ⊆ range (p.loop j) ∪ v := by
    intro z hz
    rcases connectedComponentIn_subset _ _ hz with hz | hz
    · exact Or.inr (Or.inl hz)
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 hz
      by_cases hjj : j' = j
      · rw [hjj] at hj'
        exact Or.inl hj'
      · exact Or.inr (Or.inr (mem_biUnion (mem_compl_singleton_iff.2 hjj) hj'))
  have hdisj : connectedComponentIn p.image (p.loop j s) ∩ (range (p.loop j) ∩ v) = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨_, hz, hzv⟩ => hnv z hz hzv
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    _ _ (p.isCompact_range_loop j).isClosed hv hcover hdisj with h' | h'
  · exact h'
  · exact absurd (h' (mem_connectedComponentIn hx)) (hnv _ (mem_range_self s))

/-- In the picture of a parametrised flat tangle, the points whose connected component reaches
the bottom line `y = 0` or the top line `y = 1` are exactly the points of the arcs: an arc is
connected and ends on these lines, while the component of a point of a loop stays in the loop,
which lies strictly between them. -/
theorem sep_image_eq_iUnion_arc (p : FlatTangleEmbedding m n) :
    {x ∈ p.image | ∃ y ∈ connectedComponentIn p.image x, y.2 = 0 ∨ y.2 = 1} =
      ⋃ i, p.arc i '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, hy01⟩
    rcases hx with hx | hx
    · exact hx
    exfalso
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t, rfl⟩ := p.connectedComponentIn_image_loop_subset j s hy
    have := p.loop_mem j t
    rcases hy01 with h' | h' <;> rw [h'] at this <;> simp at this
  · intro hx
    refine ⟨mem_union_left _ hx, ?_⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    refine ⟨p.arc i 0, ?_, ?_⟩
    · have hconn : IsPreconnected (p.arc i '' Icc 0 1) :=
        isPreconnected_Icc.image _ (p.smooth_arc i).continuous.continuousOn
      exact hconn.subset_connectedComponentIn ⟨s, hs, rfl⟩
        (fun z hz => mem_union_left _ (mem_iUnion.2 ⟨i, hz⟩))
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    · obtain ⟨k, ⟨-, h⟩ | ⟨-, h⟩⟩ := (p.ends _).2 ⟨i, Or.inl rfl⟩
      exacts [Or.inl (by rw [h]), Or.inr (by rw [h])]

/-- The arcs of a parametrised flat tangle, without its loops, are a parametrised flat tangle
with the same end points and with no loop. -/
theorem exists_image_eq_iUnion_arc (p : FlatTangleEmbedding m n) :
    ∃ q : FlatTangleEmbedding m n, q.nL = 0 ∧ q.image = ⋃ i, p.arc i '' Icc 0 1 := by
  refine ⟨{ nA := p.nA
            nL := 0
            arc := p.arc
            loop := fun j => j.elim0
            smooth_arc := p.smooth_arc
            smooth_loop := fun j => j.elim0
            periodic := fun j => j.elim0
            immersion_arc := p.immersion_arc
            immersion_loop := fun j => j.elim0
            arc_inj := p.arc_inj
            loop_inj := fun j => j.elim0
            arc_ne_loop := fun _ j => j.elim0
            arc_mem := p.arc_mem
            loop_mem := fun j => j.elim0
            ends := p.ends
            vertical := p.vertical }, rfl, ?_⟩
  refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_union_left _ hx
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

/-- In the picture of a parametrised flat tangle every connected component reaches a boundary
line exactly when the parametrisation has no loop. -/
theorem sep_image_eq_image_iff (p : FlatTangleEmbedding m n) :
    {x ∈ p.image | ∃ y ∈ connectedComponentIn p.image x, y.2 = 0 ∨ y.2 = 1} = p.image ↔
      p.nL = 0 := by
  rw [p.sep_image_eq_iUnion_arc]
  constructor
  · intro h
    by_contra hL
    have hx : p.loop ⟨0, Nat.pos_of_ne_zero hL⟩ 0 ∈ p.image :=
      mem_union_right _ (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hL⟩, mem_range_self 0⟩)
    rw [← h] at hx
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hx
    exact p.arc_ne_loop i _ s hs 0 he
  · intro hL
    refine Subset.antisymm (fun x hx => mem_union_left _ hx) fun x hx => ?_
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact absurd j.2 (by omega)

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- The flat tangles without circles, those all of whose connected components reach a boundary
line, form a subset of the space of flat tangles that is both open and closed: the number of
loops of a parametrisation is locally constant. -/
theorem isClopen_setOf_sep_boundary_eq (m n : ℕ) :
    IsClopen {T : FlatTangle m n |
      {x ∈ T.carrier | ∃ y ∈ connectedComponentIn T.carrier x, y.2 = 0 ∨ y.2 = 1} =
        T.carrier} := by
  have key : (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) ⁻¹'
      {T | {x ∈ T.carrier | ∃ y ∈ connectedComponentIn T.carrier x, y.2 = 0 ∨ y.2 = 1} =
        T.carrier} =
        (fun p : FlatTangleEmbedding m n => p.toMaps.1) ⁻¹' {k : ℕ × ℕ | k.2 = 0} := by
    ext p
    exact p.sep_image_eq_image_iff
  have hc : IsClopen
      ((fun p : FlatTangleEmbedding m n => p.toMaps.1) ⁻¹' {k : ℕ × ℕ | k.2 = 0}) :=
    (isClopen_discrete _).preimage
      ((continuous_sigma_iff.2 fun _ => continuous_const).comp continuous_induced_dom)
  rw [← key] at hc
  exact ⟨isClosed_coinduced.2 hc.1, isOpen_coinduced.2 hc.2⟩

/-- The points of a flat tangle whose connected component reaches the bottom line `y = 0` or the
top line `y = 1` form a flat tangle with the same end points: the tangle without its circles. -/
theorem isFlatTangle_sep_boundary {T : Set (ℝ × ℝ)} (hT : IsFlatTangle m n T) :
    IsFlatTangle m n {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} := by
  obtain ⟨p, rfl⟩ := hT
  obtain ⟨q, -, hq⟩ := p.exists_image_eq_iUnion_arc
  exact ⟨q, hq.trans p.sep_image_eq_iUnion_arc.symm⟩

/-- For every subset `T` of the plane, the set of the points of `T` whose connected component
reaches the bottom or the top line is left unchanged when the same operation is applied to it:
it is a union of connected components of `T`, each of which reaches one of the two lines. -/
theorem sep_sep_boundary (T : Set (ℝ × ℝ)) :
    {x ∈ {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} |
        ∃ y ∈ connectedComponentIn {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} x,
          y.2 = 0 ∨ y.2 = 1} =
      {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} := by
  refine Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
  obtain ⟨hxT, y, hy, hy01⟩ := hx
  have hsub : connectedComponentIn T x ⊆
      {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} := fun z hz =>
    ⟨connectedComponentIn_subset _ _ hz, y, by rwa [← connectedComponentIn_eq hz], hy01⟩
  exact ⟨y, isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxT) hsub hy, hy01⟩

end FlatTangle
