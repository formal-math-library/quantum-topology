/-
The components of a stack of two surfaces.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Reading.Basic

/-!
# The components of a stack of two surfaces

The components of a stack of two surfaces are glued from the components of the two surfaces, along
the arcs and the loops of the curve in the middle.

## Main definitions and results

* `BarNatan.Reading.cell`: the part of a stack at a port.
* `BarNatan.Reading.isCellUnion_stack`: a stack consists of its cells and of closed components.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open CylinderCobordism EmbeddedCob3
open Underlying (component eq_of_mem_pieces closedPieces IsCellUnion
  isClosed_sUnion_of_subset_pieces)

/-- The cylinder is squeezed into its lower half, for `c = 0`, or its upper half, for `c = 1`. -/
def rescale (c : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (p.1, (p.2 + c) / 2)
  invFun p := (p.1, 2 * p.2 - c)
  left_inv p := Prod.ext rfl (by ring)
  right_inv p := Prod.ext rfl (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A stack consists of the two squeezed surfaces. -/
theorem stack_eq_image_union (C D : Set (ℂ × ℝ)) :
    stack C D = rescale 1 '' C ∪ rescale 0 '' D := by
  rw [stack_eq_union, union_comm]
  congr 1
  exact image_congr fun p _ => Prod.ext rfl (by simp [rescale])

variable {k : ℕ} {b : Fin k → ℂ} {S S' S'' : Set ℂ} {C D : Set (ℂ × ℝ)}
  {O O' O'' : BarNatan.Smoothing k} {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ}
  {l'' : O''.Loop → Set ℂ}

/-- The cell of a stack at a port: the squeezed component of the upper surface with this port and
the squeezed component of the lower surface with this port, if there are any. -/
def cell (b : Fin k → ℂ) (l : O.Loop → Set ℂ) (l' : O'.Loop → Set ℂ) (l'' : O''.Loop → Set ℂ)
    (C D : Set (ℂ × ℝ)) (z : Cobordism.Mid O O' O'') : Set (ℂ × ℝ) :=
  (⋃ p ∈ Cobordism.asLow z, rescale 1 '' component C (edge b l l' p)) ∪
    ⋃ q ∈ Cobordism.asUp z, rescale 0 '' component D (edge b l' l'' q)

/-- The cell at a port of the upper surface contains the component at this port. -/
theorem image_subset_cell_lowPort (p : Port O O') :
    rescale 1 '' component C (edge b l l' p) ⊆
      cell b l l' l'' C D (Cobordism.lowPort O'' p) := fun _ h =>
  Or.inl (mem_iUnion₂.2 ⟨p, Cobordism.asLow_lowPort p, h⟩)

/-- The cell at a port of the lower surface contains the component at this port. -/
theorem image_subset_cell_upPort (q : Port O' O'') :
    rescale 0 '' component D (edge b l' l'' q) ⊆
      cell b l l' l'' C D (Cobordism.upPort O q) := fun _ h =>
  Or.inr (mem_iUnion₂.2 ⟨q, Cobordism.asUp_upPort q, h⟩)

/-- A part of the middle curve is a port of the upper and of the lower surface. -/
theorem lowPort_map_eq_upPort_map (m : Fin k ⊕ O'.Loop) :
    Cobordism.lowPort O'' (m.map id Sum.inr : Port O _) =
      Cobordism.upPort O (m.map id Sum.inl) := by
  rcases m with i | a <;> rfl

variable {X : Cobordism O O'} {Y : Cobordism O' O''} (hS : IsReading b S O l)
  (hS' : IsReading b S' O' l') (hS'' : IsReading b S'' O'' l'') (hC : IsSurface b S S' C)
  (hD : IsSurface b S' S'' D) (hX : IsUnderlying b l l' C X) (hY : IsUnderlying b l' l'' D Y)

include hS hS' hS'' hC hD in
/-- The components on both sides of a part of the middle curve meet there. -/
theorem mem_image_component (m : Fin k ⊕ O'.Loop) {z : ℂ} (hz : z ∈ part b S' l' m) :
    ((z, 1 / 2) : ℂ × ℝ) ∈ rescale 1 '' component C (edge b l l' (m.map id Sum.inr)) ∩
      rescale 0 '' component D (edge b l' l'' (m.map id Sum.inl)) :=
  ⟨⟨(z, 0), part_prod_subset_lower hS hS' hC m ⟨hz, rfl⟩, Prod.ext rfl (by simp [rescale])⟩,
    (z, 1), part_prod_subset_upper hS' hS'' hD m ⟨hz, rfl⟩, Prod.ext rfl (by simp [rescale])⟩

include hS hS' hC hX in
/-- The lower edge of a component of the upper surface consists of parts of the middle curve. -/
theorem exists_rel_of_mem_lower {p : Port O O'} {z : ℂ}
    (h : (z, 0) ∈ component C (edge b l l' p)) :
    ∃ m : Fin k ⊕ O'.Loop, z ∈ part b S' l' m ∧ X.rel.r p (m.map id Sum.inr) := by
  have hmem := component_edge_mem_pieces hS hS' hC
  obtain ⟨m, hm⟩ := hS'.exists_mem_part ((hC.bottom z).1 (subset_of_mem_pieces (hmem p) h))
  exact ⟨m, hm, (hX.rel_iff _ _).2 (eq_of_mem_pieces (hmem _) (hmem _) h
    (part_prod_subset_lower hS hS' hC m ⟨hm, rfl⟩))⟩

include hS' hS'' hD hY in
/-- The upper edge of a component of the lower surface consists of parts of the middle curve. -/
theorem exists_rel_of_mem_upper {q : Port O' O''} {z : ℂ}
    (h : (z, 1) ∈ component D (edge b l' l'' q)) :
    ∃ m : Fin k ⊕ O'.Loop, z ∈ part b S' l' m ∧ Y.rel.r q (m.map id Sum.inl) := by
  have hmem := component_edge_mem_pieces hS' hS'' hD
  obtain ⟨m, hm⟩ := hS'.exists_mem_part ((hD.top z).1 (subset_of_mem_pieces (hmem q) h))
  exact ⟨m, hm, (hY.rel_iff _ _).2 (eq_of_mem_pieces (hmem _) (hmem _) h
    (part_prod_subset_upper hS' hS'' hD m ⟨hm, rfl⟩))⟩

include hS hS' hS'' hC hD hX hY

/-- Components of the two surfaces that meet in the stack meet in a part of the middle curve. -/
theorem exists_rel_of_mem {p : Port O O'} {q : Port O' O''} {y : ℂ × ℝ}
    (h : y ∈ rescale 1 '' component C (edge b l l' p))
    (h' : y ∈ rescale 0 '' component D (edge b l' l'' q)) :
    ∃ m : Fin k ⊕ O'.Loop, X.rel.r p (m.map id Sum.inr) ∧ Y.rel.r q (m.map id Sum.inl) := by
  obtain ⟨⟨z, t⟩, ha, rfl⟩ := h
  obtain ⟨⟨z', t'⟩, ha', h⟩ := h'
  have hmem := component_edge_mem_pieces hS' hS'' hD
  have haC := subset_of_mem_pieces (component_edge_mem_pieces hS hS' hC p) ha
  have haD := subset_of_mem_pieces (hmem q) ha'
  obtain rfl : z' = z := congrArg Prod.fst h
  have h2 : (t' + 0) / 2 = (t + 1) / 2 := congrArg Prod.snd h
  have ht : t = 0 := le_antisymm (by linarith [(hD.subset haD).2.2]) (hC.subset haC).2.1
  have ht' : t' = 1 := by linarith
  subst ht ht'
  obtain ⟨m, hm, h3⟩ := exists_rel_of_mem_lower hS hS' hC hX ha
  exact ⟨m, h3, (hY.rel_iff _ _).2 (eq_of_mem_pieces (hmem _) (hmem _) ha'
    (part_prod_subset_upper hS' hS'' hD m ⟨hm, rfl⟩))⟩

/-- **A stack consists of its cells and of the closed components** of the two surfaces. -/
theorem isCellUnion_stack : IsCellUnion (X.glueAdj Y) (cell b l l' l'' C D) (stack C D)
    (rescale 1 '' ⋃₀ closedPieces C ∪ rescale 0 '' ⋃₀ closedPieces D) := by
  have := hC.locallyConnectedSpace
  have := hD.locallyConnectedSpace
  have hCp := component_edge_mem_pieces hS hS' hC
  have hDp := component_edge_mem_pieces hS' hS'' hD
  have h1 : ∀ p, IsConnected (rescale 1 '' component C (edge b l l' p)) := fun p => by
    obtain ⟨x, hx, h⟩ := hCp p
    rw [← h]
    exact (isConnected_connectedComponentIn_iff.2 hx).image _ (rescale 1).continuous.continuousOn
  have h0 : ∀ q, IsConnected (rescale 0 '' component D (edge b l' l'' q)) := fun q => by
    obtain ⟨x, hx, h⟩ := hDp q
    rw [← h]
    exact (isConnected_connectedComponentIn_iff.2 hx).image _ (rescale 0).continuous.continuousOn
  refine ⟨fun z => ?_, fun z => ?_, fun z w h => ?_, fun z w h => ?_, ?_, fun z => ?_, ?_⟩
  · rcases z with i | a | a | a
    · simp only [cell, Cobordism.asLow, Cobordism.asUp, Option.mem_some_iff, iUnion_iUnion_eq_right]
      exact (h1 _).union ⟨_, mem_image_component hS hS' hS'' hC hD (Sum.inl i)
        (hS'.mem_part_inl i)⟩ (h0 _)
    · simpa [cell, Cobordism.asLow, Cobordism.asUp] using h1 _
    · simp only [cell, Cobordism.asLow, Cobordism.asUp, Option.mem_some_iff, iUnion_iUnion_eq_right]
      exact (h1 _).union ⟨_, mem_image_component hS hS' hS'' hC hD (Sum.inr a)
        (hS'.isConnected_part (Sum.inr a)).nonempty.some_mem⟩ (h0 _)
    · simpa [cell, Cobordism.asLow, Cobordism.asUp] using h0 _
  · exact ((toFinite {p | p ∈ Cobordism.asLow z}).isClosed_biUnion fun p _ =>
      (rescale 1).isClosedMap _ (isClosed_of_mem_pieces hC.isCompact.isClosed (hCp p))).union
      ((toFinite {q | q ∈ Cobordism.asUp z}).isClosed_biUnion fun q _ =>
        (rescale 0).isClosedMap _ (isClosed_of_mem_pieces hD.isCompact.isClosed (hDp q)))
  · rcases h with ⟨p, hp, p', hp', h⟩ | ⟨q, hq, q', hq', h⟩
    · obtain ⟨y, hy⟩ := (h1 p).nonempty
      exact ⟨y, Or.inl (mem_iUnion₂.2 ⟨p, hp, hy⟩),
        Or.inl (mem_iUnion₂.2 ⟨p', hp', (hX.rel_iff p p').1 h ▸ hy⟩)⟩
    · obtain ⟨y, hy⟩ := (h0 q).nonempty
      exact ⟨y, Or.inr (mem_iUnion₂.2 ⟨q, hq, hy⟩),
        Or.inr (mem_iUnion₂.2 ⟨q', hq', (hY.rel_iff q q').1 h ▸ hy⟩)⟩
  · have key : ∀ {z w p q y}, p ∈ Cobordism.asLow z → q ∈ Cobordism.asUp w →
        y ∈ rescale 1 '' component C (edge b l l' p) →
        y ∈ rescale 0 '' component D (edge b l' l'' q) →
        Relation.EqvGen (X.glueAdj Y) z w := fun {z w p q y} hp hq hy hy' => by
      obtain ⟨m, h, h'⟩ := exists_rel_of_mem hS hS' hS'' hC hD hX hY hy hy'
      refine .trans _ _ _ (.rel _ _ (Or.inl ⟨p, hp, _, Cobordism.asLow_lowPort _, h⟩))
        (.symm _ _ (.rel _ _ (Or.inr ⟨q, hq, _, ?_, h'⟩)))
      rw [lowPort_map_eq_upPort_map]
      exact Cobordism.asUp_upPort _
    obtain ⟨y, hy | hy, hy' | hy'⟩ := h <;> obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy <;>
      obtain ⟨p', hp', hy'⟩ := mem_iUnion₂.1 hy'
    · refine .rel _ _ (Or.inl ⟨p, hp, p', hp', (hX.rel_iff p p').2 ?_⟩)
      obtain ⟨a, ha, rfl⟩ := hy
      exact eq_of_mem_pieces (hCp p) (hCp p') ha ((rescale 1).injective.mem_set_image.1 hy')
    · exact key hp hp' hy hy'
    · exact .symm _ _ (key hp' hp hy' hy)
    · refine .rel _ _ (Or.inr ⟨p, hp, p', hp', (hY.rel_iff p p').2 ?_⟩)
      obtain ⟨a, ha, rfl⟩ := hy
      exact eq_of_mem_pieces (hDp p) (hDp p') ha ((rescale 0).injective.mem_set_image.1 hy')
  · exact ((rescale 1).isClosedMap _ (isClosed_sUnion_of_subset_pieces hC.isCompact
      fun _ h => h.1).1).union ((rescale 0).isClosedMap _
        (isClosed_sUnion_of_subset_pieces hD.isCompact fun _ h => h.1).1)
  · refine disjoint_left.2 fun y hy hy' => ?_
    rcases hy with hy | hy <;> obtain ⟨p, hp, a, ha, rfl⟩ := mem_iUnion₂.1 hy
    · rcases hy' with hy' | ⟨a', ⟨P, hP, ha'⟩, h⟩
      · obtain ⟨P, hP, haP⟩ := (rescale 1).injective.mem_set_image.1 hy'
        exact not_component_edge_subset hS hS' hC p
          (eq_of_mem_pieces (hCp p) hP.1 ha haP ▸ hP.2)
      · have h2 : (a'.2 + 0) / 2 = (a.2 + 1) / 2 := congrArg Prod.snd h
        linarith [(hP.2 ha').2.2, (hC.subset (subset_of_mem_pieces (hCp p) ha)).2.1]
    · rcases hy' with ⟨a', ⟨P, hP, ha'⟩, h⟩ | hy'
      · have h2 : (a'.2 + 1) / 2 = (a.2 + 0) / 2 := congrArg Prod.snd h
        linarith [(hP.2 ha').2.1, (hD.subset (subset_of_mem_pieces (hDp p) ha)).2.2]
      · obtain ⟨P, hP, haP⟩ := (rescale 0).injective.mem_set_image.1 hy'
        exact not_component_edge_subset hS' hS'' hD p
          (eq_of_mem_pieces (hDp p) hP.1 ha haP ▸ hP.2)
  · rw [stack_eq_image_union]
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset (iUnion_subset fun z =>
      union_subset (iUnion₂_subset fun p _ => ?_) (iUnion₂_subset fun q _ => ?_))
      (union_subset_union (image_mono (sUnion_subset fun P hP => subset_of_mem_pieces hP.1))
        (image_mono (sUnion_subset fun P hP => subset_of_mem_pieces hP.1))))
    · rintro _ ⟨a, ha, rfl⟩
      rcases (eq_iUnion_component_union hS hS' hC).subset ha with h | h
      · obtain ⟨p, hp⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨_, image_subset_cell_lowPort p (mem_image_of_mem _ hp)⟩)
      · exact Or.inr (Or.inl (mem_image_of_mem _ h))
    · rintro _ ⟨a, ha, rfl⟩
      rcases (eq_iUnion_component_union hS' hS'' hD).subset ha with h | h
      · obtain ⟨p, hp⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨_, image_subset_cell_upPort p (mem_image_of_mem _ hp)⟩)
      · exact Or.inr (Or.inr (mem_image_of_mem _ h))
    · exact subset_union_of_subset_left (image_mono (subset_of_mem_pieces (hCp p))) _
    · exact subset_union_of_subset_right (image_mono (subset_of_mem_pieces (hDp q))) _

end BarNatan.Reading

end
