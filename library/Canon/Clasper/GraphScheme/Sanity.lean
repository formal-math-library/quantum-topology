/-
Tests for graph schemes (`Clasper.IsGraphScheme`).
-/
import Canon.Clasper.GraphScheme
import Canon.Lemmas.Clasper.SchemeExamples
import Canon.Lemmas.Clasper.SphereEdge

/-!
# Tests for graph schemes

* General facts: the three flags ask three independent things; a graph scheme with any
  properties is a graph scheme; strict means admissible with no leaves; admissible means that
  every member has a disk-leaf; the members of a graph scheme are distinct; a subfamily of a
  graph scheme is one; schemes of one and of two claspers; the empty clasper is no member.
* Examples in `ℝ × ℂ` and in the 3-sphere: the strict tree clasper of degree one for two lines
  forms a graph scheme with all three properties; taken twice it is no scheme; the edge from a
  leaf to a disk-leaf is admissible and not strict; the edge between two disk-leaves that miss
  the link is strict and not simple; the Y-clasper in the 3-sphere is a graph scheme that is
  not admissible; two overlapping claspers form no scheme; a strict tree clasper and a
  translate of it form a strict graph scheme of two members.
* The source's setting, a link in a 3-manifold: for the link of two circles
  `Clasper.sphereLoops` in the 3-sphere, the clasper with one edge whose two disk-leaves are
  each crossed once by one of the circles forms a strict, admissible and simple graph scheme.
-/

noncomputable section

namespace Clasper

namespace GraphSchemeSanity

open Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {l : ℕ}

/-- The three flags ask three independent things of a graph scheme. -/
theorem isGraphScheme_iff_and (s a p : Bool) (S : Fin l → GraphClasper o γ) :
    IsGraphScheme s a p S ↔ IsGraphScheme s false false S ∧ IsGraphScheme false a false S ∧
      IsGraphScheme false false p S := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, by simp, by simp⟩⟩,
      ⟨h.1, fun i => ⟨(h.2 i).1, by simp, (h.2 i).2.2.1, by simp⟩⟩,
      ⟨h.1, fun i => ⟨(h.2 i).1, by simp, by simp, (h.2 i).2.2.2⟩⟩⟩
  · rintro ⟨hs, ha, hp⟩
    exact ⟨hs.1, fun i => ⟨(hs.2 i).1, (hs.2 i).2.1, (ha.2 i).2.2.1, (hp.2 i).2.2.2⟩⟩

/-- A graph scheme with any of the three properties is a graph scheme. -/
theorem isGraphScheme_plain_of {s a p : Bool} {S : Fin l → GraphClasper o γ}
    (h : IsGraphScheme s a p S) : IsGraphScheme false false false S :=
  ⟨h.1, fun i => ⟨(h.2 i).1, by simp, by simp, by simp⟩⟩

/-- A graph scheme is strict exactly if it is admissible and no member has a leaf. -/
theorem isGraphScheme_strict_iff {S : Fin l → GraphClasper o γ} :
    IsGraphScheme true false false S ↔
      IsGraphScheme false true false S ∧ ∀ i, (S i).numLeaves = 0 := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun i => ⟨(h.2 i).1, by simp, fun _ => ((h.2 i).2.1 rfl).1, by simp⟩⟩,
      fun i => ((h.2 i).2.1 rfl).2⟩
  · rintro ⟨h, h0⟩
    exact ⟨h.1, fun i => ⟨(h.2 i).1, fun _ => ⟨(h.2 i).2.2.1 rfl, h0 i⟩, by simp, by simp⟩⟩

/-- The members of a graph scheme are distinct claspers: they are nonempty and disjoint. -/
theorem injective_of_isGraphScheme {s a p : Bool} {S : Fin l → GraphClasper o γ}
    (h : IsGraphScheme s a p S) : Function.Injective S := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := (h.2 i).1.nonempty
  exact Set.disjoint_left.1 (h.1 hne) hx (hij ▸ hx)

/-- A subfamily of a graph scheme is a graph scheme with the same properties. -/
theorem isGraphScheme_comp {m : ℕ} {s a p : Bool} {S : Fin l → GraphClasper o γ}
    (h : IsGraphScheme s a p S) {f : Fin m → Fin l} (hf : Function.Injective f) :
    IsGraphScheme s a p (S ∘ f) :=
  ⟨fun _ _ hij => h.1 (hf.ne hij), fun i => h.2 (f i)⟩

/-- The family without members is a graph scheme with all three properties. -/
theorem isGraphScheme_of_size_zero (S : Fin 0 → GraphClasper o γ) :
    IsGraphScheme true true true S :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- One clasper forms a graph scheme exactly if it is connected; the scheme is then strict,
admissible, simple exactly if the clasper is. -/
theorem isGraphScheme_one_iff (s a p : Bool) (G : GraphClasper o γ) :
    IsGraphScheme s a p (fun _ : Fin 1 => G) ↔ IsConnected G.carrier ∧ (s → G.IsStrict) ∧
      (a → G.IsAdmissible) ∧ (p → G.IsSimple) :=
  ⟨fun h => h.2 0, fun h => ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩⟩

/-- Two claspers form a graph scheme exactly if their surfaces are disjoint and both are
connected; the scheme has a property exactly if both claspers have it. -/
theorem isGraphScheme_pair_iff (s a p : Bool) (G G' : GraphClasper o γ) :
    IsGraphScheme s a p ![G, G'] ↔ Disjoint G.carrier G'.carrier ∧
      IsGraphScheme s a p (fun _ : Fin 1 => G) ∧ IsGraphScheme s a p (fun _ : Fin 1 => G') := by
  have e0 : (![G, G'] : Fin 2 → GraphClasper o γ) 0 = G := rfl
  have e1 : (![G, G'] : Fin 2 → GraphClasper o γ) 1 = G' := rfl
  rw [isGraphScheme_one_iff, isGraphScheme_one_iff]
  constructor
  · intro h
    have hd : Disjoint ((![G, G'] : Fin 2 → GraphClasper o γ) 0).carrier
        ((![G, G'] : Fin 2 → GraphClasper o γ) 1).carrier := h.1 (show (0 : Fin 2) ≠ 1 by decide)
    have h0 := h.2 0
    have h1 := h.2 1
    rw [e0] at hd h0
    rw [e1] at hd h1
    exact ⟨hd, h0, h1⟩
  · rintro ⟨hd, h0, h1⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact absurd rfl hij
      · show Disjoint ((![G, G'] : Fin 2 → GraphClasper o γ) 0).carrier
          ((![G, G'] : Fin 2 → GraphClasper o γ) 1).carrier
        rw [e0, e1]; exact hd
      · show Disjoint ((![G, G'] : Fin 2 → GraphClasper o γ) 1).carrier
          ((![G, G'] : Fin 2 → GraphClasper o γ) 0).carrier
        rw [e0, e1]; exact hd.symm
      · exact absurd rfl hij
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [e0]; exact h0
      · rw [e1]; exact h1

/-- Every member of an admissible graph scheme has a disk-leaf. -/
theorem numDiskLeaves_pos_of_isGraphScheme {S : Fin l → GraphClasper o γ}
    (h : IsGraphScheme false true false S) (i : Fin l) : 0 < (S i).numDiskLeaves := by
  obtain ⟨x, hx⟩ := (h.2 i).1.nonempty
  obtain ⟨d, -⟩ := (h.2 i).2.2.1 rfl x hx
  exact d.pos

/-- A graph scheme is admissible exactly if every member has a disk-leaf: the members are
connected, so each has one component. -/
theorem isGraphScheme_admissible_iff {S : Fin l → GraphClasper o γ} :
    IsGraphScheme false true false S ↔
      IsGraphScheme false false false S ∧ ∀ i, 0 < (S i).numDiskLeaves := by
  refine ⟨fun h => ⟨isGraphScheme_plain_of h, numDiskLeaves_pos_of_isGraphScheme h⟩,
    fun h => ⟨h.1.1, fun i => ⟨(h.1.2 i).1, by simp, fun _ x hx => ⟨⟨0, h.2 i⟩, ?_⟩, by simp⟩⟩⟩
  rw [(h.1.2 i).1.isPreconnected.connectedComponentIn hx]
  exact fun p hp => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨_, hp⟩)))

/-- Every member of a strict graph scheme has a disk-leaf and no leaf. -/
theorem counts_of_isGraphScheme_strict {S : Fin l → GraphClasper o γ}
    (h : IsGraphScheme true false false S) (i : Fin l) :
    0 < (S i).numDiskLeaves ∧ (S i).numLeaves = 0 :=
  ⟨numDiskLeaves_pos_of_isGraphScheme (isGraphScheme_strict_iff.1 h).1 i,
    (isGraphScheme_strict_iff.1 h).2 i⟩

/-- For the empty link a graph scheme with a member is not both admissible and simple: a
disk-leaf of a simple clasper meets the link. -/
theorem not_admissible_and_simple_of_link_empty (S : Fin (l + 1) → GraphClasper o (∅ : Set M)) :
    ¬ IsGraphScheme false true true S := by
  intro h
  have ha : IsGraphScheme false true false S := ((isGraphScheme_iff_and _ _ _ S).1 h).2.1
  have hpos := numDiskLeaves_pos_of_isGraphScheme ha 0
  obtain ⟨x, hx⟩ := (h.2 0).2.2.2 rfl ⟨0, hpos⟩
  rw [Set.inter_empty] at hx
  exact Set.singleton_ne_empty x hx.symm

/-- The empty clasper is not connected, so it forms no graph scheme. -/
theorem not_isGraphScheme_empty (s a p : Bool) :
    ¬ IsGraphScheme s a p (fun _ : Fin 1 => GraphClasper.empty o γ) := by
  intro h
  obtain ⟨x, hx⟩ := (h.2 0).1.nonempty
  rw [GraphClasper.carrier_empty] at hx
  exact hx

end General

section Examples

/-- Non-example: the empty clasper for two lines in `ℝ × ℂ` forms no graph scheme. -/
theorem not_isGraphScheme_empty_stdLines :
    ¬ IsGraphScheme false false false (fun _ : Fin 1 => GraphClasper.empty stdOr stdLines) :=
  not_isGraphScheme_empty _ _ _

/-- Example: the strict tree clasper of degree one for two lines in `ℝ × ℂ`, two disk-leaves
joined by an edge, forms a graph scheme that is strict, admissible and simple. -/
theorem isGraphScheme_stdTree : IsGraphScheme true true true (fun _ : Fin 1 => stdTree) :=
  (isGraphScheme_one_iff _ _ _ stdTree).2 ⟨isConnected_edgeTree_carrier _ _,
    fun _ => isStrict_edgeTree _ _, fun _ => (isStrict_edgeTree _ _).1, fun _ => stdTree_isSimple⟩

/-- Non-example: the same clasper taken twice is no scheme, so no graph scheme: the members of a
scheme are disjoint. -/
theorem not_isGraphScheme_stdTree_twice :
    ¬ IsGraphScheme false false false (fun _ : Fin 2 => stdTree) := fun h =>
  absurd (injective_of_isGraphScheme h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Example and non-example: the edge from a leaf to a disk-leaf, a clasper for the empty link,
forms an admissible graph scheme which is not strict, since it has a leaf. -/
theorem freeLeafEdge_admissible_not_strict :
    IsGraphScheme false true false (fun _ : Fin 1 => freeLeafEdge) ∧
      ¬ IsGraphScheme true false false (fun _ : Fin 1 => freeLeafEdge) := by
  refine ⟨(isGraphScheme_one_iff _ _ _ _).2
    ⟨isConnected_freeLeafEdge_carrier, by simp, fun _ => isAdmissible_freeLeafEdge, by simp⟩,
    fun h => ?_⟩
  have h0 : freeLeafEdge.numLeaves = 0 := (counts_of_isGraphScheme_strict h 0).2
  rw [numLeaves_freeLeafEdge] at h0
  exact absurd h0 (by decide)

/-- Example and non-example: the edge between two disk-leaves that miss the link forms a strict
and admissible graph scheme which is not simple. -/
theorem freeEdgeTree_strict_not_simple :
    IsGraphScheme true true false (fun _ : Fin 1 => freeEdgeTree) ∧
      ¬ IsGraphScheme false false true (fun _ : Fin 1 => freeEdgeTree) := by
  have hs : IsGraphScheme true true false (fun _ : Fin 1 => freeEdgeTree) :=
    (isGraphScheme_one_iff _ _ _ _).2 ⟨isConnected_freeEdgeTree_carrier,
      fun _ => isStrict_freeEdgeTree, fun _ => isStrict_freeEdgeTree.1, by simp⟩
  refine ⟨hs, fun h => not_admissible_and_simple_of_link_empty (fun _ : Fin 1 => freeEdgeTree) ?_⟩
  exact (isGraphScheme_iff_and _ _ _ _).2 ⟨isGraphScheme_plain_of h,
    ((isGraphScheme_iff_and _ _ _ _).1 hs).2.1, h⟩

/-- Example and non-example: the Y-clasper in the 3-sphere, one node joined to three leaves,
forms a graph scheme which is not admissible: it has no disk-leaf. -/
theorem sphereY_plain_not_admissible :
    IsGraphScheme false false false (fun _ : Fin 1 => sphereY) ∧
      ¬ IsGraphScheme false true false (fun _ : Fin 1 => sphereY) :=
  ⟨(isGraphScheme_one_iff _ _ _ _).2 ⟨isConnected_sphereY_carrier, by simp, by simp, by simp⟩,
    fun h => absurd (numDiskLeaves_pos_of_isGraphScheme h 0) (by show ¬ 0 < 0; decide)⟩

/-- Non-example: the edge between two disk-leaves and the edge from a leaf to a disk-leaf are
distinct connected graph claspers, but both contain the standard band, so together they form no
scheme. -/
theorem not_isGraphScheme_overlapping :
    freeEdgeTree ≠ freeLeafEdge ∧
      ¬ IsGraphScheme false false false ![freeEdgeTree, freeLeafEdge] :=
  ⟨freeEdgeTree_ne_freeLeafEdge, fun h =>
    not_disjoint_freeEdgeTree_freeLeafEdge ((isGraphScheme_pair_iff _ _ _ _ _).1 h).1⟩

/-- Example with two members: the edge between two disk-leaves and its translate by `20` in the
plane are disjoint connected strict graph claspers for the empty link, so they form a strict
graph scheme. -/
theorem isGraphScheme_freeEdgeTree_shiftedEdgeTree :
    IsGraphScheme true true false ![freeEdgeTree, shiftedEdgeTree] :=
  (isGraphScheme_pair_iff _ _ _ _ _).2 ⟨disjoint_freeEdgeTree_shiftedEdgeTree,
    (isGraphScheme_one_iff _ _ _ _).2 ⟨isConnected_freeEdgeTree_carrier,
      fun _ => isStrict_freeEdgeTree, fun _ => isStrict_freeEdgeTree.1, by simp⟩,
    (isGraphScheme_one_iff _ _ _ _).2 ⟨isConnected_shiftedEdgeTree_carrier,
      fun _ => isStrict_shiftedEdgeTree, fun _ => isStrict_shiftedEdgeTree.1, by simp⟩⟩

/-- Example for a link in a closed 3-manifold: the clasper with one edge in the 3-sphere, whose
two disk-leaves are each crossed once by one of the two circles of the link
`Clasper.sphereLoops`, forms a graph scheme for this link that is strict, admissible and
simple. -/
theorem isGraphScheme_sphereEdge :
    IsGraphScheme true true true (fun _ : Fin 1 => sphereEdge) := by
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => ⟨?_,
    fun _ => sphereEdge_spec.2.1, fun _ => sphereEdge_spec.2.1.1, fun _ => sphereEdge_spec.2.2.1⟩⟩
  have h : sphereEdge.carrier = modelToSphere '' (edgeTree leafLoops.carrier
      (exChart_mem_iff_of_segments (fun _ hp => mem_carrier_leafLoops_iff hp)
        fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp)).carrier :=
    GraphClasper.carrier_map _ _ _ _ _ _
  rw [h]
  exact (isConnected_edgeTree_carrier _ _).image _ contMDiff_modelToSphere.continuous.continuousOn

end Examples

end GraphSchemeSanity

end Clasper

end
