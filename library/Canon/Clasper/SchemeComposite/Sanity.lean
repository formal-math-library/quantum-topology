/-
Tests for the composition of schemes for string links in a thickened surface.
-/
import Canon.Clasper.SchemeComposite
import Canon.Clasper.RelativeHomotopy
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.StringLink.Sanity
import Canon.Lemmas.Clasper.BoxSqueeze
import Canon.Lemmas.Clasper.HalfSqueeze

/-!
# Composition of schemes: tests

The composite of two schemes exists whenever the two string links have a composite, it is a
scheme, it is determined by the two schemes up to the numbering of the pieces of its members,
its first members lie in the lower half and its last members in the upper half of the thickened
surface, and the composite of schemes of simple claspers consists of simple claspers.  In the
thickened plane the scheme made of the clasper with one edge for the trivial string link on two
strings is composed with itself, and the braids on two strings which turn show that the third
string link has to be the composition of the first two, in this order.  The Y-tree with a box
for the string link without strings shows that a box of a member is carried to a box of the
composite, with its output end.
-/

namespace Clasper

open Set StringLinkSanity
open scoped Manifold ContDiff

/-! ### Images of claspers -/

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ γ' γ'' : Set M}

/-- For two claspers for the same set, one is the image of the other under a map exactly when
the map carries the one onto the other in the sense used for isotopies and homotopies of
claspers. -/
theorem BoxedClasper.isImageUnder_iff_isCarriedOnto (f : M → M) (G G' : BoxedClasper o γ) :
    G.IsImageUnder f G' ↔ G.IsCarriedOnto G' f :=
  Iff.rfl

/-- The surface of the image of a clasper under a map is the image of its surface. -/
theorem BoxedClasper.IsImageUnder.carrier_eq {f : M → M} {G : BoxedClasper o γ}
    {G' : BoxedClasper o γ'} (h : G.IsImageUnder f G') : G'.carrier = f '' G.carrier := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : ∀ {γ : Set M} (G : BoxedClasper o γ), Set.range G.node = G.node '' G.boxesᶜ ∪
      Prod.fst '' Set.range fun v : G.boxes => (G.node v, G.outputEnd v) := by
    intro γ G
    ext A
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ G.boxes
      · exact Or.inr ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
    · rintro (⟨v, -, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
      · exact ⟨v, rfl⟩
      · exact ⟨v, rfl⟩
  have hn : Set.image f '' Set.range G.node = Set.range G'.node := by
    rw [e G, e G', Set.image_union, h3, ← h5]
    congr 1
    rw [Set.image_image, Set.image_image]
    rfl
  have hU : ∀ {n : ℕ} (p : Fin n → Set M), f '' ⋃ i, p i = ⋃₀ (Set.image f '' Set.range p) := by
    intro n p
    rw [Set.image_iUnion, ← Set.sUnion_range, ← Set.range_comp]
    rfl
  unfold GraphClasper.carrier
  rw [Set.image_union, Set.image_union, Set.image_union, hU, hU, hU, hU, h1, h2, hn, h4,
    Set.sUnion_range, Set.sUnion_range, Set.sUnion_range, Set.sUnion_range]

/-- The image of a clasper under a map is determined up to the numbering of its pieces: two
images of one clasper under one map have the same leaves, disk-leaves, nodes, edges, and boxes
with their output ends. -/
theorem BoxedClasper.IsImageUnder.unique {f : M → M} {G : BoxedClasper o γ}
    {G' : BoxedClasper o γ'} {G'' : BoxedClasper o γ''} (h : G.IsImageUnder f G')
    (h' : G.IsImageUnder f G'') : G'.IsImageUnder id G'' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.image_id_eq, Set.image_id, ← h1, h1']
  · rw [Set.image_id_eq, Set.image_id, ← h2, h2']
  · rw [Set.image_id_eq, Set.image_id, ← h3, h3']
  · rw [Set.image_id_eq, Set.image_id, ← h4, h4']
  · rw [Set.image_id_eq, Prod.map_id, Set.image_id, ← h5, h5']

end Image

/-! ### The composite of two schemes -/

section Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {n : ℕ} {x : Fin n → S}
  {o : Manifold.Orientation (I.prod (𝓡∂ 1)) (S × unitInterval)} {γ γ' δ : StringLink I x}
  {l l' : ℕ} {𝒮 : Fin l → BoxedClasper o γ.carrier} {𝒮' : Fin l' → BoxedClasper o γ'.carrier}
  {𝒯 : Fin (l + l') → BoxedClasper o δ.carrier}

/-- The surface of the `i`-th member of a composite, for `i` among the first `l` indices, is the
surface of the `i`-th member of the first scheme squeezed into the lower half. -/
theorem IsSchemeComposite.carrier_castAdd (h : IsSchemeComposite 𝒮 𝒮' 𝒯) (i : Fin l) :
    (𝒯 (Fin.castAdd l' i)).carrier = lowerHalf '' (𝒮 i).carrier :=
  (h.2.2.2.1 i).carrier_eq

/-- The surface of the `l + j`-th member of a composite is the surface of the `j`-th member of
the second scheme squeezed into the upper half. -/
theorem IsSchemeComposite.carrier_natAdd (h : IsSchemeComposite 𝒮 𝒮' 𝒯) (j : Fin l') :
    (𝒯 (Fin.natAdd l j)).carrier = upperHalf '' (𝒮' j).carrier :=
  (h.2.2.2.2 j).carrier_eq

/-- The first `l` members of a composite lie strictly below the level `1/2`, in the lower half
of the thickened surface. -/
theorem IsSchemeComposite.snd_lt_half (h : IsSchemeComposite 𝒮 𝒮' 𝒯) (i : Fin l)
    {q : S × unitInterval} (hq : q ∈ (𝒯 (Fin.castAdd l' i)).carrier) : (q.2 : ℝ) < 1 / 2 := by
  rw [h.carrier_castAdd i] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have h1 := (snd_mem_Ioo_of_mem_interior ((𝒮 i).carrier_subset_interior hp)).2
  show (p.2 : ℝ) / 2 < 1 / 2
  linarith

/-- The last `l'` members of a composite lie strictly above the level `1/2`, in the upper half
of the thickened surface. -/
theorem IsSchemeComposite.half_lt_snd (h : IsSchemeComposite 𝒮 𝒮' 𝒯) (j : Fin l')
    {q : S × unitInterval} (hq : q ∈ (𝒯 (Fin.natAdd l j)).carrier) : 1 / 2 < (q.2 : ℝ) := by
  rw [h.carrier_natAdd j] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have h1 := (snd_mem_Ioo_of_mem_interior ((𝒮' j).carrier_subset_interior hp)).1
  show 1 / 2 < 1 / 2 + (p.2 : ℝ) / 2
  linarith

/-- The composite of two schemes is a scheme: the surfaces of its members are pairwise
disjoint. -/
theorem IsSchemeComposite.pairwise_disjoint (h : IsSchemeComposite 𝒮 𝒮' 𝒯) :
    Pairwise fun a b => Disjoint (𝒯 a).carrier (𝒯 b).carrier := by
  have hlow : ∀ i, ∀ p ∈ (𝒮 i).carrier, (p.2 : ℝ) < 1 := fun i p hp =>
    (snd_mem_Ioo_of_mem_interior ((𝒮 i).carrier_subset_interior hp)).2
  intro a b hab
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left i' =>
      rw [h.carrier_castAdd i, h.carrier_castAdd i']
      exact (Set.disjoint_image_iff lowerHalf_injective).2
        (h.2.1 fun hii => hab (congrArg _ hii))
    | right j =>
      rw [h.carrier_castAdd i, h.carrier_natAdd j]
      exact disjoint_lowerHalf_image_upperHalf_image (hlow i)
  | right j =>
    induction b using Fin.addCases with
    | left i =>
      rw [h.carrier_natAdd j, h.carrier_castAdd i]
      exact (disjoint_lowerHalf_image_upperHalf_image (hlow i)).symm
    | right j' =>
      rw [h.carrier_natAdd j, h.carrier_natAdd j']
      exact (Set.disjoint_image_iff upperHalf_injective).2
        (h.2.2.1 fun hjj => hab (congrArg _ hjj))

/-- The composite is determined by the two schemes, up to the numbering of the pieces of its
members: two composites of the same two schemes, which may be families of claspers for two
composites of the two string links, are families of claspers for the same set, and their
members with the same index have the same leaves, disk-leaves, nodes, edges, and boxes with
their output ends. -/
theorem IsSchemeComposite.unique {δ₂ : StringLink I x}
    {𝒯₂ : Fin (l + l') → BoxedClasper o δ₂.carrier} (h : IsSchemeComposite 𝒮 𝒮' 𝒯)
    (h₂ : IsSchemeComposite 𝒮 𝒮' 𝒯₂) :
    δ.carrier = δ₂.carrier ∧ ∀ k, (𝒯 k).IsImageUnder id (𝒯₂ k) := by
  refine ⟨carrier_eq_of_isComposition h.1 h₂.1, fun k => ?_⟩
  induction k using Fin.addCases with
  | left i => exact (h.2.2.2.1 i).unique (h₂.2.2.2.1 i)
  | right j => exact (h.2.2.2.2 j).unique (h₂.2.2.2.2 j)

/-- The composite of two schemes of simple claspers consists of simple claspers for the
composed string link: each disk-leaf of a member meets the composed string link in exactly one
point. -/
theorem IsSchemeComposite.isSimple (h : IsSchemeComposite 𝒮 𝒮' 𝒯)
    (hs : ∀ i, (𝒮 i).toGraphClasper.IsSimple) (hs' : ∀ j, (𝒮' j).toGraphClasper.IsSimple)
    (k : Fin (l + l')) : (𝒯 k).toGraphClasper.IsSimple := by
  induction k using Fin.addCases with
  | left i =>
    intro d
    have hd : (𝒯 (Fin.castAdd l' i)).diskLeaf d ∈
        Set.image lowerHalf '' Set.range (𝒮 i).diskLeaf := by
      rw [(h.2.2.2.1 i).2.1]
      exact ⟨d, rfl⟩
    obtain ⟨_, ⟨d₀, rfl⟩, hd₀⟩ := hd
    obtain ⟨y, hy⟩ := hs i d₀
    refine ⟨lowerHalf y, ?_⟩
    rw [← hd₀, ← image_singleton, ← hy]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      have hp1 := (snd_mem_Ioo_of_mem_interior ((𝒮 i).carrier_subset_interior
        (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d₀, hp⟩)))))).2
      exact ⟨p, ⟨hp, (lowerHalf_mem_carrier_iff h.1 hp1).1 hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpγ⟩, rfl⟩
      have hp1 := (snd_mem_Ioo_of_mem_interior ((𝒮 i).carrier_subset_interior
        (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d₀, hp⟩)))))).2
      exact ⟨⟨p, hp, rfl⟩, (lowerHalf_mem_carrier_iff h.1 hp1).2 hpγ⟩
  | right j =>
    intro d
    have hd : (𝒯 (Fin.natAdd l j)).diskLeaf d ∈
        Set.image upperHalf '' Set.range (𝒮' j).diskLeaf := by
      rw [(h.2.2.2.2 j).2.1]
      exact ⟨d, rfl⟩
    obtain ⟨_, ⟨d₀, rfl⟩, hd₀⟩ := hd
    obtain ⟨y, hy⟩ := hs' j d₀
    refine ⟨upperHalf y, ?_⟩
    rw [← hd₀, ← image_singleton, ← hy]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      have hp1 := (snd_mem_Ioo_of_mem_interior ((𝒮' j).carrier_subset_interior
        (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d₀, hp⟩)))))).1
      exact ⟨p, ⟨hp, (upperHalf_mem_carrier_iff h.1 hp1).1 hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpγ⟩, rfl⟩
      have hp1 := (snd_mem_Ioo_of_mem_interior ((𝒮' j).carrier_subset_interior
        (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d₀, hp⟩)))))).1
      exact ⟨⟨p, hp, rfl⟩, (upperHalf_mem_carrier_iff h.1 hp1).2 hpγ⟩

/-- The composite of the scheme without members with itself is the family without members,
over every composition of string links. -/
theorem isSchemeComposite_empty (hc : IsComposition γ γ' δ) (𝒮 : Fin 0 → BoxedClasper o γ.carrier)
    (𝒮' : Fin 0 → BoxedClasper o γ'.carrier) (𝒯 : Fin (0 + 0) → BoxedClasper o δ.carrier) :
    IsSchemeComposite 𝒮 𝒮' 𝒯 :=
  ⟨hc, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩

end Composite

/-! ### Existence -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] {n : ℕ} {x : Fin n → S}

/-- Any two schemes have a composite over every composition of their string links, when the
thickened surface carries the product of an orientation of the surface and of the orientation of
the interval, as in the source: the family of the members of the first scheme squeezed into the
lower half, followed by the members of the second scheme squeezed into the upper half. -/
theorem exists_isSchemeComposite (oS : Manifold.Orientation I S) {γ γ' δ : StringLink I x}
    (hc : IsComposition γ γ' δ) {l l' : ℕ}
    (𝒮 : Fin l → BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ.carrier)
    (𝒮' : Fin l' → BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ'.carrier)
    (h𝒮 : Pairwise fun i j => Disjoint (𝒮 i).carrier (𝒮 j).carrier)
    (h𝒮' : Pairwise fun i j => Disjoint (𝒮' i).carrier (𝒮' j).carrier) :
    ∃ 𝒯 : Fin (l + l') → BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) δ.carrier,
      IsSchemeComposite 𝒮 𝒮' 𝒯 := by
  refine ⟨Fin.append (fun i => (𝒮 i).squeezeLower hc) (fun j => (𝒮' j).squeezeUpper hc), hc,
    h𝒮, h𝒮', fun i => ?_, fun j => ?_⟩
  · rw [Fin.append_left]
    exact BoxedClasper.squeezeLower_pieces hc (𝒮 i)
  · rw [Fin.append_right]
    exact BoxedClasper.squeezeUpper_pieces hc (𝒮' j)

end Existence

/-! ### The clasper with one edge in the thickened plane -/

section Example

/-- Example.  In the thickened plane `ℂ × [0, 1]` take the trivial string link on two strings,
over the points `0` and `26/5`; it is its own composition with itself.  The clasper with one
edge is a simple clasper for it with two disk-leaves, each crossed by one string, one edge and
no leaf, node or box.  The scheme whose one member is this clasper is composed with itself: the
composite has two members, the clasper squeezed into the lower half and the clasper squeezed
into the upper half. -/
theorem isSchemeComposite_planeEdge :
    (∀ t, planeStrings.arc 0 t = ((0 : ℂ), t) ∧ planeStrings.arc 1 t = ((26 / 5 : ℂ), t)) ∧
      (planeEdge.toGraphClasper.IsSimple ∧ planeEdge.numDiskLeaves = 2 ∧
        planeEdge.numEdges = 1 ∧ planeEdge.numNodes = 0 ∧ planeEdge.numLeaves = 0 ∧
        planeEdge.boxes = ∅) ∧
      IsSchemeComposite ![planeEdge] ![planeEdge] ![planeEdgeLower, planeEdgeUpper] := by
  obtain ⟨hsimple, -, h2, h1, h0, hl, hb⟩ := planeEdge_spec
  refine ⟨fun t => ⟨rfl, rfl⟩, ⟨hsimple, h2, h1, h0, hl, hb⟩, isComposition_planeStrings,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => ?_, fun j => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact BoxedClasper.squeezeLower_pieces isComposition_planeStrings planeEdge
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact BoxedClasper.squeezeUpper_pieces isComposition_planeStrings planeEdge

/-- Every composite of the scheme of the clasper with one edge with itself has two members, both
simple claspers for the trivial string link with a surface that is not empty; the first lies
below the level `1/2`, the second above it, and they are disjoint. -/
theorem isSchemeComposite_planeEdge_spec
    {𝒯 : Fin (1 + 1) → BoxedClasper
      (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1)) planeStrings.carrier}
    (h : IsSchemeComposite ![planeEdge] ![planeEdge] 𝒯) :
    ((𝒯 0).toGraphClasper.IsSimple ∧ (𝒯 0).carrier.Nonempty ∧
        ∀ q ∈ (𝒯 0).carrier, (q.2 : ℝ) < 1 / 2) ∧
      ((𝒯 1).toGraphClasper.IsSimple ∧ (𝒯 1).carrier.Nonempty ∧
        ∀ q ∈ (𝒯 1).carrier, 1 / 2 < (q.2 : ℝ)) ∧
      Disjoint (𝒯 0).carrier (𝒯 1).carrier := by
  have hsimple := planeEdge_spec.1
  have hs : ∀ i : Fin 1, (![planeEdge] i).toGraphClasper.IsSimple := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hsimple
  refine ⟨⟨h.isSimple hs hs 0, ?_, fun q hq => h.snd_lt_half 0 hq⟩,
    ⟨h.isSimple hs hs 1, ?_, fun q hq => h.half_lt_snd 0 hq⟩,
    h.pairwise_disjoint (show (0 : Fin (1 + 1)) ≠ 1 by decide)⟩
  · rw [show (𝒯 0).carrier = lowerHalf '' planeEdge.carrier from h.carrier_castAdd 0]
    exact planeEdge_carrier_nonempty.image _
  · rw [show (𝒯 1).carrier = upperHalf '' planeEdge.carrier from h.carrier_natAdd 0]
    exact planeEdge_carrier_nonempty.image _

/-- Non-example.  The two squeezed claspers in the other order are not the composite of the
scheme of the clasper with one edge with itself: the first scheme goes into the lower half. -/
theorem not_isSchemeComposite_planeEdge_swap :
    ¬ IsSchemeComposite ![planeEdge] ![planeEdge] ![planeEdgeUpper, planeEdgeLower] := by
  intro h
  obtain ⟨q, hq⟩ := (isSchemeComposite_planeEdge_spec isSchemeComposite_planeEdge.2.2).2.1.2.1
  have h1 : (q.2 : ℝ) < 1 / 2 := h.snd_lt_half 0 hq
  have h2 := (isSchemeComposite_planeEdge_spec isSchemeComposite_planeEdge.2.2).2.1.2.2 q hq
  linarith

/-- Non-example.  The clasper squeezed into the lower half, taken twice, is not the composite
of the scheme of the clasper with one edge with itself: the second scheme goes into the upper
half. -/
theorem not_isSchemeComposite_planeEdge_lower_lower :
    ¬ IsSchemeComposite ![planeEdge] ![planeEdge] ![planeEdgeLower, planeEdgeLower] := by
  intro h
  obtain ⟨q, hq⟩ := (isSchemeComposite_planeEdge_spec isSchemeComposite_planeEdge.2.2).1.2.1
  have h1 : 1 / 2 < (q.2 : ℝ) := h.half_lt_snd 0 hq
  have h2 := (isSchemeComposite_planeEdge_spec isSchemeComposite_planeEdge.2.2).1.2.2 q hq
  linarith

/-- Non-example.  The scheme of the clasper with one edge and itself, not squeezed, are not a
composite: the members of a composite are squeezed into the halves. -/
theorem not_isSchemeComposite_planeEdge_unsqueezed :
    ¬ IsSchemeComposite ![planeEdge] ![planeEdge] ![planeEdge, planeEdge] := by
  intro h
  obtain ⟨q, hq⟩ := planeEdge_carrier_nonempty
  have h1 : (q.2 : ℝ) < 1 / 2 := h.snd_lt_half 0 hq
  have h2 : 1 / 2 < (q.2 : ℝ) := h.half_lt_snd 0 hq
  linarith

/-- Non-example.  The family in which the clasper with one edge occurs twice is not a scheme,
and nothing is its composite with the scheme without members. -/
theorem not_isSchemeComposite_planeEdge_twice :
    ¬ IsSchemeComposite ![planeEdge, planeEdge]
      (Fin.elim0 : Fin 0 → BoxedClasper _ planeStrings.carrier)
      ![planeEdgeLower, planeEdgeLower] := by
  intro h
  obtain ⟨q, hq⟩ := planeEdge_carrier_nonempty
  exact Set.disjoint_left.1 (h.2.1 (show (0 : Fin 2) ≠ 1 by decide)) hq hq

/-- Non-example, on the other side: nothing is the composite of the scheme without members with
the family in which the clasper with one edge occurs twice. -/
theorem not_isSchemeComposite_twice_planeEdge :
    ¬ IsSchemeComposite (Fin.elim0 : Fin 0 → BoxedClasper _ planeStrings.carrier)
      ![planeEdge, planeEdge] ![planeEdgeUpper, planeEdgeUpper] := by
  intro h
  obtain ⟨q, hq⟩ := planeEdge_carrier_nonempty
  exact Set.disjoint_left.1 (h.2.2.1 (show (0 : Fin 2) ≠ 1 by decide)) hq hq

/-- Example.  The braid on two strings which makes a full turn during the first half of the time
and then rests is the composition of the braid of a full turn and the trivial braid, in this
order, and the family without members for it is the composite of their schemes without members,
whatever the orientation of the thickened plane. -/
theorem isSchemeComposite_turn
    {o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)}
    (𝒮 : Fin 0 → BoxedClasper o (turnBraid 1).carrier)
    (𝒮' : Fin 0 → BoxedClasper o (turnBraid 0).carrier)
    (𝒯 : Fin (0 + 0) → BoxedClasper o (twoTurnBraid 1 0).carrier) :
    IsSchemeComposite (x := basePoints) 𝒮 𝒮' 𝒯 :=
  isSchemeComposite_empty (isComposition_turnBraid 1 0) 𝒮 𝒮' 𝒯

/-- Non-example.  A family of claspers for a string link which is not the composition of the two
string links is not a composite.  The braid of a full turn is not the composition of the trivial
braid on two strings with itself, so no family of claspers for it is a composite of two schemes
for the trivial braid, whatever the orientation of the thickened plane. -/
theorem not_isSchemeComposite_turn
    {o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)} {l l' : ℕ}
    (𝒮 : Fin l → BoxedClasper o (turnBraid 0).carrier)
    (𝒮' : Fin l' → BoxedClasper o (turnBraid 0).carrier)
    (𝒯 : Fin (l + l') → BoxedClasper o (twoTurnBraid 1 0).carrier) :
    ¬ IsSchemeComposite (x := basePoints) 𝒮 𝒮' 𝒯 :=
  fun h => not_isComposition_trivial_turn h.1

/-- Non-example.  The order of the two string links matters as it does for their composition:
the braid which makes a full turn during the first half of the time is not the composition of
the trivial braid and the braid of a full turn, in this order, so no family of claspers for it
is a composite of a scheme for the trivial braid and a scheme for the braid of a full turn, in
this order. -/
theorem not_isSchemeComposite_turn_swap
    {o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)} {l l' : ℕ}
    (𝒮 : Fin l → BoxedClasper o (turnBraid 0).carrier)
    (𝒮' : Fin l' → BoxedClasper o (turnBraid 1).carrier)
    (𝒯 : Fin (l + l') → BoxedClasper o (twoTurnBraid 1 0).carrier) :
    ¬ IsSchemeComposite (x := basePoints) 𝒮 𝒮' 𝒯 :=
  fun h => not_isComposition_swap h.1

end Example

/-! ### The Y-tree with a box in the thickened plane -/

section Box

/-- Example with a box.  In the thickened plane `ℂ × [0, 1]` the string link without strings is
its own composition with itself.  The Y-tree with a box is a clasper for it with three
disk-leaves, three edges and one node, which is a box whose output end is the image of the chord
at the slot `k`.  The scheme whose one member is this clasper and the scheme without members
have a composite with one member, the clasper squeezed into the lower half; its node is a box
again, with the squeezed output end. -/
theorem isSchemeComposite_planeYBox (k : Fin 3) :
    ((planeYBox k).numNodes = 1 ∧ (planeYBox k).boxes = Set.univ ∧ (planeYBox k).numEdges = 3 ∧
        (planeYBox k).numDiskLeaves = 3 ∧ (planeYBox k).numLeaves = 0 ∧
        ∀ v, (planeYBox k).outputEnd v = cylinderMap id '' (slotRot k '' stdChord)) ∧
      IsSchemeComposite ![planeYBox k]
        (Fin.elim0 : Fin 0 → BoxedClasper _ planeNoStrings.carrier)
        ![(planeYBox k).squeezeLower isComposition_planeNoStrings] ∧
      ((planeYBox k).squeezeLower isComposition_planeNoStrings).boxes = Set.univ ∧
      ∀ v, ((planeYBox k).squeezeLower isComposition_planeNoStrings).outputEnd v =
        lowerHalf '' (cylinderMap id '' (slotRot k '' stdChord)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, fun v => rfl⟩,
    ⟨isComposition_planeNoStrings, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i => i.elim0, fun i => ?_, fun j => j.elim0⟩, rfl, fun v => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact BoxedClasper.squeezeLower_pieces isComposition_planeNoStrings (planeYBox k)
  · rw [lowerHalf_eq_halfMap]
    rfl

/-- Non-example.  The claspers with a box for the three slots have the same disk-leaves, edges
and box, and differ in the output end of the box alone.  The clasper whose output end is at
another slot, squeezed into the lower half, is not the composite of the scheme of the clasper
with a box with the scheme without members: the output end of a box of a member of the
composite is the image of the output end of the box. -/
theorem not_isSchemeComposite_planeYBox_outputEnd {k k' : Fin 3} (hk : k ≠ k') :
    (planeYBox k).toGraphClasper = (planeYBox k').toGraphClasper ∧
      (planeYBox k).boxes = (planeYBox k').boxes ∧
      ¬ IsSchemeComposite ![planeYBox k]
        (Fin.elim0 : Fin 0 → BoxedClasper _ planeNoStrings.carrier)
        ![(planeYBox k').squeezeLower isComposition_planeNoStrings] := by
  refine ⟨rfl, rfl, fun h => hk ?_⟩
  have h5 : Prod.map (Set.image lowerHalf) (Set.image lowerHalf) ''
      Set.range (fun v : (planeYBox k).boxes => ((planeYBox k).node v, (planeYBox k).outputEnd v)) =
      Set.range fun v : ((planeYBox k').squeezeLower isComposition_planeNoStrings).boxes =>
        (((planeYBox k').squeezeLower isComposition_planeNoStrings).node v,
          ((planeYBox k').squeezeLower isComposition_planeNoStrings).outputEnd v) :=
    (h.2.2.2.1 0).2.2.2.2
  obtain ⟨v', -⟩ : ∃ v' : (planeYBox k').boxes, v' = v' := ⟨⟨(0 : Fin 1), mem_univ _⟩, rfl⟩
  have hmem : (lowerHalf '' (planeYBox k').node v', lowerHalf '' (planeYBox k').outputEnd v') ∈
      Set.range fun v : ((planeYBox k').squeezeLower isComposition_planeNoStrings).boxes =>
        (((planeYBox k').squeezeLower isComposition_planeNoStrings).node v,
          ((planeYBox k').squeezeLower isComposition_planeNoStrings).outputEnd v) := by
    rw [lowerHalf_eq_halfMap]
    exact ⟨v', rfl⟩
  rw [← h5] at hmem
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hmem
  exact planeYBox_outputEnd_injective v v'
    (lowerHalf_injective.image_injective (congrArg Prod.snd hv))

/-- Non-example.  The Y-tree without boxes has the same disk-leaves, edges and disc as the
Y-tree with a box, but its disc is a node and not a box.  Squeezed into the lower half, it is
not the composite of the scheme of the clasper with a box with the scheme without members: a
box of a member is carried to a box of the composite, not to a node. -/
theorem not_isSchemeComposite_planeYBox_node (k : Fin 3) :
    planeY.toGraphClasper = (planeYBox k).toGraphClasper ∧ planeY.boxes = ∅ ∧
      ¬ IsSchemeComposite ![planeYBox k]
        (Fin.elim0 : Fin 0 → BoxedClasper _ planeNoStrings.carrier)
        ![planeY.squeezeLower isComposition_planeNoStrings] := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have h3 : Set.image lowerHalf '' ((planeYBox k).node '' (planeYBox k).boxesᶜ) =
      (planeY.squeezeLower isComposition_planeNoStrings).node ''
        (planeY.squeezeLower isComposition_planeNoStrings).boxesᶜ := (h.2.2.2.1 0).2.2.1
  obtain ⟨v', -⟩ : ∃ v' : Fin (planeY.squeezeLower isComposition_planeNoStrings).numNodes,
      v' = v' := ⟨(0 : Fin 1), rfl⟩
  have hmem : (planeY.squeezeLower isComposition_planeNoStrings).node v' ∈
      (planeY.squeezeLower isComposition_planeNoStrings).node ''
        (planeY.squeezeLower isComposition_planeNoStrings).boxesᶜ :=
    ⟨v', fun h0 => h0, rfl⟩
  rw [← h3] at hmem
  obtain ⟨_, ⟨v, hv, rfl⟩, -⟩ := hmem
  exact hv (mem_univ v)

end Box

end Clasper
