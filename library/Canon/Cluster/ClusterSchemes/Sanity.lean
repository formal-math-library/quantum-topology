import Canon.Cluster.ClusterSchemes
import Canon.Cluster.SeedTorusMutation.Sanity
import Canon.Lemmas.Cluster.TorusGluingAutomorphism
import Canon.Lemmas.Cluster.TorusGluingNotTorus

/-!
# Tests for the cluster schemes of a seed

The pair `Cluster.CoordinateSeed.clusterSchemes` of the cluster `A`-scheme and the cluster
`X`-scheme of a seed is checked on the following.

* The schemes: each of them has charts that make it a scheme glued from the seed tori of the
  vertices of the tree along the composites of the mutation maps; two schemes glued in this way
  are related by exactly one morphism that respects the charts, an isomorphism, so the choice
  made is harmless; the schemes are integral and covered by the tori, and every chart
  identifies the rational functions of the scheme with those of the torus.
* The tree: every vertex lies on exactly one edge with each label; the tree of the seed of type
  `A₁` is one edge, the tree of a seed all of whose vertices are frozen is one vertex, and the
  tree of the seed of type `A₂` is infinite; the seeds carried by the vertices.
* The cluster coordinates: along one edge they are given by the mutation formulas; the values
  for the seeds of the types `A₁` and `A₂`; going back along an edge undoes the mutation; the
  coordinates of every vertex are the pullbacks of the coordinates along a positive birational
  automorphism of the torus.
* The pentagon: for the seed of type `A₂` the composite of the mutation maps of `X`-tori along
  the path with the labels `0, 1, 0, 1, 0` exchanges the two coordinates.  So in the cluster
  `X`-scheme the torus of the vertex at the end of that path is the torus of the root with its
  coordinates exchanged (`chart_pentagonVertex`, `range_chart_pentagonVertex`,
  `exists_chart_pentagonVertex_clusterSchemes_typeA2_snd`): the gluing identifies the tori of
  different vertices of the tree.
* A value of the gluing away from the root: the coordinate `X₁` of the vertex two edges from the
  root of the seed of type `A₂`, as a rational function on the torus of the root
  (`exists_functionField_oneZeroVertex`).
* Examples: the cluster `X`-scheme of the seed of type `A₁` is the torus `G_m`, glued to itself
  along `X ↦ 1 / X`; the cluster `A`-scheme of the seed of type `A₁` is glued from two copies of
  `G_m` along `A ↦ 2 / A`, which is not an isomorphism of `G_m` over the integers, and the
  torus of the root is not the whole scheme; it is not isomorphic to the torus at all
  (`not_nonempty_iso_torus_clusterSchemes_typeA1_fst`), so the two schemes of one seed differ;
  for a seed all of whose vertices are frozen both schemes are the torus.
* What the schemes are not: the torus with the identity charts is not glued in the required
  way for the seed of type `A₁`.
-/

namespace Cluster.ClusterSchemesSanity

open CoordinateSeed CoordinateSeed.clusterSchemes AlgebraicGeometry CategoryTheory
  SeedTorusMutationSanity

variable {I : Type} [Fintype I] [DecidableEq I]

section Schemes

/-- The cluster `A`-scheme has charts that make it a scheme glued from the seed `A`-tori. -/
theorem exists_isTorusGluing_clusterSchemes_fst (s : CoordinateSeed I) :
    ∃ ι : TreeVertex s → (torus I ⟶ (clusterSchemes s).1),
      IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path)
        (clusterSchemes s).1 ι :=
  (exists_isTorusGluing_aCoordinates s).choose_spec

/-- The cluster `X`-scheme has charts that make it a scheme glued from the seed `X`-tori. -/
theorem exists_isTorusGluing_clusterSchemes_snd (s : CoordinateSeed I) :
    ∃ ι : TreeVertex s → (torus I ⟶ (clusterSchemes s).2),
      IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path)
        (clusterSchemes s).2 ι :=
  (exists_isTorusGluing_xCoordinates s).choose_spec

/-- Two schemes glued from the seed `A`-tori of the tree are related by exactly one morphism
that respects the charts. -/
theorem existsUnique_hom_of_isTorusGluing_aCoordinates (s : CoordinateSeed I)
    {X X' : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    {ι' : TreeVertex s → (torus I ⟶ X')}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path) X ι)
    (h' : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path)
      X' ι') :
    ∃! f : X ⟶ X', ∀ v, ι v ≫ f = ι' v := by
  obtain ⟨e, he, huniq⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => aCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_aCoordinates s v.1) h h'
  exact ⟨e.hom, he, fun f hf => huniq f hf⟩

/-- Two schemes glued from the seed `X`-tori of the tree are related by exactly one morphism
that respects the charts. -/
theorem existsUnique_hom_of_isTorusGluing_xCoordinates (s : CoordinateSeed I)
    {X X' : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    {ι' : TreeVertex s → (torus I ⟶ X')}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path) X ι)
    (h' : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path)
      X' ι') :
    ∃! f : X ⟶ X', ∀ v, ι v ≫ f = ι' v := by
  obtain ⟨e, he, huniq⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => xCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_xCoordinates s v.1) h h'
  exact ⟨e.hom, he, fun f hf => huniq f hf⟩

/-- The morphism between two schemes glued from the seed `A`-tori of the tree that respects the
charts is an isomorphism. -/
theorem isIso_of_isTorusGluing_aCoordinates (s : CoordinateSeed I)
    {X X' : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    {ι' : TreeVertex s → (torus I ⟶ X')}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path) X ι)
    (h' : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path)
      X' ι')
    (f : X ⟶ X') (hf : ∀ v, ι v ≫ f = ι' v) : IsIso f := by
  obtain ⟨e, -, huniq⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => aCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_aCoordinates s v.1) h h'
  rw [huniq f hf]
  infer_instance

/-- The morphism between two schemes glued from the seed `X`-tori of the tree that respects the
charts is an isomorphism. -/
theorem isIso_of_isTorusGluing_xCoordinates (s : CoordinateSeed I)
    {X X' : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    {ι' : TreeVertex s → (torus I ⟶ X')}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path) X ι)
    (h' : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path)
      X' ι')
    (f : X ⟶ X') (hf : ∀ v, ι v ≫ f = ι' v) : IsIso f := by
  obtain ⟨e, -, huniq⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => xCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_xCoordinates s v.1) h h'
  rw [huniq f hf]
  infer_instance

/-- Every scheme glued from the seed `A`-tori of the tree is isomorphic to the cluster
`A`-scheme. -/
theorem nonempty_iso_clusterSchemes_fst (s : CoordinateSeed I) {X : Scheme.{0}}
    {ι : TreeVertex s → (torus I ⟶ X)}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path) X ι) :
    Nonempty (X ≅ (clusterSchemes s).1) := by
  obtain ⟨ι', h'⟩ := exists_isTorusGluing_clusterSchemes_fst s
  obtain ⟨e, -, -⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => aCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_aCoordinates s v.1) h h'
  exact ⟨e⟩

/-- Every scheme glued from the seed `X`-tori of the tree is isomorphic to the cluster
`X`-scheme. -/
theorem nonempty_iso_clusterSchemes_snd (s : CoordinateSeed I) {X : Scheme.{0}}
    {ι : TreeVertex s → (torus I ⟶ X)}
    (h : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path) X ι) :
    Nonempty (X ≅ (clusterSchemes s).2) := by
  obtain ⟨ι', h'⟩ := exists_isTorusGluing_clusterSchemes_snd s
  obtain ⟨e, -, -⟩ :=
    IsTorusGluing.exists_iso (c := fun v : TreeVertex s => xCoordinates s torus.coordinate v.path)
      (fun v => isPositiveCoordinates_xCoordinates s v.1) h h'
  exact ⟨e⟩

/-- The cluster `A`-scheme is integral. -/
theorem isIntegral_clusterSchemes_fst (s : CoordinateSeed I) :
    IsIntegral (clusterSchemes s).1 := by
  obtain ⟨ι, h, -⟩ := exists_isTorusGluing_clusterSchemes_fst s
  exact h

/-- The cluster `X`-scheme is integral. -/
theorem isIntegral_clusterSchemes_snd (s : CoordinateSeed I) :
    IsIntegral (clusterSchemes s).2 := by
  obtain ⟨ι, h, -⟩ := exists_isTorusGluing_clusterSchemes_snd s
  exact h

/-- The charts of a scheme glued from copies of the torus, one for each vertex of the tree, are
open immersions. -/
theorem isOpenImmersion_of_isTorusGluing (s : CoordinateSeed I)
    {c : TreeVertex s → I → (torus I).functionField} {X : Scheme.{0}}
    {ι : TreeVertex s → (torus I ⟶ X)} (h : IsTorusGluing (TreeVertex.root s) c X ι)
    (v : TreeVertex s) : IsOpenImmersion (ι v) := by
  obtain ⟨-, h, -⟩ := h
  exact h v

/-- Every point of a scheme glued from copies of the torus, one for each vertex of the tree,
lies in one of the copies. -/
theorem exists_mem_range_of_isTorusGluing (s : CoordinateSeed I)
    {c : TreeVertex s → I → (torus I).functionField} {X : Scheme.{0}}
    {ι : TreeVertex s → (torus I ⟶ X)} (h : IsTorusGluing (TreeVertex.root s) c X ι) (x : X) :
    ∃ v, x ∈ Set.range (ι v) := by
  obtain ⟨-, _, hcover, -⟩ := h
  have hx : x ∈ ⨆ v, (ι v).opensRange := by
    rw [hcover]
    trivial
  obtain ⟨v, hv⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨v, hv⟩

/-- The tori are glued along birational maps: every chart of a scheme glued from copies of the
torus, one for each vertex of the tree, identifies the field of rational functions of the
scheme with that of the torus. -/
theorem bijective_functionFieldPullback_of_isTorusGluing (s : CoordinateSeed I)
    {c : TreeVertex s → I → (torus I).functionField} {X : Scheme.{0}}
    {ι : TreeVertex s → (torus I ⟶ X)} (h : IsTorusGluing (TreeVertex.root s) c X ι)
    (v : TreeVertex s) :
    ∃ (_ : IsIntegral X) (_ : IsOpenImmersion (ι v)),
      Function.Bijective (ι v).functionFieldPullback.hom := by
  obtain ⟨hX, hι, -⟩ := h
  exact ⟨hX, hι v, (ι v).functionFieldPullback.hom.injective,
    GluedComparison.functionFieldPullback_surjective (ι v)⟩

end Schemes

section Tree

/-- Every vertex of the tree lies on exactly one edge with each label: for a vertex `v` and a
vertex `k` of the seed that is not frozen there is exactly one vertex `w` joined to `v` by the
edge labelled `k`. -/
theorem existsUnique_edge (s : CoordinateSeed I) (v : TreeVertex s)
    (k : {k : I // k ∉ s.frozen}) :
    ∃! w : TreeVertex s, w.path = k :: v.path ∨ v.path = k :: w.path := by
  show ∃! w : TreeVertex s, w.1 = k :: v.1 ∨ v.1 = k :: w.1
  obtain ⟨l, hl⟩ := v
  rcases l with _ | ⟨a, u⟩
  · refine ⟨⟨[k], List.isChain_singleton k⟩, Or.inl rfl, fun w hw => Subtype.ext ?_⟩
    rcases hw with hw | hw
    · exact hw
    · exact absurd hw (List.cons_ne_nil k w.1).symm
  · by_cases hak : a = k
    · subst hak
      refine ⟨⟨u, hl.tail⟩, Or.inr rfl, fun w hw => Subtype.ext ?_⟩
      rcases hw with hw | hw
      · have hw2 := w.2
        rw [hw, List.isChain_cons_cons] at hw2
        exact absurd rfl hw2.1
      · exact (List.cons.inj hw).2.symm
    · refine ⟨⟨k :: a :: u, List.isChain_cons_cons.2 ⟨fun h => hak h.symm, hl⟩⟩,
        Or.inl rfl, fun w hw => Subtype.ext ?_⟩
      rcases hw with hw | hw
      · exact hw
      · exact absurd (List.cons.inj hw).1 hak

/-- The tree of the seed of type `A₁` is one edge: its vertices are the root and the vertex
joined to it by the edge labelled `0`. -/
theorem treeVertex_typeA1 (v : TreeVertex typeA1) :
    v.path = [] ∨ v.path = [⟨0, Set.notMem_empty _⟩] := by
  show v.1 = [] ∨ v.1 = [⟨0, Set.notMem_empty _⟩]
  obtain ⟨l, hl⟩ := v
  rcases l with _ | ⟨a, u⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    have ha (b : {k : Fin 1 // k ∉ typeA1.frozen}) : b = ⟨0, Set.notMem_empty _⟩ :=
      Subtype.ext (Subsingleton.elim _ _)
    rcases u with _ | ⟨b, u'⟩
    · exact congrArg (fun b => [b]) (ha a)
    · rw [List.isChain_cons_cons] at hl
      exact absurd ((ha a).trans (ha b).symm) hl.1

omit [DecidableEq I] in
/-- The tree of a seed all of whose vertices are frozen is one vertex. -/
theorem treeVertex_eq_root_of_frozen (s : CoordinateSeed I) (h : ∀ k, k ∈ s.frozen)
    (v : TreeVertex s) : v = TreeVertex.root s := by
  obtain ⟨l, hl⟩ := v
  rcases l with _ | ⟨a, u⟩
  · rfl
  · exact absurd (h a.1) a.2

/-- The tree of the seed of type `A₂` is infinite, although the seed has finitely many
clusters: the tori are indexed by the vertices of the tree, not by the seeds. -/
theorem infinite_treeVertex_typeA2 : Infinite (TreeVertex typeA2) := by
  let alt : ℕ → List {k : Fin 2 // k ∉ typeA2.frozen} := fun n =>
    (List.range n).map fun i => ⟨if i % 2 = 0 then 0 else 1, Set.notMem_empty _⟩
  have hchain (n : ℕ) : (alt n).IsChain (· ≠ ·) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    simp only [alt, List.getElem_map, List.getElem_range, ne_eq, Subtype.mk.injEq]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h2 : (i + 1) % 2 = 1 := by omega
      simp [h, h2]
    · have h2 : (i + 1) % 2 = 0 := by omega
      simp [h, h2]
  refine Infinite.of_injective (fun n => (⟨alt n, hchain n⟩ : TreeVertex typeA2))
    fun m n h => ?_
  have h' := congrArg (fun v : TreeVertex typeA2 => v.1.length) h
  simpa [alt] using h'

/-- The root of the tree carries the seed. -/
theorem seedAt_nil (s : CoordinateSeed I) : (seedAt s []).1 = s :=
  rfl

/-- The vertex joined to a vertex by the edge labelled `k` carries the mutated seed: for the
seed of type `A₂` the vertex at the end of the edge labelled `0` carries the seed with the
opposite orientation, and the next vertex along the edge labelled `1` carries the seed of type
`A₂` again. -/
theorem seedAt_typeA2 :
    (seedAt typeA2 [⟨0, Set.notMem_empty _⟩]).1 = typeA2Op ∧
      (seedAt typeA2 [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 = typeA2 := by
  have h1 : (seedAt typeA2 [⟨0, Set.notMem_empty _⟩]).1 = typeA2Op :=
    typeA2_mutate 0 (Set.notMem_empty _)
  refine ⟨h1, ?_⟩
  have key (t t' : CoordinateSeed (Fin 2)) (h : t = t') (hk : (1 : Fin 2) ∉ t.frozen)
      (hk' : (1 : Fin 2) ∉ t'.frozen) : t.mutate 1 hk = t'.mutate 1 hk' := by
    subst h
    rfl
  exact (key _ _ h1 (Set.notMem_empty _) (Set.notMem_empty _)).trans
    (typeA2Op_mutate 1 (Set.notMem_empty _))

end Tree

section Coordinates

variable {K : Type} [Field K]

/-- At the root the cluster coordinates are the coordinates. -/
theorem xCoordinates_nil (s : CoordinateSeed I) (x : I → K) : xCoordinates s x [] = x :=
  rfl

/-- At the root the cluster coordinates are the coordinates. -/
theorem aCoordinates_nil (s : CoordinateSeed I) (a : I → K) : aCoordinates s a [] = a :=
  rfl

/-- Along one edge from the root the cluster `X`-coordinates are given by the mutation
formula. -/
theorem xCoordinates_singleton (s : CoordinateSeed I) (k : {k : I // k ∉ s.frozen})
    (x : I → K) : xCoordinates s x [k] = IsSeedTorusMap.xMutation s k.1 x :=
  rfl

/-- Along one edge from the root the cluster `A`-coordinates are given by the exchange
relation. -/
theorem aCoordinates_singleton (s : CoordinateSeed I) (k : {k : I // k ∉ s.frozen})
    (a : I → K) : aCoordinates s a [k] = IsSeedTorusMap.aMutation s k.1 a :=
  rfl

/-- Type `A₁`: the `X`-coordinate of the second vertex is `1 / X`. -/
theorem xCoordinates_typeA1 (x : Fin 1 → K) :
    xCoordinates typeA1 x [⟨0, Set.notMem_empty _⟩] = fun _ => (x 0)⁻¹ :=
  xMutation_typeA1 x

/-- Type `A₁`: the `A`-coordinate of the second vertex is `2 / A`. -/
theorem aCoordinates_typeA1 (a : Fin 1 → K) :
    aCoordinates typeA1 a [⟨0, Set.notMem_empty _⟩] = fun _ => 2 / a 0 :=
  aMutation_typeA1 a

/-- Type `A₂`, the path along the edges labelled `0` and then `1`: the second mutation is that
of the mutated seed. -/
theorem xCoordinates_typeA2_one_zero (x : Fin 2 → K) :
    xCoordinates typeA2 x [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩] =
      ![(x 0)⁻¹ * (1 + x 1 * (1 + x 0)), (x 1 * (1 + x 0))⁻¹] := by
  show IsSeedTorusMap.xMutation (seedAt typeA2 [⟨0, Set.notMem_empty _⟩]).1 1
    (IsSeedTorusMap.xMutation typeA2 0 x) = _
  rw [seedAt_typeA2.1, xMutation_typeA2_zero, xMutation_typeA2Op_one]
  simp

/-- Type `A₂`, the path along the edges labelled `0` and then `1`: two exchange relations. -/
theorem aCoordinates_typeA2_one_zero (a : Fin 2 → K) :
    aCoordinates typeA2 a [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩] =
      ![(a 1 + 1) / a 0, ((a 1 + 1) / a 0 + 1) / a 1] := by
  show IsSeedTorusMap.aMutation (seedAt typeA2 [⟨0, Set.notMem_empty _⟩]).1 1
    (IsSeedTorusMap.aMutation typeA2 0 a) = _
  rw [seedAt_typeA2.1, aMutation_typeA2_zero, aMutation_typeA2Op_one]
  simp

/-- Going back along an edge undoes the mutation, where no denominator vanishes: the composite
of the mutation maps along a path of the tree does not change when an edge is traversed back
and forth. -/
theorem xCoordinates_cons_cons (s : CoordinateSeed I) (k : {k : I // k ∉ s.frozen})
    (w : List {k : I // k ∉ s.frozen}) (x : I → K) (hx : xCoordinates s x w k.1 ≠ 0)
    (h1 : 1 + xCoordinates s x w k.1 ≠ 0) :
    xCoordinates s x (k :: k :: w) = xCoordinates s x w :=
  xMutation_mutate_xMutation (seedAt s w).1 ((Set.ext_iff.1 (seedAt s w).2 k.1).not.2 k.2)
    (xCoordinates s x w) hx h1

/-- The maps along which the seed `X`-tori are glued are positive birational isomorphisms: the
cluster `X`-coordinates of every vertex of the tree are the pullbacks of the coordinates along
a positive birational automorphism of the torus. -/
theorem isPositiveCoordinates_xCoordinates_path (s : CoordinateSeed I) (v : TreeVertex s) :
    IsPositiveCoordinates (xCoordinates s torus.coordinate v.path) :=
  isPositiveCoordinates_xCoordinates s v.path

/-- The maps along which the seed `A`-tori are glued are positive birational isomorphisms. -/
theorem isPositiveCoordinates_aCoordinates_path (s : CoordinateSeed I) (v : TreeVertex s) :
    IsPositiveCoordinates (aCoordinates s torus.coordinate v.path) :=
  isPositiveCoordinates_aCoordinates s v.path

end Coordinates

section Pentagon

variable {K : Type} [Field K]

/-- One edge further: if the vertex at the end of the path `w` carries the seed `t`, then the
vertex joined to it by the edge labelled `k` carries the mutation of `t` in the direction
`k`. -/
theorem seedAt_cons_of_eq (s t : CoordinateSeed I) (k : {k : I // k ∉ s.frozen})
    (w : List {k : I // k ∉ s.frozen}) (h : (seedAt s w).1 = t) (hk : k.1 ∉ t.frozen) :
    (seedAt s (k :: w)).1 = t.mutate k.1 hk := by
  subst h
  rfl

/-- Type `A₂`: along the path with the labels `0, 1, 0, 1, 0` the vertices carry the seed with
the opposite orientation and the seed of type `A₂` in turn. -/
theorem seedAt_typeA2_pentagon :
    (seedAt typeA2 [⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩,
        ⟨0, Set.notMem_empty _⟩]).1 = typeA2Op ∧
      (seedAt typeA2 [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩,
        ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 = typeA2 ∧
      (seedAt typeA2 [⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩,
        ⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 =
          typeA2Op := by
  have s3 : (seedAt typeA2 [⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩,
      ⟨0, Set.notMem_empty _⟩]).1 = typeA2Op :=
    (seedAt_cons_of_eq typeA2 typeA2 _ _ seedAt_typeA2.2 (Set.notMem_empty _)).trans
      (typeA2_mutate _ _)
  have s4 : (seedAt typeA2 [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩,
      ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 = typeA2 :=
    (seedAt_cons_of_eq typeA2 typeA2Op _ _ s3 (Set.notMem_empty _)).trans (typeA2Op_mutate _ _)
  exact ⟨s3, s4, (seedAt_cons_of_eq typeA2 typeA2 _ _ s4 (Set.notMem_empty _)).trans
    (typeA2_mutate _ _)⟩

/-- The pentagon.  Type `A₂`, the path along the edges labelled `0, 1, 0, 1, 0`: the cluster
`X`-coordinates of the vertex reached are the coordinates of the root with the two vertices of
the seed exchanged, where no denominator on the way vanishes.  So the composite of the five
mutation maps is the isomorphism of the seed tori that exchanges the vertices. -/
theorem xCoordinates_typeA2_pentagon (x : Fin 2 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (h2 : 1 + x 0 ≠ 0) (h3 : 1 + x 1 ≠ 0) (h4 : 1 + x 1 + x 0 * x 1 ≠ 0) :
    xCoordinates typeA2 x [⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩,
        ⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩] =
      relabelPoint (Equiv.swap 0 1) x := by
  rw [← xMutation_pentagon x h0 h1 h2 h3 h4]
  show IsSeedTorusMap.xMutation (seedAt typeA2 [⟨1, Set.notMem_empty _⟩,
      ⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 0
    (IsSeedTorusMap.xMutation (seedAt typeA2 [⟨0, Set.notMem_empty _⟩,
      ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩]).1 1
      (IsSeedTorusMap.xMutation (seedAt typeA2 [⟨1, Set.notMem_empty _⟩,
        ⟨0, Set.notMem_empty _⟩]).1 0
        (IsSeedTorusMap.xMutation (seedAt typeA2 [⟨0, Set.notMem_empty _⟩]).1 1
          (IsSeedTorusMap.xMutation typeA2 0 x)))) = _
  rw [seedAt_typeA2.1, seedAt_typeA2.2, seedAt_typeA2_pentagon.1, seedAt_typeA2_pentagon.2.1]

end Pentagon

section Examples

/-- The inverse of a coordinate of the torus is the character of the opposite basis vector. -/
theorem inv_coordinate (i : I) :
    (torus.coordinate i)⁻¹ =
      algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField
        (AddMonoidAlgebra.single (-Pi.single i 1) 1) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [torus.coordinate, ← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
    ← AddMonoidAlgebra.one_def, map_one]

/-- A seed all of whose vertices are frozen: the cluster `A`-scheme is the seed torus. -/
theorem isIso_chart_root_of_frozen_fst (s : CoordinateSeed I) (h : ∀ k, k ∈ s.frozen)
    {X : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path) X ι) :
    IsIso (ι (TreeVertex.root s)) :=
  IsTorusGluing.isIso_of_forall_ringEquiv hg (fun _ => RingEquiv.refl _) fun v i => by
    rw [treeVertex_eq_root_of_frozen s h v]
    rfl

/-- A seed all of whose vertices are frozen: the cluster `X`-scheme is the seed torus. -/
theorem isIso_chart_root_of_frozen_snd (s : CoordinateSeed I) (h : ∀ k, k ∈ s.frozen)
    {X : Scheme.{0}} {ι : TreeVertex s → (torus I ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path) X ι) :
    IsIso (ι (TreeVertex.root s)) :=
  IsTorusGluing.isIso_of_forall_ringEquiv hg (fun _ => RingEquiv.refl _) fun v i => by
    rw [treeVertex_eq_root_of_frozen s h v]
    rfl

/-- Type `A₁`: in a scheme glued from the two seed `X`-tori along `X ↦ 1 / X`, an automorphism
of the torus, the torus of the root is the whole scheme. -/
theorem isIso_chart_root_typeA1_snd {X : Scheme.{0}}
    {ι : TreeVertex typeA1 → (torus (Fin 1) ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root typeA1)
      (fun v => xCoordinates typeA1 torus.coordinate v.path) X ι) :
    IsIso (ι (TreeVertex.root typeA1)) := by
  classical
  refine IsTorusGluing.isIso_of_forall_ringEquiv hg (fun v => if v.path = [] then RingEquiv.refl _
    else (AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg (Fin 1 → ℤ))).toRingEquiv)
    fun v i => ?_
  rcases treeVertex_typeA1 v with hv | hv
  · simp only [hv, if_true]
    rfl
  · have hne : v.path ≠ [] := by
      rw [hv]
      exact List.cons_ne_nil _ _
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [hv, xCoordinates_typeA1, inv_coordinate]
    rw [if_neg (by simp)]
    simp

/-- Type `A₁`: the cluster `X`-scheme is the torus `G_m`. -/
theorem nonempty_torus_iso_clusterSchemes_typeA1_snd :
    Nonempty (torus (Fin 1) ≅ (clusterSchemes typeA1).2) := by
  obtain ⟨ι, hg⟩ := exists_isTorusGluing_clusterSchemes_snd typeA1
  have := isIso_chart_root_typeA1_snd hg
  exact ⟨asIso (ι (TreeVertex.root typeA1))⟩

/-- Type `A₁`: in a scheme glued from the two seed `A`-tori along `A ↦ 2 / A`, the torus of the
root is not the whole scheme. -/
theorem not_isIso_chart_root_typeA1_fst {X : Scheme.{0}}
    {ι : TreeVertex typeA1 → (torus (Fin 1) ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root typeA1)
      (fun v => aCoordinates typeA1 torus.coordinate v.path) X ι) :
    ¬ IsIso (ι (TreeVertex.root typeA1)) :=
  IsTorusGluing.not_isIso_of_coordinate_eq_two_div
    (v := ⟨[⟨0, Set.notMem_empty _⟩], List.isChain_singleton _⟩) hg (by
      show aCoordinates typeA1 torus.coordinate [⟨0, Set.notMem_empty _⟩] 0 = _
      rw [aCoordinates_typeA1, one_add_one_eq_two])

/-- Type `A₁`: the cluster `A`-scheme is not the torus `G_m`, unlike the cluster `X`-scheme: its
two tori have no common point over the prime `2`, so its fibre there is not irreducible. -/
theorem not_nonempty_iso_torus_clusterSchemes_typeA1_fst :
    ¬ Nonempty ((clusterSchemes typeA1).1 ≅ torus (Fin 1)) := by
  obtain ⟨ι, hg⟩ := exists_isTorusGluing_clusterSchemes_fst typeA1
  exact IsTorusGluing.not_nonempty_iso_torus_of_coordinate_eq_two_div
    (v := ⟨[⟨0, Set.notMem_empty _⟩], List.isChain_singleton _⟩) hg (by
      show aCoordinates typeA1 torus.coordinate [⟨0, Set.notMem_empty _⟩] 0 = _
      rw [aCoordinates_typeA1, one_add_one_eq_two])

/-- Type `A₁`: the torus with the identity charts is not glued from the seed `A`-tori. -/
theorem not_isTorusGluing_id_typeA1_fst :
    ¬ IsTorusGluing (TreeVertex.root typeA1)
      (fun v => aCoordinates typeA1 torus.coordinate v.path) (torus (Fin 1)) (fun _ => 𝟙 _) :=
  fun h => not_isIso_chart_root_typeA1_fst h (inferInstanceAs (IsIso (𝟙 (torus (Fin 1)))))

/-- Type `A₁`: the torus with the identity charts is not glued from the seed `X`-tori: the
chart of the second vertex is not the identity, because `X` is not `1 / X`. -/
theorem not_isTorusGluing_id_typeA1_snd :
    ¬ IsTorusGluing (TreeVertex.root typeA1)
      (fun v => xCoordinates typeA1 torus.coordinate v.path) (torus (Fin 1)) (fun _ => 𝟙 _) := by
  rintro ⟨_, _, -, hcoord, -⟩
  obtain ⟨F, h1, h2⟩ := hcoord ⟨[⟨0, Set.notMem_empty _⟩], List.isChain_singleton _⟩ 0
  have h3 : torus.coordinate (0 : Fin 1) = (torus.coordinate (0 : Fin 1))⁻¹ :=
    h1.symm.trans (h2.trans (congrFun (xCoordinates_typeA1 torus.coordinate) 0))
  rw [inv_coordinate, torus.coordinate] at h3
  have h4 := MonomialGluing.isFractionRing_laurentInt (Λ := Fin 1 → ℤ)
  have h5 := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ))
    (IsFractionRing.injective _ _ h3)
  have h6 := congrFun h5 0
  simp at h6

/-- The vertex of the tree of the seed of type `A₂` at the end of the path from the root along
the edges labelled `0` and then `1`. -/
def oneZeroVertex : TreeVertex typeA2 :=
  ⟨[⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩], by
    simp only [List.isChain_cons_cons, List.isChain_singleton, ne_eq, and_true]
    decide⟩

/-- Type `A₂`, a value of the gluing: in a scheme glued from the seed `X`-tori of the vertices
of the tree, the coordinate `X₁` of the torus of the vertex at the end of the path along the
edges labelled `0` and then `1` is, on the torus of the root, the rational function
`1 / (X₁ (1 + X₀))`. -/
theorem exists_functionField_oneZeroVertex {X : Scheme.{0}}
    {ι : TreeVertex typeA2 → (torus (Fin 2) ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root typeA2)
      (fun v => xCoordinates typeA2 torus.coordinate v.path) X ι) :
    ∃ (_ : IsIntegral X) (_ : ∀ v, IsOpenImmersion (ι v)) (F : X.functionField),
      (ι oneZeroVertex).functionFieldPullback.hom F = torus.coordinate 1 ∧
        (ι (TreeVertex.root typeA2)).functionFieldPullback.hom F =
          (torus.coordinate 1 * (1 + torus.coordinate 0))⁻¹ := by
  obtain ⟨hX, hι, -, hcoord, -⟩ := hg
  obtain ⟨F, h1, h2⟩ := hcoord oneZeroVertex 1
  refine ⟨hX, hι, F, h1, h2.trans ?_⟩
  show xCoordinates typeA2 torus.coordinate
    [⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩] 1 = _
  rw [xCoordinates_typeA2_one_zero]
  rfl

/-- The vertex of the tree of the seed of type `A₂` at the end of the path from the root along
the edges labelled `0, 1, 0, 1, 0`. -/
def pentagonVertex : TreeVertex typeA2 :=
  ⟨[⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩,
    ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩], by
    simp only [List.isChain_cons_cons, List.isChain_singleton, ne_eq, and_true]
    decide⟩

/-- The automorphism of the ring of Laurent polynomials in two coordinates that exchanges the
coordinates. -/
noncomputable def swapLaurent :
    AddMonoidAlgebra ℤ (Fin 2 → ℤ) ≃+* AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  (AddMonoidAlgebra.domCongr ℤ ℤ
    (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1)).toAddEquiv).toRingEquiv

/-- The exchange of the coordinates sends the coordinate `i` to the other coordinate. -/
theorem swapLaurent_single (i : Fin 2) :
    swapLaurent (AddMonoidAlgebra.single (Pi.single i 1) 1) =
      AddMonoidAlgebra.single (Pi.single (Equiv.swap 0 1 i) 1) 1 := by
  have h : LinearMap.funLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1) (Pi.single i 1) =
      Pi.single (Equiv.swap 0 1 i) 1 := by
    funext j
    rw [LinearMap.funLeft_apply, Pi.single_apply, Pi.single_apply]
    exact if_congr Equiv.swap_apply_eq_iff rfl rfl
  unfold swapLaurent
  simp [h]

/-- The pentagon in the cluster `X`-scheme.  Type `A₂`: in a scheme glued from the seed
`X`-tori of the vertices of the tree, the torus of the vertex at the end of the path along the
edges labelled `0, 1, 0, 1, 0` is the torus of the root with the two coordinates exchanged: its
chart is the chart of the root composed with the automorphism of the torus that exchanges the
coordinates.  So the gluing identifies the tori of two different vertices of the tree. -/
theorem chart_pentagonVertex {X : Scheme.{0}} {ι : TreeVertex typeA2 → (torus (Fin 2) ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root typeA2)
      (fun v => xCoordinates typeA2 torus.coordinate v.path) X ι) :
    ι pentagonVertex = Spec.map (CommRingCat.ofHom (swapLaurent.symm :
      AddMonoidAlgebra ℤ (Fin 2 → ℤ) →+* AddMonoidAlgebra ℤ (Fin 2 → ℤ))) ≫
        ι (TreeVertex.root typeA2) := by
  refine hg.eq_specMap_comp_of_ringEquiv pentagonVertex swapLaurent fun i => ?_
  have hinj := IsFractionRing.injective (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (torus (Fin 2)).functionField
  have hne {p : AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (hp : p ≠ 0) :
      algebraMap (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (torus (Fin 2)).functionField p ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hp
  have hsum :
      (Pi.single (0 : Fin 2) (1 : ℤ) + Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ 0 :=
    fun h => by simpa using congrFun h 0
  have h0 : torus.coordinate (0 : Fin 2) ≠ 0 := hne (by simp)
  have h1 : torus.coordinate (1 : Fin 2) ≠ 0 := hne (by simp)
  have h2 : 1 + torus.coordinate (0 : Fin 2) ≠ 0 := by
    rw [torus.coordinate, ← map_one (algebraMap (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
      (torus (Fin 2)).functionField), ← map_add]
    refine hne fun h => ?_
    have h' := congrArg (fun p : AddMonoidAlgebra ℤ (Fin 2 → ℤ) => p.coeff 0) h
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
      at h'
  have h3 : 1 + torus.coordinate (1 : Fin 2) ≠ 0 := by
    rw [torus.coordinate, ← map_one (algebraMap (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
      (torus (Fin 2)).functionField), ← map_add]
    refine hne fun h => ?_
    have h' := congrArg (fun p : AddMonoidAlgebra ℤ (Fin 2 → ℤ) => p.coeff 0) h
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
      at h'
  have h4 : 1 + torus.coordinate (1 : Fin 2) +
      torus.coordinate (0 : Fin 2) * torus.coordinate (1 : Fin 2) ≠ 0 := by
    rw [torus.coordinate, torus.coordinate,
      ← map_one (algebraMap (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (torus (Fin 2)).functionField),
      ← map_mul, ← map_add, ← map_add]
    refine hne fun h => ?_
    have h' := congrArg (fun p : AddMonoidAlgebra ℤ (Fin 2 → ℤ) => p.coeff 0) h
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.single_mul_single, hsum] at h'
  show xCoordinates typeA2 torus.coordinate
    [⟨0, Set.notMem_empty _⟩, ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩,
      ⟨1, Set.notMem_empty _⟩, ⟨0, Set.notMem_empty _⟩] i = _
  rw [xCoordinates_typeA2_pentagon torus.coordinate h0 h1 h2 h3 h4, swapLaurent_single]
  rfl

/-- The pentagon in the cluster `X`-scheme, on points.  Type `A₂`: in a scheme glued from the
seed `X`-tori of the vertices of the tree, the torus of the vertex at the end of the path along
the edges labelled `0, 1, 0, 1, 0` and the torus of the root are the same open subset. -/
theorem range_chart_pentagonVertex {X : Scheme.{0}}
    {ι : TreeVertex typeA2 → (torus (Fin 2) ⟶ X)}
    (hg : IsTorusGluing (TreeVertex.root typeA2)
      (fun v => xCoordinates typeA2 torus.coordinate v.path) X ι) :
    Set.range (ι pentagonVertex) = Set.range (ι (TreeVertex.root typeA2)) := by
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (swapLaurent.symm :
      AddMonoidAlgebra ℤ (Fin 2 → ℤ) →+* AddMonoidAlgebra ℤ (Fin 2 → ℤ)))) := by
    have : IsIso (CommRingCat.ofHom (swapLaurent.symm :
        AddMonoidAlgebra ℤ (Fin 2 → ℤ) →+* AddMonoidAlgebra ℤ (Fin 2 → ℤ))) :=
      (RingEquiv.toCommRingCatIso swapLaurent.symm).isIso_hom
    infer_instance
  rw [chart_pentagonVertex hg]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (Spec.map (CommRingCat.ofHom (swapLaurent.symm :
      AddMonoidAlgebra ℤ (Fin 2 → ℤ) →+* AddMonoidAlgebra ℤ (Fin 2 → ℤ)))).surjective y
    exact ⟨z, rfl⟩

/-- The cluster `X`-scheme of the seed of type `A₂` at a vertex two edges from the root: it has
charts, glued in the required way, and a rational function that is the coordinate `X₁` on the
torus of the vertex at the end of the path along the edges labelled `0` and then `1`, and is
`1 / (X₁ (1 + X₀))` on the torus of the root. -/
theorem exists_functionField_oneZeroVertex_clusterSchemes_typeA2_snd :
    ∃ (ι : TreeVertex typeA2 → (torus (Fin 2) ⟶ (clusterSchemes typeA2).2))
      (_ : IsIntegral (clusterSchemes typeA2).2) (_ : ∀ v, IsOpenImmersion (ι v))
      (F : (clusterSchemes typeA2).2.functionField),
      (ι oneZeroVertex).functionFieldPullback.hom F = torus.coordinate 1 ∧
        (ι (TreeVertex.root typeA2)).functionFieldPullback.hom F =
          (torus.coordinate 1 * (1 + torus.coordinate 0))⁻¹ := by
  obtain ⟨ι, hg⟩ := exists_isTorusGluing_clusterSchemes_snd typeA2
  exact ⟨ι, exists_functionField_oneZeroVertex hg⟩

/-- The pentagon in the cluster `X`-scheme of the seed of type `A₂`: it has charts, glued in the
required way, for which the chart of the vertex at the end of the path along the edges labelled
`0, 1, 0, 1, 0` is the chart of the root composed with the exchange of the two coordinates. -/
theorem exists_chart_pentagonVertex_clusterSchemes_typeA2_snd :
    ∃ ι : TreeVertex typeA2 → (torus (Fin 2) ⟶ (clusterSchemes typeA2).2),
      IsTorusGluing (TreeVertex.root typeA2)
          (fun v => xCoordinates typeA2 torus.coordinate v.path) (clusterSchemes typeA2).2 ι ∧
        ι pentagonVertex = Spec.map (CommRingCat.ofHom (swapLaurent.symm :
          AddMonoidAlgebra ℤ (Fin 2 → ℤ) →+* AddMonoidAlgebra ℤ (Fin 2 → ℤ))) ≫
            ι (TreeVertex.root typeA2) := by
  obtain ⟨ι, hg⟩ := exists_isTorusGluing_clusterSchemes_snd typeA2
  exact ⟨ι, hg, chart_pentagonVertex hg⟩

end Examples

end Cluster.ClusterSchemesSanity
