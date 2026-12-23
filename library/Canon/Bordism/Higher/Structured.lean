import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Bordisms with a tangential structure

For a real vector bundle `E` over a space `X`, with model fibre `F`, this file defines the
`d`-uple simplicial space of `n`-dimensional bordisms with an `(X, E)`-structure embedded in
`ℝ^∞ × ℝ^d`, following Calaque and Scheimbauer and Lurie, and the `Γ`-object that encodes the
disjoint union of such bordisms.

The structured simplices of `Canon.Bordism.Higher.StrSimplex` are carried along the maps of
extended simplices and along the simplicial operators in the cut directions: the underlying
family of bordisms is moved as in the space of embedded bordisms, and the `(X, E)`-structure is
restricted to the new total space.  As for plain embedded bordisms, the spaces of structured
bordisms embedded in `ℝ^r × ℝ^d` form an increasing chain as `r` grows, and the space of
structured bordisms is the union of the chain.  A structured simplex embedded in `ℝ^r × ℝ^d` is
recorded inside `ℝ^∞` by the graph of its structure map: the set of triples of a point of the
manifold, a vertical tangent vector at that point and the image of the vector in the total space
of the bundle.  The graph determines the manifold, the map to `X` and the isomorphism of bundles.

Tuples of pairwise disjoint structured bordisms with common intervals form a functor from Segal's
category `Γ` to `d`-uple simplicial spaces: a pointed map sends a tuple to the tuple of the
unions over its fibres, each union carrying the structures of its pieces.

## Main definitions

* `HigherBord.StrSimplex.spatial f`, `HigherBord.StrSimplex.reindex g`: the two kinds of structure
  maps of structured simplices.
* `HigherBord.GraphInf F E d l`: the space containing the graphs.
* `HigherBord.StrSimplex.graphInf σ`: the graph in `ℝ^∞` of a structured simplex.
* `HigherBord.StableStrSimplex F E n d k l`: the simplices of the union over `r`.
* `HigherBord.PBordStr F E n d`: the `d`-uple simplicial space of structured bordisms embedded in
  `ℝ^∞ × ℝ^d`.
* `HigherBord.PBordStr.forget F E n d`: the forgetful map to `HigherBord.PBord n d`.
* `HigherBord.StableStrTuple F E n d m k l`: the simplices of the value at `⟨m⟩` of the
  `Γ`-object.
* `HigherBord.StableStrTuple.gamma f`: the action of a pointed map `f` by unions.
* `HigherBord.PBordStrGamma F E n d`: the functor from `Γ` to `d`-uple simplicial spaces.
* `HigherBord.PBordStrGamma.forget F E n d`: the forgetful map to `HigherBord.PBordGamma n d`.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

section StructureMaps

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

namespace StrSimplex

/-- The spatial structure map of structured simplices induced by a map `f` of vertex sets: the
family of bordisms is pulled back along the induced map of extended simplices, and the structure
at a point of the new family is the structure at its image in the old one; the vertical tangent
spaces at the two points are the same subspace of `ℝ^r × ℝ^d`. -/
noncomputable def spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : StrSimplex F E r n d k l) :
    StrSimplex F E r n d k m :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.spatial f)
    (fun x => σ.base ⟨Total.map f x.1, x.2⟩)
    (σ.continuous_base.comp
      (Continuous.subtype_mk ((Total.continuous_map f).comp continuous_subtype_val) _))
    (fun x => (LinearEquiv.ofEq _ _ (σ.toPBordSimplex.verticalSpace_spatial f x.1 x.2)).trans
      (σ.triv ⟨Total.map f x.1, x.2⟩))
    (by
      let φ : verticalBundle (σ.toPBordSimplex.spatial f).M → verticalBundle σ.M :=
        fun p => ⟨(Total.map f p.1.1, p.1.2), p.2.1,
          (σ.toPBordSimplex.verticalSpace_spatial f p.1.1 p.2.1) ▸ p.2.2⟩
      have hφ : Continuous φ := by
        apply Continuous.subtype_mk
        exact ((Total.continuous_map f).comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      exact σ.continuous_triv.comp hφ)

/-- The simplicial structure map of structured simplices induced by monotone maps `g i` of the
index sets of the intervals: the family of bordisms is cut down to the box spanned by the selected
intervals, and the structure is restricted to the part that remains. -/
noncomputable def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : StrSimplex F E r n d k l) : StrSimplex F E r n d k' l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.reindex g)
    (fun x => σ.base ⟨x.1, x.2.1⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun x => (LinearEquiv.ofEq _ _
      (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) x.2.2)).trans
        (σ.triv ⟨x.1, x.2.1⟩))
    (by
      let φ : verticalBundle (σ.toPBordSimplex.reindex g).M → verticalBundle σ.M :=
        fun p => ⟨p.1, p.2.1.1,
          (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) p.2.1.2) ▸ p.2.2⟩
      have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
      exact σ.continuous_triv.comp hφ)

/-- The total map of a pulled back structured simplex is the total map of the original one at the
image point. -/
theorem spatial_total (f : Fin (m + 1) → Fin (l + 1)) (σ : StrSimplex F E r n d k l)
    (q : verticalBundle (σ.spatial f).M) :
    (σ.spatial f).total q = σ.total ⟨(Total.map f q.1.1, q.1.2), q.2.1,
      (σ.toPBordSimplex.verticalSpace_spatial f q.1.1 q.2.1) ▸ q.2.2⟩ := rfl

/-- The total map of a structured simplex cut down to a smaller box is the restriction of the
total map of the original one. -/
theorem reindex_total (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : StrSimplex F E r n d k l) (q : verticalBundle (σ.reindex g).M) :
    (σ.reindex g).total q = σ.total ⟨q.1, q.2.1.1,
      (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) q.2.1.2) ▸ q.2.2⟩ := rfl

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (σ : StrSimplex F E r n d k l) : σ.spatial id = σ := by
  refine ext_total (PBordSimplex.spatial_id _) fun q hq hq' => ?_
  rw [spatial_total]
  exact σ.total_congr (by simp [Total.map_id])

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : StrSimplex F E r n d k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f := by
  refine ext_total (PBordSimplex.spatial_comp _ _ _) fun q hq hq' => ?_
  rw [spatial_total, spatial_total, spatial_total]
  exact σ.total_congr (by simp [Total.map_comp])

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : StrSimplex F E r n d k l) : σ.reindex (fun _ => OrderHom.id) = σ := by
  refine ext_total (PBordSimplex.reindex_id _) fun q hq hq' => ?_
  rw [reindex_total]

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : StrSimplex F E r n d k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) := by
  refine ext_total (PBordSimplex.reindex_comp _ _ _) fun q hq hq' => ?_
  rw [reindex_total, reindex_total, reindex_total]

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (σ : StrSimplex F E r n d k l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g := by
  refine ext_total (PBordSimplex.spatial_reindex _ _ _) fun q hq hq' => ?_
  rw [spatial_total, reindex_total, reindex_total, spatial_total]

end StrSimplex

end StructureMaps

section Stable

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

section Graph

variable {X : Type} (F : Type) (E : X → Type)

/-- The space containing the graphs of structured simplices embedded in `ℝ^∞ × ℝ^d`: triples of
a point of `ℝ^∞ × ℝ^d × |Δ^l|_e`, a vector of `ℝ^∞ × ℝ^d` and a point of the total space of the
bundle `E`. -/
abbrev GraphInf (d l : ℕ) : Type :=
  (TotalInf d l × ((ℕ → ℝ) × (Fin d → ℝ))) × TotalSpace F E

variable {F E}

/-- The map of graph spaces induced by a map `f` of vertex sets: it moves the point of
`ℝ^∞ × ℝ^d × |Δ^m|_e` and keeps the vector and the point of the total space. -/
def GraphInf.map (f : Fin (m + 1) → Fin (l + 1)) (z : GraphInf F E d m) : GraphInf F E d l :=
  ((TotalInf.map f z.1.1, z.1.2), z.2)

/-- The map of graph spaces induced by the identity is the identity. -/
theorem GraphInf.map_id (z : GraphInf F E d l) :
    GraphInf.map (id : Fin (l + 1) → Fin (l + 1)) z = z := by
  obtain ⟨⟨⟨v, t, s⟩, a⟩, e⟩ := z
  simp [GraphInf.map, TotalInf.map, ExtSimplex.map_id]

/-- The map of graph spaces induced by a composite is the composite. -/
theorem GraphInf.map_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l' + 1)) (z : GraphInf F E d m) :
    GraphInf.map (g ∘ f) z = GraphInf.map g (GraphInf.map f z) := by
  obtain ⟨⟨⟨v, t, s⟩, a⟩, e⟩ := z
  simp [GraphInf.map, TotalInf.map, ExtSimplex.map_comp]

end Graph

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The graph in `ℝ^∞` of a structured simplex embedded in `ℝ^r × ℝ^d`: the triples of a point
`x` of the manifold, a vertical tangent vector `u` at `x` and the image of `u` in the total space
of the bundle, where `x` and `u` are moved to `ℝ^∞` by extending vectors of `ℝ^r` by zero. -/
noncomputable def StrSimplex.graphInf (σ : StrSimplex F E r n d k l) : Set (GraphInf F E d l) :=
  Set.range fun q : verticalBundle σ.M =>
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q)

/-- The graph of a pulled back structured simplex is the preimage of the graph. -/
theorem StrSimplex.graphInf_spatial (f : Fin (m + 1) → Fin (l + 1))
    (σ : StrSimplex F E r n d k l) :
    (σ.spatial f).graphInf = GraphInf.map f ⁻¹' σ.graphInf := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨(Total.map f q.1.1, q.1.2), q.2.1,
      (σ.toPBordSimplex.verticalSpace_spatial f q.1.1 q.2.1) ▸ q.2.2⟩, rfl⟩
  · rintro ⟨q', hq'⟩
    have h1 : q'.1.1.toInf = TotalInf.map f z.1.1 := congrArg (fun y => y.1.1) hq'
    have h2 : (extendZero r q'.1.2.1, q'.1.2.2) = z.1.2 := congrArg (fun y => y.1.2) hq'
    have h3 : σ.total q' = z.2 := congrArg Prod.snd hq'
    have hx : Total.map f (q'.1.1.1, z.1.1.2) = q'.1.1 := by
      have h4 : q'.1.1.2 = (TotalInf.map f z.1.1).2 := congrArg Prod.snd h1
      exact Prod.ext rfl h4.symm
    have hxM : Total.map f (q'.1.1.1, z.1.1.2) ∈ σ.M := hx ▸ q'.2.1
    have hv : q'.1.2 ∈ verticalSpace (Total.map f ⁻¹' σ.M) (q'.1.1.1, z.1.1.2) := by
      rw [σ.toPBordSimplex.verticalSpace_spatial f _ hxM, hx]
      exact q'.2.2
    refine ⟨⟨((q'.1.1.1, z.1.1.2), q'.1.2), hxM, hv⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ h2) ?_
    · have h5 : extendZero r q'.1.1.1 = z.1.1.1 := congrArg Prod.fst h1
      exact Prod.ext h5 rfl
    · rw [← h3]
      change (σ.spatial f).total _ = _
      rw [StrSimplex.spatial_total]
      exact σ.total_congr (Prod.ext hx rfl)

/-- The graph of a structured simplex cut down to a smaller box is the part of the graph over
that box. -/
theorem StrSimplex.graphInf_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : StrSimplex F E r n d k l) :
    (σ.reindex g).graphInf =
      σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q.1, q.2.1.1,
      (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) q.2.1.2) ▸ q.2.2⟩, rfl⟩,
      q.2.1.2⟩
  · rintro ⟨⟨q', rfl⟩, hbox⟩
    have hbox' : q'.1.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i) := hbox
    exact ⟨⟨q'.1, ⟨q'.2.1, hbox'⟩,
      (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) hbox') ▸ q'.2.2⟩, rfl⟩

/-- The points of `ℝ^∞ × ℝ^d × |Δ^l|_e` under the graph of a structured simplex are the points
of its manifold. -/
theorem StrSimplex.image_graphInf (σ : StrSimplex F E r n d k l) :
    (fun z : GraphInf F E d l => z.1.1) '' σ.graphInf = Total.toInf '' σ.M := by
  ext y
  constructor
  · rintro ⟨z, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1.1, q.2.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩

/-- A finite family of structured simplices with the same intervals and pairwise disjoint
manifolds has a union whose graph is the union of the graphs. -/
theorem StrSimplex.exists_iUnion_graphInf {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → StrSimplex F E r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = I ∧ τ.graphInf = ⋃ β, (σ β).graphInf := by
  obtain ⟨τ, hτI, hτM, htot⟩ := StrSimplex.exists_iUnion I σ hI hdisj
  have hvert : ∀ (β : ι) (x : Total r d l), x ∈ (σ β).M →
      verticalSpace τ.M x = verticalSpace (σ β).M x := fun β x hx => by
    rw [hτM]
    exact PBordSimplex.verticalSpace_iUnion I (fun β => (σ β).toPBordSimplex) hI hdisj β x hx
  refine ⟨τ, hτI, ?_⟩
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q, rfl⟩
    have hqM : q.1.1 ∈ ⋃ β, (σ β).M := by
      rw [← hτM]
      exact q.2.1
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hqM
    refine ⟨β, ⟨⟨q.1, hβ, (hvert β q.1.1 hβ) ▸ q.2.2⟩, ?_⟩⟩
    refine Prod.ext rfl ?_
    exact (htot β ⟨q.1, hβ, (hvert β q.1.1 hβ) ▸ q.2.2⟩ q.2).symm
  · rintro ⟨β, q, rfl⟩
    have hqM : q.1.1 ∈ τ.M := by
      rw [hτM]
      exact Set.mem_iUnion.2 ⟨β, q.2.1⟩
    have hq : q.1 ∈ verticalBundle τ.M := ⟨hqM, (hvert β q.1.1 q.2.1).symm ▸ q.2.2⟩
    refine ⟨⟨q.1, hq⟩, ?_⟩
    refine Prod.ext rfl ?_
    exact htot β q hq

variable (F E) in
/-- An `l`-simplex of the level `k` of the space of `n`-dimensional bordisms with an
`(X, E)`-structure embedded in `ℝ^∞ × ℝ^d`: intervals `I` and a subset `G` of the graph space
which, for some `r`, is the graph of an `l`-simplex of the level `k` of the space of structured
bordisms embedded in `ℝ^r × ℝ^d` with the intervals `I`. -/
def StableStrSimplex (n d : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × Set (GraphInf F E d l) //
    ∃ (r : ℕ) (σ : StrSimplex F E r n d k l), σ.I = p.1 ∧ σ.graphInf = p.2}

namespace StableStrSimplex

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and the graph is replaced by its preimage. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (p : StableStrSimplex F E n d k l) :
    StableStrSimplex F E n d k m :=
  ⟨(fun i => (p.1.1 i).spatial f, GraphInf.map f ⁻¹' p.1.2), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    refine ⟨r, σ.spatial f, ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hG]
      exact σ.graphInf_spatial f⟩

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and the
graph is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrSimplex F E n d k l) :
    StableStrSimplex F E n d k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      p.1.2 ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    refine ⟨r, σ.reindex g, ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hG, ← hI]
      exact σ.graphInf_reindex g⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : StableStrSimplex F E n d k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  ext z
  change GraphInf.map id z ∈ p.1.2 ↔ z ∈ p.1.2
  rw [GraphInf.map_id]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (p : StableStrSimplex F E n d k l') : p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  ext z
  change GraphInf.map (g ∘ f) z ∈ p.1.2 ↔ GraphInf.map g (GraphInf.map f z) ∈ p.1.2
  rw [GraphInf.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : StableStrSimplex F E n d k l) : p.reindex (fun _ => OrderHom.id) = p := by
  obtain ⟨r, σ, hI, hG⟩ := p.2
  refine Subtype.ext (Prod.ext rfl ?_)
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [← hG] at h
  obtain ⟨q, rfl⟩ := h
  exact hI ▸ σ.subset_box q.1.1 q.2.1

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : StableStrSimplex F E n d k l) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  ext z
  constructor
  · rintro ⟨⟨hz, -⟩, hbox⟩
    exact ⟨hz, hbox⟩
  · rintro ⟨hz, hbox⟩
    exact ⟨⟨hz, boxFamily_reindex_subset (fun i => (p.1.1 i).reindex (g i)) h hbox⟩, hbox⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrSimplex F E n d k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The simplex of the space of bordisms embedded in `ℝ^∞ × ℝ^d` under a structured one: the
intervals, and the set of points under the graph. -/
def forget (p : StableStrSimplex F E n d k l) : StablePBordSimplex n d k l :=
  ⟨(p.1.1, (fun z : GraphInf F E d l => z.1.1) '' p.1.2), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    exact ⟨r, σ.toPBordSimplex, hI, by rw [← hG]; exact σ.image_graphInf.symm⟩⟩

/-- Forgetting the structure commutes with the spatial structure maps. -/
theorem forget_spatial (f : Fin (m + 1) → Fin (l + 1)) (p : StableStrSimplex F E n d k l) :
    (p.spatial f).forget = p.forget.spatial f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨GraphInf.map f z, hz, rfl⟩
  · rintro ⟨z', hz', hzy⟩
    refine ⟨((y, z'.1.2), z'.2), ?_, rfl⟩
    have : GraphInf.map f ((y, z'.1.2), z'.2) = z' := by
      change ((TotalInf.map f y, z'.1.2), z'.2) = z'
      rw [← hzy]
    exact this ▸ hz'

/-- Forgetting the structure commutes with the simplicial structure maps. -/
theorem forget_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrSimplex F E n d k l) : (p.reindex g).forget = p.forget.reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hbox⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hbox⟩
  · rintro ⟨⟨z, hz, rfl⟩, hbox⟩
    exact ⟨z, ⟨hz, hbox⟩, rfl⟩

end StableStrSimplex

variable (F E)

/-- The colimit, over the finite-dimensional subspaces `V` of `ℝ^∞`, of the `d`-uple simplicial
spaces of `n`-dimensional bordisms with an `(X, E)`-structure embedded in `V × ℝ^d`, for a real
vector bundle `E` with model fibre `F` over a topological space `X`; it is formed as the union
over the subspaces `V = ℝ^r`.  The number `d` of simplicial directions is a parameter, as for the
spaces of bordisms without structure; for `d = n` this is the `n`-fold simplicial space whose
completion is the `(∞, n)`-category of `(X, E)`-structured bordisms.  An `l`-simplex of its level
`(k_1, …, k_d)` is a family over `|Δ^l|_e` of bordisms embedded in `ℝ^r × ℝ^d` for some `r`, with
a continuous map to `X` and an isomorphism from the vertical tangent bundle to the pullback of
`E`, regarded inside `ℝ^∞` by extending vectors by zero.  The structure maps are those of the
spaces of structured bordisms embedded in `ℝ^r × ℝ^d`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: lurie-classification-tft-cobordism-hypothesis p.45
Convention: the source's homotopy colimit over the finite-dimensional V ⊂ ℝ^∞ (Definition 5.22, p.46) is formed as the union over the chain V = ℝ^r; a structured simplex is recorded in ℝ^∞ by the graph of its structure map; d simplicial directions as in Definition 6.1, the source's structured case being d = n. -/
def PBordStr (n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableStrSimplex F E n d (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StableStrSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact StableStrSimplex.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact StableStrSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (StableStrSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (StableStrSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact StableStrSimplex.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (StableStrSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The forgetful map from the `d`-uple simplicial space of bordisms with an `(X, E)`-structure
embedded in `ℝ^∞ × ℝ^d` to the `d`-uple simplicial space of bordisms embedded in `ℝ^∞ × ℝ^d`:
a structured simplex goes to its underlying family of bordisms with its intervals. -/
def PBordStr.forget (n d : ℕ) : PBordStr F E n d ⟶ PBord n d where
  app _ :=
    { app := fun _ => TypeCat.ofHom StableStrSimplex.forget
      naturality := fun _ _ f => by
        ext p : 3
        exact StableStrSimplex.forget_spatial f.unop.toOrderHom p }
  naturality _ _ g := by
    ext L p : 4
    exact StableStrSimplex.forget_reindex (fun i => (g.unop i).toOrderHom) p

end Stable

section Tuples

variable {r n d l m m' : ℕ} {k k' : Fin d → ℕ}
variable {X : Type} {F : Type} {E : X → Type}

variable (F E) in
/-- The set of points of `ℝ^∞ × ℝ^d × |Δ^l|_e` lying under a subset of the graph space; for the
graph of a structured simplex this is its manifold. -/
def GraphInf.support (G : Set (GraphInf F E d l)) : Set (TotalInf d l) :=
  (fun z : GraphInf F E d l => z.1.1) '' G

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- An `l`-simplex of the level `k` of the space of `m`-tuples of disjoint structured bordisms:
intervals `I` and subsets `G_1, …, G_m` of the graph space such that, for some `r` independent of
`β`, every `G_β` is the graph of an `l`-simplex of the level `k` of the space of structured
bordisms embedded in `ℝ^r × ℝ^d` with the intervals `I`, and such that the manifolds under the
`G_β` are pairwise disjoint. -/
def StableStrTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × (Fin m → Set (GraphInf F E d l)) //
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k l,
      σ.I = p.1 ∧ σ.graphInf = p.2 β) ∧
    Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (p.2 β))}

namespace StableStrTuple

/-- The restricted intervals and the preimages of the graphs of a tuple, under the map of extended
simplices induced by `f`, form a tuple again. -/
theorem spatial_property (f : Fin (m' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k m',
        σ.I = (fun i => (p.1.1 i).spatial f) ∧ σ.graphInf = GraphInf.map f ⁻¹' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (GraphInf.map f ⁻¹' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := h β
    refine ⟨σ.spatial f, ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hG]
      exact σ.graphInf_spatial f
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    refine Set.disjoint_left.1 (hdisj hββ') ⟨GraphInf.map f z, hz, rfl⟩
      ⟨GraphInf.map f z', hz', ?_⟩
    have hzz'' : z'.1.1 = z.1.1 := hzz'
    change TotalInf.map f z'.1.1 = TotalInf.map f z.1.1
    rw [hzz'']

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and each graph is replaced by its preimage. -/
def spatial (f : Fin (m' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m k m' :=
  ⟨(fun i => (p.1.1 i).spatial f, fun β => GraphInf.map f ⁻¹' p.1.2 β), spatial_property f p⟩

/-- The intervals selected along the monotone maps `g i` and the parts of the graphs of a tuple
over the box spanned by the selected intervals form a tuple again. -/
theorem reindex_property (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k' l,
        σ.I = (fun i => (p.1.1 i).reindex (g i)) ∧ σ.graphInf =
          p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E
        (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)})) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' =>
    (hdisj hββ').mono (Set.image_mono Set.inter_subset_left)
      (Set.image_mono Set.inter_subset_left)⟩
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨σ.reindex g, ?_, ?_⟩
  · rw [← hI]
    rfl
  · rw [← hG, ← hI]
    exact σ.graphInf_reindex g

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and each
graph is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}),
    reindex_property g p⟩

/-- The intervals of a tuple and the unions of its graphs over the fibres of a map `f` of
pointed sets form a tuple again. -/
theorem gamma_property (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ j : Fin m', ∃ σ : StrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun j : Fin m' =>
        GraphInf.support F E (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hσI hσG using h
  have hsupp : ∀ β, GraphInf.support F E (p.1.2 β) = Total.toInf '' (σ β).M := fun β => by
    rw [← hσG]
    exact (σ β).image_graphInf
  refine ⟨⟨r, fun j => ?_⟩, fun j j' hjj' => ?_⟩
  · obtain ⟨τ, hτI, hτG⟩ := StrSimplex.exists_iUnion_graphInf p.1.1
      (fun β : {β : Fin m // f β.succ = j.succ} => σ β.1) (fun β => hσI β.1)
      (fun β β' hββ' => Disjoint.of_image (f := Total.toInf) (by
        rw [← hsupp, ← hsupp]
        exact hdisj fun h => hββ' (Subtype.ext h)))
    refine ⟨τ, hτI, ?_⟩
    rw [hτG, Set.iUnion_subtype]
    exact Set.iUnion₂_congr fun β _ => hσG β
  · change Disjoint (GraphInf.support F E _) (GraphInf.support F E _)
    unfold GraphInf.support
    rw [Set.image_iUnion₂, Set.image_iUnion₂]
    refine Set.disjoint_iUnion₂_left.2 fun β hβ => Set.disjoint_iUnion₂_right.2 fun β' hβ' => ?_
    refine hdisj fun h => hjj' ?_
    subst h
    exact Fin.succ_injective _ (hβ.symm.trans hβ')

/-- The action of a map `f : ⟨m⟩ → ⟨m'⟩` of pointed sets on tuples of disjoint structured
bordisms: the intervals are kept, and the `j`-th entry of the new tuple is the union of the
entries `G_β` with `f β = j`, for `1 ≤ j ≤ m'`.  Entries sent to the base point are dropped.  The
entry index `β : Fin m` stands for the element `β + 1` of `⟨m⟩`. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m' k l :=
  ⟨(p.1.1, fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β), gamma_property f p⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : StableStrTuple F E n d m k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map id z ∈ p.1.2 β ↔ z ∈ p.1.2 β
  rw [GraphInf.map_id]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : StableStrTuple F E n d m k l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map (g ∘ f) z ∈ p.1.2 β ↔ GraphInf.map g (GraphInf.map f z) ∈ p.1.2 β
  rw [GraphInf.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : StableStrTuple F E n d m k l) : p.reindex (fun _ => OrderHom.id) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG] at h
  obtain ⟨q, rfl⟩ := h
  exact hI ▸ σ.subset_box q.1.1 q.2.1

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : StableStrTuple F E n d m k l) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  constructor
  · rintro ⟨⟨hz, -⟩, hbox⟩
    exact ⟨hz, hbox⟩
  · rintro ⟨hz, hbox⟩
    exact ⟨⟨hz, boxFamily_reindex_subset (fun i => (p.1.1 i).reindex (g i)) h hbox⟩, hbox⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m' + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrTuple F E n d m k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : StableStrTuple F E n d m k l) : p.gamma id = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, id, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hz⟩
    exact Fin.succ_injective _ hβ ▸ hz
  · intro hz
    exact ⟨j, rfl, hz⟩

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (p : StableStrTuple F E n d m k l) :
    p.gamma (g ∘ f) = (p.gamma f).gamma g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, Function.comp_apply, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hz⟩
    have hne : f β.succ ≠ 0 := by
      intro h0
      rw [h0, hg] at hβ
      exact (Fin.succ_ne_zero j).symm hβ
    obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hz⟩
  · rintro ⟨β', hβ', β, hβ, hz⟩
    exact ⟨β, by rw [hβ]; exact hβ', hz⟩

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) {l' : ℕ} (e : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n d m k l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrTuple F E n d m k l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

/-- The intervals of a tuple of structured bordisms and the manifolds under its graphs form a
tuple of disjoint bordisms. -/
theorem forget_property (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : PBordSimplex r n d k l,
        σ.I = p.1.1 ∧ Total.toInf '' σ.M = GraphInf.support F E (p.1.2 β)) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, hdisj⟩
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨σ.toPBordSimplex, hI, ?_⟩
  rw [← hG]
  exact σ.image_graphInf.symm

/-- The tuple of disjoint bordisms embedded in `ℝ^∞ × ℝ^d` under a tuple of structured ones: the
intervals, and the manifolds under the graphs. -/
def forget (p : StableStrTuple F E n d m k l) : StablePBordTuple n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.support F E (p.1.2 β)), forget_property p⟩

/-- Forgetting the structure commutes with the spatial structure maps. -/
theorem forget_spatial (f : Fin (m' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l) :
    (p.spatial f).forget = p.forget.spatial f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨GraphInf.map f z, hz, rfl⟩
  · rintro ⟨z', hz', hzy⟩
    refine ⟨((y, z'.1.2), z'.2), ?_, rfl⟩
    have : GraphInf.map f ((y, z'.1.2), z'.2) = z' := by
      change ((TotalInf.map f y, z'.1.2), z'.2) = z'
      rw [← hzy]
    exact this ▸ hz'

/-- Forgetting the structure commutes with the simplicial structure maps. -/
theorem forget_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) : (p.reindex g).forget = p.forget.reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hbox⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hbox⟩
  · rintro ⟨⟨z, hz, rfl⟩, hbox⟩
    exact ⟨z, ⟨hz, hbox⟩, rfl⟩

/-- Forgetting the structure commutes with the action of pointed maps. -/
theorem forget_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l) :
    (p.gamma f).forget = p.forget.gamma f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  change GraphInf.support F E (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β) =
    ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), GraphInf.support F E (p.1.2 β)
  unfold GraphInf.support
  rw [Set.image_iUnion₂]

end StableStrTuple

variable (F E)

/-- The `d`-uple simplicial space of `m`-tuples of pairwise disjoint `n`-dimensional bordisms
with an `(X, E)`-structure embedded in `ℝ^∞ × ℝ^d`, with common intervals; its structure maps act
on each entry as those of the space of structured bordisms. -/
def PBordStrTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableStrTuple F E n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StableStrTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact StableStrTuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact StableStrTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (StableStrTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (StableStrTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact StableStrTuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (StableStrTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The `Γ`-object of `n`-dimensional bordisms with an `(X, E)`-structure embedded in
`ℝ^∞ × ℝ^d`, which encodes their disjoint union.  Its value at `⟨m⟩` is the `d`-uple simplicial
space of `m`-tuples of pairwise disjoint structured bordisms with common intervals, and a map
`f : ⟨m⟩ → ⟨m'⟩` of pointed sets sends such a tuple to the tuple whose `j`-th entry is the union
of the entries with index in the fibre of `f` over `j`, with the structures of its pieces.

As in the source, the end points of the intervals of a simplex are ordered at every parameter of
the family.  With this order a level with at least two intervals in some direction is no Kan
complex, although Lemma 4.5 and Proposition 5.11 of Calaque and Scheimbauer take every level for
one.  A `Γ`-object whose levels are Kan complexes and to which this one maps by a weak equivalence
at every level is symmetric monoidal if `d = n` and `E` has the model fibre `ℝ^n` and lies on a CW
complex (`HigherBord.PBordStrGamma.isSymmetricMonoidal_of_cwComplex`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.51
See more: lurie-classification-tft-cobordism-hypothesis p.45
Convention: the homotopy colimit over V is formed as the union over the chain V = ℝ^r inside ℝ^∞, and the entries of a tuple lie in a common ℝ^r; entries are recorded by the graphs of their structure maps; the source's case is d = n simplicial directions; levels are Kan complexes only up to weak equivalence. -/
def PBordStrGamma (n d : ℕ) : HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordStrTuples F E n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableStrTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact StableStrTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact StableStrTuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact StableStrTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

/-- The forgetful map from the `Γ`-object of structured bordisms to the `Γ`-object of embedded
bordisms: every entry of a tuple goes to its underlying family of bordisms. -/
def PBordStrGamma.forget (n d : ℕ) : PBordStrGamma F E n d ⟶ PBordGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom StableStrTuple.forget
          naturality := fun L L' f => by
            ext p : 3
            exact StableStrTuple.forget_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.forget_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.forget_gamma f.hom.toFun p

end Tuples

end HigherBord
