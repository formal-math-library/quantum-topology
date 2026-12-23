import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Bordisms with coloured boundary

A boundary condition for a field theory `Z₀` is an extension of `Z₀` to the bordisms whose
boundary may have, besides the incoming and the outgoing part, a third, coloured part: the
manifolds of every dimension are manifolds with boundary, and the closed manifolds are those
whose coloured boundary is empty.  This file defines these bordisms, with an `(X, E)`-structure,
inside the model of Calaque and Scheimbauer for the structured bordisms
(`Canon.Bordism.Higher.Structured`).

The ambient space `ℝ^∞` has the closed half-space of the sequences with first coordinate `≥ 0`,
bounded by the hyperplane where the first coordinate vanishes.  A bordism with coloured boundary
is the part in the half-space of a structured bordism that crosses the hyperplane transversally,
and transversally inside every cut; its coloured boundary is the part on the hyperplane.  A
simplex is recorded by its intervals and by the part of the graph over the half-space, so that
the part of the structured bordism beyond the hyperplane does not matter.  The structure maps
are those of the structured bordisms: preimages under the maps of extended simplices, parts over
smaller boxes, and unions over the fibres of maps of pointed sets; all of them commute with
taking the part over the half-space.

A structured bordism is made a bordism with empty coloured boundary by the shift of `ℝ^∞` that
puts the coordinate `1` in front, which moves it off the hyperplane into the half-space.

## Main definitions

* `HigherBord.GraphInf.halfSpace F E d l`, `HigherBord.GraphInf.wall F E d l`: the part of the
  graph space over the half-space and over the hyperplane.
* `HigherBord.GraphInf.IsTransverse I G`: the graph `G` crosses the hyperplane transversally,
  also inside the cuts at the intervals `I`.
* `HigherBord.StableBdryTuple F E n d m k l`: the simplices of tuples of disjoint bordisms with
  coloured boundary, with the structure maps `spatial`, `reindex`, `gamma`.
* `HigherBord.PBordStrBdryGamma F E n d`: the functor from `Γ` to `d`-uple simplicial spaces of
  the bordisms with coloured boundary.
* `HigherBord.StableStrTuple.toBdry`, `HigherBord.PBordStrBdryGamma.inclusion F E n d`: the
  inclusion of the structured bordisms, as the bordisms with empty coloured boundary.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

section Half

variable {d l l' m : ℕ} {k k' : Fin d → ℕ} {X : Type}

section Defs

variable (F : Type) (E : X → Type)

/-- The part of the graph space over the closed half-space of `ℝ^∞`: the triples whose point
has a first coordinate in `ℝ^∞` that is not negative. -/
def GraphInf.halfSpace (d l : ℕ) : Set (GraphInf F E d l) := {z | 0 ≤ z.1.1.1 0}

/-- The part of the graph space over the hyperplane of `ℝ^∞` that bounds the half-space: the
triples whose point has first coordinate `0` in `ℝ^∞`. -/
def GraphInf.wall (d l : ℕ) : Set (GraphInf F E d l) := {z | z.1.1.1 0 = 0}

end Defs

variable {F : Type} {E : X → Type}

/-- The subset `G` of the graph space, thought of as the graph of a structured bordism with the
intervals `I`, crosses the hyperplane of `ℝ^∞` transversally, also inside the cuts:

* over every point of `G` on the hyperplane, `G` has a triple whose vector, a vertical tangent
  vector at that point, has a first coordinate in `ℝ^∞` different from `0`;
* if the point lies, in a direction `i`, over one of the intervals of `I`, then the vector can
  be taken with vanishing box coordinates from `i` on: it is tangent to the fibre of the
  projection to the box directions `i, …, d`, onto which the bordism is submersed there.

So the part of the bordism in the half-space is a manifold with boundary, its boundary being the
part on the hyperplane, and the same holds for its sources and targets in every direction. -/
def GraphInf.IsTransverse (I : ∀ i : Fin d, IntSimplex (k i) l) (G : Set (GraphInf F E d l)) :
    Prop :=
  (∀ z ∈ G, z.1.1.1 0 = 0 → ∃ z' ∈ G, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0) ∧
    ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ z ∈ G, z.1.1.1 0 = 0 →
      (I i).a j z.1.1.2.2 ≤ z.1.1.2.1 i → z.1.1.2.1 i ≤ (I i).b j z.1.1.2.2 →
        ∃ z' ∈ G, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ ∀ i' : Fin d, i ≤ i' → z'.1.2.2 i' = 0

/-- A graph with no point on the hyperplane crosses it transversally. -/
theorem GraphInf.isTransverse_of_disjoint_wall (I : ∀ i : Fin d, IntSimplex (k i) l)
    {G : Set (GraphInf F E d l)} (h : Disjoint G (GraphInf.wall F E d l)) :
    GraphInf.IsTransverse I G :=
  ⟨fun _ hz hz0 => absurd hz0 (Set.disjoint_left.1 h hz),
    fun _ _ _ hz hz0 _ _ => absurd hz0 (Set.disjoint_left.1 h hz)⟩

/-- Transversality to the hyperplane passes to the preimage under a map of extended
simplices. -/
theorem GraphInf.IsTransverse.preimage_map {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G : Set (GraphInf F E d l)} (h : GraphInf.IsTransverse I G)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    GraphInf.IsTransverse (fun i => (I i).spatial f) (GraphInf.map f ⁻¹' G) := by
  refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, hne⟩ := h.1 (GraphInf.map f z) hz hz0
    have hmap : GraphInf.map f ((z.1.1, z'.1.2), z'.2) = z' :=
      Prod.ext (Prod.ext hpt.symm rfl) rfl
    exact ⟨((z.1.1, z'.1.2), z'.2), hmap ▸ hz', rfl, hne⟩
  · obtain ⟨z', hz', hpt, hne, hbox⟩ := h.2 i j (GraphInf.map f z) hz hz0 h1 h2
    have hmap : GraphInf.map f ((z.1.1, z'.1.2), z'.2) = z' :=
      Prod.ext (Prod.ext hpt.symm rfl) rfl
    exact ⟨((z.1.1, z'.1.2), z'.2), hmap ▸ hz', rfl, hne, hbox⟩

/-- Transversality to the hyperplane passes to the part over the box spanned by selected
intervals. -/
theorem GraphInf.IsTransverse.inter_box {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G : Set (GraphInf F E d l)} (h : GraphInf.IsTransverse I G)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    GraphInf.IsTransverse (fun i => (I i).reindex (g i))
      (G ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)}) := by
  refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, hne⟩ := h.1 z hz.1 hz0
    refine ⟨z', ⟨hz', ?_⟩, hpt, hne⟩
    show z'.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)
    rw [hpt]
    exact hz.2
  · obtain ⟨z', hz', hpt, hne, hbox⟩ := h.2 i (g i j) z hz.1 hz0 h1 h2
    refine ⟨z', ⟨hz', ?_⟩, hpt, hne, hbox⟩
    show z'.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)
    rw [hpt]
    exact hz.2

/-- Transversality to the hyperplane passes to unions. -/
theorem GraphInf.IsTransverse.iUnion {ι : Sort*} {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G : ι → Set (GraphInf F E d l)} (h : ∀ β, GraphInf.IsTransverse I (G β)) :
    GraphInf.IsTransverse I (⋃ β, G β) := by
  refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨z', hz', hpt, hne⟩ := (h β).1 z hβ hz0
    exact ⟨z', Set.mem_iUnion.2 ⟨β, hz'⟩, hpt, hne⟩
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨z', hz', hpt, hne, hbox⟩ := (h β).2 i j z hβ hz0 h1 h2
    exact ⟨z', Set.mem_iUnion.2 ⟨β, hz'⟩, hpt, hne, hbox⟩

/-- The points of a shifted graph that puts `1` in front do not lie on the hyperplane. -/
theorem GraphInf.disjoint_shift_wall (G : Set (GraphInf F E d l)) :
    Disjoint (GraphInf.shift 1 '' G) (GraphInf.wall F E d l) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, -, rfl⟩ h0
  exact one_ne_zero (h0 : (1 : ℝ) = 0)

/-- A shifted graph that puts `1` in front lies over the half-space. -/
theorem GraphInf.shift_subset_halfSpace (G : Set (GraphInf F E d l)) :
    GraphInf.shift 1 '' G ⊆ GraphInf.halfSpace F E d l := by
  rintro _ ⟨_, -, rfl⟩
  exact (zero_le_one : (0 : ℝ) ≤ 1)

/-- The shift of graph spaces commutes with the maps induced by maps of vertex sets. -/
theorem GraphInf.map_shift (a : ℝ) (f : Fin (l' + 1) → Fin (l + 1)) (z : GraphInf F E d l') :
    GraphInf.map f (GraphInf.shift a z) = GraphInf.shift a (GraphInf.map f z) := rfl

/-- The preimage of a shifted graph under the map induced by a map of vertex sets is the shift
of the preimage. -/
theorem GraphInf.preimage_map_shift (a : ℝ) (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (GraphInf.shift a '' G) = GraphInf.shift a '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨w, hw, hwz⟩
    have h1 : shiftInf a w.1.1.1 = z.1.1.1 := congrArg (fun y => y.1.1.1) hwz
    have h2 : w.1.1.2.1 = z.1.1.2.1 := congrArg (fun y => y.1.1.2.1) hwz
    have h3 : w.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 := congrArg (fun y => y.1.1.2.2) hwz
    have h4 : (shiftInf 0 w.1.2.1, w.1.2.2) = z.1.2 := congrArg (fun y => y.1.2) hwz
    have h5 : w.2 = z.2 := congrArg Prod.snd hwz
    refine ⟨(((w.1.1.1, z.1.1.2), w.1.2), w.2), ?_, ?_⟩
    · have : GraphInf.map f (((w.1.1.1, z.1.1.2), w.1.2), w.2) = w :=
        Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext h2.symm h3.symm)) rfl) rfl
      exact this ▸ hw
    · exact Prod.ext (Prod.ext (Prod.ext h1 rfl) h4) h5
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩

end Half

section Tuples

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable (F E) in
/-- An `l`-simplex of the level `k` of the space of `m`-tuples of disjoint bordisms with
coloured boundary: intervals `I` and subsets `G_1, …, G_m` of the graph space such that, for
some simplex `q` of the space of `m`-tuples of disjoint structured bordisms with the intervals
`I`, every graph of `q` crosses the hyperplane of `ℝ^∞` transversally, also inside the cuts
(`GraphInf.IsTransverse`), and every `G_β` is the part of the `β`-th graph of `q` over the closed
half-space.  The tuple `q` is not part of the simplex: two of them with the same parts over the
half-space give the same simplex. -/
def StableBdryTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × (Fin m → Set (GraphInf F E d l)) //
    ∃ q : StableStrTuple F E n d m k l, q.1.1 = p.1 ∧
      (∀ β, GraphInf.IsTransverse p.1 (q.1.2 β)) ∧
        ∀ β, p.2 β = q.1.2 β ∩ GraphInf.halfSpace F E d l}

namespace StableBdryTuple

/-- The coloured boundary of the `β`-th entry of a tuple of bordisms with coloured boundary: the
part of its graph over the hyperplane of `ℝ^∞`. -/
def colouredBoundary (p : StableBdryTuple F E n d m k l) (β : Fin m) :
    Set (GraphInf F E d l) :=
  p.1.2 β ∩ GraphInf.wall F E d l

/-- The restricted intervals and the preimages of the graphs of a tuple of bordisms with
coloured boundary, under the map of extended simplices induced by `f`, form such a tuple. -/
theorem spatial_property (f : Fin (l' + 1) → Fin (l + 1)) (p : StableBdryTuple F E n d m k l) :
    ∃ q : StableStrTuple F E n d m k l', q.1.1 = (fun i => (p.1.1 i).spatial f) ∧
      (∀ β, GraphInf.IsTransverse (fun i => (p.1.1 i).spatial f) (q.1.2 β)) ∧
        ∀ β, GraphInf.map f ⁻¹' p.1.2 β = q.1.2 β ∩ GraphInf.halfSpace F E d l' := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  refine ⟨q.spatial f, ?_, fun β => (htr β).preimage_map f, fun β => ?_⟩
  · show (fun i => (q.1.1 i).spatial f) = _
    rw [hI]
  · rw [hG β]
    rfl

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and each graph is replaced by its preimage. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StableBdryTuple F E n d m k l) :
    StableBdryTuple F E n d m k l' :=
  ⟨(fun i => (p.1.1 i).spatial f, fun β => GraphInf.map f ⁻¹' p.1.2 β), spatial_property f p⟩

/-- The intervals selected along the monotone maps `g i` and the parts of the graphs of a tuple
of bordisms with coloured boundary over the box spanned by the selected intervals form such a
tuple. -/
theorem reindex_property (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableBdryTuple F E n d m k l) :
    ∃ q : StableStrTuple F E n d m k' l, q.1.1 = (fun i => (p.1.1 i).reindex (g i)) ∧
      (∀ β, GraphInf.IsTransverse (fun i => (p.1.1 i).reindex (g i)) (q.1.2 β)) ∧
        ∀ β, p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)} =
          q.1.2 β ∩ GraphInf.halfSpace F E d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  refine ⟨q.reindex g, ?_, fun β => ?_, fun β => ?_⟩
  · show (fun i => (q.1.1 i).reindex (g i)) = _
    rw [hI]
  · have h := (htr β).inter_box g
    rw [← hI] at h ⊢
    exact h
  · rw [hG β]
    show _ = (q.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (q.1.1 i).reindex (g i)}) ∩ _
    rw [hI, Set.inter_right_comm]

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and each
graph is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableBdryTuple F E n d m k l) : StableBdryTuple F E n d m k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}),
    reindex_property g p⟩

/-- The intervals of a tuple of bordisms with coloured boundary and the unions of its graphs
over the fibres of a map `f` of pointed sets form such a tuple. -/
theorem gamma_property (f : Fin (m + 1) → Fin (m' + 1)) (p : StableBdryTuple F E n d m k l) :
    ∃ q : StableStrTuple F E n d m' k l, q.1.1 = p.1.1 ∧
      (∀ j, GraphInf.IsTransverse p.1.1 (q.1.2 j)) ∧
        ∀ j : Fin m', (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β) =
          q.1.2 j ∩ GraphInf.halfSpace F E d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  refine ⟨q.gamma f, hI, fun j => ?_, fun j => ?_⟩
  · exact GraphInf.IsTransverse.iUnion fun β => GraphInf.IsTransverse.iUnion fun _ => htr β
  · show _ = (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), q.1.2 β) ∩ _
    rw [Set.iUnion₂_inter]
    exact Set.iUnion₂_congr fun β _ => hG β

/-- The action of a map `f : ⟨m⟩ → ⟨m'⟩` of pointed sets on tuples of disjoint bordisms with
coloured boundary: the intervals are kept, and the `j`-th entry of the new tuple is the union of
the entries `G_β` with `f β = j`, for `1 ≤ j ≤ m'`.  Entries sent to the base point are dropped.
The entry index `β : Fin m` stands for the element `β + 1` of `⟨m⟩`. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableBdryTuple F E n d m k l) :
    StableBdryTuple F E n d m' k l :=
  ⟨(p.1.1, fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β), gamma_property f p⟩

/-- Every graph of a tuple of bordisms with coloured boundary lies over the box spanned by its
intervals. -/
theorem subset_box (p : StableBdryTuple F E n d m k l) (β : Fin m) :
    p.1.2 β ⊆ {z | z.1.1.2 ∈ boxFamily p.1.1} := by
  obtain ⟨q, hI, -, hG⟩ := p.2
  intro z hz
  rw [hG β] at hz
  have h := congrArg (fun t : StableStrTuple F E n d m k l => t.1.2 β) q.reindex_id
  have hz' : z ∈ q.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (q.1.1 i).reindex OrderHom.id} := by
    rw [show (q.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (q.1.1 i).reindex OrderHom.id}) =
      q.1.2 β from h]
    exact hz.1
  rw [← hI]
  exact hz'.2

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : StableBdryTuple F E n d m k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map id z ∈ p.1.2 β ↔ z ∈ p.1.2 β
  rw [GraphInf.map_id]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : StableBdryTuple F E n d m k l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map (g ∘ f) z ∈ p.1.2 β ↔ GraphInf.map g (GraphInf.map f z) ∈ p.1.2 β
  rw [GraphInf.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : StableBdryTuple F E n d m k l) :
    p.reindex (fun _ => OrderHom.id) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h, p.subset_box β h⟩⟩

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : StableBdryTuple F E n d m k l) :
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
theorem spatial_reindex (f : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableBdryTuple F E n d m k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : StableBdryTuple F E n d m k l) : p.gamma id = p := by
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
    (hg : g 0 = 0) (p : StableBdryTuple F E n d m k l) :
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
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) → Fin (l + 1))
    (p : StableBdryTuple F E n d m k l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableBdryTuple F E n d m k l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

end StableBdryTuple

namespace StableStrTuple

/-- The intervals of a tuple of disjoint structured bordisms and the images of its graphs under
the shift of `ℝ^∞` that puts `a` in front form such a tuple. -/
theorem shift_property (a : ℝ) (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = GraphInf.shift a '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (GraphInf.shift a '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := h β
    exact ⟨σ.shift a, hI, by rw [← hG]; exact σ.graphInf_shift a⟩
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, hzz'⟩
    refine Set.disjoint_left.1 (hdisj hββ') ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
    have h0 : (shiftInf a z'.1.1.1, z'.1.1.2) = (shiftInf a z.1.1.1, z.1.1.2) := hzz'
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    show z'.1.1 = z.1.1
    exact Prod.ext (shiftInf_injective a h1) h2

/-- A tuple of disjoint structured bordisms moved by the shift of `ℝ^∞` that puts `a` in
front. -/
def shift (a : ℝ) (p : StableStrTuple F E n d m k l) : StableStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.shift a '' p.1.2 β), shift_property a p⟩

/-- A tuple of disjoint structured bordisms as a tuple of disjoint bordisms with empty coloured
boundary: the intervals are kept and every graph is moved by the shift of `ℝ^∞` that puts `1` in
front, off the hyperplane and into the half-space. -/
def toBdry (p : StableStrTuple F E n d m k l) : StableBdryTuple F E n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.shift 1 '' p.1.2 β), p.shift 1, rfl,
    fun β => GraphInf.isTransverse_of_disjoint_wall _ (GraphInf.disjoint_shift_wall (p.1.2 β)),
    fun β => (Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace (p.1.2 β))).symm⟩

/-- The inclusion of the structured bordisms commutes with the spatial structure maps. -/
theorem toBdry_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l) :
    (p.spatial f).toBdry = p.toBdry.spatial f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  exact (GraphInf.preimage_map_shift 1 f (p.1.2 β)).symm

/-- The inclusion of the structured bordisms commutes with the simplicial structure maps. -/
theorem toBdry_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) : (p.reindex g).toBdry = p.toBdry.reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hbox⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, hbox⟩
  · rintro ⟨⟨w, hw, rfl⟩, hbox⟩
    exact ⟨w, ⟨hw, hbox⟩, rfl⟩

/-- The inclusion of the structured bordisms commutes with the action of pointed maps. -/
theorem toBdry_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l) :
    (p.gamma f).toBdry = p.toBdry.gamma f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  exact Set.image_iUnion₂ _ _

end StableStrTuple

variable (F E)

/-- The `d`-uple simplicial space of `m`-tuples of pairwise disjoint `n`-dimensional bordisms
with coloured boundary and an `(X, E)`-structure, with common intervals; its structure maps act
on each entry. -/
def PBordStrBdryTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableBdryTuple F E n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StableBdryTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact StableBdryTuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact StableBdryTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (StableBdryTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (StableBdryTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact StableBdryTuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (StableBdryTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The `Γ`-object of `n`-dimensional bordisms with coloured boundary and an `(X, E)`-structure,
embedded in `ℝ^∞ × ℝ^d`, which encodes their disjoint union: the bordisms whose boundary may
have a coloured part besides the sources and the targets, the manifolds of a boundary condition
of a field theory on the bordisms with an `(X, E)`-structure.

Such a bordism is the part, in the closed half-space of `ℝ^∞` where the first coordinate is not
negative, of a structured bordism that crosses the bounding hyperplane transversally, also
inside every cut (`GraphInf.IsTransverse`); its coloured boundary is its part on the hyperplane,
and the structure is that of the structured bordism, so on the coloured boundary it is a
structure on the tangent bundle of the boundary with a normal direction added.  The value at
`⟨m⟩` is the `d`-uple simplicial space of `m`-tuples of pairwise disjoint such bordisms with
common intervals: its `l`-simplices of level `k` are the intervals and the parts over the
half-space of the graphs of an `l`-simplex of `m`-tuples of structured bordisms.  The structure
maps take preimages under maps of extended simplices and parts over smaller boxes, and a map of
pointed sets acts by unions over its fibres, as for the structured bordisms.

The half alone is recorded, not the structured bordism that continues it beyond the hyperplane.
The coloured boundary carries the structure induced from the bulk, with the normal direction
free in the bundle `E`.  For the classifying space of `O(n)`, or of `SO(n)`, with its
tautological bundle and `d = n` these are the bordisms of manifolds with boundary of the
source's example, or the oriented ones, whose boundary has the classifying space of `O(n - 1)`,
or of `SO(n - 1)`, as its structure.  For a framing the normal direction at the coloured
boundary is not tied to a vector of the frame: these are not the framed bordisms whose boundary
is framed in one rank less.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: Lurie's specified collar is given by the embedding: a bordism with coloured boundary is the half, in the first coordinate of ℝ^∞, of a structured bordism of Calaque and Scheimbauer transverse to the hyperplane, collared along gradient lines; its boundary has the structure induced from the bulk. -/
def PBordStrBdryGamma (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordStrBdryTuples F E n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableBdryTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact StableBdryTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableBdryTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact StableBdryTuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact StableBdryTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

/-- The inclusion of the bordisms with an `(X, E)`-structure among the bordisms with coloured
boundary, as those with empty coloured boundary: a map of `Γ`-objects that keeps the intervals
of a tuple of structured bordisms and moves every entry, by the shift of `ℝ^∞` that puts the
coordinate `1` in front, off the hyperplane and into the half-space.

See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: a closed manifold is a manifold with empty boundary; in this model the structured bordisms must be moved off the hyperplane, and the shift by one coordinate does it for all of them at once, compatibly with all structure maps. -/
def PBordStrBdryGamma.inclusion (n d : ℕ) : PBordStrGamma F E n d ⟶ PBordStrBdryGamma F E n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom StableStrTuple.toBdry
          naturality := fun L L' f => by
            ext p : 3
            exact StableStrTuple.toBdry_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.toBdry_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.toBdry_gamma f.hom.toFun p

end Tuples

end HigherBord
