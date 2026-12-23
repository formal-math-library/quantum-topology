import Canon.Bordism.Higher.Structured
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.Bordism.Higher.Stable.Sanity
import Canon.Bordism.Higher.StrSimplex.Sanity
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.FusionFieldTheory.Closed.StrGlue
import Canon.Lemmas.HigherCat.KanReplacement

/-!
# Tests for bordisms with a tangential structure

The simplices of the space `HigherBord.PBordStr F E n d` are the structured simplices embedded in
some `ℝ^r × ℝ^d`, each determined by its graph, and the union over `r` is that of an increasing
chain, so that every structured simplex occurs whatever room it needs; its structure maps are those
of the structured simplices, the vertex `j` of a simplex being the member of the family over the
vertex `j` of the extended simplex, the source and the target of a `1`-morphism in one box direction
being the parts of its graph before the right end of the first interval and beyond the left end of
the last one, its forgetful map gives the underlying family of bordisms, and the bundle has rank `n`
over every point that a bordism meets.  Composable structured bordisms in one box direction, which
agree with their structures over the common interval, have exactly one composite (the strict Segal
condition), and so have composable tuples.  Example: the unit cube sent to a point of the base with
an isomorphism from `ℝ^n` onto the fibre, which remembers the point and the isomorphism; for the
tautological bundles over the Grassmannians every simplex of embedded bordisms underlies a
structured one, with its Gauss map; for the tautological bundle over the oriented Grassmannian of
lines of `ℝ^1` the open unit interval underlies two different vertices, one for each orientation.
Non-example: for a bundle of another rank only the empty bordisms have a structure.  Value: over a
single interval in a direction from which on the box directions outnumber the dimension only the
empty bordism is left, so that the objects are empty when there are more box directions than
dimensions.

The simplices of the value of `HigherBord.PBordStrGamma F E n d` at `⟨m⟩` are the `m`-tuples of
simplices of the space of structured bordisms with the same intervals over pairwise disjoint
manifolds, which always lie in a common `ℝ^r`; the value at `⟨0⟩` has one simplex for each choice of
intervals, so that the forgetful map is a bijection there, and the value at `⟨1⟩` is the space of
structured bordisms.  The fold map takes unions,
the Segal morphisms pick an entry, so that a tuple with at least one entry is determined by its
images under them, and the swap exchanges the entries; the vertices of a simplex of tuples, and
the source and the target of a `1`-morphism of tuples in one box direction, are taken entry by
entry.  Two structured simplices with the same intervals and disjoint manifolds form a
pair, also when they lie over the same points of the boxes, as two parallel intervals do.  Examples:
the point with the structure of a frame is the `1`-tuple of a structured cube; a structured simplex
beside the empty bordism, a unit for the disjoint union; for a bundle of rank `0`, two points at
different heights with labels in `X`, a pair with two entries that are not empty, whose union has
two points.  Non-example: a non-empty bordism taken twice.

A level with at least two intervals in some direction is no Kan complex, but level by level the
`Γ`-object is weakly equivalent to one all of whose levels are Kan complexes.
-/

namespace HigherBord.StructuredSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat

section General

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {r n d l m : ℕ} {k k' : Fin d → ℕ}
variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### The space of structured bordisms -/

/-- The simplex of the space of structured bordisms given by a structured simplex embedded in
`ℝ^r × ℝ^d`: its intervals and its graph in `ℝ^∞`. -/
noncomputable def ofStr (σ : StrSimplex F E r n d k l) :
    ((PBordStr F E n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  ⟨(σ.I, σ.graphInf), r, σ, rfl, rfl⟩

/-- Every simplex of the space of structured bordisms is given by a structured simplex embedded
in `ℝ^r × ℝ^d` for some `r`. -/
theorem exists_eq_ofStr (p : ((PBordStr F E n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    ∃ (r : ℕ) (σ : StrSimplex F E r n d k l), p = ofStr σ := by
  obtain ⟨r, σ, hI, hG⟩ := p.2
  exact ⟨r, σ, Subtype.ext (Prod.ext hI.symm hG.symm)⟩

/-- The simplex of the space of structured bordisms determines the structured simplex that gives
it: its manifold, its map to `X` and its isomorphism of bundles. -/
theorem ofStr_injective (σ τ : StrSimplex F E r n d k l) (h : ofStr σ = ofStr τ) : σ = τ := by
  have hI : σ.I = τ.I := congrArg (fun p => p.1.1) h
  have hG : σ.graphInf = τ.graphInf := congrArg (fun p => p.1.2) h
  have hM : σ.M = τ.M := by
    have := σ.image_graphInf
    rw [hG, τ.image_graphInf] at this
    exact (Total.toInf_injective.image_injective this).symm
  have h0 : σ.toPBordSimplex = τ.toPBordSimplex := PBordSimplex.ext hI hM
  refine StrSimplex.ext_total h0 fun q hq hq' => ?_
  have hz : ((q.1.toInf, (extendZero r q.2.1, q.2.2)), σ.total ⟨q, hq⟩) ∈ τ.graphInf :=
    hG ▸ ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨q', hq'q⟩ := hz
  have h1 : q'.1.1 = q.1 := Total.toInf_injective (congrArg (fun z => z.1.1) hq'q)
  have h2 : q'.1.2 = q.2 := by
    have h3 : (extendZero r q'.1.2.1, q'.1.2.2) = (extendZero r q.2.1, q.2.2) :=
      congrArg (fun z => z.1.2) hq'q
    exact Prod.ext (extendZero_injective r (Prod.ext_iff.1 h3).1) (Prod.ext_iff.1 h3).2
  have h4 : τ.total q' = σ.total ⟨q, hq⟩ := congrArg Prod.snd hq'q
  rw [← h4]
  exact τ.total_congr (Prod.ext h1 h2)

/-- The union over `r` is the union of an increasing chain: a structured simplex embedded in
`ℝ^r × ℝ^d` and the same simplex regarded as embedded in `ℝ^(r+1) × ℝ^d` give the same simplex
of the space of structured bordisms. -/
theorem ofStr_stabilize (σ : StrSimplex F E r n d k l) : ofStr σ.stabilize = ofStr σ :=
  Subtype.ext (Prod.ext rfl σ.graphInf_stabilize)

/-- A simplex of the space of structured bordisms that is given by a structured simplex embedded
in `ℝ^r × ℝ^d` is also given by one embedded in `ℝ^r' × ℝ^d`, for every `r' ≥ r`. -/
theorem exists_ofStr_eq_of_le {r' : ℕ} (h : r ≤ r') (σ : StrSimplex F E r n d k l) :
    ∃ τ : StrSimplex F E r' n d k l, ofStr τ = ofStr σ := by
  obtain ⟨τ, hI, hG⟩ := σ.exists_graphInf_eq h
  exact ⟨τ, Subtype.ext (Prod.ext hI hG)⟩

/-- The spatial structure maps of the space of structured bordisms are those of the structured
simplices: the family is pulled back along the map of extended simplices. -/
theorem map_ofStr (f : ⦋m⦌ ⟶ ⦋l⦌) (σ : StrSimplex F E r n d k l) :
    ((PBordStr F E n d).obj (op fun i => ⦋k i⦌)).map f.op (ofStr σ) =
      ofStr (σ.spatial f.toOrderHom) :=
  Subtype.ext (Prod.ext rfl (σ.graphInf_spatial f.toOrderHom).symm)

/-- The simplicial structure maps of the space of structured bordisms are those of the
structured simplices: the family is cut down to the box spanned by the selected intervals. -/
theorem map_app_ofStr (g : (fun i => ⦋k' i⦌ : Fin d → SimplexCategory) ⟶ fun i => ⦋k i⦌)
    (σ : StrSimplex F E r n d k l) :
    ((PBordStr F E n d).map g.op).app (op ⦋l⦌) (ofStr σ) =
      ofStr (σ.reindex fun i => (g i).toOrderHom) :=
  Subtype.ext (Prod.ext rfl (σ.graphInf_reindex _).symm)

/-- The forgetful map sends a structured simplex to its underlying family of bordisms, with the
same intervals. -/
theorem forget_ofStr (σ : StrSimplex F E r n d k l) :
    PBord.intervals (((PBordStr.forget F E n d).app _).app _ (ofStr σ)) = σ.I ∧
      PBord.total (((PBordStr.forget F E n d).app _).app _ (ofStr σ)) = Total.toInf '' σ.M :=
  ⟨rfl, σ.image_graphInf⟩

/-- The space of structured bordisms holds the structured simplices embedded in `ℝ^r × ℝ^d` for
every `r`, not only those embedded in `ℝ^d` itself: each of them gives a simplex with its
intervals whose underlying family of bordisms is its manifold, moved to `ℝ^∞`. -/
theorem exists_forget_eq (σ : StrSimplex F E r n d k l) :
    ∃ p : ((PBordStr F E n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌),
      PBord.intervals (((PBordStr.forget F E n d).app _).app _ p) = σ.I ∧
        PBord.total (((PBordStr.forget F E n d).app _).app _ p) = Total.toInf '' σ.M :=
  ⟨ofStr σ, forget_ofStr σ⟩

/-- For the tautological bundles over the Grassmannians, the finite stages of the classifying
space of the orthogonal group, a structure asks nothing of the bordisms: every simplex of the
space of embedded bordisms is the underlying family, for some `r`, of a simplex of the space of
structured bordisms for the tautological bundle over the Grassmannian of `n`-planes of
`ℝ^(r+d)`, which it carries with its Gauss map. -/
theorem exists_forget_eq_tautological
    (q : ((PBord n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    ∃ (r : ℕ) (p : ((PBordStr (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n d).obj
          (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)),
      ((PBordStr.forget (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n d).app _).app _ p =
          q := by
  obtain ⟨r, σ, hI, hM⟩ := q.2
  refine ⟨r, ofStr σ.gaussStr, PBord.ext ?_ ?_⟩
  · exact (forget_ofStr σ.gaussStr).1.trans hI
  · exact (forget_ofStr σ.gaussStr).2.trans hM

/-- For the tautological bundles over the oriented Grassmannians, the finite stages of the
classifying space of the rotation group, a structure is more than the bordism: the open unit
interval with its two orientations gives two different vertices of the space of
`1`-dimensional bordisms with a structure for the tautological bundle over the oriented
Grassmannian of lines of `ℝ^1`, and the two have the same underlying bordism, the interval. -/
theorem exists_oriented_interval_ne :
    ∃ p q : ((PBordStr (EuclideanSpace ℝ (Fin 1))
        (RealGrassmannian.Oriented.Tautological 1 (EuclideanSpace ℝ (Fin 0 ⊕ Fin 1))) 1 1).obj
          (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      p ≠ q ∧
      ((PBordStr.forget (EuclideanSpace ℝ (Fin 1))
        (RealGrassmannian.Oriented.Tautological 1 (EuclideanSpace ℝ (Fin 0 ⊕ Fin 1))) 1 1).app
          _).app _ p =
        ((PBordStr.forget (EuclideanSpace ℝ (Fin 1))
          (RealGrassmannian.Oriented.Tautological 1 (EuclideanSpace ℝ (Fin 0 ⊕ Fin 1))) 1 1).app
            _).app _ q ∧
      PBord.total (((PBordStr.forget (EuclideanSpace ℝ (Fin 1))
        (RealGrassmannian.Oriented.Tautological 1 (EuclideanSpace ℝ (Fin 0 ⊕ Fin 1))) 1 1).app
          _).app _ p) =
        Total.toInf '' {x : Total 0 1 0 | 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  obtain ⟨τ, τ', hτ, hτ', -, -, hne⟩ := StrSimplexSanity.exists_oriented_interval_ne
  have hM : τ.M = {x : Total 0 1 0 | 0 < x.2.1 0 ∧ x.2.1 0 < 1} :=
    (congrArg PBordSimplex.M hτ).trans
      (Set.ext fun x => StrSimplexSanity.mem_framedInterval_iff x)
  refine ⟨ofStr τ, ofStr τ', fun h => hne (ofStr_injective τ τ' h), PBord.ext ?_ ?_, ?_⟩
  · exact (forget_ofStr τ).1.trans
      ((congrArg PBordSimplex.I (hτ.trans hτ'.symm)).trans (forget_ofStr τ').1.symm)
  · exact (forget_ofStr τ).2.trans
      ((congrArg (fun σ : PBordSimplex 0 1 1 (fun _ => 0) 0 => Total.toInf '' σ.M)
        (hτ.trans hτ'.symm)).trans (forget_ofStr τ').2.symm)
  · exact (forget_ofStr τ).2.trans (congrArg (Total.toInf '' ·) hM)

/-- The vertex `j` of an `l`-simplex of the space of structured bordisms is the member of the
family over the vertex `j` of the extended simplex: its graph consists of the triples of the
graph of the simplex that lie over that vertex. -/
theorem map_const (p : ((PBordStr F E n d).obj K).obj (op ⦋l⦌)) (j : Fin (l + 1)) :
    (((PBordStr F E n d).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p).1.2 =
      {z | (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex j), z.1.2), z.2) ∈ p.1.2} := by
  ext z
  change (((z.1.1.1, z.1.1.2.1, ExtSimplex.map _ z.1.1.2.2), z.1.2), z.2) ∈ p.1.2 ↔ _
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- The graph of a simplex of the space of structured bordisms lies over the boxes spanned by
its intervals. -/
theorem graph_subset_box (p : ((PBordStr F E n d).obj K).obj L)
    (z : GraphInf F E d L.unop.len) (hz : z ∈ p.1.2) : z.1.1.2 ∈ boxFamily p.1.1 := by
  obtain ⟨r, σ, hI, hG⟩ := p.2
  rw [← hG] at hz
  obtain ⟨q, rfl⟩ := hz
  exact hI ▸ σ.subset_box q.1.1 q.2.1

/-- The source of a structured `1`-morphism in one box direction, its face named by `δ 1`, keeps
the first interval and the part of the graph over the points before its right end. -/
theorem graph_source (p : ((PBordStr F E n 1).obj (op fun _ => ⦋1⦌)).obj L) :
    (∀ s, ((((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).b 0 s =
        (p.1.1 0).b 0 s) ∧
      (((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 =
        {z | z ∈ p.1.2 ∧ z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2} := by
  refine ⟨fun _ => rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).2⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨(graph_subset_box p z hz 0).1, hb⟩

/-- The target of a structured `1`-morphism in one box direction, its face named by `δ 0`, keeps
the last interval and the part of the graph over the points beyond its left end. -/
theorem graph_target (p : ((PBordStr F E n 1).obj (op fun _ => ⦋1⦌)).obj L) :
    (∀ s, ((((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).a 0 s =
        (p.1.1 0).a 1 s) ∧
      (((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 =
        {z | z ∈ p.1.2 ∧ (p.1.1 0).a 1 z.1.1.2.2 < z.1.1.2.1 0} := by
  refine ⟨fun _ => rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).1⟩
  · rintro ⟨hz, ha⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨ha, (graph_subset_box p z hz 0).2⟩

/-- Gluing, the strict Segal condition in one cutting direction: two families of composable
structured bordisms, with `p + 1` and with `q + 1` intervals, the last interval of the first being
the first interval of the second, whose manifolds and structures agree over it, are the front and
the back part of exactly one structured family with `p + q + 1` intervals. -/
theorem existsUnique_glue (p q : ℕ) (x₁ : ((PBordStr F E n 1).obj (op fun _ => ⦋p⦌)).obj L)
    (x₂ : ((PBordStr F E n 1).obj (op fun _ => ⦋q⦌)).obj L)
    (h : ((PBordStr F E n 1).map (Quiver.Hom.op fun _ =>
          SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) :
          op (fun _ : Fin 1 => ⦋p⦌) ⟶ op fun _ => ⦋0⦌)).app L x₁ =
        ((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 :
          op (fun _ : Fin 1 => ⦋q⦌) ⟶ op fun _ => ⦋0⦌)).app L x₂) :
    ∃! x : ((PBordStr F E n 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      ((PBordStr F E n 1).map
          (Quiver.Hom.op fun _ => SimplexCategory.subinterval 0 p (by omega) :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋p⦌)).app L x = x₁ ∧
        ((PBordStr F E n 1).map (Quiver.Hom.op fun _ => SimplexCategory.subinterval p q le_rfl :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋q⦌)).app L x = x₂ := by
  let c₁ : Fin (0 + 1) →o Fin (p + 1) := (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).toOrderHom
  let c₂ : Fin (0 + 1) →o Fin (q + 1) := (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).toOrderHom
  let g₁ : Fin (p + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).toOrderHom
  let g₂ : Fin (q + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) p q le_rfl).toOrderHom
  have hg₁ : ∀ j, (g₁ j : ℕ) = j := fun _ => rfl
  have hg₂ : ∀ j, (g₂ j : ℕ) = j + p := fun _ => rfl
  -- the structured families as simplices of the spaces of bordisms without structure
  have hI : (fun i => (x₁.1.1 i).reindex c₁) = fun i => (x₂.1.1 i).reindex c₂ :=
    congrArg (fun y => y.1.1) h
  have hG : x₁.1.2 ∩ {z | z.1.1.2 ∈ boxFamily fun i => (x₁.1.1 i).reindex c₁} =
      x₂.1.2 ∩ {z | z.1.1.2 ∈ boxFamily fun i => (x₂.1.1 i).reindex c₂} :=
    congrArg (fun y => y.1.2) h
  obtain ⟨y, ⟨hy₁, hy₂⟩, -⟩ := PBordSanity.existsUnique_glue (L := L) p q
    (StableStrSimplex.forget x₁) (StableStrSimplex.forget x₂)
    ((StableStrSimplex.forget_reindex (fun _ => c₁) x₁).symm.trans
      ((congrArg StableStrSimplex.forget h).trans
        (StableStrSimplex.forget_reindex (fun _ => c₂) x₂)))
  have hyI₁ : (fun i => (y.1.1 i).reindex g₁) = x₁.1.1 := congrArg (fun z => z.1.1) hy₁
  have hyI₂ : (fun i => (y.1.1 i).reindex g₂) = x₂.1.1 := congrArg (fun z => z.1.1) hy₂
  have hyM₁ : y.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (y.1.1 i).reindex g₁) =
      (fun z => z.1.1) '' x₁.1.2 := congrArg (fun z => z.1.2) hy₁
  have hyM₂ : y.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (y.1.1 i).reindex g₂) =
      (fun z => z.1.1) '' x₂.1.2 := congrArg (fun z => z.1.2) hy₂
  -- all three embedded in the same space
  obtain ⟨r₀, τ₀, hτI₀, hτM₀⟩ := y.2
  obtain ⟨r₁, ρ₁, hρI₁, hρG₁⟩ := x₁.2
  obtain ⟨r₂, ρ₂, hρI₂, hρG₂⟩ := x₂.2
  obtain ⟨τ, hτI, hτM⟩ := τ₀.exists_toInf_image_eq
    ((le_max_left r₀ r₁).trans (le_max_left (max r₀ r₁) r₂))
  obtain ⟨σ₁, hI₁, hG₁⟩ := ρ₁.exists_graphInf_eq
    ((le_max_right r₀ r₁).trans (le_max_left (max r₀ r₁) r₂))
  obtain ⟨σ₂, hI₂, hG₂⟩ := ρ₂.exists_graphInf_eq (le_max_right (max r₀ r₁) r₂)
  replace hI₁ := hI₁.trans hρI₁
  replace hI₂ := hI₂.trans hρI₂
  replace hG₁ := hG₁.trans hρG₁
  replace hG₂ := hG₂.trans hρG₂
  replace hτI := hτI.trans hτI₀
  replace hτM := hτM.trans hτM₀
  have hM₁ : σ₁.M = τ.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    apply Set.image_injective.2 Total.toInf_injective
    rw [Total.toInf_image_inter, hτM, hI₁, ← hyI₁, hyM₁, ← hG₁]
    exact σ₁.image_graphInf.symm
  have hM₂ : σ₂.M = τ.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I := by
    apply Set.image_injective.2 Total.toInf_injective
    rw [Total.toInf_image_inter, hτM, hI₂, ← hyI₂, hyM₂, ← hG₂]
    exact σ₂.image_graphInf.symm
  -- over the boxes of both families lies the common interval
  have ha : ∀ i s, (x₁.1.1 i).a (Fin.last p) s = (x₂.1.1 i).a 0 s := fun i s =>
    congrArg (fun J : IntSimplex 0 L.unop.len => J.a 0 s) (congrFun hI i)
  have hb : ∀ i s, (x₁.1.1 i).b (Fin.last p) s = (x₂.1.1 i).b 0 s := fun i s =>
    congrArg (fun J : IntSimplex 0 L.unop.len => J.b 0 s) (congrFun hI i)
  have hb₁ : ∀ z ∈ x₁.1.2, z.1.1.2 ∈ boxFamily x₁.1.1 := graph_subset_box x₁
  have hb₂ : ∀ z ∈ x₂.1.2, z.1.1.2 ∈ boxFamily x₂.1.1 := graph_subset_box x₂
  have h₁₂ : ∀ z ∈ x₁.1.2, z.1.1.2 ∈ boxFamily x₂.1.1 → z ∈ x₂.1.2 := fun z hz hz₂ =>
    (hG.subset ⟨hz, fun i => ⟨(ha i _).trans_lt (hz₂ i).1, (hb₁ z hz i).2⟩⟩).1
  have h₂₁ : ∀ z ∈ x₂.1.2, z.1.1.2 ∈ boxFamily x₁.1.1 → z ∈ x₁.1.2 := fun z hz hz₁ =>
    (hG.symm.subset ⟨hz, fun i => ⟨(hb₂ z hz i).1, (hz₁ i).2.trans_eq (hb i _)⟩⟩).1
  have hf : boxFamily (fun i => (τ.I i).reindex g₁) = boxFamily σ₁.I := by rw [hI₁, ← hyI₁, hτI]
  have hl : boxFamily (fun i => (τ.I i).reindex g₂) = boxFamily σ₂.I := by rw [hI₂, ← hyI₂, hτI]
  obtain ⟨σ, hσI, hσG⟩ := FusionFieldTheory.exists_strSimplex_of_cover τ
    (k' := fun b : Bool => fun _ => cond b p q)
    (fun b => match b with
      | true => σ₁
      | false => σ₂)
    (fun b => match b with
      | true => hM₁
      | false => hM₂)
    (fun x hx => by
      rcases boxFamily_subset_union_reindex τ.I g₁ g₂ hg₁ hg₂ (τ.subset_box x hx) with h | h
      · exact Set.mem_iUnion.2 ⟨true, hM₁.symm.subset ⟨hx, hf.subset h⟩⟩
      · exact Set.mem_iUnion.2 ⟨false, hM₂.symm.subset ⟨hx, hl.subset h⟩⟩)
    (fun b c z hz => by
      match b, c with
      | true, true => exact hz.1
      | false, false => exact hz.1
      | true, false => exact hG₂.symm.subset (h₁₂ z (hG₁.subset hz.1) (hI₂ ▸ hz.2))
      | false, true => exact hG₁.symm.subset (h₂₁ z (hG₂.subset hz.1) (hI₁ ▸ hz.2)))
  have hσG' : σ.graphInf = x₁.1.2 ∪ x₂.1.2 := by
    rw [hσG, ← hG₁, ← hG₂, Set.union_eq_iUnion]
    exact Set.iUnion_congr fun b => by cases b <;> rfl
  -- a simplex is the union of its front and its back part
  have key : ∀ z : ((PBordStr F E n 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      z.1.2 ∩ {w | w.1.1.2 ∈ boxFamily fun i => (z.1.1 i).reindex g₁} = x₁.1.2 →
      z.1.2 ∩ {w | w.1.1.2 ∈ boxFamily fun i => (z.1.1 i).reindex g₂} = x₂.1.2 →
      z.1.2 = x₁.1.2 ∪ x₂.1.2 := by
    intro z hz₁ hz₂
    rw [← hz₁, ← hz₂, ← Set.inter_union_distrib_left]
    exact (Set.inter_eq_left.2 fun w hw => (boxFamily_subset_union_reindex z.1.1 g₁ g₂ hg₁ hg₂
      (graph_subset_box z w hw)).imp id id).symm
  refine ⟨⟨(y.1.1, x₁.1.2 ∪ x₂.1.2), _, σ, hσI.trans hτI, hσG'⟩,
    ⟨Subtype.ext (Prod.ext hyI₁ ?_), Subtype.ext (Prod.ext hyI₂ ?_)⟩, ?_⟩
  · change (x₁.1.2 ∪ x₂.1.2) ∩ {w | w.1.1.2 ∈ boxFamily fun i => (y.1.1 i).reindex g₁} = _
    rw [hyI₁]
    ext w
    exact ⟨fun hw => hw.1.elim id fun h => h₂₁ w h hw.2, fun hw => ⟨Or.inl hw, hb₁ w hw⟩⟩
  · change (x₁.1.2 ∪ x₂.1.2) ∩ {w | w.1.1.2 ∈ boxFamily fun i => (y.1.1 i).reindex g₂} = _
    rw [hyI₂]
    ext w
    exact ⟨fun hw => hw.1.elim (fun h => h₁₂ w h hw.2) id, fun hw => ⟨Or.inr hw, hb₂ w hw⟩⟩
  · rintro z ⟨hz₁, hz₂⟩
    refine Subtype.ext (Prod.ext (funext fun i => ?_)
      (key z (congrArg (fun w => w.1.2) hz₁) (congrArg (fun w => w.1.2) hz₂)))
    exact IntSimplex.eq_of_reindex_eq _ _ g₁ g₂ hg₁ hg₂
      ((congrFun (congrArg (fun w => w.1.1) hz₁) i).trans (congrFun hyI₁ i).symm)
      ((congrFun (congrArg (fun w => w.1.1) hz₂) i).trans (congrFun hyI₂ i).symm)

/-- The fibres of the bundle over the points of `X` that a structured bordism meets have the
dimension of the bordisms. -/
theorem finrank_fibre_eq (p : ((PBordStr F E n d).obj K).obj L)
    (z : GraphInf F E d L.unop.len) (hz : z ∈ p.1.2) : Module.finrank ℝ (E z.2.proj) = n := by
  obtain ⟨r, σ, hI, hG⟩ := p.2
  rw [← hG] at hz
  obtain ⟨q, rfl⟩ := hz
  exact σ.finrank_fibre ⟨q.1.1, q.2.1⟩

/-- For a bundle whose rank is not the dimension of the bordisms, only the empty bordisms have a
structure. -/
theorem graph_eq_empty_of_finrank_ne (h : ∀ x, Module.finrank ℝ (E x) ≠ n)
    (p : ((PBordStr F E n d).obj K).obj L) : p.1.2 = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => h _ (finrank_fibre_eq p z hz)

/-- With one interval in a box direction `i` such that the directions from `i` on outnumber the
dimension `n`, only the empty bordisms occur, whatever the structure: the manifold lies over the
interior of that interval, where its projection to these directions is a submersion. -/
theorem graph_eq_empty_of_lt_of_eq_zero (i : Fin d) (h : n + i < d) (hk : k i = 0)
    (p : ((PBordStr F E n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) : p.1.2 = ∅ := by
  obtain ⟨r, σ, rfl⟩ := exists_eq_ofStr p
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨q, rfl⟩ := hz
  exact (σ.toPBordSimplex.eq_empty_of_lt_of_eq_zero i h hk).le q.2.1

/-- The objects of the space of structured `n`-dimensional bordisms in `d > n` box directions
are empty. -/
theorem graph_eq_empty_of_lt (h : n < d)
    (p : ((PBordStr F E n d).obj (op fun _ => ⦋0⦌)).obj (op ⦋l⦌)) : p.1.2 = ∅ :=
  graph_eq_empty_of_lt_of_eq_zero (k := fun _ => 0) ⟨0, by omega⟩ (by simpa using h) rfl p

/-! ### The `Γ`-object: simplices -/

/-- The `1`-tuple given by a structured simplex embedded in `ℝ^r × ℝ^d`. -/
noncomputable def single (σ : StrSimplex F E r n d k l) :
    (((PBordStrGamma F E n d).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  ⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- A `1`-tuple determines the structured simplex that gives it. -/
theorem single_injective (σ τ : StrSimplex F E r n d k l) (h : single σ = single τ) : σ = τ :=
  ofStr_injective σ τ (Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h)
    (congrFun (congrArg (fun p => p.1.2) h) 0)))

/-- The value at `⟨1⟩` is the space of structured bordisms: a `1`-tuple is its only entry. -/
theorem exists_iso_one (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (n d : ℕ) :
    ∃ φ : (PBordStrGamma F E n d).obj (1 : ℕ) ≅ PBordStr F E n d,
      ∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K).obj L),
        ((φ.hom.app K).app L p).1.1 = p.1.1 ∧ ((φ.hom.app K).app L p).1.2 = p.1.2 0 := by
  refine ⟨NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => Equiv.toIso
        { toFun := fun p => ⟨(p.1.1, p.1.2 0), by
            obtain ⟨⟨r, h⟩, -⟩ := p.2
            obtain ⟨σ, hI, hG⟩ := h 0
            exact ⟨r, σ, hI, hG⟩⟩
          invFun := fun q => ⟨(q.1.1, fun _ => q.1.2), by
            obtain ⟨r, σ, hI, hG⟩ := q.2
            exact ⟨⟨r, fun _ => ⟨σ, hI, hG⟩⟩, fun β β' h => absurd (Subsingleton.elim β β') h⟩⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun β => by
            rw [Subsingleton.elim β 0]))
          right_inv := fun q => rfl })
      (fun f => by
        ext p : 3
        rfl))
    (fun g => by
      ext L p : 4
      rfl), fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The value at `⟨0⟩` consists of the empty tuples: it has exactly one simplex for each choice
of intervals. -/
theorem existsUnique_zero (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃! p : (((PBordStrGamma F E n d).obj (0 : ℕ)).obj K).obj L, p.1.1 = I :=
  ⟨⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, rfl,
    fun _ hq => Subtype.ext (Prod.ext hq (funext fun β => β.elim0))⟩

/-- At `⟨0⟩` the forgetful map to the `Γ`-object of embedded bordisms is a bijection: the empty
tuple carries no structure. -/
theorem bijective_forget_zero :
    Function.Bijective fun p : (((PBordStrGamma F E n d).obj (0 : ℕ)).obj K).obj L =>
      (((PBordStrGamma.forget F E n d).app (0 : ℕ)).app K).app L p := by
  constructor
  · intro p q h
    have hI : p.1.1 = q.1.1 := congrArg (fun y => PBordGamma.intervals y) h
    exact Subtype.ext (Prod.ext hI (funext fun β => β.elim0))
  · intro y
    exact ⟨⟨(y.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩,
      Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))⟩

/-- The simplices of the value at `⟨m⟩` are the `m`-tuples of simplices of the space of
structured bordisms with the same intervals, over pairwise disjoint manifolds; in particular the
entries of such a tuple always lie in a common `ℝ^r`. -/
theorem exists_iff (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len)
    (G : Fin m → Set (GraphInf F E d L.unop.len)) :
    (∃ p : (((PBordStrGamma F E n d).obj m).obj K).obj L, p.1.1 = I ∧ p.1.2 = G) ↔
      (∀ β, ∃ q : ((PBordStr F E n d).obj K).obj L, q.1.1 = I ∧ q.1.2 = G β) ∧
        Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (G β)) := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨fun β => ?_, hdisj⟩
    obtain ⟨σ, hI, hG⟩ := h β
    exact ⟨⟨(_, _), r, σ, hI, hG⟩, rfl, rfl⟩
  · rintro ⟨h, hdisj⟩
    have hr : ∀ β, ∃ (r : ℕ)
        (σ : StrSimplex F E r n d (fun i => (K.unop i).len) L.unop.len),
        σ.I = I ∧ σ.graphInf = G β := by
      intro β
      obtain ⟨q, hqI, hqG⟩ := h β
      obtain ⟨r, σ, hI, hG⟩ := q.2
      exact ⟨r, σ, hI.trans hqI, hG.trans hqG⟩
    choose r σ hσI hσG using hr
    have hτ : ∀ β, ∃ τ : StrSimplex F E (Finset.univ.sup r) n d (fun i => (K.unop i).len)
        L.unop.len, τ.I = I ∧ τ.graphInf = G β := by
      intro β
      obtain ⟨τ, hτI, hτG⟩ := (σ β).exists_graphInf_eq (Finset.le_sup (Finset.mem_univ β))
      exact ⟨τ, hτI.trans (hσI β), hτG.trans (hσG β)⟩
    exact ⟨⟨(I, G), ⟨_, hτ⟩, hdisj⟩, rfl, rfl⟩

/-- Every entry of a tuple is a simplex of the space of structured bordisms with the intervals
of the tuple. -/
theorem exists_entry (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ∃ q : ((PBordStr F E n d).obj K).obj L, q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 β := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h β
  exact ⟨⟨(_, _), r, σ, hI, hG⟩, rfl, rfl⟩

/-- The manifolds under the entries of a tuple are pairwise disjoint. -/
theorem disjoint_support (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') :
    Disjoint (GraphInf.support F E (p.1.2 β)) (GraphInf.support F E (p.1.2 β')) :=
  p.2.2 h

/-- A tuple has no repeated entry, except for the empty bordism. -/
theorem eq_empty_of_eq (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') (he : p.1.2 β = p.1.2 β') : p.1.2 β = ∅ := by
  have hd := disjoint_support p h
  rw [← he, disjoint_self] at hd
  exact Set.image_eq_empty.1 hd

/-! ### The `Γ`-object: maps -/

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` of Segal's category, sending both `1` and `2` to `1`. -/
def fold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => if j = 0 then (0 : Fin 2) else 1
      map_point := rfl }

/-- The swap `⟨2⟩ ⟶ ⟨2⟩` of Segal's category, exchanging `1` and `2`. -/
def swap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := ![(0 : Fin 3), 2, 1]
      map_point := rfl }

/-- The fold map takes the union of the two entries of a pair and keeps the intervals: it is
the disjoint union of structured bordisms. -/
theorem map_fold (p : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrGamma F E n d).map fold).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordStrGamma F E n d).map fold).app K).app L p).1.2 0 = p.1.2 0 ∪ p.1.2 1 := by
  refine ⟨rfl, ?_⟩
  ext x
  change x ∈ ⋃ β : Fin 2, ⋃ (_ : fold.hom.toFun β.succ = (0 : Fin 1).succ), p.1.2 β ↔ _
  simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two, Set.mem_union]
  exact or_congr (and_iff_right rfl) (and_iff_right rfl)

/-- The Segal morphism `γ_β` picks the entry `β` of a tuple. -/
theorem map_segalMorphism (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordStrGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.2 0 =
      p.1.2 β := by
  ext x
  change x ∈ ⋃ β' : Fin m, ⋃ (_ : (if β'.succ.val = β.succ.val then (1 : Fin 2) else 0) =
    (0 : Fin 1).succ), p.1.2 β' ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β', h, hx⟩
    by_cases hβ : β'.succ.val = β.succ.val
    · exact Fin.succ_injective _ (Fin.ext hβ) ▸ hx
    · rw [if_neg hβ] at h
      exact absurd h (by decide)
  · intro hx
    exact ⟨β, by rw [if_pos rfl]; rfl, hx⟩

/-- The Segal morphisms keep the intervals of a tuple. -/
theorem map_segalMorphism_intervals (p : (((PBordStrGamma F E n d).obj m).obj K).obj L)
    (β : Fin m) :
    ((((PBordStrGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.1 = p.1.1 :=
  rfl

/-- A tuple with at least one entry is determined by its images under the Segal morphisms: the
Segal map to the power of the value at `⟨1⟩` is injective on every level. -/
theorem segalMorphism_injective (hm : 0 < m)
    (p q : (((PBordStrGamma F E n d).obj m).obj K).obj L)
    (h : ∀ β : Fin m,
      (((PBordStrGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p =
        (((PBordStrGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L q) :
    p = q := by
  have hI : p.1.1 = q.1.1 := by
    rw [← map_segalMorphism_intervals p ⟨0, hm⟩, ← map_segalMorphism_intervals q ⟨0, hm⟩,
      h ⟨0, hm⟩]
  have hG : p.1.2 = q.1.2 := funext fun β => by
    rw [← map_segalMorphism p β, ← map_segalMorphism q β, h β]
  exact Subtype.ext (Prod.ext hI hG)

/-- The swap exchanges the two entries of a pair. -/
theorem map_swap (p : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrGamma F E n d).map swap).app K).app L p).1.2 0 = p.1.2 1 ∧
      ((((PBordStrGamma F E n d).map swap).app K).app L p).1.2 1 = p.1.2 0 := by
  constructor
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : swap.hom.toFun β.succ = (0 : Fin 2).succ), p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.2,
      fun h => Or.inr ⟨rfl, h⟩⟩
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : swap.hom.toFun β.succ = (1 : Fin 2).succ), p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (by decide),
      fun h => Or.inl ⟨rfl, h⟩⟩

/-- The vertex `j` of an `l`-simplex of the value at `⟨m⟩` is the tuple of the members over the
vertex `j` of the extended simplex: the graph of each entry consists of the triples of the graph
of that entry that lie over the vertex. -/
theorem map_const_tuple (p : (((PBordStrGamma F E n d).obj m).obj K).obj (op ⦋l⦌))
    (j : Fin (l + 1)) (β : Fin m) :
    ((((PBordStrGamma F E n d).obj m).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p).1.2 β =
      {z | (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex j), z.1.2), z.2) ∈ p.1.2 β} := by
  ext z
  change (((z.1.1.1, z.1.1.2.1, ExtSimplex.map _ z.1.1.2.2), z.1.2), z.2) ∈ p.1.2 β ↔ _
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- The source of a `1`-morphism of tuples of structured bordisms in one box direction, its face
named by `δ 1`, keeps the first interval and, in every entry, the part of the graph over the
points before its right end. -/
theorem entry_source (p : (((PBordStrGamma F E n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L)
    (β : Fin m) :
    (∀ s, (((((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).b 0 s =
        (p.1.1 0).b 0 s) ∧
      ((((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 β =
        {z | z ∈ p.1.2 β ∧ z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2} := by
  refine ⟨fun _ => rfl, ?_⟩
  obtain ⟨q, hqI, hqG⟩ := exists_entry p β
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).2⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨(hqI ▸ graph_subset_box q z (hqG ▸ hz) 0).1, hb⟩

/-- The target of a `1`-morphism of tuples of structured bordisms in one box direction, its face
named by `δ 0`, keeps the last interval and, in every entry, the part of the graph over the
points beyond its left end. -/
theorem entry_target (p : (((PBordStrGamma F E n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L)
    (β : Fin m) :
    (∀ s, (((((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).a 0 s =
        (p.1.1 0).a 1 s) ∧
      ((((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 β =
        {z | z ∈ p.1.2 β ∧ (p.1.1 0).a 1 z.1.1.2.2 < z.1.1.2.1 0} := by
  refine ⟨fun _ => rfl, ?_⟩
  obtain ⟨q, hqI, hqG⟩ := exists_entry p β
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).1⟩
  · rintro ⟨hz, ha⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨ha, (hqI ▸ graph_subset_box q z (hqG ▸ hz) 0).2⟩

/-- The forgetful map sends a tuple of structured bordisms to the tuple of the manifolds under
its entries, with the same intervals. -/
theorem forget_app (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    PBordGamma.intervals ((((PBordStrGamma.forget F E n d).app m).app K).app L p) = p.1.1 ∧
      PBordGamma.total ((((PBordStrGamma.forget F E n d).app m).app K).app L p) β =
        GraphInf.support F E (p.1.2 β) :=
  ⟨rfl, rfl⟩

/-! ### Pairs of disjoint structured simplices -/

/-- Two structured simplices embedded in the same `ℝ^r × ℝ^d`, with the same intervals, whose
manifolds are disjoint form a pair: the manifolds under its two entries are the two manifolds.
Nothing more is asked; the two manifolds may lie over the same points of the boxes. -/
theorem exists_pair (σ τ : StrSimplex F E r n d k l) (hI : σ.I = τ.I) (hM : Disjoint σ.M τ.M) :
    ∃ p : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌),
      PBordGamma.total ((((PBordStrGamma.forget F E n d).app (2 : ℕ)).app _).app _ p) 0 =
          Total.toInf '' σ.M ∧
        PBordGamma.total ((((PBordStrGamma.forget F E n d).app (2 : ℕ)).app _).app _ p) 1 =
          Total.toInf '' τ.M := by
  have hdisj : Disjoint (GraphInf.support F E σ.graphInf) (GraphInf.support F E τ.graphInf) := by
    unfold GraphInf.support
    rw [σ.image_graphInf, τ.image_graphInf]
    exact (Set.disjoint_image_iff Total.toInf_injective).2 hM
  refine ⟨⟨(σ.I, ![σ.graphInf, τ.graphInf]), ⟨r, fun β => ?_⟩, ?_⟩, σ.image_graphInf,
    τ.image_graphInf⟩
  · fin_cases β
    · exact ⟨σ, rfl, rfl⟩
    · exact ⟨τ, hI.symm, rfl⟩
  · intro β β' h
    fin_cases β <;> fin_cases β'
    · exact absurd rfl h
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl h

/-! ### Example: two points with labels in `X` -/

/-- A family of `0`-dimensional bordisms all of whose points are sent to the point `x` of `X`,
for a bundle whose fibres are zero: the vertical tangent spaces and the fibres are zero, and so
are the isomorphisms between them. -/
noncomputable def constStr [∀ x, Subsingleton (E x)] (σ : PBordSimplex r 0 d k l) (x : X) :
    StrSimplex F E r 0 d k l :=
  StrSimplex.ofContinuous σ (fun _ => x) continuous_const
    (fun y =>
      haveI : Subsingleton (verticalSpace σ.M (y : Total r d l)) :=
        Module.finrank_zero_iff.1 (σ.finrank_verticalSpace y.2)
      LinearEquiv.ofSubsingleton _ _)
    (continuous_of_const fun _ _ => congrArg _ (Subsingleton.elim _ _))

/-- The graph of a non-empty family of points sent to `x` lies over `x`. -/
theorem proj_constStr_graphInf [∀ x, Subsingleton (E x)] (σ : PBordSimplex r 0 d k l) (x : X)
    (h : σ.M.Nonempty) :
    (fun z : GraphInf F E d l => z.2.proj) '' (constStr (F := F) (E := E) σ x).graphInf = {x} := by
  ext x'
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨y, hy⟩ := h
    exact ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, rfl⟩

/-- Example of a pair with two entries that are not empty, for a bundle whose fibres are zero:
the points at the heights `3/8` and `5/8`, both in the gap between the intervals `[0, 1/4]` and
`[3/4, 1]`, sent to the points `x` and `y` of `X`, form a pair of disjoint structured
`0`-dimensional bordisms.  Its first entry is the point at the height `3/8` and lies over `x`,
its second entry is the point at the height `5/8` and lies over `y`. -/
theorem exists_two_points [∀ x, Subsingleton (E x)] (x y : X) :
    ∃ p : (((PBordStrGamma F E 0 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      ((fun z => z.2.1 0) '' GraphInf.support F E (p.1.2 0) = {(3 / 8 : ℝ)} ∧
        (fun z => z.2.1 0) '' GraphInf.support F E (p.1.2 1) = {(5 / 8 : ℝ)}) ∧
      (fun z : GraphInf F E 1 0 => z.2.proj) '' p.1.2 0 = {x} ∧
      (fun z : GraphInf F E 1 0 => z.2.proj) '' p.1.2 1 = {y} := by
  have hlevel : ∀ c : ℝ, (fun z : TotalInf 1 0 => z.2.1 0) ''
      (Total.toInf '' {u : Total 0 1 0 | u.2.1 0 = c}) = {c} := by
    intro c
    ext c'
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact hu
    · rintro rfl
      exact ⟨_, ⟨(0, fun _ => c', ExtSimplex.vertex 0), rfl, rfl⟩, rfl⟩
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_gapPoint (3 / 8) (by norm_num) (by norm_num)
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_gapPoint (5 / 8) (by norm_num) (by norm_num)
  have hσ : (fun z : TotalInf 1 0 => z.2.1 0) ''
      GraphInf.support F E (constStr (F := F) (E := E) σ x).graphInf = {3 / 8} := by
    rw [GraphInf.support, StrSimplex.image_graphInf]
    exact hσM ▸ hlevel _
  have hτ : (fun z : TotalInf 1 0 => z.2.1 0) ''
      GraphInf.support F E (constStr (F := F) (E := E) τ y).graphInf = {5 / 8} := by
    rw [GraphInf.support, StrSimplex.image_graphInf]
    exact hτM ▸ hlevel _
  have hdisj : Disjoint (GraphInf.support F E (constStr (F := F) (E := E) σ x).graphInf)
      (GraphInf.support F E (constStr (F := F) (E := E) τ y).graphInf) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h1 : z.2.1 0 ∈ ({3 / 8} : Set ℝ) := hσ ▸ ⟨z, hz, rfl⟩
    have h2 : z.2.1 0 ∈ ({5 / 8} : Set ℝ) := hτ ▸ ⟨z, hz', rfl⟩
    rw [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    norm_num at h2
  have hσne : σ.M.Nonempty := hσM ▸ ⟨(0, fun _ => 3 / 8, ExtSimplex.vertex 0), rfl⟩
  have hτne : τ.M.Nonempty := hτM ▸ ⟨(0, fun _ => 5 / 8, ExtSimplex.vertex 0), rfl⟩
  refine ⟨⟨(fun _ => cupIntervals,
    ![(constStr (F := F) (E := E) σ x).graphInf, (constStr (F := F) (E := E) τ y).graphInf]),
    ⟨0, fun β => ?_⟩, ?_⟩, ⟨hσ, hτ⟩, proj_constStr_graphInf σ x hσne,
    proj_constStr_graphInf τ y hτne⟩
  · fin_cases β
    · exact ⟨_, hσI, rfl⟩
    · exact ⟨_, hτI, rfl⟩
  · intro β β' h
    fin_cases β <;> fin_cases β'
    · exact absurd rfl h
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl h

/-- The union of two points is a bordism with two points: the fold map sends the pair of the
points at the heights `3/8` and `5/8` to a structured bordism whose points have these two
heights. -/
theorem exists_fold_two_points [∀ x, Subsingleton (E x)] (x y : X) :
    ∃ p : (((PBordStrGamma F E 0 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      (fun z => z.2.1 0) '' PBordGamma.total
        ((((PBordStrGamma.forget F E 0 1).app (1 : ℕ)).app _).app _
          ((((PBordStrGamma F E 0 1).map fold).app _).app _ p)) 0 = {(3 / 8 : ℝ), 5 / 8} := by
  obtain ⟨p, ⟨h0, h1⟩, -, -⟩ := exists_two_points (F := F) (E := E) x y
  refine ⟨p, ?_⟩
  have hu : PBordGamma.total ((((PBordStrGamma.forget F E 0 1).app (1 : ℕ)).app _).app _
      ((((PBordStrGamma F E 0 1).map fold).app _).app _ p)) 0 =
      GraphInf.support F E (p.1.2 0) ∪ GraphInf.support F E (p.1.2 1) := by
    refine (forget_app _ 0).2.trans ?_
    rw [(map_fold p).2]
    exact Set.image_union _ _ _
  rw [hu, Set.image_union, h0, h1]
  rfl

/-! ### Example: a structured simplex beside the empty bordism -/

/-- The graph of the empty family is empty. -/
theorem graphInf_emptyStr (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (StrSimplexSanity.emptyStr F E r n I).graphInf = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => absurd q.2.1 (Set.notMem_empty _)

/-- Gluing of tuples, the strict Segal condition for the `Γ`-object in one cutting direction: two
composable tuples of structured bordisms with equally many entries are the front and the back part
of exactly one tuple; the glued entries are pairwise disjoint since their parts are. -/
theorem existsUnique_glue_tuple (p q : ℕ)
    (x₁ : (((PBordStrGamma F E n 1).obj m).obj (op fun _ => ⦋p⦌)).obj L)
    (x₂ : (((PBordStrGamma F E n 1).obj m).obj (op fun _ => ⦋q⦌)).obj L)
    (h : (((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ =>
          SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) :
          op (fun _ : Fin 1 => ⦋p⦌) ⟶ op fun _ => ⦋0⦌)).app L x₁ =
        (((PBordStrGamma F E n 1).obj m).map (Quiver.Hom.op fun _ =>
          SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 :
          op (fun _ : Fin 1 => ⦋q⦌) ⟶ op fun _ => ⦋0⦌)).app L x₂) :
    ∃! x : (((PBordStrGamma F E n 1).obj m).obj (op fun _ => ⦋p + q⦌)).obj L,
      (((PBordStrGamma F E n 1).obj m).map
          (Quiver.Hom.op fun _ => SimplexCategory.subinterval 0 p (by omega) :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋p⦌)).app L x = x₁ ∧
        (((PBordStrGamma F E n 1).obj m).map
          (Quiver.Hom.op fun _ => SimplexCategory.subinterval p q le_rfl :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋q⦌)).app L x = x₂ := by
  let g₁ : Fin (p + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).toOrderHom
  let g₂ : Fin (q + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) p q le_rfl).toOrderHom
  have hg₁ : ∀ j, (g₁ j : ℕ) = j := fun _ => rfl
  have hg₂ : ∀ j, (g₂ j : ℕ) = j + p := fun _ => rfl
  -- the entries, and the empty bordism with the same intervals
  let e₁ : Fin m → ((PBordStr F E n 1).obj (op fun _ => ⦋p⦌)).obj L := fun β =>
    ⟨(x₁.1.1, x₁.1.2 β), x₁.2.1.imp fun _ h => h β⟩
  let e₂ : Fin m → ((PBordStr F E n 1).obj (op fun _ => ⦋q⦌)).obj L := fun β =>
    ⟨(x₂.1.1, x₂.1.2 β), x₂.2.1.imp fun _ h => h β⟩
  let o₁ : ((PBordStr F E n 1).obj (op fun _ => ⦋p⦌)).obj L :=
    ⟨(x₁.1.1, ∅), 0, StrSimplexSanity.emptyStr F E 0 n x₁.1.1, rfl, graphInf_emptyStr 0 n _⟩
  let o₂ : ((PBordStr F E n 1).obj (op fun _ => ⦋q⦌)).obj L :=
    ⟨(x₂.1.1, ∅), 0, StrSimplexSanity.emptyStr F E 0 n x₂.1.1, rfl, graphInf_emptyStr 0 n _⟩
  obtain ⟨y, ⟨hy₁, hy₂⟩, -⟩ := existsUnique_glue p q o₁ o₂ (Subtype.ext (Prod.ext
    (congrArg (fun w => w.1.1) h :) ((Set.empty_inter _).trans (Set.empty_inter _).symm)))
  have hyI₁ : (fun i => (y.1.1 i).reindex g₁) = x₁.1.1 := congrArg (fun z => z.1.1) hy₁
  have hyI₂ : (fun i => (y.1.1 i).reindex g₂) = x₂.1.1 := congrArg (fun z => z.1.1) hy₂
  choose z hz hzu using fun β => existsUnique_glue p q (e₁ β) (e₂ β) (Subtype.ext (Prod.ext
    (congrArg (fun w => w.1.1) h :) (congrArg (fun w => w.1.2 β) h :)))
  have hzI : ∀ β, (z β).1.1 = y.1.1 := fun β => funext fun i =>
    IntSimplex.eq_of_reindex_eq _ _ g₁ g₂ hg₁ hg₂
      ((congrFun (congrArg (fun w => w.1.1) (hz β).1) i).trans (congrFun hyI₁ i).symm)
      ((congrFun (congrArg (fun w => w.1.1) (hz β).2) i).trans (congrFun hyI₂ i).symm)
  have hz₁ : ∀ β, (z β).1.2 ∩ {w | w.1.1.2 ∈ boxFamily fun i => ((z β).1.1 i).reindex g₁} =
      x₁.1.2 β := fun β => congrArg (fun w => w.1.2) (hz β).1
  have hz₂ : ∀ β, (z β).1.2 ∩ {w | w.1.1.2 ∈ boxFamily fun i => ((z β).1.1 i).reindex g₂} =
      x₂.1.2 β := fun β => congrArg (fun w => w.1.2) (hz β).2
  obtain ⟨x, hxI, hxG⟩ := (exists_iff (K := op fun _ => ⦋p + q⦌) y.1.1 fun β => (z β).1.2).2
    ⟨fun β => ⟨z β, hzI β, rfl⟩, fun β β' hβ => Set.disjoint_left.2 (by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hww'⟩
      have hbox := boxFamily_subset_union_reindex (z β).1.1 g₁ g₂ hg₁ hg₂
        (graph_subset_box (z β) w hw)
      have hw₂ : w'.1.1.2 = w.1.1.2 := congrArg Prod.snd hww'
      rcases hbox with hb | hb
      · refine Set.disjoint_left.1 (disjoint_support x₁ hβ)
          ⟨w, (hz₁ β).subset ⟨hw, hb⟩, rfl⟩ ⟨w', (hz₁ β').subset ⟨hw', ?_⟩, hww'⟩
        rw [Set.mem_ofPred_eq, hw₂, hzI β', ← hzI β]
        exact hb
      · refine Set.disjoint_left.1 (disjoint_support x₂ hβ)
          ⟨w, (hz₂ β).subset ⟨hw, hb⟩, rfl⟩ ⟨w', (hz₂ β').subset ⟨hw', ?_⟩, hww'⟩
        rw [Set.mem_ofPred_eq, hw₂, hzI β', ← hzI β]
        exact hb)⟩
  refine ⟨x, ⟨Subtype.ext (Prod.ext ?_ (funext fun β => ?_)),
    Subtype.ext (Prod.ext ?_ (funext fun β => ?_))⟩, fun x' hx' => ?_⟩
  · change (fun i => (x.1.1 i).reindex g₁) = _
    rw [hxI, hyI₁]
  · change x.1.2 β ∩ {w | w.1.1.2 ∈ boxFamily fun i => (x.1.1 i).reindex g₁} = _
    rw [hxI, hxG, ← hzI β]
    exact hz₁ β
  · change (fun i => (x.1.1 i).reindex g₂) = _
    rw [hxI, hyI₂]
  · change x.1.2 β ∩ {w | w.1.1.2 ∈ boxFamily fun i => (x.1.1 i).reindex g₂} = _
    rw [hxI, hxG, ← hzI β]
    exact hz₂ β
  · have hI : x'.1.1 = x.1.1 := funext fun i => IntSimplex.eq_of_reindex_eq _ _ g₁ g₂ hg₁ hg₂
      ((congrFun (congrArg (fun w => w.1.1) hx'.1) i).trans
        ((congrFun hyI₁ i).symm.trans (by rw [hxI])))
      ((congrFun (congrArg (fun w => w.1.1) hx'.2) i).trans
        ((congrFun hyI₂ i).symm.trans (by rw [hxI])))
    refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
    rw [hxG]
    exact congrArg (fun w => w.1.2) (hzu β ⟨(x'.1.1, x'.1.2 β), x'.2.1.imp fun _ h => h β⟩
      ⟨Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) hx'.1 :)
          (congrArg (fun w => w.1.2 β) hx'.1 :)),
        Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) hx'.2 :)
          (congrArg (fun w => w.1.2 β) hx'.2 :))⟩)

/-- The pair formed by a structured simplex and the empty bordism. -/
noncomputable def pairWithEmpty (σ : StrSimplex F E r n d k l) :
    (((PBordStrGamma F E n d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  ⟨(σ.I, ![σ.graphInf, ∅]), ⟨r, fun β => by
      fin_cases β
      · exact ⟨σ, rfl, rfl⟩
      · exact ⟨StrSimplexSanity.emptyStr F E r n σ.I, rfl, graphInf_emptyStr r n σ.I⟩⟩, by
    intro β β' h
    fin_cases β <;> fin_cases β' <;> simp [GraphInf.support, Function.onFun] at h ⊢⟩

/-- The empty bordism is a unit for the disjoint union: the fold map sends the pair of a
structured simplex and the empty bordism to the simplex. -/
theorem map_fold_pairWithEmpty (σ : StrSimplex F E r n d k l) :
    (((PBordStrGamma F E n d).map fold).app _).app _ (pairWithEmpty σ) = single σ := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  rw [Subsingleton.elim β 0]
  refine ((map_fold (pairWithEmpty σ)).2).trans ?_
  show σ.graphInf ∪ ∅ = σ.graphInf
  rw [Set.union_empty]

/-- The two Segal morphisms send the pair of a structured simplex and the empty bordism to the
simplex and to the empty bordism. -/
theorem map_segalMorphism_pairWithEmpty (σ : StrSimplex F E r n d k l) :
    (((PBordStrGamma F E n d).map (SegalGamma.segalMorphism 2 0)).app _).app _
        (pairWithEmpty σ) = single σ ∧
      (((PBordStrGamma F E n d).map (SegalGamma.segalMorphism 2 1)).app _).app _
        (pairWithEmpty σ) = single (StrSimplexSanity.emptyStr F E r n σ.I) := by
  constructor
  · refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    rw [Subsingleton.elim β 0]
    exact map_segalMorphism (pairWithEmpty σ) 0
  · refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    rw [Subsingleton.elim β 0]
    refine (map_segalMorphism (pairWithEmpty σ) 1).trans ?_
    exact (graphInf_emptyStr r n σ.I).symm

/-- The swap moves the pair of a non-empty structured simplex and the empty bordism. -/
theorem map_swap_pairWithEmpty_ne (σ : StrSimplex F E r n d k l) (h : σ.M.Nonempty) :
    (((PBordStrGamma F E n d).map swap).app _).app _ (pairWithEmpty σ) ≠ pairWithEmpty σ := by
  intro he
  have h1 := (map_swap (pairWithEmpty σ)).1
  rw [he] at h1
  have h2 : σ.graphInf = ∅ := h1
  obtain ⟨x, hx⟩ := h
  have h3 : (((x.toInf, (extendZero r 0, 0)), σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) :
      GraphInf F E d l) ∈ σ.graphInf := ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  rw [h2] at h3
  exact h3

end General

/-! ### Example: the structured cube -/

section Cube

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- The open unit cube of `ℝ^n`, sent to the point `x` of `X`, with the isomorphism `g` from its
tangent spaces `ℝ^n` onto the fibre of `E` over `x`: an object of the space of bordisms with an
`(X, E)`-structure. -/
noncomputable def cube (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    ((PBordStr F E n n).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌) :=
  ofStr (StrSimplex.box (fun _ => IntSimplex.unitFamily 0 0) x g)

/-- The graph of the structured cube: over each point `t` of the open unit cube, placed at the
origin of `ℝ^∞`, every vector `w` of `ℝ^n` is a tangent vector, and the structure sends it to
`g w` in the fibre over `x`. -/
theorem mem_cube_graph (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) (z : GraphInf F E n 0) :
    z ∈ (cube (F := F) x g).1.2 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨x, g z.1.2.2⟩ :=
  FramedPointSanity.mem_graphInf_box _ x g z

/-- The structured cube remembers its isomorphism: different isomorphisms onto the fibre over
one point give different objects. -/
theorem cube_injective (x : X) :
    Function.Injective (cube (F := F) (n := n) x : ((Fin n → ℝ) ≃ₗ[ℝ] E x) → _) := by
  intro g h hc
  refine LinearEquiv.ext fun w => ?_
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)), ⟨x, g w⟩) :
      GraphInf F E n 0) ∈ (cube (F := F) x g).1.2 :=
    (mem_cube_graph x g _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [hc, mem_cube_graph] at hz
  exact TotalSpace.mk_inj.1 hz.2.2.2

/-- The structured cube remembers its point of `X`: cubes sent to different points are different
objects. -/
theorem cube_ne_of_ne {x y : X} (hxy : x ≠ y) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x)
    (h : (Fin n → ℝ) ≃ₗ[ℝ] E y) : cube (F := F) x g ≠ cube y h := by
  intro hc
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨x, g 0⟩) :
      GraphInf F E n 0) ∈ (cube (F := F) x g).1.2 :=
    (mem_cube_graph x g _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [hc, mem_cube_graph] at hz
  exact hxy (congrArg TotalSpace.proj hz.2.2.2)

end Cube

section Point

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The point with the structure of an orthonormal frame is the `1`-tuple of the unit cube with
the isomorphism that sends the coordinate vectors to the vectors of the frame. -/
theorem single_box_eq_point (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    single (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
      (fun _ : Fin n => IntSimplex.unitFamily 0 0) x
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv)) =
      PBordStrGamma.point x b :=
  rfl

end Point

/-! ### Kan complexes in place of the levels -/

section Kan

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- The intervals of a simplex are ordered at every parameter of the family, and so a level with at
least two intervals in some direction is no Kan complex. -/
theorem not_kanComplex (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d)
    (hi : 0 < (K.unop i).len) : ¬ SSet.KanComplex (((PBordStrGamma F E n d).obj m).obj K) :=
  PBordStrGamma.not_kanComplex F E n m K i hi

variable (F E n d) in
/-- The `Γ`-object of structured bordisms is weakly equivalent, level by level, to one all of whose
levels are Kan complexes. -/
theorem exists_kanComplex :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordStrGamma F E n d ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m K, SSet.KanComplex ((P.obj m).obj K) :=
  exists_isWeakEquivalence_app_app_kanComplex (PBordStrGamma F E n d)

end Kan

end HigherBord.StructuredSanity
