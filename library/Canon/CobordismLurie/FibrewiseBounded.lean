import Canon.CobordismLurie.FibrewiseSimplex
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Structured
import Canon.Bordism.Higher.Framed

/-!
# The `Γ`-object of fibrewise bounded bordisms

The tuples of pairwise disjoint `(X, E)`-bordisms, in families of which each member is bounded in
the auxiliary vector space, form a functor from Segal's category `Γ` to `d`-uple simplicial
spaces.  The structure maps are those of the library's bordisms: pullback along maps of extended
simplices, selection of intervals with cutting of the manifold, and unions over the fibres of
pointed maps.  The library's bordisms, bounded over whole extended simplices, are included in
them.

## Main definitions

* `CobordismLurie.FibStrTuple F E n d m k l`: the simplices of the value at `⟨m⟩`.
* `CobordismLurie.PBordStrFibGamma F E n d`: the functor from `Γ` to `d`-uple simplicial spaces.
* `CobordismLurie.PBordStrGamma.toFib F E n d`: the inclusion of the bounded bordisms.
* `CobordismLurie.PBordFrFibGamma n d`, `CobordismLurie.PBordFrGamma.toFib n d`: their framed
  cases.
-/

open CategoryTheory Opposite Bundle HigherBord

namespace CobordismLurie

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {n d l m m' : ℕ} {k k' : Fin d → ℕ}

variable (F E) in
/-- An `l`-simplex of the level `k` of the fibrewise bounded `m`-tuples of disjoint structured
bordisms: common intervals and `m` subsets of the graph space which, for one `r`, are the graphs
of fibrewise bounded structured families in `ℝ^r × ℝ^d` with these intervals, the manifolds under
them being pairwise disjoint. -/
def FibStrTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × (Fin m → Set (GraphInf F E d l)) //
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F E r n d k l,
      σ.I = p.1 ∧ σ.graphInf = p.2 β) ∧
    Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (p.2 β))}

namespace FibStrTuple

/-- The restricted intervals and the preimages of the graphs form a tuple again. -/
theorem spatial_property (f : Fin (m' + 1) → Fin (l + 1)) (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F E r n d k m',
        σ.I = (fun i => (p.1.1 i).spatial f) ∧ σ.graphInf = GraphInf.map f ⁻¹' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (GraphInf.map f ⁻¹' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := h β
    rw [← hI, ← hG]
    exact σ.exists_spatial f
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    refine Set.disjoint_left.1 (hdisj hββ') ⟨GraphInf.map f z, hz, rfl⟩
      ⟨GraphInf.map f z', hz', ?_⟩
    have hzz'' : z'.1.1 = z.1.1 := hzz'
    change TotalInf.map f z'.1.1 = TotalInf.map f z.1.1
    rw [hzz'']

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and each graph is replaced by its preimage. -/
def spatial (f : Fin (m' + 1) → Fin (l + 1)) (p : FibStrTuple F E n d m k l) :
    FibStrTuple F E n d m k m' :=
  ⟨(fun i => (p.1.1 i).spatial f, fun β => GraphInf.map f ⁻¹' p.1.2 β), spatial_property f p⟩

/-- The selected intervals and the parts of the graphs over their boxes form a tuple again. -/
theorem reindex_property (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F E r n d k' l,
        σ.I = (fun i => (p.1.1 i).reindex (g i)) ∧ σ.graphInf =
          p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E
        (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)})) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' =>
    (hdisj hββ').mono (Set.image_mono Set.inter_subset_left)
      (Set.image_mono Set.inter_subset_left)⟩
  obtain ⟨σ, hI, hG⟩ := h β
  rw [← hI, ← hG]
  exact σ.exists_reindex g

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and each
graph is cut down to its part over the boxes of the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : FibStrTuple F E n d m k l) :
    FibStrTuple F E n d m k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}),
    reindex_property g p⟩

/-- The intervals and the unions of the graphs over the fibres of a map of pointed sets form a
tuple again. -/
theorem gamma_property (f : Fin (m + 1) → Fin (m' + 1)) (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ j : Fin m', ∃ σ : FibStrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun j : Fin m' =>
        GraphInf.support F E (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hσI hσG using h
  have hsupp : ∀ β, GraphInf.support F E (p.1.2 β) = Total.toInf '' (σ β).M := fun β => by
    rw [← hσG]
    exact (σ β).image_graphInf
  refine ⟨⟨r, fun j => ?_⟩, fun j j' hjj' => ?_⟩
  · obtain ⟨τ, hτI, hτG⟩ := FibStrSimplex.exists_iUnion_graphInf p.1.1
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

/-- The action of a map `f : ⟨m⟩ → ⟨m'⟩` of pointed sets: the intervals are kept and the `j`-th
new entry is the union of the entries sent to `j`. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : FibStrTuple F E n d m k l) :
    FibStrTuple F E n d m' k l :=
  ⟨(p.1.1, fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β), gamma_property f p⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : FibStrTuple F E n d m k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map id z ∈ p.1.2 β ↔ z ∈ p.1.2 β
  rw [GraphInf.map_id]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : FibStrTuple F E n d m k l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  funext β
  ext z
  change GraphInf.map (g ∘ f) z ∈ p.1.2 β ↔ GraphInf.map g (GraphInf.map f z) ∈ p.1.2 β
  rw [GraphInf.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : FibStrTuple F E n d m k l) : p.reindex (fun _ => OrderHom.id) = p := by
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
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : FibStrTuple F E n d m k l) :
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
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : FibStrTuple F E n d m k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : FibStrTuple F E n d m k l) : p.gamma id = p := by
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
    (hg : g 0 = 0) (p : FibStrTuple F E n d m k l) :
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
    (p : FibStrTuple F E n d m k l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : FibStrTuple F E n d m k l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext z
  simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

/-- A tuple of bordisms bounded over the whole extended simplex is a fibrewise bounded one. -/
theorem ofBounded_property (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, hdisj⟩
  obtain ⟨σ, hI, hG⟩ := h β
  rw [← hI, ← hG]
  exact FibStrSimplex.exists_of_strSimplex σ

/-- A tuple of bordisms bounded over the whole extended simplex, read as a fibrewise bounded one:
the intervals and the graphs stay. -/
def ofBounded (p : StableStrTuple F E n d m k l) : FibStrTuple F E n d m k l :=
  ⟨p.1, ofBounded_property p⟩

end FibStrTuple

variable (F E)

/-- The `d`-uple simplicial space of fibrewise bounded `m`-tuples of pairwise disjoint
`n`-dimensional `(X, E)`-bordisms. -/
def PBordStrFibTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => FibStrTuple F E n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (FibStrTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact FibStrTuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact FibStrTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (FibStrTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (FibStrTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact FibStrTuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (FibStrTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The `Γ`-object of fibrewise bounded `n`-dimensional bordisms with an `(X, E)`-structure
embedded in `ℝ^∞ × ℝ^d`.  Its value at `⟨m⟩` is the `d`-uple simplicial space of `m`-tuples of
pairwise disjoint structured families with common intervals, each lying in some common
`ℝ^r × ℝ^d` and having, over each single point of the extended simplex, bounded image in `ℝ^r`.
The structure maps pull back along maps of extended simplices and select intervals, cutting the
manifolds; a map of pointed sets takes the unions of the entries over its fibres.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.51
Convention: bounded in 9.10 (2) names no direction; in V × B(I), over |Δ^l|_e, only M = ∅ would be bounded for l > 0. It is read in V, member by member, as each M_s is a bordism (Remark 5.8). The colimit over V is the union over ℝ^r in ℝ^∞, one r for all entries, given by their graphs; d directions (source: n). -/
def PBordStrFibGamma (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordStrFibTuples F E n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (FibStrTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact FibStrTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact FibStrTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact FibStrTuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact FibStrTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

/-- The inclusion of the `(X, E)`-bordisms whose families are bounded over the whole extended
simplex into the fibrewise bounded ones, as a map of `Γ`-objects: a tuple keeps its intervals and
its graphs, hence its manifolds and structures.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: the inclusion of 6.2.1 (p.46), which drops bounded, with its target cut down to the families whose members M_s are bounded in V; at the source the whole family is. Both are readings of bounded in 9.10 (2), said without saying over what. The clause is weakened, not dropped; over a point they agree. -/
def PBordStrGamma.toFib (n d : ℕ) :
    HigherBord.PBordStrGamma F E n d ⟶ PBordStrFibGamma F E n d where
  app _ :=
    { app := fun _ => { app := fun _ => TypeCat.ofHom FibStrTuple.ofBounded }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

variable {F E}

/-- The `Γ`-object of fibrewise bounded framed `n`-dimensional bordisms embedded in
`ℝ^∞ × ℝ^d`: the case of the `(X, E)`-structures for `X` a point and `E` the trivial bundle with
fibre `ℝ^n`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: bounded in 9.10 (2) names no direction (in V × B(I) only M = ∅ would be bounded for l > 0) and is read in V, member by member, as each M_s is a bordism (Remark 5.8); the point is PUnit and ℝ^n is the Euclidean space of dimension n, as for the library's framed bordisms. -/
noncomputable def PBordFrFibGamma (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBordStrFibGamma (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d

/-- The inclusion of the framed bordisms whose families are bounded over the whole extended
simplex into the fibrewise bounded framed bordisms, as a map of `Γ`-objects.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: the inclusion of 6.2.1 (p.46), which drops bounded, for framings (9.3) and with its target cut down to the families whose members M_s are bounded in V; at the source the whole family is. Both are readings of bounded in 9.10 (2), said without saying over what: weakened, not dropped; equal for l = 0. -/
noncomputable def PBordFrGamma.toFib (n d : ℕ) :
    HigherBord.PBordFrGamma n d ⟶ PBordFrFibGamma n d :=
  PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d

end CobordismLurie
