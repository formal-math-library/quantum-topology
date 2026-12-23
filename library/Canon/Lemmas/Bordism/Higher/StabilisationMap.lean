import Canon.Lemmas.Bordism.Higher.StrProductInterval

/-!
# The stabilisation map of framed bordisms

The product with the open unit interval, in a new last box direction, sends a tuple of
pairwise disjoint framed `n`-dimensional bordisms to a tuple of pairwise disjoint framed
`(n + 1)`-dimensional bordisms, compatibly with the spatial and the simplicial structure maps
and with the action of maps of pointed sets.  So it is a map of `Γ`-objects from the framed
`n`-dimensional bordisms, extended by a constant last direction, to the framed
`(n + 1)`-dimensional bordisms, and this map is the stabilisation.

## Main definitions

* `HigherBord.GraphInf.prodInterval G`: the set of the products with the open unit interval
  of the points of a subset `G` of the graph space.
* `HigherBord.StableStrTuple.prodInterval p`: the product of a tuple of framed bordisms with
  the open unit interval.
* `HigherBord.PBordFrGamma.stabilisationMap n`: the resulting map of `Γ`-objects.

## Main results

* `HigherBord.PBordFrGamma.isStabilisation_stabilisationMap`,
  `HigherBord.PBordFrGamma.exists_isStabilisation`: the stabilisation exists.
-/

open CategoryTheory Opposite Bundle HigherCat
open scoped Simplicial

namespace HigherBord

open PBordFrGamma.IsStabilisation (graphPoint)

variable {n l m m' : ℕ}

/-! ### Products of graphs with the interval -/

/-- The point of the graph space of one dimension less under a point of the graph space: the
last box coordinates of the point and of the vector and the last coordinate of the value are
forgotten. -/
noncomputable def GraphInf.dropLast
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :
    GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l :=
  (((z.1.1.1, fun i => z.1.1.2.1 i.castSucc, z.1.1.2.2), (z.1.2.1, fun i => z.1.2.2 i.castSucc)),
    ⟨PUnit.unit, WithLp.toLp 2 fun i => z.2.2 i.castSucc⟩)

@[simp]
theorem GraphInf.dropLast_graphPoint
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)
    (t τ : ℝ) : GraphInf.dropLast (graphPoint z t τ) = z := by
  obtain ⟨⟨⟨v, x, s⟩, ⟨u, w⟩⟩, ⟨⟨⟩, e⟩⟩ := z
  simp [GraphInf.dropLast, graphPoint]

theorem GraphInf.dropLast_map (f : Fin (m' + 1) → Fin (l + 1))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) m') :
    GraphInf.dropLast (GraphInf.map f z) = GraphInf.map f (GraphInf.dropLast z) :=
  rfl

/-- The set of the products with the open unit interval of the points of a subset of the graph
space: the triples of a point `(x, t)`, a vector `(w, τ)` and the value `(e, τ)`, for
`(x, w, e)` in the subset, a number `t` strictly between `0` and `1` and a real number `τ`. -/
noncomputable def GraphInf.prodInterval
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :=
  {z | ∃ z₀ ∈ G, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ τ : ℝ, z = graphPoint z₀ t τ}

/-- A point lies in the product of a subset of the graph space with the interval exactly when
the point under it lies in the subset, the last box coordinate of its point lies strictly
between `0` and `1`, and the last coordinate of its value is the last box coordinate of its
vector. -/
theorem GraphInf.mem_prodInterval_iff
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :
    z ∈ GraphInf.prodInterval G ↔
      GraphInf.dropLast z ∈ G ∧ 0 < z.1.1.2.1 (Fin.last n) ∧ z.1.1.2.1 (Fin.last n) < 1 ∧
        z.2.2 (Fin.last n) = z.1.2.2 (Fin.last n) := by
  constructor
  · rintro ⟨z₀, hz₀, t, ht, τ, rfl⟩
    refine ⟨by rwa [GraphInf.dropLast_graphPoint], ?_, ?_, ?_⟩
    · simpa [graphPoint] using ht.1
    · simpa [graphPoint] using ht.2
    · simp [graphPoint]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨_, h1, z.1.1.2.1 (Fin.last n), ⟨h2, h3⟩, z.1.2.2 (Fin.last n), ?_⟩
    obtain ⟨⟨⟨v, x, s⟩, ⟨u, w⟩⟩, ⟨⟨⟩, e⟩⟩ := z
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)) ?_
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) x).symm
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) w).symm
    · change (⟨PUnit.unit, e⟩ : TotalSpace _ _) = ⟨PUnit.unit, _⟩
      congr 1
      ext i
      induction i using Fin.lastCases with
      | last => simpa [GraphInf.dropLast] using h4
      | cast i => simp [GraphInf.dropLast]

/-- The product with the interval of a preimage under the map of graph spaces induced by a map
of vertex sets is the preimage of the product. -/
theorem GraphInf.prodInterval_preimage_map (f : Fin (m' + 1) → Fin (l + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    GraphInf.prodInterval (GraphInf.map f ⁻¹' G) =
      GraphInf.map f ⁻¹' GraphInf.prodInterval G := by
  ext z
  rw [Set.mem_preimage, GraphInf.mem_prodInterval_iff, GraphInf.mem_prodInterval_iff]
  rfl

/-- The product with the interval of a union is the union of the products. -/
theorem GraphInf.prodInterval_iUnion₂ {ι : Sort*} {κ : ι → Sort*}
    (G : ∀ i, κ i → Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    GraphInf.prodInterval (⋃ i, ⋃ j, G i j) = ⋃ i, ⋃ j, GraphInf.prodInterval (G i j) := by
  ext z
  simp only [GraphInf.mem_prodInterval_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, j, h⟩, h'⟩
    exact ⟨i, j, h, h'⟩
  · rintro ⟨i, j, h, h'⟩
    exact ⟨⟨i, j, h⟩, h'⟩

/-- The product with the interval of the part of a subset of the graph space over a box is
the part of its product over the box with the unit interval as last side. -/
theorem GraphInf.prodInterval_inter_box {k : Fin (n + 1) → ℕ}
    (I : ∀ i : Fin n, IntSimplex (k i.castSucc) l)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    GraphInf.prodInterval (G ∩ {z | z.1.1.2 ∈ boxFamily I}) =
      GraphInf.prodInterval G ∩ {z | z.1.1.2 ∈ boxFamily (prodIntervals I)} := by
  ext z
  simp only [GraphInf.mem_prodInterval_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_boxFamily_prodIntervals]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨h1, h3, h4, h5⟩, h2, h3, h4⟩
  · rintro ⟨⟨h1, h3, h4, h5⟩, h2, -⟩
    exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

/-! ### Products of intervals with the unit interval -/

/-- Adding the unit intervals commutes with restriction along a map of vertex sets. -/
theorem prodIntervals_spatial {k : Fin (n + 1) → ℕ} (f : Fin (m' + 1) → Fin (l + 1))
    (I : ∀ i : Fin n, IntSimplex (k i.castSucc) l) :
    prodIntervals (fun i => (I i).spatial f) = fun i => (prodIntervals I i).spatial f := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [prodIntervals_last]; rfl
  | cast i => simp only [prodIntervals_castSucc]

/-- Adding the unit intervals commutes with the selection of intervals. -/
theorem prodIntervals_reindex {k k' : Fin (n + 1) → ℕ}
    (g : ∀ i : Fin (n + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (I : ∀ i : Fin n, IntSimplex (k i.castSucc) l) :
    prodIntervals (fun i => (I i).reindex (g i.castSucc)) =
      fun i => (prodIntervals I i).reindex (g i) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [prodIntervals_last]; rfl
  | cast i => simp only [prodIntervals_castSucc]

/-! ### The product of a tuple with the interval -/

namespace StableStrTuple

variable {k k' : Fin (n + 1) → ℕ}

/-- The intervals of a tuple of framed bordisms with the unit intervals in a new last
direction, and the products of its graphs with the interval, form a tuple again. -/
theorem prodInterval_property
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m (fun i => k i.castSucc) l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) (n + 1) k l,
        σ.I = prodIntervals p.1.1 ∧ σ.graphInf = GraphInf.prodInterval (p.1.2 β)) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (GraphInf.prodInterval (p.1.2 β))) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := h β
    refine ⟨σ.prodInterval (k := k), ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hG]
      exact StrSimplex.graphInf_prodInterval σ
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    rw [GraphInf.mem_prodInterval_iff] at hz hz'
    refine Set.disjoint_left.1 (hdisj hββ') ⟨GraphInf.dropLast z, hz.1, rfl⟩
      ⟨GraphInf.dropLast z', hz'.1, ?_⟩
    have hzz'' : z'.1.1 = z.1.1 := hzz'
    change (GraphInf.dropLast z').1.1 = (GraphInf.dropLast z).1.1
    simp only [GraphInf.dropLast, hzz'']

/-- The product of a tuple of pairwise disjoint framed `n`-dimensional bordisms with the open
unit interval in a new last box direction, a tuple of pairwise disjoint framed
`(n + 1)`-dimensional bordisms. -/
noncomputable def prodInterval
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m (fun i => k i.castSucc) l) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m k l :=
  ⟨(prodIntervals p.1.1, fun β => GraphInf.prodInterval (p.1.2 β)), prodInterval_property p⟩

/-- The product with the interval commutes with the spatial structure maps. -/
theorem prodInterval_spatial (f : Fin (m' + 1) → Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m (fun i => k i.castSucc) l) :
    (p.spatial f).prodInterval = (p.prodInterval (k := k)).spatial f :=
  Subtype.ext (Prod.ext (prodIntervals_spatial f p.1.1)
    (funext fun β => GraphInf.prodInterval_preimage_map f (p.1.2 β)))

/-- The product with the interval commutes with the simplicial structure maps, the source
being constant in the last direction. -/
theorem prodInterval_reindex (g : ∀ i : Fin (n + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m (fun i => k i.castSucc) l) :
    (p.reindex fun i => g i.castSucc).prodInterval = (p.prodInterval (k := k)).reindex g := by
  refine Subtype.ext (Prod.ext (prodIntervals_reindex g p.1.1) (funext fun β => ?_))
  change GraphInf.prodInterval (p.1.2 β ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i.castSucc)}) =
    GraphInf.prodInterval (p.1.2 β) ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (prodIntervals p.1.1 i).reindex (g i)}
  rw [← prodIntervals_reindex g p.1.1]
  exact GraphInf.prodInterval_inter_box _ _

/-- The product with the interval commutes with the action of maps of pointed sets. -/
theorem prodInterval_gamma {m'' : ℕ} (f : Fin (m + 1) → Fin (m'' + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m (fun i => k i.castSucc) l) :
    (p.gamma f).prodInterval = (p.prodInterval (k := k)).gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => GraphInf.prodInterval_iUnion₂ _))

end StableStrTuple

/-! ### The stabilisation map -/

/-- The map of `Γ`-objects from the framed `n`-dimensional bordisms, extended by a constant
last direction, to the framed `(n + 1)`-dimensional bordisms that sends a tuple of framed
bordisms to its product with the open unit interval in the new last box direction. -/
noncomputable def PBordFrGamma.stabilisationMap (n : ℕ) :
    PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom
            (StableStrTuple.prodInterval (k := fun i => (K.unop i).len))
          naturality := fun L L' f => by
            ext p : 3
            exact StableStrTuple.prodInterval_spatial (k := fun i => (K.unop i).len)
              f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.prodInterval_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.prodInterval_gamma (k := fun i => (K.unop i).len) f.hom.toFun p

/-- The product with the open unit interval is the stabilisation. -/
theorem PBordFrGamma.isStabilisation_stabilisationMap (n : ℕ) :
    PBordFrGamma.IsStabilisation (PBordFrGamma.stabilisationMap n) := by
  intro m L l p
  have h := prodIntervals_last (k := fun i => (L i).len) (l := l) p.1.1
  exact ⟨fun i => prodIntervals_castSucc (k := fun i => (L i).len) p.1.1 i,
    fun j s => ⟨congrFun (congrFun (congrArg IntSimplex.a h) j) s,
      congrFun (congrFun (congrArg IntSimplex.b h) j) s⟩, fun _ => rfl⟩

/-- The stabilisation of framed bordisms exists: there is a map of `Γ`-objects from the framed
`n`-dimensional bordisms, extended by a constant last direction, to the framed
`(n + 1)`-dimensional bordisms that sends a family of tuples of framed bordisms to the family
of their products with the open unit interval. -/
theorem PBordFrGamma.exists_isStabilisation (n : ℕ) :
    ∃ ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1), PBordFrGamma.IsStabilisation ι :=
  ⟨PBordFrGamma.stabilisationMap n, PBordFrGamma.isStabilisation_stabilisationMap n⟩

end HigherBord
