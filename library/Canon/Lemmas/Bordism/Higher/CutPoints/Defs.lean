import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.CobordismProgram.FramedPointObjects
import Canon.Lemmas.CobordismProgram.Fold.Graph
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Lemmas.Bordism.Higher.CutPoints.Shift

/-!
# Framed bordisms cut at points

Lurie describes the bordisms of dimension `n` by closed submanifolds `M` of `V × ℝ^n`, proper over
`ℝ^n`, with cut points `t_0 ≤ ⋯ ≤ t_k` in each direction of `ℝ^n`.  A composable family of
bordisms is read off `M` between the cut points, and the manifold does not end there.  This file
defines the framed bordisms in this form, and those with boundary theory: manifolds with boundary
in the half-space of `ℝ^∞`, whose frame at the boundary consists of vectors tangent to the boundary
and a last vector that points inward.

The condition at the cut points is that of Calaque and Scheimbauer, who correct Lurie's: where the
coordinate `i` is a cut point, the projection of `M` to the coordinates `i, …, d` is submersive.

## Main definitions

* `HigherBord.CutSimplex k l`: smooth families of cut points `t_0 ≤ ⋯ ≤ t_k`.
* `HigherBord.CutData n d m k l`: cut points in `d` directions and `m` sets of framed vectors.
* `HigherBord.CutData.IsClosed`: the sets are disjoint closed framed manifolds, cut transversally.
* `HigherBord.CutData.HasBoundary`: they are framed manifolds with boundary in the half-space.
* `HigherBord.cutBord n d`, `HigherBord.cutBdryBord n d`: the two `Γ`-objects.
* `HigherBord.cutBord.inclusion n d`: closed manifolds as manifolds with empty boundary.
-/

namespace HigherBord

open CategoryTheory Opposite Bundle Simplicial CobordismProgram CobordismProgram.Fold HigherCat

noncomputable section

/-- An `l`-simplex of the space of ordered cut points `t_0 ≤ ⋯ ≤ t_k` of the real line: smooth
functions on the extended simplex, ordered at every parameter. -/
@[ext]
structure CutSimplex (k l : ℕ) where
  /-- The cut points. -/
  t : Fin (k + 1) → ExtSimplex l → ℝ
  smooth_t : ∀ j, ExtSimplex.IsSmooth (t j)
  mono : ∀ i j, i ≤ j → ∀ s, t i s ≤ t j s

namespace CutSimplex

variable {k k' l l' : ℕ}

/-- Restriction of a family of cut points along a map of extended simplices. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (t : CutSimplex k l) : CutSimplex k l' where
  t j s := t.t j (ExtSimplex.map f s)
  smooth_t j := (t.smooth_t j).comp_map f
  mono i j h s := t.mono i j h (ExtSimplex.map f s)

/-- Selection of cut points along a monotone map. -/
def reindex (g : Fin (k' + 1) →o Fin (k + 1)) (t : CutSimplex k l) : CutSimplex k' l where
  t j s := t.t (g j) s
  smooth_t j := t.smooth_t (g j)
  mono i j h s := t.mono (g i) (g j) (g.monotone h) s

end CutSimplex

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- Cut points in `d` directions and `m` sets of triples of a point, a vector and a value of the
framing. -/
@[ext]
structure CutData (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) where
  /-- The cut points in each direction. -/
  cut : ∀ i : Fin d, CutSimplex (k i) l
  /-- The graphs of the framings. -/
  graph : Fin m → Set (FrGraph n d l)

namespace CutData

/-- The restriction along a map of extended simplices. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : CutData n d m k l) : CutData n d m k l' where
  cut i := (p.cut i).spatial f
  graph β := GraphInf.map f ⁻¹' p.graph β

/-- The selection of cut points; the manifolds stay. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : CutData n d m k l) :
    CutData n d m k' l where
  cut i := (p.cut i).reindex (g i)
  graph := p.graph

/-- The unions of the manifolds over the fibres of a map of pointed sets. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : CutData n d m k l) : CutData n d m' k l where
  cut := p.cut
  graph j := ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.graph β

/-- Restriction along the identity changes nothing. -/
theorem spatial_id (p : CutData n d m k l) : p.spatial id = p := by
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s => ?_)) (funext fun β => ?_)
  · exact congrArg ((p.cut i).t j) (ExtSimplex.map_id s)
  · ext z
    exact Iff.of_eq (congrArg (· ∈ p.graph β) (GraphInf.map_id z))

/-- Restriction along a composite is restriction in two steps. -/
theorem spatial_comp {l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l'' + 1))
    (p : CutData n d m k l'') : p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s => ?_)) (funext fun β => ?_)
  · exact congrArg ((p.cut i).t j) (ExtSimplex.map_comp f g s)
  · ext z
    exact Iff.of_eq (congrArg (· ∈ p.graph β) (GraphInf.map_comp f g z))

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : CutData n d m k l) : p.gamma id = p := by
  refine CutData.ext rfl (funext fun j => Set.ext fun z => ?_)
  simp only [gamma, id, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨β, hβ, hz⟩ => Fin.succ_injective _ hβ ▸ hz, fun hz => ⟨j, rfl, hz⟩⟩

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (p : CutData n d m k l) : p.gamma (g ∘ f) = (p.gamma f).gamma g := by
  refine CutData.ext rfl (funext fun j => Set.ext fun z => ?_)
  simp only [gamma, Function.comp_apply, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hz⟩
    have hne : f β.succ ≠ 0 := fun h0 => Fin.succ_ne_zero j (hβ.symm.trans (h0 ▸ hg))
    obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hz⟩
  · rintro ⟨β', hβ', β, hβ, hz⟩
    exact ⟨β, by rw [hβ]; exact hβ', hz⟩

/-- The action of pointed maps commutes with restriction. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) → Fin (l + 1))
    (p : CutData n d m k l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine CutData.ext rfl (funext fun j => Set.ext fun z => ?_)
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

end CutData

/-- A condition on cut points and graphs that the structure maps keep. -/
structure CutCondition (n d : ℕ) where
  /-- The condition. -/
  Holds : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ}, CutData n d m k l → Prop
  spatial : ∀ {m l l' : ℕ} {k : Fin d → ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {p : CutData n d m k l}, Holds p → Holds (p.spatial f)
  reindex : ∀ {m l : ℕ} {k k' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    {p : CutData n d m k l}, Holds p → Holds (p.reindex g)
  gamma : ∀ {m m' l : ℕ} {k : Fin d → ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    {p : CutData n d m k l}, Holds p → Holds (p.gamma f)

/-- The `Γ`-object of the data that satisfy a condition. -/
def CutCondition.bord (C : CutCondition n d) :
    SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj M :=
    { obj := fun K =>
        { obj := fun L =>
            {p : CutData n d M (fun i => (K.unop i).len) L.unop.len // C.Holds p}
          map := fun f => TypeCat.ofHom fun p => ⟨_, C.spatial f.unop.toOrderHom p.2⟩
          map_id := fun L => by
            ext p : 3
            exact Subtype.ext p.1.spatial_id
          map_comp := fun f g => by
            ext p : 3
            exact Subtype.ext (p.1.spatial_comp g.unop.toOrderHom f.unop.toOrderHom) }
      map := fun g =>
        { app := fun L => TypeCat.ofHom fun p =>
            ⟨_, C.reindex (fun i => (g.unop i).toOrderHom) p.2⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => ⟨_, C.gamma f.hom.toFun p.2⟩
          naturality := fun L L' e => by
            ext p : 3
            exact Subtype.ext (p.1.gamma_spatial f.hom.toFun e.unop.toOrderHom) }
      naturality := fun _ _ _ => rfl }
  map_id M := by
    ext K L p : 6
    exact Subtype.ext p.1.gamma_id
  map_comp f g := by
    ext K L p : 6
    exact Subtype.ext (p.1.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point)

/-- The vertical vectors of the graph `G` at the point `x` take all values in the coordinates
`i, …, d` of `ℝ^d`: the projection `p_{i,…,d}` of the manifold is submersive at `x`. -/
def GraphInf.IsCutAt (G : Set (FrGraph n d l)) (i : Fin d) (x : TotalInf d l) : Prop :=
  ∀ u : Fin d → ℝ, ∃ z ∈ G, z.1.1 = x ∧ ∀ i' : Fin d, i ≤ i' → z.1.2.2 i' = u i'

/-- The manifold of the graph `G` crosses the hyperplane at the point `x` transversally inside the
fibre of `p_{i,…,d}`. -/
def GraphInf.IsCrossingAt (G : Set (FrGraph n d l)) (i : Fin d) (x : TotalInf d l) : Prop :=
  ∃ z ∈ G, z.1.1 = x ∧ z.1.2.1 0 ≠ 0 ∧ ∀ i' : Fin d, i ≤ i' → z.1.2.2 i' = 0

/-- The coordinate `i` is one of the cut points. -/
def AtCut (t : ∀ i : Fin d, CutSimplex (k i) l) (i : Fin d) (q : (Fin d → ℝ) × ExtSimplex l) :
    Prop :=
  ∃ j, q.1 i = (t i).t j q.2

namespace CutData

/-- The data are `m` disjoint **closed framed manifolds** of dimension `n + 1` in `ℝ^∞ × ℝ^d`, or
smooth families of them, proper over `ℝ^d`, and each is cut transversally: where the coordinate `i`
is a cut point, the projection to the coordinates `i, …, d` is submersive. -/
structure IsClosed (p : CutData n d m k l) : Prop where
  isFamily : ∀ β, IsStructuredFamily (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) Set.univ (p.graph β)
  exists_support : ∃ r, ∀ β, IsSupportedBelow r (p.graph β)
  disjoint : Pairwise (Function.onFun Disjoint fun β =>
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (p.graph β))
  isCutAt : ∀ β i, ∀ z ∈ p.graph β, AtCut p.cut i z.1.1.2 → GraphInf.IsCutAt (p.graph β) i z.1.1

/-- The closed manifolds `q` continue the manifolds `p` beyond the hyperplane of `ℝ^∞`: `p` is the
part of `q` in the half-space.  They cross the hyperplane transversally, and where the coordinate
`i` is a cut point, so do the fibres of the projection to the coordinates `i, …, d`. -/
structure IsContinuation (q p : CutData n d m k l) : Prop where
  isClosed : q.IsClosed
  cut_eq : q.cut = p.cut
  graph_eq : ∀ β, p.graph β = q.graph β ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l
  crosses : ∀ β, ∀ z ∈ q.graph β, z.1.1.1 0 = 0 →
    ∃ z' ∈ q.graph β, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0
  isCrossingAt : ∀ β i, ∀ z ∈ q.graph β, z.1.1.1 0 = 0 → AtCut q.cut i z.1.1.2 →
    GraphInf.IsCrossingAt (q.graph β) i z.1.1

/-- The data are `m` disjoint **framed manifolds with boundary** in the half-space of `ℝ^∞`, the
boundary being their part on the hyperplane: the parts in the half-space of closed manifolds that
cross the hyperplane transversally.  At the boundary all but the last vector of the frame are
tangent to the boundary, and the last one points inward.  The closed manifolds are no restriction:
every framed manifold with boundary in the half-space, given near its points alone, is such a part
(`CutData.hasBoundary_iff`). -/
def HasBoundary (p : CutData n d m k l) : Prop :=
  (∃ q : CutData n d m k l, q.IsContinuation p) ∧ ∀ β, GraphInf.IsInwardFramed (p.graph β)

end CutData

/-- Submersivity at a cut passes to the preimage under a map of extended simplices. -/
theorem GraphInf.IsCutAt.preimage_map {G : Set (FrGraph n d l)} {i : Fin d}
    (f : Fin (l' + 1) → Fin (l + 1)) {x : TotalInf d l'}
    (h : GraphInf.IsCutAt G i (TotalInf.map f x)) :
    GraphInf.IsCutAt (GraphInf.map f ⁻¹' G) i x := fun u => by
  obtain ⟨z, hz, hzx, hu⟩ := h u
  have hmap : GraphInf.map f ((x, z.1.2), z.2) = z := Prod.ext (Prod.ext hzx.symm rfl) rfl
  exact ⟨((x, z.1.2), z.2), hmap ▸ hz, rfl, hu⟩

/-- Crossing the hyperplane inside a cut passes to the preimage under a map of extended
simplices. -/
theorem GraphInf.IsCrossingAt.preimage_map {G : Set (FrGraph n d l)} {i : Fin d}
    (f : Fin (l' + 1) → Fin (l + 1)) {x : TotalInf d l'}
    (h : GraphInf.IsCrossingAt G i (TotalInf.map f x)) :
    GraphInf.IsCrossingAt (GraphInf.map f ⁻¹' G) i x := by
  obtain ⟨z, hz, hzx, hu⟩ := h
  have hmap : GraphInf.map f ((x, z.1.2), z.2) = z := Prod.ext (Prod.ext hzx.symm rfl) rfl
  exact ⟨((x, z.1.2), z.2), hmap ▸ hz, rfl, hu⟩

/-- Submersivity at a cut passes to larger graphs. -/
theorem GraphInf.IsCutAt.mono {G G' : Set (FrGraph n d l)} {i : Fin d} {x : TotalInf d l}
    (h : GraphInf.IsCutAt G i x) (hG : G ⊆ G') : GraphInf.IsCutAt G' i x := fun u =>
  let ⟨z, hz, hzx⟩ := h u
  ⟨z, hG hz, hzx⟩

/-- Crossing the hyperplane inside a cut passes to larger graphs. -/
theorem GraphInf.IsCrossingAt.mono {G G' : Set (FrGraph n d l)} {i : Fin d} {x : TotalInf d l}
    (h : GraphInf.IsCrossingAt G i x) (hG : G ⊆ G') : GraphInf.IsCrossingAt G' i x :=
  let ⟨z, hz, hzx⟩ := h
  ⟨z, hG hz, hzx⟩

/-- A finite disjoint union of structured families is a structured family. -/
theorem isStructuredFamily_biUnion {F : Type} {X : Type} {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    {e : ℕ} {Ω : Set ((Fin d → ℝ) × ExtSimplex l)} {G : Fin m → Set (GraphInf F E d l)}
    (h : ∀ β, IsStructuredFamily F E e Ω (G β))
    (hdisj : Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (G β)))
    (S : Set (Fin m)) : IsStructuredFamily F E e Ω (⋃ β ∈ S, G β) := by
  refine S.toFinite.induction_on (motive := fun S _ => IsStructuredFamily F E e Ω (⋃ β ∈ S, G β))
    S ?_ fun {β S'} hβ _ ih => ?_
  · simpa using IsStructuredFamily.empty Ω
  · rw [Set.biUnion_insert]
    refine (h β).union_disjoint ih fun z hz z' hz' he => ?_
    obtain ⟨β', hβ', hz'⟩ := Set.mem_iUnion₂.1 hz'
    exact Set.disjoint_left.1 (hdisj fun h : β = β' => hβ (h ▸ hβ')) ⟨z, hz, rfl⟩ ⟨z', hz', he.symm⟩

namespace CutData

variable {p q : CutData n d m k l}

theorem IsClosed.spatial (h : p.IsClosed) (f : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial f).IsClosed where
  isFamily β := (h.isFamily β).pullback f
  exists_support := h.exists_support.imp fun _ h β z hz => h β (GraphInf.map f z) hz
  disjoint β β' hβ := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact Set.disjoint_left.1 (h.disjoint hβ) ⟨GraphInf.map f z, hz, rfl⟩
      ⟨GraphInf.map f z', hz', congrArg (TotalInf.map f) he⟩
  isCutAt β i z hz hi := (h.isCutAt β i (GraphInf.map f z) hz hi).preimage_map f

theorem IsClosed.reindex (h : p.IsClosed) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (p.reindex g).IsClosed where
  isFamily := h.isFamily
  exists_support := h.exists_support
  disjoint := h.disjoint
  isCutAt β i z hz := fun ⟨j, hj⟩ => h.isCutAt β i z hz ⟨g i j, hj⟩

theorem IsClosed.gamma (h : p.IsClosed) (f : Fin (m + 1) → Fin (m' + 1)) :
    (p.gamma f).IsClosed where
  isFamily j := isStructuredFamily_biUnion h.isFamily h.disjoint {β | f β.succ = j.succ}
  exists_support := h.exists_support.imp fun _ h j z hz => by
    obtain ⟨β, -, hz⟩ := Set.mem_iUnion₂.1 hz
    exact h β z hz
  disjoint j j' hj := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨β', hβ', hz'⟩ := Set.mem_iUnion₂.1 hz'
    refine Set.disjoint_left.1 (h.disjoint fun hb : β = β' => hj ?_) ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    subst hb
    exact Fin.succ_injective _ (hβ.symm.trans hβ')
  isCutAt j i z hz hi := by
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    exact (h.isCutAt β i z hz hi).mono (Set.subset_biUnion_of_mem (u := p.graph) hβ)

theorem IsContinuation.spatial (h : q.IsContinuation p) (f : Fin (l' + 1) → Fin (l + 1)) :
    (q.spatial f).IsContinuation (p.spatial f) where
  isClosed := h.isClosed.spatial f
  cut_eq := funext fun i => congrArg (CutSimplex.spatial f) (congrFun h.cut_eq i)
  graph_eq β := congrArg (GraphInf.map f ⁻¹' ·) (h.graph_eq β)
  crosses β z hz h0 := by
    obtain ⟨z', hz', hzz, h1⟩ := h.crosses β (GraphInf.map f z) hz h0
    have hmap : GraphInf.map f ((z.1.1, z'.1.2), z'.2) = z' :=
      Prod.ext (Prod.ext hzz.symm rfl) rfl
    exact ⟨((z.1.1, z'.1.2), z'.2), hmap ▸ hz', rfl, h1⟩
  isCrossingAt β i z hz h0 hi := (h.isCrossingAt β i (GraphInf.map f z) hz h0 hi).preimage_map f

theorem IsContinuation.reindex (h : q.IsContinuation p)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (q.reindex g).IsContinuation (p.reindex g) where
  isClosed := h.isClosed.reindex g
  cut_eq := funext fun i => congrArg (CutSimplex.reindex (g i)) (congrFun h.cut_eq i)
  graph_eq := h.graph_eq
  crosses := h.crosses
  isCrossingAt β i z hz h0 := fun ⟨j, hj⟩ => h.isCrossingAt β i z hz h0 ⟨g i j, hj⟩

theorem IsContinuation.gamma (h : q.IsContinuation p) (f : Fin (m + 1) → Fin (m' + 1)) :
    (q.gamma f).IsContinuation (p.gamma f) where
  isClosed := h.isClosed.gamma f
  cut_eq := h.cut_eq
  graph_eq j := by
    refine Eq.trans ?_ (Set.iUnion₂_inter _ _).symm
    exact Set.iUnion₂_congr fun β _ => h.graph_eq β
  crosses j z hz h0 := by
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨z', hz', h1⟩ := h.crosses β z hz h0
    exact ⟨z', Set.subset_biUnion_of_mem (u := q.graph) hβ hz', h1⟩
  isCrossingAt j i z hz h0 hi := by
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    exact (h.isCrossingAt β i z hz h0 hi).mono (Set.subset_biUnion_of_mem (u := q.graph) hβ)

end CutData

/-- Constraints on the framing along the hyperplane pass to unions. -/
theorem GraphInf.IsInwardFramed.biUnion {G : Fin m → Set (FrGraph n d l)}
    (h : ∀ β, GraphInf.IsInwardFramed (G β)) (S : Set (Fin m)) :
    GraphInf.IsInwardFramed (⋃ β ∈ S, G β) := fun z hz h0 => by
  obtain ⟨β, -, hz⟩ := Set.mem_iUnion₂.1 hz
  exact h β z hz h0

variable (n d) in
/-- The condition on disjoint closed framed manifolds, cut transversally. -/
def CutCondition.closed : CutCondition n d where
  Holds p := p.IsClosed
  spatial f _ h := h.spatial f
  reindex g _ h := h.reindex g
  gamma f _ h := h.gamma f

variable (n d) in
/-- The condition on disjoint framed manifolds with boundary, cut transversally. -/
def CutCondition.boundary : CutCondition n d where
  Holds p := p.HasBoundary
  spatial f _ := fun ⟨⟨_, hq⟩, hp⟩ => ⟨⟨_, hq.spatial f⟩, fun β z hz => hp β (GraphInf.map f z) hz⟩
  reindex g _ := fun ⟨⟨_, hq⟩, hp⟩ => ⟨⟨_, hq.reindex g⟩, hp⟩
  gamma f _ := fun ⟨⟨_, hq⟩, hp⟩ => ⟨⟨_, hq.gamma f⟩, fun j =>
    GraphInf.IsInwardFramed.biUnion hp {β | f β.succ = j.succ}⟩

variable (n d) in
/-- **Lurie's framed bordisms** of dimension `n + 1`, cut in `d` directions: the `Γ`-object of the
closed framed submanifolds of `ℝ^∞ × ℝ^d`, proper over `ℝ^d`, with cut points in each direction.
At the cut points they satisfy the condition of Calaque and Scheimbauer in place of Lurie's.

See more: lurie-classification-tft-cobordism-hypothesis p.36; lurie-classification-tft-cobordism-hypothesis p.37
See more: calaque-scheimbauer-infinity-n-cobordisms p.47 -/
def cutBord : SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (CutCondition.closed n d).bord

variable (n d) in
/-- **Lurie's framed bordisms with boundary theory**: the `Γ`-object of the framed submanifolds
with boundary of the half-space of `ℝ^∞`, times `ℝ^d`, with cut points in each direction.  The last
vector of the frame points inward at the boundary, as it does for Freed and Teleman.  A collar is
not part of the data.

See more: lurie-classification-tft-cobordism-hypothesis p.103; lurie-classification-tft-cobordism-hypothesis p.104
See more: freed-teleman-gapped-boundary-3d p.13 -/
def cutBdryBord : SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (CutCondition.boundary n d).bord

namespace CutData

/-- The manifolds moved off the hyperplane into the half-space, to the height `1` of the first
coordinate of `ℝ^∞`. -/
def shift (p : CutData n d m k l) : CutData n d m k l where
  cut := p.cut
  graph β := GraphInf.shift 1 '' p.graph β

/-- Closed manifolds stay closed manifolds when moved. -/
theorem IsClosed.shift {p : CutData n d m k l} (h : p.IsClosed) : p.shift.IsClosed where
  isFamily β := (h.isFamily β).shift 1
  exists_support := by
    obtain ⟨r, hr⟩ := h.exists_support
    refine ⟨r + 1, fun β => ?_⟩
    rintro _ ⟨z, hz, rfl⟩ i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact hr β z hz i (by omega)
  disjoint β β' hβ := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, he⟩
    refine Set.disjoint_left.1 (h.disjoint hβ) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
    exact Prod.ext (shiftInf_injective 1 (congrArg Prod.fst he)) (congrArg (fun x => x.2) he :)
  isCutAt β i := by
    rintro _ ⟨z, hz, rfl⟩ hi u
    obtain ⟨z', hz', hzz, hu⟩ := h.isCutAt β i z hz hi u
    exact ⟨_, ⟨z', hz', rfl⟩, congrArg (fun x : TotalInf d l => (shiftInf 1 x.1, x.2)) hzz, hu⟩

/-- The moved manifolds do not meet the hyperplane. -/
theorem shift_fst_ne_zero (p : CutData n d m k l) (β : Fin m) (z : FrGraph n d l)
    (hz : z ∈ p.shift.graph β) : z.1.1.1 0 ≠ 0 := by
  obtain ⟨z, -, rfl⟩ := hz
  exact one_ne_zero

/-- The moved manifolds continue themselves. -/
theorem IsClosed.isContinuation_shift {p : CutData n d m k l} (h : p.IsClosed) :
    p.shift.IsContinuation p.shift where
  isClosed := h.shift
  cut_eq := rfl
  graph_eq _ := (Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace _)).symm
  crosses β z hz h0 := absurd h0 (p.shift_fst_ne_zero β z hz)
  isCrossingAt β _ z hz h0 := absurd h0 (p.shift_fst_ne_zero β z hz)

/-- Closed manifolds are manifolds with empty boundary when moved into the half-space. -/
theorem IsClosed.hasBoundary_shift {p : CutData n d m k l} (h : p.IsClosed) :
    p.shift.HasBoundary :=
  ⟨⟨_, h.isContinuation_shift⟩, fun β z hz h0 => absurd h0 (p.shift_fst_ne_zero β z hz)⟩

end CutData

variable (n d) in
/-- **The inclusion of Lurie's framed bordisms** among those with boundary theory: closed manifolds,
moved to the height `1` in the half-space, are manifolds with empty boundary. -/
def cutBord.inclusion : cutBord n d ⟶ cutBdryBord n d where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun p => ⟨p.1.shift, p.2.hasBoundary_shift⟩
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (CutData.ext rfl (funext fun β => ?_))
            exact (GraphInf.preimage_map_shift 1 f.unop.toOrderHom (p.1.graph β)).symm }
      naturality := fun _ _ _ => rfl }
  naturality M M' f := by
    ext K L p : 6
    refine Subtype.ext (CutData.ext rfl (funext fun j => ?_))
    exact Set.image_iUnion₂ _ _

end

end HigherBord
