import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.Topology.InfiniteGrassmannian

/-!
# The cobordism category of Galatius–Madsen–Tillmann–Weiss and its classifying space

For a tangential structure `θ : X → BO(d)` an object is a time `a` with a closed `(d-1)`-manifold
embedded in `ℝ^∞` and a lift of its stabilised Gauss map through `θ`; a morphism from time `a` to
time `b > a` is a compact `d`-manifold embedded in `[a, b] × ℝ^∞`, cylindrical near both ends, with
a lift of its Gauss map. Manifolds with their lifts are recorded by their graphs in
`ℝ^∞ × X`, the time being coordinate `0` of `ℝ^∞`, so composition is union and faces are
restrictions to slabs.

## Main definitions

* `GMTW.ObjectSpace θ`, `GMTW.MorphismSpace θ`: the spaces of objects and of morphisms that are
  no identities.
* `GMTW.nerve θ`: the semisimplicial nerve.
* `GMTW.classifyingSpace θ`: its geometric realisation `B Cob_θ(d)`.
-/

open CategoryTheory Limits Manifold Opposite Set Topology
open scoped ContDiff

noncomputable section

namespace GMTW

/-- `ℝ^N × ℝ → ℝ^∞`, `(v, t) ↦ (t, v_0, …, v_{N-1}, 0, …)`. -/
def ambient (N : ℕ) : (EuclideanSpace ℝ (Fin N) × ℝ) →ₗ[ℝ] ℕ →₀ ℝ :=
  ((Finsupp.lmapDomain ℝ ℝ Nat.succ).comp (TopCat.finiteCoordinates N)).coprod
    (Finsupp.lsingle 0)

/-- The time of a point of `ℝ^∞`: its coordinate `0`. -/
def time (p : ℕ →₀ ℝ) : ℝ := p 0

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The plane that `θ` gives at `x`. -/
def plane (x : X) : Submodule ℝ (ℕ →₀ ℝ) := (θ x).1

/-- The points of `Gr` in the slab between the times `a` and `b`. -/
def restrict {Z : Type} (Gr : Set ((ℕ →₀ ℝ) × Z)) (a b : ℝ) : Set ((ℕ →₀ ℝ) × Z) :=
  Gr ∩ {p | time p.1 ∈ Icc a b}

/-! ### Objects -/

/-- The parameters of the objects diffeomorphic to `M` in `ℝ^N`: a time, an embedding `f` of `M`
in `ℝ^N` and a map `g : M → X` with `θ (g m) = ℝ ⊕ T_m M` inside `ℝ^∞`. -/
abbrev ObjectParam (N : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] : Type :=
  {q : ℝ × Emb (EuclideanSpace ℝ (Fin N)) (𝓡 (d - 1)) M × C(M, X) //
    ∀ m, plane θ (q.2.2 m) = Submodule.span ℝ {Finsupp.single 0 1} ⊔
      Submodule.map ((ambient N).comp (LinearMap.inl ℝ _ ℝ))
        (mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (q.2.1.1 : M → _) m :
          EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)).range}

variable {θ} in
/-- The time and the graph of an object. -/
def ObjectParam.graph {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M]
    (q : ObjectParam θ N M) : ℝ × Set ((ℕ →₀ ℝ) × X) :=
  (q.1.1, range fun m => (ambient N (q.1.2.1.1 m, q.1.1), q.1.2.2 m))

/-- A time and a graph form an object: for some `N` and some closed `(d-1)`-manifold they come
from parameters. -/
def IsObject (o : ℝ × Set ((ℕ →₀ ℝ) × X)) : Prop :=
  ∃ (N : ℕ) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
    (_ : CompactSpace M) (q : ObjectParam θ N M), q.graph = o

/-- The space of objects of `Cob_θ(d)`: pairs of a time `a` and a closed `(d-1)`-dimensional
submanifold `M` of `ℝ^∞` with a lift `g : M → X` of `m ↦ ℝ ⊕ T_m M` through `θ`, the triple being
recorded as `a` and the graph of `g` over `{a} × M`; the topology is the quotient of the
embeddings and lifts `ℝ × Emb(M, ℝ^N) × C(M, X)`, over all closed manifolds `M`, in the union
over `N`.

See more: schommer-pries-invertible-tft p.12
Convention: a θ-structure is a strict lift through θ of the Gauss map, time being coordinate 0 of ℝ^∞ and the first summand of ℝ ⊕ TM. This is the θ-structure of Galatius, Madsen, Tillmann and Weiss for a fibration θ, as in the theorem; other θ are a generalisation. -/
def ObjectSpace : TopCat.{0} :=
  @TopCat.of {o // IsObject θ o}
    (⨆ (N : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
      (_ : CompactSpace M), TopologicalSpace.coinduced
        (fun q : ObjectParam θ N M =>
          (⟨q.graph, N, M, ‹_›, ‹_›, ‹_›, ‹_›, q, rfl⟩ : {o // IsObject θ o}))
        inferInstance)

/-! ### Morphisms -/

/-- `Gr ⊆ (ℝ^N × [0, 1]) × X` is a product over the times within `ε` of each end. -/
def IsCollared {V Z : Type} (ε : ℝ) (Gr : Set ((V × ℝ) × Z)) : Prop :=
  ∀ v z (s : ℝ), 0 ≤ s → s < ε →
    (((v, s), z) ∈ Gr ↔ ((v, 0), z) ∈ Gr) ∧ (((v, 1 - s), z) ∈ Gr ↔ ((v, 1), z) ∈ Gr)

variable [NeZero d]

/-- The parameters of the morphisms diffeomorphic to `M` in `ℝ^N` with collars of width `ε`: times
`a < b`, an embedding `f` of `M` in `ℝ^N × [0, 1]` that meets the two ends exactly in the boundary
and is a product near them, and a map `g : M → X` that is constant along the collars and gives,
after the time is stretched from `[0, 1]` to `[a, b]`, the tangent planes. -/
abbrev MorphismParam (N : ℕ) (ε : ℝ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] : Type :=
  {q : (ℝ × ℝ) × Emb (EuclideanSpace ℝ (Fin N) × ℝ) (𝓡∂ d) M × C(M, X) //
    q.1.1 < q.1.2 ∧
    (∀ m, (q.2.1.1 m).2 ∈ Icc (0 : ℝ) 1) ∧
    (∀ m, m ∈ (𝓡∂ d).boundary M ↔ ((q.2.1.1 m).2 = 0 ∨ (q.2.1.1 m).2 = 1)) ∧
    IsCollared ε (range fun m => (q.2.1.1 m, q.2.2 m)) ∧
    ∀ m, plane θ (q.2.2 m) = Submodule.map
      ((ambient N).comp (LinearMap.id.prodMap ((q.1.2 - q.1.1) • LinearMap.id)))
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) (q.2.1.1 : M → _) m :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ).range}

variable {θ} in
/-- The times and the graph of a morphism. -/
def MorphismParam.graph {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    (q : MorphismParam θ N ε M) : (ℝ × ℝ) × Set ((ℕ →₀ ℝ) × X) :=
  (q.1.1, range fun m => (ambient N ((q.1.2.1.1 m).1,
    q.1.1.1 + (q.1.1.2 - q.1.1.1) * (q.1.2.1.1 m).2), q.1.2.2 m))

/-- Two times and a graph form a morphism that is no identity. -/
def IsMorphism (f : (ℝ × ℝ) × Set ((ℕ →₀ ℝ) × X)) : Prop :=
  ∃ (N : ℕ) (ε : {ε : ℝ // 0 < ε}) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace d) M) (_ : IsManifold (𝓡∂ d) ∞ M)
    (_ : CompactSpace M) (q : MorphismParam θ N ε.1 M), q.graph = f

/-- The space of the morphisms of `Cob_θ(d)` that are no identities: times `a < b` and a compact
`d`-dimensional submanifold `W` of `[a, b] × ℝ^∞` that meets the two ends exactly in its boundary,
with a lift `g : W → X` of its Gauss map through `θ`, such that for some `ε > 0` both `W` and `g`
are products on the collars of width `ε`; recorded as `(a, b)` and the graph of `g`. The topology
is the quotient of the collared embeddings and lifts, in the union over `N` and `ε`.

See more: schommer-pries-invertible-tft p.12
Convention: the collar width ε is measured after the time interval is scaled to [0, 1], as in Galatius, Madsen, Tillmann and Weiss; the source and target of a morphism are its ends, and composition is union. -/
def MorphismSpace : TopCat.{0} :=
  @TopCat.of {f // IsMorphism θ f}
    (⨆ (N : ℕ) (ε : {ε : ℝ // 0 < ε}) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace d) M) (_ : IsManifold (𝓡∂ d) ∞ M)
      (_ : CompactSpace M), TopologicalSpace.coinduced
        (fun q : MorphismParam θ N ε.1 M =>
          (⟨q.graph, N, ε, M, ‹_›, ‹_›, ‹_›, ‹_›, q, rfl⟩ : {f // IsMorphism θ f}))
        inferInstance)

/-! ### The nerve -/

/-- Times `t_0 < ⋯ < t_k` and a graph between the first and the last of them form a string of
`k` composable morphisms with their union: each cut is an object and each piece a morphism. -/
def IsChain {k : ℕ} (x : (Fin (k + 1) → ℝ) × Set ((ℕ →₀ ℝ) × X)) : Prop :=
  StrictMono x.1 ∧ x.2 ⊆ {p | time p.1 ∈ Icc (x.1 0) (x.1 (Fin.last k))} ∧
    (∀ i, IsObject θ (x.1 i, restrict x.2 (x.1 i) (x.1 i))) ∧
    ∀ i j, i < j → IsMorphism θ ((x.1 i, x.1 j), restrict x.2 (x.1 i) (x.1 j))

/-- The strings of `k` morphisms. -/
abbrev Chain (k : ℕ) : Type := {x : (Fin (k + 1) → ℝ) × Set ((ℕ →₀ ℝ) × X) // IsChain θ x}

/-- The objects and the morphisms of a string. -/
def Chain.parts {k : ℕ} (x : Chain θ k) :
    (Fin (k + 1) → ObjectSpace θ) ×
      ({ij : Fin (k + 1) × Fin (k + 1) // ij.1 < ij.2} → MorphismSpace θ) :=
  (fun i => ⟨_, x.2.2.2.1 i⟩, fun ij => ⟨_, x.2.2.2.2 ij.1.1 ij.1.2 ij.2⟩)

instance (k : ℕ) : TopologicalSpace (Chain θ k) := .induced (Chain.parts θ) inferInstance

omit [TopologicalSpace X] [NeZero d] in
theorem restrict_restrict {Z : Type} (Gr : Set ((ℕ →₀ ℝ) × Z)) {a b c e : ℝ} (h : a ≤ c)
    (h' : e ≤ b) : restrict (restrict Gr a b) c e = restrict Gr c e :=
  ext fun _ => ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, h.trans hp.2.1, hp.2.2.trans h'⟩, hp.2⟩⟩

/-- The face along `f`: the times `t ∘ f` and the part between the first and last of them. -/
def Chain.face {k m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) (x : Chain θ m) : Chain θ k :=
  ⟨(x.1.1 ∘ f, restrict x.1.2 (x.1.1 (f 0)) (x.1.1 (f (Fin.last k)))), by
    obtain ⟨ht, -, ho, hm⟩ := x.2
    have h0 i := ht.monotone (f.monotone (Fin.zero_le i))
    have h1 i := ht.monotone (f.monotone (Fin.le_last i))
    refine ⟨ht.comp f.strictMono, inter_subset_right, fun i => ?_, fun i j hij => ?_⟩
    · simpa only [Function.comp_apply, restrict_restrict _ (h0 i) (h1 i)] using ho (f i)
    · simpa only [Function.comp_apply, restrict_restrict _ (h0 i) (h1 j)] using
        hm (f i) (f j) (f.strictMono hij)⟩

theorem Chain.continuous_face {k m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) :
    Continuous (Chain.face θ f) := by
  have hp : Continuous (Chain.parts θ (k := m)) := continuous_induced_dom
  refine continuous_induced_rng.2 (Continuous.prodMk
    (continuous_pi (A := fun _ => ↥(ObjectSpace θ)) fun i => ?_)
    (continuous_pi (A := fun _ => ↥(MorphismSpace θ)) fun ij => ?_))
  · refine ((continuous_apply (A := fun _ => ↥(ObjectSpace θ)) (f i)).comp
      (continuous_fst.comp hp)).congr fun x => ?_
    exact Subtype.ext (congrArg (Prod.mk _) (restrict_restrict _
      (x.2.1.monotone (f.monotone (Fin.zero_le i)))
      (x.2.1.monotone (f.monotone (Fin.le_last i)))).symm)
  · refine ((continuous_apply (A := fun _ => ↥(MorphismSpace θ))
      (⟨(f ij.1.1, f ij.1.2), f.strictMono ij.2⟩ :
        {ij : Fin (m + 1) × Fin (m + 1) // ij.1 < ij.2})).comp (continuous_snd.comp hp)).congr
      fun x => ?_
    exact Subtype.ext (congrArg (Prod.mk _) (restrict_restrict _
      (x.2.1.monotone (f.monotone (Fin.zero_le ij.1.1)))
      (x.2.1.monotone (f.monotone (Fin.le_last ij.1.2)))).symm)

/-- The nerve of `Cob_θ(d)` without its identities: the semisimplicial space whose `k`-simplices
are the strings of `k` composable morphisms, each string recorded as the times `t_0 < ⋯ < t_k`
and the union of the morphisms with their lifts. A face forgets times and restricts to the slab
that is left, so inner faces compose by union and outer faces drop the first or last morphism.
The topology is induced from the objects and the morphisms (composites included) of the string.

See more: schommer-pries-invertible-tft p.12
Convention: the topology is the coarsest in which all objects and all composites of a string are continuous, so composition is continuous by definition; it is the fibre product topology when that makes composition continuous. Identities are a separate summand, with degeneracies freely adjoined. -/
def nerve : SemiSimplicialObject TopCat.{0} where
  obj k := TopCat.of (Chain θ k.unop.len)
  map φ := TopCat.ofHom
    ⟨Chain.face θ (SemiSimplexCategory.homEquiv φ.unop), Chain.continuous_face θ _⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    change (_, restrict x.1.2 (x.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop 0))
      (x.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop (Fin.last _)))) = x.1
    rw [unop_id, SemiSimplexCategory.homEquiv_id]
    exact Prod.ext rfl (inter_eq_left.2 x.2.2.1)
  map_comp {a b c} φ ψ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    change (_, restrict x.1.2 _ _) = (_, restrict (restrict x.1.2 _ _) _ _)
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    exact Prod.ext rfl (restrict_restrict _
      (x.2.1.monotone ((SemiSimplexCategory.homEquiv φ.unop).monotone (Fin.zero_le _)))
      (x.2.1.monotone ((SemiSimplexCategory.homEquiv φ.unop).monotone (Fin.le_last _)))).symm

/-- The classifying space `B Cob_θ(d)`: the geometric realisation of the nerve, the coend of
`k ↦ N_k × Δ^k` over the injections.

See more: schommer-pries-invertible-tft p.12
Convention: the realisation of the semisimplicial nerve without identities, which is that of the nerve of the category with its disjoint identities. -/
def classifyingSpace : TopCat.{0} :=
  (SimplexCategory.realizationBifunctor.{0} SemiSimplexCategory.toSimplexCategory ⋙
    coendFunctor SemiSimplexCategory TopCat.{0}).obj (nerve θ)

end GMTW
