import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Canon.FactorizationHomology.Manifold
import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FactorizationHomology.Finitary

/-!
# The symmetric monoidal ∞-category of finitary manifolds

The ∞-category of finitary topological manifolds of dimension `n` and embeddings, with the
symmetric monoidal structure given by disjoint union, in the form of a simplicial set whose
simplices record finite families of manifolds.

## Main definitions

* `FactorizationHomology.MfldOp.Fam n`: finite families of finitary manifolds of dimension `n`.
  A morphism `(M_i)_{i < k} ⟶ (N_j)_{j < l}` is a map of pointed finite sets
  `α : ⟨k⟩ → ⟨l⟩` together with, for every `j`, an embedding of the disjoint union of the `M_i`
  with `α i = j` in `N_j`.  Both are encoded by one continuous base point preserving map
  between the disjoint unions with a base point added.  The morphisms form a topological
  space, and composition is continuous.
* `FactorizationHomology.MfldOp n`: the homotopy coherent nerve of this topological category.
* `FactorizationHomology.MfldOp.proj n`: its map to the nerve of pointed finite sets, which
  sends a family `(M_i)_{i < k}` to `⟨k⟩` and a morphism `(α, φ)` to `α`.
* `FactorizationHomology.MfldOp.ofNerve n`: the map from the nerve of the ordinary category of
  finitary manifolds and embeddings, through one-member families (a helper, used to view
  manifolds and diagrams of embeddings in `MfldOp n`).
-/

universe u

open CategoryTheory TopologicalSpace Topology MonoidalCategory Simplicial

namespace FactorizationHomology

/-- A finite family of finitary manifolds of dimension `n`: a natural number `k` together with
manifolds `M 0, …, M (k - 1)`. -/
def MfldOp.Fam (n : ℕ) : Type (u + 1) :=
  Σ k : ℕ, (Fin k → Mfld.{u} n)

namespace MfldOp.Fam

variable {n : ℕ}

/-- The disjoint union of the members of a family. -/
abbrev total (X : MfldOp.Fam.{u} n) : Type u :=
  Σ i : Fin X.1, (X.2 i : Type u)

/-- The disjoint union of the members of a family together with one more isolated point, the
base point. -/
abbrev pointed (X : MfldOp.Fam.{u} n) : Type u :=
  X.total ⊕ PUnit.{u + 1}

/-- The index of a point of the pointed disjoint union of a family: `some i` on the member `M i`
and `none` at the base point. -/
def indexPt (X : MfldOp.Fam.{u} n) : X.pointed → Option (Fin X.1) :=
  Sum.elim (fun x => some x.1) (fun _ => none)

/-- A morphism of families from `(M_i)_{i < k}` to `(N_j)_{j < l}`: a map
`α : Fin k → Option (Fin l)` (a base point preserving map from `{0, …, k - 1}` with a base point
added to `{0, …, l - 1}` with a base point added, where `none` stands for the base point) and a
continuous map `φ` from the pointed disjoint union of the `M_i` to the pointed disjoint union of
the `N_j` such that

* `φ` lies over `α`: it sends the base point to the base point, the members `M i` with
  `α i = none` to the base point, and the members `M i` with `α i = some j` into `N j`;
* the restriction of `φ` to the points that are not sent to the base point is a topological
  embedding in the disjoint union of the `N_j`.

So for each `j` the map `φ` restricts to an embedding of the disjoint union of the `M i` with
`α i = some j` in `N j`. -/
def Hom (X Y : MfldOp.Fam.{u} n) : Type u :=
  {p : (Fin X.1 → Option (Fin Y.1)) × C(X.pointed, Y.pointed) //
    (∀ x, Y.indexPt (p.2 x) = (X.indexPt x).bind p.1) ∧
      IsEmbedding ((Set.range (Sum.inl : Y.total → Y.pointed)).restrictPreimage p.2)}

/-- The index map `α` of a morphism `(α, φ)` of families. -/
def Hom.index {X Y : MfldOp.Fam.{u} n} (f : Hom X Y) : Fin X.1 → Option (Fin Y.1) :=
  f.1.1

/-- The continuous map `φ` between the pointed disjoint unions that underlies a morphism
`(α, φ)` of families. -/
def Hom.map {X Y : MfldOp.Fam.{u} n} (f : Hom X Y) : C(X.pointed, Y.pointed) :=
  f.1.2

/-- The topology on the set of morphisms between two families: the coarsest topology for which
the continuous map `φ` of a morphism `(α, φ)` depends continuously on the morphism, for the
compact-open topology, and the index map `α` is locally constant. -/
instance instTopologicalSpaceHom (X Y : MfldOp.Fam.{u} n) : TopologicalSpace (Hom X Y) :=
  TopologicalSpace.induced Hom.map ContinuousMap.compactOpen ⊓
    TopologicalSpace.induced Hom.index ⊥

theorem continuous_hom_map (X Y : MfldOp.Fam.{u} n) : Continuous fun f : Hom X Y => f.1.2 :=
  continuous_iff_le_induced.2 inf_le_left

theorem isLocallyConstant_hom_index (X Y : MfldOp.Fam.{u} n) :
    IsLocallyConstant fun f : Hom X Y => f.1.1 := by
  let _ : TopologicalSpace (Fin X.1 → Option (Fin Y.1)) := ⊥
  have : DiscreteTopology (Fin X.1 → Option (Fin Y.1)) := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2 (continuous_iff_le_induced.2 inf_le_right)

theorem continuous_hom_of {T : Type*} [TopologicalSpace T] {X Y : MfldOp.Fam.{u} n}
    {F : T → Hom X Y} (h₁ : Continuous fun t => (F t).1.2)
    (h₂ : IsLocallyConstant fun t => (F t).1.1) : Continuous F := by
  let _ : TopologicalSpace (Fin X.1 → Option (Fin Y.1)) := ⊥
  have : DiscreteTopology (Fin X.1 → Option (Fin Y.1)) := ⟨rfl⟩
  exact (continuous_inf_rng
    (t₂ := TopologicalSpace.induced (fun f : Hom X Y => f.1.2) ContinuousMap.compactOpen)
    (t₃ := TopologicalSpace.induced (fun f : Hom X Y => f.1.1) ⊥)).2
      ⟨continuous_induced_rng.2 h₁,
        continuous_induced_rng.2 ((IsLocallyConstant.iff_continuous _).1 h₂)⟩

theorem locallyCompactSpace_pointed (X : MfldOp.Fam.{u} n) : LocallyCompactSpace X.pointed :=
  haveI : ∀ i, LocallyCompactSpace (X.2 i) := fun i => (X.2 i).2.locallyCompactSpace
  haveI : LocallyCompactSpace X.total := LocallyCompactSum.sigma
  LocallyCompactSum.sum

theorem preimage_range_inl_subset {X Y : MfldOp.Fam.{u} n} (f : Hom X Y) :
    f.1.2 ⁻¹' (Set.range (Sum.inl : Y.total → Y.pointed)) ⊆ Set.range Sum.inl := by
  rintro (x | x) hx
  · exact ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ := hx
    have h := f.2.1 (Sum.inr x)
    rw [← hy] at h
    nomatch h

/-- The category of finite families of finitary manifolds.  The identity is the pair of the
identity maps; the composite of `(α, φ)` and `(β, ψ)` is the pair of the composite of `α` and `β`
as base point preserving maps and of the composite of `φ` and `ψ`. -/
instance instCategory : Category.{u} (MfldOp.Fam.{u} n) where
  Hom := Hom
  id X := ⟨(some, ContinuousMap.id _), fun x => (Option.bind_fun_some _).symm,
    IsEmbedding.id.restrictPreimage _⟩
  comp {X Y Z} f g := ⟨(fun i => (f.1.1 i).bind g.1.1, g.1.2.comp f.1.2),
    fun x => by
      change Z.indexPt (g.1.2 (f.1.2 x)) = _
      rw [g.2.1, f.2.1, Option.bind_assoc],
    g.2.2.comp (RestrictPreimage.isEmbedding_of_subset f.2.2 (preimage_range_inl_subset g))⟩
  id_comp f := rfl
  comp_id f := Subtype.ext (Prod.ext (funext fun i => Option.bind_fun_some _) rfl)
  assoc f g h := Subtype.ext (Prod.ext (funext fun i => Option.bind_assoc _ _ _) rfl)

instance instTopologicalSpaceQuiverHom (X Y : MfldOp.Fam.{u} n) : TopologicalSpace (X ⟶ Y) :=
  instTopologicalSpaceHom X Y

theorem continuous_comp (X Y Z : MfldOp.Fam.{u} n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have := locallyCompactSpace_pointed Y
  refine continuous_hom_of (X := X) (Y := Z) ?_ ?_
  · exact ContinuousMap.continuous_comp'.comp
      (((continuous_hom_map X Y).comp continuous_fst).prodMk
        ((continuous_hom_map Y Z).comp continuous_snd))
  · exact ((isLocallyConstant_hom_index X Y).comp_continuous continuous_fst).comp₂
      ((isLocallyConstant_hom_index Y Z).comp_continuous continuous_snd)
      (fun a b i => (a i).bind b)

/-- The category of finite families of finitary manifolds is enriched in topological spaces:
the morphisms between two families form a space and composition is continuous. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{u} (MfldOp.Fam.{u} n) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp X Y Z⟩
  id_comp X Y := by ext f; exact Category.id_comp (f : X ⟶ Y)
  comp_id X Y := by ext f; exact Category.comp_id (f : X ⟶ Y)
  assoc W X Y Z := by ext f; exact Category.assoc (f.1 : W ⟶ X) f.2.1 f.2.2
  homEquiv {X Y} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id X := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of finite families of finitary manifolds: the simplicial set of
morphisms between two families is the singular simplicial set of their space of morphisms. -/
noncomputable instance instSimplicialCategory : SimplicialCategory (MfldOp.Fam.{u} n) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := MfldOp.Fam.{u} n) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

theorem homEquiv'_eq {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem homEquiv'_symm_eq {X Y : MfldOp.Fam.{u} n} (s : (SimplicialCategory.sHom X Y) _⦋0⦌) :
    (SimplicialCategory.homEquiv' X Y).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' X Y).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The functor from finite families of manifolds to pointed finite sets that sends a family
`(M_i)_{i < k}` to the pointed set `⟨k⟩` and a morphism `(α, φ)` to `α`. -/
def indexFunctor (n : ℕ) : MfldOp.Fam.{u} n ⥤ InfinityCat.FinPtd.{u + 1} where
  obj X := InfinityCat.FinPtd.of X.1
  map f := Hom.index f

theorem isConstantOnEdges_indexFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (indexFunctor.{u} n) := by
  intro X Y e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact ((isLocallyConstant_hom_index X Y).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y))
      (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

/-- The morphism of families over a map `α` of index sets that sends no index to the base
point, given by an embedding `ψ` of the disjoint union of the first family in the disjoint
union of the second that sends the member `M i` into the member `N (α i)`. -/
def homOfEmbedding {X Y : MfldOp.Fam.{u} n} (α : Fin X.1 → Fin Y.1) (ψ : C(X.total, Y.total))
    (hα : ∀ x, (ψ x).1 = α x.1) (hψ : IsEmbedding ψ) : X ⟶ Y :=
  ⟨(fun i => some (α i), ⟨Sum.map ψ id, ψ.continuous.sumMap continuous_id⟩),
    fun x => by
      rcases x with x | x
      · exact congrArg some (hα x)
      · rfl,
    (SumMapEmbedding.isEmbedding_sumMap hψ IsEmbedding.id).restrictPreimage _⟩

/-- The family with one member `M`. -/
abbrev singleObj (M : Mfld.{u} n) : MfldOp.Fam.{u} n :=
  ⟨1, fun _ => M⟩

/-- The map between the disjoint unions of two one-member families given by a continuous map
between the members. -/
def singleMap {M N : Mfld.{u} n} (f : C(M, N)) : C((singleObj M).total, (singleObj N).total) :=
  ⟨Sigma.map id fun _ => f, Continuous.sigma_map fun _ => f.continuous⟩

theorem isEmbedding_singleMap {M N : Mfld.{u} n} (f : C(M, N)) (hf : IsEmbedding f) :
    IsEmbedding (singleMap f) :=
  (isEmbedding_sigmaMap (σ := fun _ : Fin 1 => (M : Type u)) (τ := fun _ : Fin 1 => (N : Type u))
    (f₁ := id) (f₂ := fun _ => f) Function.injective_id).2 fun _ => hf

/-- The functor from finitary manifolds and embeddings to finite families of manifolds that
sends a manifold to the family with this one member. -/
def single (n : ℕ) : Mfld.{u} n ⥤ MfldOp.Fam.{u} n where
  obj M := singleObj M
  map {M N} f := homOfEmbedding (X := singleObj M) (Y := singleObj N) id (singleMap f.1)
    (fun _ => rfl) (isEmbedding_singleMap f.1 f.2)
  map_id M := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun x => by
    rcases x with ⟨i, m⟩ | x <;> rfl))
  map_comp f g := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun x => by
    rcases x with ⟨i, m⟩ | x <;> rfl))

end MfldOp.Fam

/-- The simplicial set of finite families of finitary topological manifolds of dimension `n`:
the homotopy coherent nerve of the topological category `MfldOp.Fam n`.  That category is the
category of operators of the topological category of finitary manifolds and embeddings with
disjoint union, and its coherent nerve, with the map `MfldOp.proj n` to the nerve of pointed
finite sets, is the form in which the symmetric monoidal ∞-category of manifolds is used.

A vertex is a finite family `(M_i)_{i < k}`.  A morphism of families from `(M_i)_{i < k}` to
`(N_j)_{j < l}` gives an edge; it is a map of pointed finite sets `α` from `{0, …, k - 1}` to
`{0, …, l - 1}`, each with a base point added, together with an embedding of the disjoint
union of the `M_i` with `α i = j` in `N_j` for every `j`.  The morphisms between two families
form a space, with the compact-open topology, and the simplices of higher dimension carry the
homotopies that make composition coherent.

See more: ayala-francis-factorization-homology p.6 ; ayala-francis-factorization-homology p.5 ; lurie-ha p.165
Convention: the symmetric monoidal topological category of manifolds and embeddings is presented by the homotopy coherent nerve of its topological category of operators, whose objects are the finite families of manifolds; it is a simplicial set over the nerve of pointed finite sets. -/
noncomputable def MfldOp (n : ℕ) : SSet.{u + 1} :=
  SimplicialNerve (MfldOp.Fam.{u} n)

namespace MfldOp

/-- The structure map of the simplicial set of finite families of finitary manifolds of
dimension `n`, which forgets the manifolds: the map from `MfldOp n` to the nerve of the
category of pointed finite sets that sends a vertex `(M_i)_{i < k}` to the pointed set `⟨k⟩`
and the edge of a morphism of families `(α, φ)` to the map of pointed sets `α`.  On a simplex
of higher dimension it records the index maps of the morphisms between consecutive vertices;
these do not depend on the higher coherence data because the index map is locally constant on
the spaces of morphisms.

See more: lurie-ha p.166
Convention: the forgetful functor from the category of operators to pointed finite sets, applied to homotopy coherent nerves; the base is `InfinityCat.NFin` in the universe of `MfldOp n`. -/
noncomputable def proj (n : ℕ) : MfldOp.{u} n ⟶ InfinityCat.NFin.{u + 1} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_indexFunctor n) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (MfldOp.Fam.isConstantOnEdges_indexFunctor n)
      g.unop S

/-- The finite family of manifolds that a vertex of `MfldOp n` stands for. -/
def family {n : ℕ} (S : (MfldOp.{u} n) _⦋0⦌) : MfldOp.Fam.{u} n :=
  S.obj ⟨⟨0⟩⟩

/-- Manifolds and embeddings in `MfldOp n`: the canonical map from the nerve of the underlying
ordinary category of a topological category to its homotopy coherent nerve, applied to the
manifolds viewed as one-member families.  It sends a manifold `M` to the family with the one
member `M`, an embedding `f` of `M` in `N` to the edge over the identity of the pointed set
`⟨1⟩` given by `f`, and a chain of composable embeddings to the simplex of one-member families
whose coherence data are constant.  Only this map of simplicial sets is used, to view diagrams
of manifolds and embeddings in `MfldOp n`; it lies over the vertex `⟨1⟩` of the nerve of pointed
finite sets. -/
noncomputable def ofNerve (n : ℕ) : nerve (Mfld.{u} n) ⟶ MfldOp.{u} n :=
  nerveMap (MfldOp.Fam.single n) ≫ CoherentNerve.ofNerve (MfldOp.Fam.{u} n)

/-- The vertex of `MfldOp n` given by the family with the one member `M`. -/
noncomputable def pt {n : ℕ} (M : Mfld.{u} n) : (MfldOp.{u} n) _⦋0⦌ :=
  (ofNerve n).app _ (nerveEquiv.symm M)

end MfldOp

end FactorizationHomology
