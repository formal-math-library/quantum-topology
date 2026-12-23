import Canon.FactorizationHomology.ChiralHomology
import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.FactorizationHomology.Models.ComponentsProductKan
import Canon.FactorizationHomology.Models.CubeEmbeddings
import Canon.FactorizationHomology.Models.CubeMonoid
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.Properties.CoCartesianExact
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.NerveTypeEdges
import Canon.Lemmas.InfinityCat.OverSliceCone

/-!
# The chiral homology of a commutative monoid

For a commutative monoid `A` the map that sends a framed manifold `M` to the set of finitely
supported functions `π₀ M →₀ A` is topological chiral homology as a functor, with values in sets
with the cartesian product: this set is the colimit of the sets `π₀ D →₀ A` over the unions `D` of
cubes in `M`.  The colimit takes the homotopies between embeddings of cubes into account, so two
unions of cubes around the same labelled points give the same class, and a labelled point can move
inside its component.

## Main definitions and results

* `FactorizationHomology.monoidMap A n`: the map `M ↦ (π₀ M →₀ A)` on framed manifolds.
* `FactorizationHomology.existsUnique_finsupp_desc`: the universal property of `π₀ M →₀ A`.
* `FactorizationHomology.isSymMonFunctor_monoidMap`: disjoint unions go to products.
* `FactorizationHomology.isChiralHomologyFunctor_monoidMap`: the map is chiral homology.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-! ### Components along embeddings -/

namespace Emb1

/-- The map of the sets of connected components given by an embedding. -/
def componentsMap {P Q : Piece n} (e : Emb1 P Q) :
    _root_.ConnectedComponents P.pts → _root_.ConnectedComponents Q.pts :=
  e.map.continuous.connectedComponentsMap

/-- The map of components of a composite. -/
theorem componentsMap_comp {P Q R : Piece n} (e' : Emb1 Q R) (e : Emb1 P Q) :
    (e'.comp e).componentsMap = e'.componentsMap ∘ e.componentsMap := by
  funext c
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- Embeddings that are joined by a path give the same map of components. -/
theorem componentsMap_eq_of_joined {P Q : Piece n} {e e' : Emb1 P Q} (h : Joined e e') :
    e.componentsMap = e'.componentsMap := by
  funext c
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨γ⟩ := h
  have hc : Continuous fun t => (ConnectedComponents.mk ((γ t).map p) : _root_.ConnectedComponents Q.pts) :=
    ConnectedComponents.continuous_coe.comp
      ((continuous_eval_const p).comp ((Emb1.continuous_map _ _).comp γ.continuous))
  have h1 := (isPreconnected_range hc).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
  simp only [γ.source, γ.target] at h1
  exact h1

/-- The components of a pushed-forward labelled configuration of points. -/
theorem mapDomain_componentsMap_mk {A : Type} [AddCommMonoid A] {P Q : Piece n} (e : Emb1 P Q)
    (ν : P.pts →₀ A) :
    Finsupp.mapDomain e.componentsMap
        (Finsupp.mapDomain (ConnectedComponents.mk : P.pts → _) ν) =
      Finsupp.mapDomain (ConnectedComponents.mk : Q.pts → _) (Finsupp.mapDomain e.map ν) :=
  (Finsupp.mapDomain_comp (f := ConnectedComponents.mk) (g := e.componentsMap)).symm.trans
    (Finsupp.mapDomain_comp (f := e.map) (g := (ConnectedComponents.mk : Q.pts → _)))

end Emb1

/-! ### The universal property -/

section Desc

variable {A : Type} [AddCommMonoid A] {M : FramedManifold n} {b : Type}
  {γ : ∀ k : ℕ, Emb1 (Sum.inl k : Piece n) (Sum.inr M) →
    (_root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece n)) →₀ A) → b}
  (hγ : ∀ (k l : ℕ) (φ : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (g : Emb1 (Sum.inl l : Piece n) (Sum.inr M)) c,
    γ k (g.comp φ) c = γ l g (Finsupp.mapDomain φ.componentsMap c))

include hγ in
/-- A compatible family has the same value at a labelled configuration in two unions of cubes if
it has the same image in the manifold: around the points is a smaller union of cubes. -/
theorem desc_eq_of_mapDomain_eq {k l : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr M))
    (ν : Piece.pts (Sum.inl k : Piece n) →₀ A) (g₁ : Emb1 (Sum.inl l : Piece n) (Sum.inr M))
    (μ : Piece.pts (Sum.inl l : Piece n) →₀ A)
    (h : Finsupp.mapDomain g.map ν = Finsupp.mapDomain g₁.map μ) :
    γ k g (Finsupp.mapDomain ConnectedComponents.mk ν) =
      γ l g₁ (Finsupp.mapDomain ConnectedComponents.mk μ) := by
  classical
  have hsupp : (ν.support : Set (Piece.pts (Sum.inl k : Piece n))) ⊆
      g.map ⁻¹' Set.range g₁.map := by
    intro p hp
    have h1 : Finsupp.mapDomain g.map ν (g.map p) = ν p :=
      Finsupp.mapDomain_apply g.injective_map ν p
    have h2 : g.map p ∈ (Finsupp.mapDomain g₁.map μ).support := by
      rw [← h, Finsupp.mem_support_iff, h1]
      exact Finsupp.mem_support_iff.1 hp
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h2)
    exact ⟨q, hq⟩
  obtain ⟨m, j, hPj, hjO⟩ := Emb1.exists_cubes_range_subset (Sum.inl k : Piece n)
    (g₁.isOpenEmbedding_map.isOpen_range.preimage g.map.continuous) ν.support hsupp
  have hr : Set.range (g.comp j).map ⊆ Set.range g₁.map := by
    rintro _ ⟨x, rfl⟩
    exact hjO ⟨x, rfl⟩
  let j' := Emb1.lift g₁.hasSmoothInverse_cubes (g.comp j) hr
  have hj' : g₁.comp j' = g.comp j := Emb1.comp_lift _ _ hr
  let ν₂ : Piece.pts (Sum.inl m : Piece n) →₀ A :=
    Finsupp.comapDomain j.map ν j.injective_map.injOn
  have hν₂ : Finsupp.mapDomain j.map ν₂ = ν :=
    Finsupp.mapDomain_comapDomain j.map j.injective_map ν hPj
  have hμ : Finsupp.mapDomain j'.map ν₂ = μ := by
    apply Finsupp.mapDomain_injective g₁.injective_map
    rw [← h, ← hν₂, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (fun e : Emb1 (Sum.inl m : Piece n) (Sum.inr M) => Finsupp.mapDomain e.map ν₂) hj'
  calc γ k g (Finsupp.mapDomain ConnectedComponents.mk ν)
      = γ k g (Finsupp.mapDomain j.componentsMap (Finsupp.mapDomain ConnectedComponents.mk ν₂)) :=
        congrArg (γ k g) ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hν₂.symm).trans
          (j.mapDomain_componentsMap_mk ν₂).symm)
    _ = γ m (g.comp j) (Finsupp.mapDomain ConnectedComponents.mk ν₂) := (hγ m k j g _).symm
    _ = γ m (g₁.comp j') (Finsupp.mapDomain ConnectedComponents.mk ν₂) := by rw [hj']
    _ = γ l g₁ (Finsupp.mapDomain j'.componentsMap
          (Finsupp.mapDomain ConnectedComponents.mk ν₂)) := hγ m l j' g₁ _
    _ = γ l g₁ (Finsupp.mapDomain ConnectedComponents.mk μ) :=
        congrArg (γ l g₁) ((j'.mapDomain_componentsMap_mk ν₂).trans
          (congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ))

include hγ in
/-- A compatible family gives a function of labelled configurations of points of the manifold. -/
theorem exists_desc_mk_eq :
    ∃ Λ : (Piece.pts (Sum.inr M : Piece n) →₀ A) → b,
      ∀ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr M))
        (ν : Piece.pts (Sum.inl k : Piece n) →₀ A),
        γ k g (Finsupp.mapDomain ConnectedComponents.mk ν) = Λ (Finsupp.mapDomain g.map ν) := by
  classical
  have key : ∀ ω : Piece.pts (Sum.inr M : Piece n) →₀ A,
      ∃ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr M))
        (μ : Piece.pts (Sum.inl k : Piece n) →₀ A), Finsupp.mapDomain g.map μ = ω := by
    intro ω
    obtain ⟨k, g, hP, -⟩ := Emb1.exists_cubes_range_subset (Sum.inr M : Piece n) isOpen_univ
      ω.support (Set.subset_univ _)
    exact ⟨k, g, Finsupp.comapDomain g.map ω g.injective_map.injOn,
      Finsupp.mapDomain_comapDomain g.map g.injective_map ω hP⟩
  choose k₀ g₀ μ₀ heq using key
  exact ⟨fun ω => γ (k₀ ω) (g₀ ω) (Finsupp.mapDomain ConnectedComponents.mk (μ₀ ω)),
    fun k g ν => desc_eq_of_mapDomain_eq hγ g ν (g₀ _) (μ₀ _) (heq _).symm⟩

/-- This function does not change when a labelled point moves inside its component. -/
theorem desc_add_single_eq {Λ : (Piece.pts (Sum.inr M : Piece n) →₀ A) → b}
    (hΛ : ∀ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr M))
      (ν : Piece.pts (Sum.inl k : Piece n) →₀ A),
      γ k g (Finsupp.mapDomain ConnectedComponents.mk ν) = Λ (Finsupp.mapDomain g.map ν))
    (u : Piece.pts (Sum.inr M : Piece n) →₀ A) (a : A) {x y : Piece.pts (Sum.inr M : Piece n)}
    (hxy : (ConnectedComponents.mk x : _root_.ConnectedComponents _) = ConnectedComponents.mk y) :
    Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
  classical
  have hloc : ∀ x : Piece.pts (Sum.inr M : Piece n), ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ a : A,
      Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
    intro x
    obtain ⟨k, g, hS, -⟩ := Emb1.exists_cubes_range_subset (Sum.inr M : Piece n) isOpen_univ
      (insert x u.support) (Set.subset_univ _)
    obtain ⟨⟨c, x'⟩, hx'⟩ := hS (Finset.mem_insert_self x _)
    refine ⟨g.map '' ({c} ×ˢ Set.univ), (g.isOpenEmbedding_map.isOpenMap _
      ((isOpen_discrete _).prod isOpen_univ)).mem_nhds ⟨(c, x'), ⟨rfl, trivial⟩, hx'⟩, ?_⟩
    rintro y ⟨⟨c', y'⟩, ⟨hc, -⟩, rfl⟩ a
    obtain rfl : c' = c := hc
    have hμ : Finsupp.mapDomain g.map (Finsupp.comapDomain g.map u g.injective_map.injOn) = u :=
      Finsupp.mapDomain_comapDomain g.map g.injective_map u fun z hz =>
        hS (Finset.mem_insert_of_mem hz)
    have e1 : ∀ (z : Piece.pts (Sum.inr M : Piece n)) (z' : Piece.pts (Sum.inl k : Piece n)),
        g.map z' = z → Λ (u + Finsupp.single z a) =
          γ k g (Finsupp.mapDomain ConnectedComponents.mk
            (Finsupp.comapDomain g.map u g.injective_map.injOn) +
              Finsupp.single (ConnectedComponents.mk z') a) := by
      intro z z' hz
      have h1 := hΛ k g (Finsupp.comapDomain g.map u g.injective_map.injOn + Finsupp.single z' a)
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, hμ, hz] at h1
      exact h1.symm
    rw [e1 x (c', x') hx', e1 _ (c', y') rfl]
    exact congrArg (fun z => γ k g (_ + Finsupp.single z a))
      (connectedComponents_mk_cube_eq c' x' y')
  have hy : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 hxy.symm
  exact (isPreconnected_connectedComponent (x := x)).induction₂'
    (fun p q => ∀ a : A, Λ (u + Finsupp.single p a) = Λ (u + Finsupp.single q a))
    (fun p _ => by
      obtain ⟨N, hN, hNq⟩ := hloc p
      exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hN) fun q hq =>
        ⟨fun a => hNq q hq a, fun a => (hNq q hq a).symm⟩)
    (fun p q r _ _ _ h1 h2 a => (h1 a).trans (h2 a)) mem_connectedComponent hy a

include hγ in
/-- A compatible family of functions on the unions of cubes in a framed manifold factors through
exactly one function on the finitely supported functions on the components of the manifold. -/
theorem existsUnique_finsupp_desc :
    ∃! f : (_root_.ConnectedComponents (Piece.pts (Sum.inr M : Piece n)) →₀ A) → b,
      ∀ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr M)) c,
        f (Finsupp.mapDomain g.componentsMap c) = γ k g c := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_desc_mk_eq hγ
  have hsurj : ∀ P : Piece n,
      Function.Surjective (ConnectedComponents.mk : P.pts → _root_.ConnectedComponents P.pts) :=
    fun _ => ConnectedComponents.surjective_coe
  have hσ : ∀ (P : Piece n) (c : _root_.ConnectedComponents P.pts →₀ A),
      Finsupp.mapDomain (ConnectedComponents.mk : P.pts → _)
        (Finsupp.mapDomain (Function.surjInv (hsurj P)) c) = c := by
    intro P c
    have h1 : (ConnectedComponents.mk : P.pts → _root_.ConnectedComponents P.pts) ∘
        Function.surjInv (hsurj P) = id := funext fun c => Function.surjInv_eq (hsurj P) c
    exact Finsupp.mapDomain_comp.symm.trans
      ((congrArg (fun f => Finsupp.mapDomain f c) h1).trans Finsupp.mapDomain_id)
  refine ⟨fun x => Λ (Finsupp.mapDomain (Function.surjInv (hsurj _)) x), fun k g c => ?_,
    fun f hf => ?_⟩
  · have h1 : γ k g c =
        Λ (Finsupp.mapDomain g.map (Finsupp.mapDomain (Function.surjInv (hsurj _)) c)) :=
      (congrArg (γ k g) (hσ _ c).symm).trans (hΛ k g _)
    rw [h1]
    refine finsupp_apply_eq_of_mapDomain_eq ConnectedComponents.mk (hsurj _) Λ
      (fun u a p q hpq => desc_add_single_eq hΛ u a hpq) ((hσ _ _).trans ?_)
    exact (congrArg (Finsupp.mapDomain g.componentsMap) (hσ _ c).symm).trans
      (g.mapDomain_componentsMap_mk _)
  · funext x
    obtain ⟨k, g, hP, -⟩ := Emb1.exists_cubes_range_subset (Sum.inr M : Piece n) isOpen_univ
      (Finsupp.mapDomain (Function.surjInv (hsurj _)) x).support (Set.subset_univ _)
    have hμ := Finsupp.mapDomain_comapDomain g.map g.injective_map
      (Finsupp.mapDomain (Function.surjInv (hsurj _)) x) hP
    have h1 : Finsupp.mapDomain g.componentsMap (Finsupp.mapDomain ConnectedComponents.mk
        (Finsupp.comapDomain g.map (Finsupp.mapDomain (Function.surjInv (hsurj _)) x)
          g.injective_map.injOn)) = x :=
      (g.mapDomain_componentsMap_mk _).trans
        ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ).trans (hσ _ x))
    exact (congrArg f h1).symm.trans ((hf k g _).trans ((hΛ k g _).trans (congrArg Λ hμ)))

end Desc

/-! ### The cubes over a manifold -/

namespace IsChiralHomology

variable (G : FramedManifold n)

/-- The edge of a framed embedding of a union of cubes, in the underlying ∞-category. -/
def cubeEdge {k : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)) :
    (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋1⦌ :=
  ⟨(FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom g)),
    FrOp.ofNerve_app_mk₁_ofEmb_mem_underlying g⟩

/-- The target of this edge is the manifold. -/
theorem δ_zero_cubeEdge {k : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)) :
    (underlying (FrOp.proj.{1} n) : SSet.{1}).δ 0 (cubeEdge G g) =
      pieceVertex (Sum.inr G) :=
  Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ _)

/-- The vertex of the cubes over a manifold given by an embedding of a union of cubes. -/
def cubeVertex {k : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)) :
    (cubesOver.{1} G : SSet.{1}) _⦋0⦌ :=
  ⟨altSliceOver.coneVertex _ (cubeEdge G g) (δ_zero_cubeEdge G g), by
    change (underlying (FrOp.proj.{1} n)).ι.app _ ((altSliceOver.forget _).app _
      (altSliceOver.coneVertex _ (cubeEdge G g) (δ_zero_cubeEdge G g))) ∈
        (CubeUnions n).obj (op ⦋0⦌)
    rw [altSliceOver.forget_app_coneVertex]
    change (FrOp.{1} n).δ 1 _ ∈ _
    rw [cubeEdge, FrOp.δ_one_ofNerve_app_mk₁]
    exact (FrOp.vertex_single_mem_cubeUnions_iff _).2 ⟨k, rfl⟩⟩

/-- Every object of the cubes over a manifold is given by an embedding of a union of cubes. -/
theorem exists_eq_cubeVertex (v : (cubesOver.{1} G : SSet.{1}) _⦋0⦌) :
    ∃ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)), v = cubeVertex G g := by
  obtain ⟨s, hs⟩ := v
  obtain ⟨ε, hε, rfl⟩ : ∃ ε hε, s = altSliceOver.coneVertex (pieceVertex (Sum.inr G)) ε hε :=
    ⟨_, altSliceOver.exists_eq_coneVertex _ s⟩
  have h1 : (FrOp.{1} n).δ 1 ε.1 ∈ (CubeUnions n).obj (op ⦋0⦌) := by
    have h : (underlying (FrOp.proj.{1} n)).ι.app _ ((altSliceOver.forget _).app _
        (altSliceOver.coneVertex (pieceVertex (Sum.inr G)) ε hε)) ∈
          (CubeUnions n).obj (op ⦋0⦌) := hs
    rw [altSliceOver.forget_app_coneVertex] at h
    exact h
  obtain ⟨e, he⟩ := ε
  change (FrOp.{1} n).δ 1 e ∈ _ at h1
  obtain ⟨N, hN⟩ := FrOp.exists_eq_vertex_single_of_mem_underlying _
    ((underlying (FrOp.proj.{1} n)).map (SimplexCategory.δ (1 : Fin 2)).op he)
  rw [show (FrOp.{1} n).δ 1 e = _ from hN] at h1
  obtain ⟨k, rfl⟩ := (FrOp.vertex_single_mem_cubeUnions_iff _).1 h1
  obtain ⟨g, rfl⟩ := FrOp.exists_emb1_of_mem_underlying e he hN (congrArg Subtype.val hε)
  exact ⟨k, g, rfl⟩

/-- The edge of the tautological cocone at a vertex of a part of a slice is the edge of this
vertex. -/
theorem whiskerRight_ι_cocone_app_coneVertex {W : SSet.{1}} (x : W _⦋0⦌)
    (K : (altSliceOver (SSet.yonedaEquiv.symm x)).Subcomplex) (ε : W _⦋1⦌) (hε : W.δ 0 ε = x)
    (v : (K : SSet.{1}) _⦋0⦌) (hv : v.1 = altSliceOver.coneVertex x ε hε) :
    ((K.ι ▷ Δ[1]) ≫ altSliceOver.cocone x).app _ (((K : SSet.{1}).σ 0 v,
      SSet.yonedaEquiv (𝟙 Δ[1])) : ((K : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) = ε := by
  erw [ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (altSliceOver.cocone_app_coneVertex x ε hε)
  congr 1
  exact Prod.ext ((σ_naturality_apply K.ι (n := 0) 0 v).trans
    (congrArg ((altSliceOver (SSet.yonedaEquiv.symm x)).σ 0) hv)) rfl

/-- The edge of the tautological cocone at the object of an embedding is the edge of the
embedding. -/
theorem cubesCocone_app_cubeVertex {k : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)) :
    (cubesCocone.{1} G).app _ (((cubesOver.{1} G : SSet.{1}).σ 0 (cubeVertex G g),
      SSet.yonedaEquiv (𝟙 Δ[1])) : ((cubesOver.{1} G : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
      cubeEdge G g :=
  whiskerRight_ι_cocone_app_coneVertex (pieceVertex (Sum.inr G)) (cubesOver.{1} G) (cubeEdge G g)
    (δ_zero_cubeEdge G g) (cubeVertex G g) rfl

/-- A rectilinear embedding of cubes in cubes gives an edge between two objects whose embeddings
agree along it up to a path. -/
theorem exists_edge_cubeVertex {k l : ℕ} (ρ : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (hρ : ρ.IsRect) (g' : Emb1 (Sum.inl k : Piece n) (Sum.inr G))
    (g : Emb1 (Sum.inl l : Piece n) (Sum.inr G)) (hj : Joined g' (g.comp ρ)) :
    ∃ E : Edge (cubeVertex G g') (cubeVertex G g),
      ((underlying (FrOp.proj.{1} n)).ι.app _ ((altSliceOver.forget _).app _ E.edge.1) :
        (FrOp.{1} n) _⦋1⦌) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ρ)) := by
  let a : EmbClass.Obj.{1} (EmbClass.all n) := ⟨⟨Sum.inl k, trivial⟩⟩
  let m : EmbClass.Obj.{1} (EmbClass.all n) := ⟨⟨Sum.inl l, trivial⟩⟩
  let z : EmbClass.Obj.{1} (EmbClass.all n) := ⟨⟨Sum.inr G, trivial⟩⟩
  let R : a ⟶ m := ⟨ρ, trivial⟩
  let F : m ⟶ z := ⟨g, trivial⟩
  let F' : a ⟶ z := ⟨g', trivial⟩
  have hj' : Joined F' (R ≫ F) :=
    (hj.map (f := fun e => (⟨e, trivial⟩ : a ⟶ z)) (continuous_id.subtype_mk _) :)
  obtain ⟨s, hs1, hs0⟩ := (exists_edge_toSSet_iff_joined (TopCat.of (a ⟶ z)) F' (R ≫ F)).2 hj'
  rw [← EmbClass.homEquiv'_eq] at hs0 hs1
  replace hs1 : (SimplicialCategory.sHom a z).δ 1 s = SimplicialCategory.homEquiv' a z F' := hs1
  let θ : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋2⦌ :=
    ⟨(EmbClass.nerveMap (EmbClass.all n)).app _ (CoherentNerve.triangle R F s hs0),
      (range_nerveMap_all _).le ⟨_, rfl⟩⟩
  have h0 : (underlying (FrOp.proj.{1} n) : SSet.{1}).δ 0 θ = cubeEdge G g := Subtype.ext (by
    refine (SSet.δ_naturality_apply (EmbClass.nerveMap (EmbClass.all n)) 0 _).symm.trans ?_
    rw [CoherentNerve.δ_zero_triangle, EmbClass.nerveMap_app_edge]
    rfl)
  have h1 : (underlying (FrOp.proj.{1} n) : SSet.{1}).δ 1 θ = cubeEdge G g' := Subtype.ext (by
    refine (SSet.δ_naturality_apply (EmbClass.nerveMap (EmbClass.all n)) 1 _).symm.trans ?_
    rw [CoherentNerve.δ_one_triangle, hs1, Equiv.symm_apply_apply, EmbClass.nerveMap_app_edge]
    rfl)
  have h2 : ((underlying (FrOp.proj.{1} n) : SSet.{1}).δ 2 θ).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} ρ)) := by
    refine (SSet.δ_naturality_apply (EmbClass.nerveMap (EmbClass.all n)) 2 _).symm.trans ?_
    rw [CoherentNerve.δ_two_triangle, EmbClass.nerveMap_app_edge]
  have hθ : (underlying (FrOp.proj.{1} n) : SSet.{1}).δ 0
      ((underlying (FrOp.proj.{1} n) : SSet.{1}).δ 0 θ) = pieceVertex (Sum.inr G) := by
    rw [h0]; exact δ_zero_cubeEdge G g
  have hθ' : (underlying (FrOp.proj.{1} n) : SSet.{1}).δ 0
      ((underlying (FrOp.proj.{1} n) : SSet.{1}).δ 1 θ) = pieceVertex (Sum.inr G) := by
    rw [h1]; exact δ_zero_cubeEdge G g'
  let ε := altSliceOver.coneEdge (pieceVertex (Sum.inr G)) θ hθ
  have hf : ((altSliceOver.forget _).app _ ε).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} ρ)) := by
    rw [altSliceOver.forget_app_coneEdge]
    exact h2
  have hmem : ε ∈ (cubesOver.{1} G).obj (op ⦋1⦌) := by
    change ((altSliceOver.forget _).app _ ε).1 ∈ (CubeUnions n).obj (op ⦋1⦌)
    rw [hf]
    exact ⟨(FrOp.ofNerve_app_mk₁_mem_underlying_iff _).2 ⟨ρ, rfl⟩,
      edge_mem_cubeFamilies _ (fun _ => ⟨k, rfl⟩) (fun _ => ⟨l, rfl⟩) fun _ => hρ⟩
  exact ⟨Edge.mk ⟨ε, hmem⟩
    (Subtype.ext ((altSliceOver.δ_one_coneEdge _ _ hθ hθ').trans
      (altSliceOver.coneVertex_congr h1 _ (δ_zero_cubeEdge G g'))))
    (Subtype.ext ((altSliceOver.δ_zero_coneEdge _ _ hθ).trans
      (altSliceOver.coneVertex_congr h0 _ (δ_zero_cubeEdge G g)))), hf⟩

end IsChiralHomology

/-! ### The map of a monoid -/

variable (A : Type) [AddCommMonoid A]

/-- The map that sends a family of pieces to the family of the sets of finitely supported
functions on their components with values in `A`. -/
def monoidMap (n : ℕ) : FrOp.{1} n ⟶ nerve TypeProd :=
  FrOp.toNerve (isConstantOnEdges_monoidFunctor A n)

/-- On the unions of cubes this map is the algebra of the monoid. -/
theorem ι_comp_monoidMap (n : ℕ) : (cubeFamilies.{1} n).ι ≫ monoidMap A n = monoidAlgebra A n :=
  rfl

/-- The map lies over pointed finite sets. -/
theorem monoidMap_comp_proj (n : ℕ) : monoidMap A n ≫ TypeProd.proj = FrOp.proj.{1} n :=
  rfl

/-- On one-member families the functor of a monoid is the pushforward along components. -/
theorem monoidFunctor_map_singleHom {P Q : Piece n} (e : Emb1 P Q) :
    (monoidFunctor A n).map (FrFam.singleHom e) =
      TypeProd.single.map (↾(Finsupp.mapDomain (M := A) e.componentsMap) :
        (_root_.ConnectedComponents P.pts →₀ A) ⟶ (_root_.ConnectedComponents Q.pts →₀ A)) := by
  have h : (FrFam.componentsFunctor n).map (FrFam.singleHom e) =
      TypeFam.single.map (↾e.componentsMap : _root_.ConnectedComponents P.pts ⟶ _root_.ConnectedComponents Q.pts) :=
    TypeFam.hom_ext (funext fun i : Fin 1 => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl) (funext fun ⟨i, c⟩ => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl)
  exact (congrArg (TypeProd.free A).map h).trans (TypeProd.free_map_single_map A _)

/-- On the edge of an embedding the map is the pushforward along components. -/
theorem monoidMap_app_singleHom {P Q : Piece n} (e : Emb1 P Q) :
    (monoidMap A n).app _ ((FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom e))) =
      (nerveMap TypeProd.single).app (op ⦋1⦌) (ComposableArrows.mk₁
        (↾(Finsupp.mapDomain (M := A) e.componentsMap) :
          (_root_.ConnectedComponents P.pts →₀ A) ⟶ (_root_.ConnectedComponents Q.pts →₀ A))) := by
  rw [monoidMap, FrOp.toNerve_app_edge, nerveMap_app_mk₁, monoidFunctor_map_singleHom]
  rfl

/-- An exact morphism is a bijection on components. -/
theorem existsUnique_components_of_isExact {X Y : FrFam.{1} n} {f : X ⟶ Y}
    (hf : FrFam.Hom.IsExact f) (y : (FrFam.componentsObj Y).total) :
    ∃! x, ((FrFam.componentsFunctor n).map f).1.2 x = some y := by
  obtain ⟨j, d⟩ := y
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨i, p, hp⟩ := (hf j).exists_map_eq q
  refine ⟨⟨i.1, ConnectedComponents.mk p⟩, ?_, ?_⟩
  · change FrFam.componentOfSlot (f.1 i.1) _ = _
    rw [FrFam.Hom.emb_spec f i.2]
    exact congrArg (fun z => some (⟨j, ConnectedComponents.mk z⟩ : (FrFam.componentsObj Y).total)) hp
  · rintro ⟨i', d'⟩ h
    obtain ⟨p', rfl⟩ := ConnectedComponents.surjective_coe d'
    change FrFam.componentOfSlot (f.1 i') _ = _ at h
    have hi' : FrFam.Hom.index f i' = some j :=
      (FrFam.componentOfSlot_map_fst _ _).symm.trans (congrArg (Option.map Sigma.fst) h)
    rw [FrFam.Hom.emb_spec f hi'] at h
    have h' := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    let c : (Σ i : {i // FrFam.Hom.index f i = some j}, (X.piece i.1).pts) →
        Σ i : {i // FrFam.Hom.index f i = some j},
          _root_.ConnectedComponents (X.piece i.1).pts :=
      Sigma.map id fun _ => ConnectedComponents.mk
    have hc : Continuous c := Continuous.sigma_map fun _ => ConnectedComponents.continuous_coe
    let r : (Y.piece j).pts → Σ i : {i // FrFam.Hom.index f i = some j},
        _root_.ConnectedComponents (X.piece i.1).pts := c ∘ (hf j).homeomorph.symm
    have hr : Continuous r := hc.comp (hf j).homeomorph.symm.continuous
    have hrr : ∀ (i : {i // FrFam.Hom.index f i = some j}) (z : (X.piece i.1).pts),
        r ((FrFam.Hom.emb f i.2).map z) = ⟨i, ConnectedComponents.mk z⟩ := fun i z =>
      congrArg c ((hf j).homeomorph_symm_map i z)
    have h2 : hr.connectedComponentsLift (ConnectedComponents.mk ((FrFam.Hom.emb f hi').map p')) =
        hr.connectedComponentsLift (ConnectedComponents.mk q) :=
      congrArg hr.connectedComponentsLift h'
    rw [hr.connectedComponentsLift_apply_coe, hr.connectedComponentsLift_apply_coe,
      hrr ⟨i', hi'⟩, ← hp] at h2
    replace h2 := h2.trans (hrr i p)
    exact congrArg (fun z : Σ i : {i // FrFam.Hom.index f i = some j},
      _root_.ConnectedComponents (X.piece i.1).pts => (⟨z.1.1, z.2⟩ : (FrFam.componentsObj X).total)) h2

/-- A morphism of families of types that is a bijection on disjoint unions, followed by an
isomorphism, is one. -/
theorem existsUnique_comp_of_isIso {X Y Z : TypeFam} (φ : X ⟶ Y) (ψ : Y ⟶ Z) [IsIso ψ]
    (hφ : ∀ y, ∃! x, φ.1.2 x = some y) (z : Z.total) : ∃! x, (φ ≫ ψ).1.2 x = some z := by
  have h1 : ((inv ψ).1.2 z).bind ψ.1.2 = some z :=
    congrArg (fun χ : Z ⟶ Z => χ.1.2 z) (IsIso.inv_hom_id ψ)
  have h2 : ∀ y, (ψ.1.2 y).bind (inv ψ).1.2 = some y := fun y =>
    congrArg (fun χ : Y ⟶ Y => χ.1.2 y) (IsIso.hom_inv_id ψ)
  obtain ⟨y, hy, hyz⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨x, hx, hx'⟩ := hφ y
  refine ⟨x, (congrArg (Option.bind · ψ.1.2) hx).trans hyz, fun x' h' => hx' x' ?_⟩
  obtain ⟨y', hy', hyz'⟩ := Option.bind_eq_some_iff.1 h'
  have h3 := (h2 y').symm.trans ((congrArg (Option.bind · (inv ψ).1.2) hyz').trans hy)
  exact hy'.trans h3

/-- The map of a monoid sends disjoint unions to products: a coCartesian edge is an exact
morphism followed by a homotopy equivalence, and components do not see homotopies. -/
theorem isSymMonFunctor_monoidMap (n : ℕ) :
    IsSymMonFunctor (FrOp.proj n) TypeProd.proj (monoidMap A n) := by
  refine ⟨monoidMap_comp_proj A n, fun ε hε => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ ε
  obtain ⟨X', e, g, g', γ₁, γ₂, he, rfl, h₁, h₁', h₂, h₂'⟩ :=
    FrOp.exists_isExact_comp_of_isCoCartesianEdge f hε
  have hc := FrFam.isConstantOnEdges_componentsFunctor n
  have e₁ := hc γ₁
  have e₂ := hc γ₂
  rw [h₁, h₁', Equiv.symm_apply_apply, Equiv.symm_apply_apply, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_comp] at e₁
  rw [h₂, h₂', Equiv.symm_apply_apply, Equiv.symm_apply_apply, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_comp] at e₂
  have : IsIso ((FrFam.componentsFunctor n).map g) :=
    ⟨(FrFam.componentsFunctor n).map g', e₁.symm, e₂.symm⟩
  rw [monoidMap, FrOp.toNerve_app_edge]
  have h := (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    (TypeFam.isCoCartesianEdge_of_bijective ((FrFam.componentsFunctor n).map (e ≫ g))
      (by
        rw [CategoryTheory.Functor.map_comp]
        exact existsUnique_comp_of_isIso _ _ (existsUnique_components_of_isExact he)))
  rw [nerveMap_app_mk₁] at h
  exact h

open IsChiralHomology in
/-- **The chiral homology of a commutative monoid.**  The map `M ↦ (π₀ M →₀ A)` is topological
chiral homology as a functor. -/
theorem isChiralHomologyFunctor_monoidMap (n : ℕ) :
    IsChiralHomologyFunctor TypeProd.proj (monoidAlgebra A n)
      (underlyingMap (monoidMap A n) (monoidMap_comp_proj A n)) := by
  refine (isChiralHomologyFunctor_underlyingMap_iff _).2 ⟨TypeProd.isSymmetricMonoidal_proj,
    isSymMonFunctor_monoidAlgebra A n, fun G => ?_⟩
  have hc : (cubesCocone.{1} G ≫ (underlying (FrOp.proj n)).ι ≫ monoidMap A n) ≫
      TypeProd.proj = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, monoidMap_comp_proj, fibre_ι_comp, comp_const]
  let h : (cubesOver.{1} G : SSet.{1}) ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc)
  have he : h ≫ (underlying TypeProd.proj).ι =
      cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ monoidMap A n :=
    Subcomplex.lift_ι _ _
  let h₀ : (cubesOver.{1} G : SSet.{1}) ⊗ Δ[1] ⟶ nerve Type := h ≫ TypeProd.underlyingIso.inv
  have hh : h = h₀ ≫ TypeProd.underlyingIso.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let L : Piece n → Type := fun P => _root_.ConnectedComponents P.pts →₀ A
  let x₀ : (nerve Type) _⦋0⦌ := nerveEquiv.symm (L (Sum.inr G))
  have hx : (TypeProd.underlyingIso.hom.app _ x₀).1 =
      (monoidMap A n).app _ (FrOp.vertex (FrFam.single (Sum.inr G))) := by
    rw [monoidMap, FrOp.toNerve_app_vertex]
    exact ComposableArrows.ext₀ rfl
  refine ⟨h, TypeProd.underlyingIso.hom.app _ x₀, he, hx, ?_⟩
  rw [hh]
  refine IsColimitCocone.comp_iso TypeProd.underlyingIso ?_
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (y : ((cubesOver.{1} G : SSet.{1}) ⊗ Δ[1]).obj d)
      (w : (nerve Type).obj d),
      (monoidMap A n).app d ((underlying (FrOp.proj n)).ι.app d ((cubesCocone G).app d y)) =
        (nerveMap TypeProd.single).app d w → h₀.app d y = w :=
    fun {d} y w hy => TypeProd.underlyingIso_inv_app_eq _ _
      ((congrArg (fun ψ : (cubesOver.{1} G : SSet.{1}) ⊗ Δ[1] ⟶ nerve TypeProd => ψ.app d y)
        he).trans hy)
  have hleg : ∀ {k : ℕ} (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)),
      h₀.app _ (((cubesOver.{1} G : SSet.{1}).σ 0 (cubeVertex G g), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((cubesOver.{1} G : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ (↾(Finsupp.mapDomain (M := A) g.componentsMap) :
          L (Sum.inl k) ⟶ L (Sum.inr G)) := fun g => hval _ _ (by
      rw [cubesCocone_app_cubeVertex]
      exact monoidMap_app_singleHom A g)
  have h1 : ι₁ ≫ cubesCocone.{1} G = SSet.const (pieceVertex (Sum.inr G)) := by
    change ι₁ ≫ ((cubesOver G).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have h0 : ι₀ ≫ cubesCocone.{1} G = (cubesOver G).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((cubesOver G).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hx₀ : ι₁ ≫ h₀ = SSet.const x₀ := by
    have h2 : ι₁ ≫ h = SSet.const x₀ ≫ TypeProd.underlyingIso.hom := by
      rw [← cancel_mono (underlying TypeProd.proj).ι, Category.assoc, he, ← Category.assoc, h1,
        const_comp, const_comp, const_comp]
      exact congrArg SSet.const hx.symm
    change ι₁ ≫ h ≫ TypeProd.underlyingIso.inv = _
    rw [← Category.assoc, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone h₀ rfl x₀ hx₀
  obtain rfl : L (Sum.inr G) = a := nerveEquiv.symm.injective ha
  refine (isColimitCocone_nerve_iff_of_legs h₀ rfl hx₀ hα).2 fun b β hβ => ?_
  have key1 : ∀ (k : ℕ) (g : Emb1 (Sum.inl k : Piece n) (Sum.inr G)),
      ∃ hT : nerveEquiv ((ι₀ ≫ h₀).app _ (cubeVertex G g)) = L (Sum.inl k),
        ∀ x, α (cubeVertex G g) x = Finsupp.mapDomain g.componentsMap (cast hT x) := by
    intro k g
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((hα (cubeVertex G g)).symm.trans (hleg g))
    exact ⟨hA, fun x => hx x⟩
  choose hT hαT using key1
  let γ : ∀ k : ℕ, Emb1 (Sum.inl k : Piece n) (Sum.inr G) → L (Sum.inl k) → b := fun k g c =>
    β (cubeVertex G g) (cast (hT k g).symm c)
  have key2 : ∀ (k l : ℕ) (φ : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
      (g : Emb1 (Sum.inl l : Piece n) (Sum.inr G)) (c : L (Sum.inl k)),
      γ k (g.comp φ) c = γ l g (Finsupp.mapDomain φ.componentsMap c) := by
    intro k l φ g c
    obtain ⟨ρ, hρ, hj⟩ := φ.exists_isRect_joined
    obtain ⟨E, hE⟩ := exists_edge_cubeVertex G ρ hρ (g.comp φ) g
      (hj.map (f := fun e => g.comp e)
        ((Emb1.continuous_comp _ _ _).comp (Continuous.prodMk_right g)))
    have h2 : (ι₀ ≫ h₀).app _ E.edge = ComposableArrows.mk₁
        (↾(Finsupp.mapDomain (M := A) ρ.componentsMap) : L (Sum.inl k) ⟶ L (Sum.inl l)) := by
      refine hval _ _ ?_
      have h3 : (underlying (FrOp.proj.{1} n)).ι.app _ ((cubesCocone G).app _ (ι₀.app _ E.edge)) =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ρ)) :=
        (congrArg (fun ψ : (cubesOver.{1} G : SSet.{1}) ⟶ _ =>
          (underlying (FrOp.proj.{1} n)).ι.app _ (ψ.app _ E.edge)) h0).trans hE
      exact (congrArg ((monoidMap A n).app _) h3).trans (monoidMap_app_singleHom A ρ)
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((mk₁_homEquiv_map (ι₀ ≫ h₀) E).trans h2)
    have h4 := congrArg (fun ψ => ψ (cast (hT k (g.comp φ)).symm c)) (hβ E)
    have h5 : nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT k (g.comp φ)).symm c) =
        cast (hT l g).symm (Finsupp.mapDomain ρ.componentsMap c) := by
      have h6 : cast hB (nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT k (g.comp φ)).symm c)) =
          Finsupp.mapDomain ρ.componentsMap c :=
        (hx (cast (hT k (g.comp φ)).symm c)).trans
          (congrArg (fun z => Finsupp.mapDomain ρ.componentsMap z) (cast_cast_self hA _ c))
      exact (cast_cast_self (hT l g).symm hB _).symm.trans
        (congrArg (cast (hT l g).symm) h6)
    rw [Emb1.componentsMap_eq_of_joined hj]
    change β (cubeVertex G (g.comp φ)) _ = β (cubeVertex G g) _
    rw [← h5]
    exact h4.symm
  obtain ⟨f, hf, huniq⟩ := existsUnique_finsupp_desc (γ := γ) key2
  have hfα : ∀ v, α v ≫ ↾f = β v := by
    intro v
    obtain ⟨k, g, rfl⟩ := exists_eq_cubeVertex G v
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg f (hαT k g x)).trans ((hf k g (cast (hT k g) x)).trans
      (congrArg (fun z => β (cubeVertex G g) z)
        (cast_cast_self (hT k g).symm (hT k g) x)))
  refine ⟨↾f, hfα, fun f' hf' => ?_⟩
  have h7 : (fun x => f' x) = f := by
    refine huniq _ fun k g c => ?_
    have e1 : α (cubeVertex G g) (cast (hT k g).symm c) =
        Finsupp.mapDomain g.componentsMap c :=
      (hαT k g _).trans (congrArg (Finsupp.mapDomain g.componentsMap)
        (cast_cast_self (hT k g) (hT k g).symm c))
    rw [← e1]
    exact congrArg (fun ψ => ψ (cast (hT k g).symm c)) (hf' (cubeVertex G g))
  exact ConcreteCategory.hom_ext _ _ fun x => congrFun h7 x

end FactorizationHomology
