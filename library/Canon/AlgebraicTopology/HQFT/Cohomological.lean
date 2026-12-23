import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.AlgebraicTopology.SingularHomology.Chains
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

open CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff DirectSum TensorProduct

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The value `θ(c) = ∏_σ θ(σ)^{c(σ)} ∈ K*` of a `K*`-valued cochain on an integral chain
(cochains with values in `K*` are written additively, as cochains in `Additive Kˣ`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def evalUnits {K : Type u} [CommRing K] {n : ℕ} (θ : X.SimplexCochain (Additive Kˣ) n)
    (c : X.SingularChain n) : Kˣ :=
  Additive.toMul (c.sum fun σ k => k • θ σ)

end TopCat

namespace HQFT

open TopCat

section Charts

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- An `ε`-oriented chart of an oriented manifold `M` modelled on `E`: an open embedding
`ψ : E → M` whose derivative has determinant of sign `ε` times the sign of the orientation at
every point, i.e. an orientation preserving chart for `ε = 1` and a reversing one for `ε = -1`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def IsOrientedChart (o : ManifoldOrientation I M) (ε : ℤˣ) (ψ : C(E, M)) : Prop :=
  Topology.IsOpenEmbedding ψ ∧ ∀ v, 0 < (((ε * o.sign (ψ v) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I ψ v).toLinearMap

variable {I} {A B : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]

/-- `i : A → M` and `j : B → M` exhibit the oriented manifold `M` as the oriented disjoint union
of `A` and `B`: orientation preserving open embeddings with complementary images.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def IsOrientedDisjointUnion (oA : ManifoldOrientation I A) (oB : ManifoldOrientation I B)
    (o : ManifoldOrientation I M) (i : C(A, M)) (j : C(B, M)) : Prop :=
  Topology.IsOpenEmbedding i ∧ Topology.IsOpenEmbedding j ∧ oA.IsPreserving o i ∧
    oB.IsPreserving o j ∧ IsCompl (Set.range i) (Set.range j)

end Charts

/-- The positively oriented affine `k`-simplex `ι_k` in `ℝᵏ` with vertices
`-(e₀ + ⋯ + e_{k-1}), e₀, …, e_{k-1}` (in this order), whose barycentre `0` is an interior point:
`t ↦ (t₁ - t₀, …, t_k - t₀)`. The edge vectors from the first vertex form the matrix `1 + J` of
determinant `k + 1 > 0`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def affineSimplex (k : ℕ) : C(stdSimplex ℝ (Fin (k + 1)), EuclideanSpace ℝ (Fin k)) where
  toFun t := WithLp.toLp 2 fun j => t.1 j.succ - t.1 0
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    ((continuous_apply _).comp continuous_subtype_val).sub
      ((continuous_apply _).comp continuous_subtype_val))

/-- The singular `k`-chain `ψ_* ι_k` of a chart `ψ : ℝᵏ → Y`: the image of the positively
oriented affine simplex around `0`, a generator of the local homology `H_k(Y, Y ∖ ψ(0))` when `ψ`
is an open embedding of a `k`-manifold.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def orientedSimplex {Y : Type u} [TopologicalSpace Y] {k : ℕ}
    (ψ : C(EuclideanSpace ℝ (Fin k), Y)) : (TopCat.of Y).SingularChain k :=
  Finsupp.single (((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌)).symm (ψ.comp (affineSimplex k))) 1

/-- The chains of `Y` vanishing in the local homology `H_k(Y, Y ∖ {y})`: boundaries plus chains
of `Y ∖ {y}`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def localNullChains (Y : TopCat.{u}) (y : Y) (k : ℕ) : Submodule ℤ (Y.SingularChain k) :=
  LinearMap.range (Y.singularBoundary k) ⊔ LinearMap.range
    (pushChain (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ({y}ᶜ : Set Y) ⟶ Y) k)

variable (n : ℕ)

/-- Fundamental cycles of pointed closed oriented `n`-manifolds and relative fundamental chains of
cobordisms: the cycles of `M` form one homology class, mapped onto that of `N` by orientation
preserving diffeomorphisms, and the chains of `W` form one class of `H_{n+1}(W, ∂W)` with boundary
`-b₀ + b₁` for fundamental cycles `bᵢ` of the bases. The class is pinned to the orientation by
local degree: at every `ε`-oriented chart `ψ` a fundamental cycle is `ε ψ_* ι_n` in the local
homology `H_n(M, M ∖ ψ(0))`, and a relative fundamental chain is `ε ψ_* ι_{n+1}` in
`H_{n+1}(W, W ∖ ψ(0))` (charts at interior points, closed components included); its local class
at every (interior) point has infinite order, as the generator of `H_n(M, M ∖ m) ≅ ℤ` does; and
it is additive under oriented disjoint union. (Mathlib has no fundamental class.)
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
structure FundamentalClasses where
  /-- The fundamental cycles of `M`. -/
  cycles : ∀ M : PointedClosedManifold.{u} n, Set ((TopCat.of M.M).SingularChain n)
  /-- The relative fundamental chains of `W`. -/
  chains : ∀ W : Cobordism.{u} n, Set ((TopCat.of W.W).SingularChain (n + 1))
  nonempty : ∀ M : PointedClosedManifold.{u} n, (cycles M).Nonempty
  isCycle : ∀ M : PointedClosedManifold.{u} n, ∀ a ∈ cycles M, ∀ m (h : n = m + 1),
    (TopCat.of M.M).singularBoundary m (cast (congrArg (TopCat.of M.M).SingularChain h) a) = 0
  mem_cycles_iff : ∀ M : PointedClosedManifold.{u} n, ∀ a ∈ cycles M, ∀ b,
    b ∈ cycles M ↔ ∃ c, (TopCat.of M.M).singularBoundary n c = a - b
  image_cycles : ∀ (M N : PointedClosedManifold.{u} n) (φ : M.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N.M),
    M.orientation.IsPreserving N.orientation φ →
      pushChain (ofHom ⟨φ, φ.continuous⟩) n '' cycles M = cycles N
  exists_chains : ∀ W : Cobordism.{u} n, ∀ b₀ ∈ cycles W.base₀, ∀ b₁ ∈ cycles W.base₁,
    ∃ B ∈ chains W, (TopCat.of W.W).singularBoundary n B =
      -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁
  mem_chains_iff : ∀ W : Cobordism.{u} n, ∀ B ∈ chains W, ∀ B', B' ∈ chains W ↔
    (∃ b₀ ∈ cycles W.base₀, ∃ b₁ ∈ cycles W.base₁, (TopCat.of W.W).singularBoundary n B' =
      -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁) ∧
    ∃ c e₀ e₁, B - B' = (TopCat.of W.W).singularBoundary (n + 1) c +
      pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) (n + 1) e₀ +
        pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) (n + 1) e₁
  /-- Local degree of fundamental cycles: `a = ε ψ_* ι_n` in `H_n(M, M ∖ ψ(0))`. -/
  cycles_localDegree : ∀ M : PointedClosedManifold.{u} n, ∀ a ∈ cycles M, ∀ (ε : ℤˣ)
    (ψ : C(EuclideanSpace ℝ (Fin n), M.M)), IsOrientedChart (𝓡 n) M.orientation ε ψ →
      a - (ε : ℤ) • orientedSimplex ψ ∈ localNullChains (TopCat.of M.M) (ψ 0) n
  /-- The local class of a fundamental cycle at any point has infinite order. -/
  cycles_local_ne_zero : ∀ M : PointedClosedManifold.{u} n, ∀ a ∈ cycles M, ∀ (m : M.M) (k : ℤ),
    k ≠ 0 → k • a ∉ localNullChains (TopCat.of M.M) m n
  /-- Additivity of fundamental cycles under oriented disjoint union. -/
  cycles_disjointUnion : ∀ (M N L : PointedClosedManifold.{u} n) (i : C(M.M, L.M))
    (j : C(N.M, L.M)), IsOrientedDisjointUnion M.orientation N.orientation L.orientation i j →
      ∀ a ∈ cycles M, ∀ b ∈ cycles N, pushChain (ofHom i) n a + pushChain (ofHom j) n b ∈ cycles L
  /-- Local degree of relative fundamental chains at interior charts, in degree `n + 1`. -/
  chains_localDegree : ∀ W : Cobordism.{u} n, ∀ B ∈ chains W, ∀ (ε : ℤˣ)
    (ψ : C(EuclideanSpace ℝ (Fin (n + 1)), W.W)),
    IsOrientedChart (𝓡∂ (n + 1)) W.orientation ε ψ →
      B - (ε : ℤ) • orientedSimplex ψ ∈ localNullChains (TopCat.of W.W) (ψ 0) (n + 1)
  /-- The local class of a relative fundamental chain at any interior point has infinite order
  (in particular on closed components). -/
  chains_local_ne_zero : ∀ W : Cobordism.{u} n, ∀ B ∈ chains W, ∀ w ∉ (𝓡∂ (n + 1)).boundary W.W,
    ∀ k : ℤ, k ≠ 0 → k • B ∉ localNullChains (TopCat.of W.W) w (n + 1)
  /-- Additivity of relative fundamental chains under oriented disjoint union respecting the
  incoming and outgoing boundaries. -/
  chains_disjointUnion : ∀ (W₁ W₂ W : Cobordism.{u} n) (i : C(W₁.W, W.W)) (j : C(W₂.W, W.W)),
    IsOrientedDisjointUnion W₁.orientation W₂.orientation W.orientation i j →
    (∀ m, i (W₁.incl₀ m) ∈ Set.range W.incl₀) → (∀ m, i (W₁.incl₁ m) ∈ Set.range W.incl₁) →
    (∀ m, j (W₂.incl₀ m) ∈ Set.range W.incl₀) → (∀ m, j (W₂.incl₁ m) ∈ Set.range W.incl₁) →
      ∀ B₁ ∈ chains W₁, ∀ B₂ ∈ chains W₂,
        pushChain (ofHom i) (n + 1) B₁ + pushChain (ofHom j) (n + 1) B₂ ∈ chains W

variable {n} {X : Type u} [TopologicalSpace X] {x : X} (K : Type u) [CommRing K]
  (Φ : FundamentalClasses.{u} n) (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))

/-- The relations `⟨a⟩ = g*(θ)(c) ⟨b⟩` for fundamental cycles `a, b` of `M` and `∂c = a - b`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def primitiveRel (M : XManifold.{u} X x n) :
    Submodule K (Φ.cycles M.toPointedClosedManifold →₀ K) :=
  Submodule.span K {v | ∃ (a b : Φ.cycles M.toPointedClosedManifold) (c : _),
    (TopCat.of M.M).singularBoundary n c = a.1 - b.1 ∧ v = Finsupp.single a 1 -
      ((TopCat.of X).evalUnits θ.1 (pushChain (ofHom M.charMap) _ c) : K) • Finsupp.single b 1}

/-- The module `A^θ_M`: generated by symbols `⟨a⟩` for fundamental cycles `a` of `M`, subject to
`⟨a⟩ = g*(θ)(c) ⟨b⟩` whenever `∂c = a - b`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def primitiveSpace (M : XManifold.{u} X x n) : ModuleCat.{u} K :=
  ModuleCat.of K ((Φ.cycles M.toPointedClosedManifold →₀ K) ⧸ primitiveRel K Φ θ M)

/-- The generator `⟨a⟩ ∈ A^θ_M` of a fundamental cycle `a`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def primitiveGen {M : XManifold.{u} X x n} (a : Φ.cycles M.toPointedClosedManifold) :
    primitiveSpace K Φ θ M :=
  Submodule.Quotient.mk (Finsupp.single a 1)

/-- Here `X` is
any pointed space and `θ` any cocycle; no `K(π, 1)` hypothesis is carried.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.3, Definition.
Catalogue: qt-con-primitive-cohomological-hqft-associated-with-a-cohomology-cl. -/
def primitiveCohomological : Data.{u} X x n K where
  space := primitiveSpace K Φ θ
  act {M N} f := by
    have hcomp : ∀ {A B C : TopCat.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) (k : ℕ) (c : A.SingularChain k),
        pushChain ψ k (pushChain φ k c) = pushChain (φ ≫ ψ) k c := fun φ ψ k c => by
      simp only [pushChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Functor.map_comp]
      rfl
    have hid : ∀ {A : TopCat.{u}} (k : ℕ) (c : A.SingularChain k), pushChain (𝟙 A) k c = c :=
      fun k c => by simp only [pushChain, Finsupp.lmapDomain_apply]; exact Finsupp.mapDomain_id
    have hbd : ∀ {A B : TopCat.{u}} (φ : A ⟶ B) (k : ℕ) (c : A.SingularChain (k + 1)),
        B.singularBoundary k (pushChain φ (k + 1) c) = pushChain φ k (A.singularBoundary k c) := by
      intro A B φ k c
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
      congr 1
      refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
      simp only [singularBoundary, pushChain, LinearMap.comp_apply, Finsupp.lsingle_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        one_smul, map_sum, map_zsmul]
      rfl
    have hle : ∀ (M N : XManifold.{u} X x n) (φ : TopCat.of M.M ⟶ TopCat.of N.M)
        (e : Φ.cycles M.toPointedClosedManifold ≃ Φ.cycles N.toPointedClosedManifold),
        (∀ a, (e a).1 = pushChain φ n a.1) → φ ≫ ofHom N.charMap = ofHom M.charMap →
        (primitiveRel K Φ θ M).map (Finsupp.domLCongr (R := K) (M := K) e).toLinearMap ≤
          primitiveRel K Φ θ N := by
      intro M N φ e he hφ
      rw [primitiveRel, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, c, hc, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨e a, e b, pushChain φ _ c, ?_, ?_⟩
      · rw [hbd, hc, map_sub, he, he]
      · simp only [LinearEquiv.coe_coe, map_sub, map_smul, Finsupp.domLCongr_single, hcomp, hφ]
    let φ : TopCat.of M.M ⟶ TopCat.of N.M := ofHom ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩
    let ψ : TopCat.of N.M ⟶ TopCat.of M.M :=
      ofHom ⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩
    have hφψ : φ ≫ ψ = 𝟙 _ := by ext m; exact f.toDiffeomorph.symm_apply_apply m
    have hψφ : ψ ≫ φ = 𝟙 _ := by ext m; exact f.toDiffeomorph.apply_symm_apply m
    have hcyc := Φ.image_cycles _ _ f.toDiffeomorph f.isPreserving
    let e : Φ.cycles M.toPointedClosedManifold ≃ Φ.cycles N.toPointedClosedManifold :=
      { toFun := fun a => ⟨pushChain φ n a.1, hcyc ▸ ⟨a.1, a.2, rfl⟩⟩
        invFun := fun b => ⟨pushChain ψ n b.1, by
          obtain ⟨a, ha, hab⟩ : b.1 ∈ pushChain φ n '' _ := by rw [hcyc]; exact b.2
          rw [← hab, hcomp, hφψ, hid]; exact ha⟩
        left_inv := fun a => Subtype.ext (by simp only [hcomp, hφψ, hid])
        right_inv := fun b => Subtype.ext (by simp only [hcomp, hψφ, hid]) }
    refine Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (R := K) (M := K) e) (le_antisymm
      (hle M N φ e (fun _ => rfl) (by ext m; exact f.charMap_comp m)) ?_)
    rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap,
      Finsupp.domLCongr_symm]
    exact hle N M ψ e.symm (fun _ => rfl) (by
      ext m
      exact ((congrArg N.charMap (f.toDiffeomorph.apply_symm_apply m)).symm.trans
        (f.charMap_comp (f.toDiffeomorph.symm m))).symm)
  τ W := by
    classical
    exact if h : ∃ T : primitiveSpace K Φ θ W.xBase₀ →ₗ[K] primitiveSpace K Φ θ W.xBase₁,
        ∀ (b₀ : Φ.cycles W.base₀) (b₁ : Φ.cycles W.base₁), ∀ B ∈ Φ.chains W.toCobordism,
          (TopCat.of W.W).singularBoundary n B =
            -pushChain (ofHom ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) n b₀ +
              pushChain (ofHom ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) n b₁ →
          T (primitiveGen K Φ θ (M := W.xBase₀) b₀) =
            (((TopCat.of X).evalUnits θ.1 (pushChain (ofHom W.charMap) _ B))⁻¹ : Kˣ) •
              primitiveGen K Φ θ (M := W.xBase₁) b₁
      then h.choose else 0

variable (X x) in
/-- A connected finite-sheeted covering `p : (E, e) → (X, x)` with a map `q : E → E` homotopic to
the identity sending the fibre `p⁻¹(x)` to `e` (the data the transfer depends on).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
structure FiniteCovering (E : Type u) [TopologicalSpace E] where
  /-- The covering map. -/
  p : C(E, X)
  isCoveringMap : IsCoveringMap p
  finite_fiber : ∀ y, (p ⁻¹' {y}).Finite
  connectedSpace : ConnectedSpace E
  /-- The base point of `E`. -/
  e : E
  p_e : p e = x
  /-- The map pushing the fibre over `x` to `e`. -/
  q : C(E, E)
  homotopic_q : q.Homotopic (ContinuousMap.id E)
  q_fiber : ∀ y, p y = x → q y = e

namespace FiniteCovering

variable {E : Type u} [TopologicalSpace E] (T : FiniteCovering X x E)

/-- The lifts `g̃ : Z → E` of a map `g : Z → X` through the covering, `p ∘ g̃ = g`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def Lifts {Z : Type*} [TopologicalSpace Z] (g : C(Z, X)) : Type _ :=
  {g' : C(Z, E) // T.p.comp g' = g}

/-- The E-manifold `(M, q ∘ g̃)` of a lift `g̃` of the characteristic map of `M`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def liftManifold (M : XManifold.{u} X x n) (g : T.Lifts M.charMap) : XManifold.{u} E T.e n :=
  { M.toPointedClosedManifold with
    charMap := T.q.comp g.1
    charMap_basepoint := fun b hb =>
      T.q_fiber _ ((DFunLike.congr_fun g.2 b).trans (M.charMap_basepoint b hb)) }

/-- The E-cobordism `(W, q ∘ G)` of a lift `G` of the characteristic map of `W`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def liftCobordism (W : XCobordism.{u} X x n) (G : T.Lifts W.charMap) : XCobordism.{u} E T.e n :=
  { W.toCobordism with
    charMap := T.q.comp G.1
    charMap_basepoint₀ := fun b hb =>
      T.q_fiber _ ((DFunLike.congr_fun G.2 _).trans (W.charMap_basepoint₀ b hb))
    charMap_basepoint₁ := fun b hb =>
      T.q_fiber _ ((DFunLike.congr_fun G.2 _).trans (W.charMap_basepoint₁ b hb)) }

/-- The restriction of a lift on `W` to the incoming base.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def restrict₀ {W : XCobordism.{u} X x n} (G : T.Lifts W.charMap) : T.Lifts W.xBase₀.charMap :=
  ⟨G.1.comp ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩,
    ContinuousMap.ext fun m => DFunLike.congr_fun G.2 (W.incl₀ m)⟩

/-- The restriction of a lift on `W` to the outgoing base.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def restrict₁ {W : XCobordism.{u} X x n} (G : T.Lifts W.charMap) : T.Lifts W.xBase₁.charMap :=
  ⟨G.1.comp ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩,
    ContinuousMap.ext fun m => DFunLike.congr_fun G.2 (W.incl₁ m)⟩

/-- The bijection `g̃ ↦ g̃ ∘ f⁻¹` of lifts induced by an X-homeomorphism `f : M → N`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def liftsEquiv {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    T.Lifts M.charMap ≃ T.Lifts N.charMap where
  toFun g := ⟨g.1.comp ⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩,
    ContinuousMap.ext fun y => (DFunLike.congr_fun g.2 _).trans ((f.charMap_comp _).symm.trans
      (congrArg N.charMap (f.toDiffeomorph.apply_symm_apply y)))⟩
  invFun k := ⟨k.1.comp ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩,
    ContinuousMap.ext fun m => (DFunLike.congr_fun k.2 _).trans (f.charMap_comp m)⟩
  left_inv g := Subtype.ext (ContinuousMap.ext fun m =>
    congrArg g.1 (f.toDiffeomorph.symm_apply_apply m))
  right_inv k := Subtype.ext (ContinuousMap.ext fun y =>
    congrArg k.1 (f.toDiffeomorph.apply_symm_apply y))

open scoped Classical in
/-- The transfer `(Ã, τ̃)` with target `X` of HQFT data `(A, τ)` with target `E`:
`Ã_{(M,g)} = ⊕_{g̃} A_{(M, q g̃)}` over the lifts `g̃` of `g`, `f_#` the sum of the `f_#` of `A`
along `g̃ ↦ g̃ ∘ f⁻¹`, and `τ̃(W, g) = Σ_{G} τ(W, q G)` over the lifts `G` of `g`, the summand
of `G` mapping the summand of `G|∂₀W` to that of `G|∂₁W`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.5, Definition.
Catalogue: qt-con-transfer. -/
def transfer (H : Data.{u} E T.e n K) : Data.{u} X x n K where
  space M := ModuleCat.of K (⨁ g : T.Lifts M.charMap, H.space (T.liftManifold M g))
  act f := (DirectSum.lequivCongrLeft K (T.liftsEquiv f)).trans
    (DFinsupp.mapRange.linearEquiv fun _ => H.act { f with charMap_comp := fun _ => rfl })
  τ W := ∑ᶠ G : T.Lifts W.charMap,
    DirectSum.lof K _ (fun g => H.space (T.liftManifold W.xBase₁ g)) (T.restrict₁ G) ∘ₗ
      H.τ (T.liftCobordism W G) ∘ₗ DirectSum.component K _ _ (T.restrict₀ G)

end FiniteCovering

variable (X x) in
/-- The connected finite covering `p : E → X = K(π, 1)` corresponding to a subgroup `G ⊂ π`:
`p_* π₁(E, e) ⊂ π₁(X, x) ≅ π` is `G`. Its index is the number of sheets (finite).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
structure SubgroupCovering (π : Type*) [Group π] (G : Subgroup π) (E : Type u)
    [TopologicalSpace E] extends FiniteCovering X x E where
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne π X
  /-- The identification `π₁(X, x) ≅ π`. -/
  iso : FundamentalGroup X (p e) ≃* π
  map_range : (FundamentalGroup.map p e).range.map iso.toMonoidHom = G

/-- The cohomological HQFT data `(A^{π,G,θ}, τ^{π,G,θ})`: the transfer along the covering
`E → X` of `G` of the primitive cohomological HQFT of `θ ∈ H^{d+1}(E; K*) = H^{d+1}(G; K*)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
def cohomological {π : Type*} [Group π] {G : Subgroup π} {E : Type u} [TopologicalSpace E]
    (T : SubgroupCovering X x π G E) (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) :
    Data.{u} X x n K :=
  T.toFiniteCovering.transfer K (primitiveCohomological K Φ θ)

variable {K}

/-- A splitting of a `(1+1)`-dimensional HQFT `H` as the direct sum `⊕ᵢ Hᵢ`: isomorphisms
`H_M ≅ ⊕ᵢ (Hᵢ)_M` on connected X-manifolds, natural in X-homeomorphisms, under which `τ` of every
connected X-surface with at most two incoming and at most one outgoing circle (the generators:
cylinders, discs, caps, pairs of pants) is `⊕ᵢ τᵢ`, zero on mixed summands, the disc going to
`Σᵢ τᵢ(disc)` and the cap to `Σᵢ τᵢ(cap)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
structure DirectSumSplitting {ι : Type*} [Fintype ι] [DecidableEq ι] (H : HQFT.{u} X x 1 K)
    (Hs : ι → HQFT.{u} X x 1 K) where
  /-- The isomorphism `H_M ≅ ⊕ᵢ (Hᵢ)_M` on a connected X-manifold. -/
  iso : ∀ M : XManifold.{u} X x 1, ConnectedSpace M.M → (H.space M ≃ₗ[K] ⨁ i, (Hs i).space M)
  iso_act : ∀ {M N : XManifold.{u} X x 1} (hM hN) (f : M.XHomeomorph N) i v,
    DirectSum.component K ι _ i (iso N hN (H.act f v)) =
      (Hs i).act f (DirectSum.component K ι _ i (iso M hM v))
  τ_cylinder : ∀ (W : XCobordism.{u} X x 1), ConnectedSpace W.W → ∀ h₀ h₁ i v,
    DirectSum.component K ι _ i (iso W.xBase₁ h₁ (H.τ W v)) =
      (Hs i).τ W (DirectSum.component K ι _ i (iso W.xBase₀ h₀ v))
  τ_disc : ∀ (W : XCobordism.{u} X x 1), ConnectedSpace W.W → ∀ h₀ h₁ i,
    DirectSum.component K ι _ i (iso W.xBase₁ h₁ (H.τ W ((H.unitIso _ h₀).symm 1))) =
      (Hs i).τ W (((Hs i).unitIso _ h₀).symm 1)
  τ_cap : ∀ (W : XCobordism.{u} X x 1), ConnectedSpace W.W → ∀ h₀ h₁ v,
    H.unitIso _ h₁ (H.τ W v) =
      ∑ i, (Hs i).unitIso _ h₁ ((Hs i).τ W (DirectSum.component K ι _ i (iso W.xBase₀ h₀ v)))
  τ_pants_ne : ∀ (W : XCobordism.{u} X x 1), ConnectedSpace W.W →
    ∀ {M N} (D : XManifold.DisjointUnion M N W.xBase₀) hM hN i j, i ≠ j → ∀ a b,
      H.τ W ((H.tensorIso D).symm ((iso M hM).symm (DirectSum.lof K ι _ i a) ⊗ₜ
        (iso N hN).symm (DirectSum.lof K ι _ j b))) = 0
  τ_pants_eq : ∀ (W : XCobordism.{u} X x 1), ConnectedSpace W.W →
    ∀ {M N} (D : XManifold.DisjointUnion M N W.xBase₀) hM hN h₁ i a b,
      iso W.xBase₁ h₁ (H.τ W ((H.tensorIso D).symm ((iso M hM).symm (DirectSum.lof K ι _ i a) ⊗ₜ
        (iso N hN).symm (DirectSum.lof K ι _ i b)))) =
      DirectSum.lof K ι _ i ((Hs i).τ W (((Hs i).tensorIso D).symm (a ⊗ₜ b)))

/-- The semi-characteristic `ρ₀(W) = (χ(W) + b₀(∂₀W) - b₀(∂₁W)) / 2` of a `2`-dimensional
cobordism (1.4.a). Here `χ(W) = Σ_{i ≤ 2} (-1)ⁱ bᵢ(W)` is the Euler characteristic from the
rational Betti numbers `bᵢ(W) = dim_ℚ Hⁱ(W; ℚ)`, computed as the rank over `ℤ` of the `ℚ`-vector
space `Hⁱ(W; ℚ)` (singular cohomology), and `b₀` is the number of connected components. On a
connected surface of genus `h` with `k₁` outgoing circles it is `1 - h - k₁`: `0` on the disc,
the cylinder and the pair of pants, `1` on the cap.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.4, (1.4.a).
Catalogue: qt-ex-semi-characteristic. -/
def Cobordism.semiCharacteristic (W : Cobordism.{u} 1) : ℤ :=
  ((∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i *
      ((Module.rank ℤ ((TopCat.of W.W).singularCohomology ℚ i)).toNat : ℤ)) +
    Nat.card (ConnectedComponents W.base₀.M) - Nat.card (ConnectedComponents W.base₁.M)) / 2

end HQFT

end
