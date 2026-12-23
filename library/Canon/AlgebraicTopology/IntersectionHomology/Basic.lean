import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Finsupp.Supported

universe u v w

open CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

/-- The `k`-th stratum `X_k ∖ X_{k-1}` of a filtration `X_0 ⊆ X_1 ⊆ ⋯`, with `X_{-1} = ∅`.

Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, Classification of extended 2D TQFTs (thesis), Definition 1.39.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, §3.2, p. 32.
Catalogue: qt-def-stratified-space-filtration-by-closed-submanifolds-of-dimens. -/
def Set.filtrationStratum {X : Type*} (s : ℕ → Set X) (k : ℕ) : Set X :=
  match k with
  | 0 => s 0
  | k + 1 => s (k + 1) \ s k

/-- A stratified space structure of dimension `n` on `X`: an increasing filtration of `X` by
closed subsets `X_0 ⊆ X_1 ⊆ ⋯`, with `X_n = X`, in which each stratum `X_k ∖ X_{k-1}` is equipped
with the structure of a smooth manifold without boundary of dimension `k`.

See more: schommer-pries-thesis-2d-extended-tqft p.94
Convention: the filtration is indexed by all natural numbers, so it is constantly `X` from `n` on and the strata above `n` are empty; `X` is any topological space, as in the source; a smooth manifold here is a space with a smooth atlas, separation and countability axioms being left to the theorems that need them, so the strata may be more general than Hausdorff second countable manifolds, and are such when `X` is Hausdorff and second countable. -/
structure StratifiedSpace (X : Type u) [TopologicalSpace X] (n : ℕ) where
  /-- The filtration piece `X_i`. -/
  skeleton : ℕ → Set X
  isClosed_skeleton : ∀ i, IsClosed (skeleton i)
  monotone_skeleton : Monotone skeleton
  skeleton_dim : skeleton n = Set.univ
  /-- The charts of the `k`-dimensional stratum. -/
  chartedSpace : ∀ k, ChartedSpace (EuclideanSpace ℝ (Fin k)) (Set.filtrationStratum skeleton k)
  isManifold : ∀ k, letI := chartedSpace k; IsManifold (𝓡 k) ∞ (Set.filtrationStratum skeleton k)

/-- The relation on `L × [0, 1)` identifying all points of `L × {0}`.

See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1
(after Goresky–MacPherson, 1980).
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.4.
Catalogue: qt-def-pseudomanifold. -/
def OpenCone.setoid (L : Type*) : Setoid (L × Set.Ico (0 : ℝ) 1) where
  r a b := a = b ∨ ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 0)
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩,
      fun h h' => by
        rcases h with rfl | ⟨h1, h2⟩
        · exact h'
        · rcases h' with rfl | ⟨_, h3⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h3⟩⟩

/-- The open cone `c°(L) = L × [0, 1) / L × {0}` (with the quotient topology when `L` is a
topological space). Convention: `c°(∅) = ∅` here, since `∅ × [0, 1)` has no points to collapse.
This differs from `PointedOpenCone` (`Canon.Geometry.Manifold.GenericMap.Chambering`, the home
of qt-con-open-cone), whose apex makes the cone on `∅` a point. The two agree for nonempty `L`,
which covers every pseudomanifold link.

See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1;
Friedman, Superperverse intersection cohomology: stratification (in)dependence, arXiv:math/0407302;
Lurie, Higher Algebra (after Goresky, MacPherson, 1980).
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.4.
Catalogue: qt-def-pseudomanifold. -/
def OpenCone (L : Type*) : Type _ := Quotient (OpenCone.setoid L)

/-- The quotient topology on the open cone.

See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1
(after Goresky–MacPherson, 1980).
Catalogue: qt-def-pseudomanifold. -/
instance (L : Type*) [TopologicalSpace L] : TopologicalSpace (OpenCone L) :=
  inferInstanceAs (TopologicalSpace (Quotient (OpenCone.setoid L)))

/-- The filtration of `c°(L)` induced by a filtration `L_0 ⊆ L_1 ⊆ ⋯` of `L`: the `0`-th piece is
the cone point and the `(j + 1)`-th piece is `c°(L_j)`.

See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1
(after Goresky–MacPherson, 1980).
Catalogue: qt-def-pseudomanifold. -/
def OpenCone.skeleton {L : Type*} (t : ℕ → Set L) (j : ℕ) : Set (OpenCone L) :=
  Quotient.mk (OpenCone.setoid L) '' {a | (a.2 : ℝ) = 0 ∨ ∃ i, i + 1 = j ∧ a.1 ∈ t i}

/-- The Goresky–MacPherson local cone condition on an `n`-dimensional stratified space, by
recursion on `n`: every point `x` of the stratum `X_{n-k} ∖ X_{n-k-1}` (`1 ≤ k ≤ n`) has an open
neighbourhood `U` with a homeomorphism `U ≃ₜ ℝ^{n-k} × c°(L)` carrying `U ∩ X_{n-k+j}` onto
`ℝ^{n-k} × c°(L_{j-1})` for every `j` (and `U ∩ X_i = ∅` for `i < n - k`), where `L` is a compact
`(k-1)`-dimensional pseudomanifold: a stratified space `T` with no codimension-one stratum, dense
top stratum, and itself locally cone-like.

See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1;
Friedman, Superperverse intersection cohomology: stratification (in)dependence, arXiv:math/0407302;
Lurie, Higher Algebra (after Goresky, MacPherson, 1980).
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.4.
Catalogue: qt-def-pseudomanifold. -/
def StratifiedSpace.IsLocallyConeLike {X : Type u} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → ∀ x ∈ Set.filtrationStratum S.skeleton (n - k),
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ (L : Type u) (_ : TopologicalSpace L) (_ : CompactSpace L)
        (T : StratifiedSpace L (k - 1)),
        (∀ i, i + 1 = k - 1 → Set.filtrationStratum T.skeleton i = ∅) ∧
        Dense (Set.filtrationStratum T.skeleton (k - 1)) ∧ T.IsLocallyConeLike ∧
        ∃ e : U ≃ₜ EuclideanSpace ℝ (Fin (n - k)) × OpenCone L, ∀ i,
          e '' {y | (y : X) ∈ S.skeleton i} =
            {z | n - k ≤ i ∧ z.2 ∈ OpenCone.skeleton T.skeleton (i - (n - k))}
termination_by n
decreasing_by omega

/-- An `n`-dimensional pseudomanifold: an `n`-dimensional stratified space with no
codimension-one stratum (`X_{n-1} = X_{n-2}`), whose top stratum `X ∖ X_{n-1}` is dense, and which
satisfies the local cone condition (`StratifiedSpace.IsLocallyConeLike`, links being compact
pseudomanifolds of lower dimension).

Neither `X` nor the link `L` in `StratifiedSpace.IsLocallyConeLike` is required to be paracompact
Hausdorff, though GM1 §1.1 and AFT's stratified spaces both assume it. Mathlib keeps separation
and covering axioms off structures and puts them on theorems, so this carrier follows suit.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.4.
See more: Friedman, McClure, Cup and cap products in intersection (co)homology, arXiv:1106.4799, §2.1;
Friedman, Superperverse intersection cohomology: stratification (in)dependence, arXiv:math/0407302;
Lurie, Higher Algebra (after Goresky, MacPherson, 1980).
Catalogue: qt-def-pseudomanifold. -/
structure Pseudomanifold (X : Type u) [TopologicalSpace X] (n : ℕ)
    extends StratifiedSpace X n where
  stratum_codim_one : ∀ k, k + 1 = n → Set.filtrationStratum skeleton k = ∅
  dense_stratum_top : Dense (Set.filtrationStratum skeleton n)
  isLocallyConeLike : toStratifiedSpace.IsLocallyConeLike

/-- A Goresky–MacPherson perversity for dimension `n`: a function `p : {2, …, n} → ℤ≥0` with
`p(2) = 0` and `p(i + 1) ∈ {p(i), p(i) + 1}`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, §4.2 (before
Definition 4.5).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0 (reporting Goresky–MacPherson).
Catalogue: qt-def-perversity-goresky-macpherson. -/
structure Perversity (n : ℕ) where
  /-- The value `p(k)` at the codimension `k ∈ {2, …, n}`. -/
  toFun : Set.Icc 2 n → ℕ
  map_two : ∀ h : 2 ≤ n, toFun ⟨2, le_rfl, h⟩ = 0
  map_succ : ∀ (i : ℕ) (h : 2 ≤ i) (h' : i + 1 ≤ n),
    toFun ⟨i + 1, by omega, h'⟩ = toFun ⟨i, h, by omega⟩ ∨
      toFun ⟨i + 1, by omega, h'⟩ = toFun ⟨i, h, by omega⟩ + 1

/-- A perversity is applied to a codimension `k ∈ {2, …, n}` as a function.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, §4.2 (before
Definition 4.5).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0 (reporting Goresky–MacPherson).
Catalogue: qt-def-perversity-goresky-macpherson. -/
instance (n : ℕ) : CoeFun (Perversity n) (fun _ => Set.Icc 2 n → ℕ) := ⟨Perversity.toFun⟩

/-- The `d`-skeleton of the standard `j`-simplex: the points with at most `d + 1` nonzero
barycentric coordinates (empty when `d < 0`).

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def stdSimplex.skeleton (j : ℕ) (d : ℤ) : Set (stdSimplex ℝ (Fin (j + 1))) :=
  {x | ∃ s : Finset (Fin (j + 1)), (s.card : ℤ) ≤ d + 1 ∧ ∀ v ∉ s, (x : Fin (j + 1) → ℝ) v = 0}

namespace AlgebraicTopology

/-- The singular chain complex `C_*(X; R)`: the alternating face map complex of the free
`R`-modules `σ →₀ R` on the singular simplices of `X`. For `R` and `X` in the same universe it is
Mathlib's `singularChainComplexFunctor` at `ModuleCat.of R R`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def singularChainComplex (R : Type v) [CommRing R] (X : Type w) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{max v w} R) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{max v w} R)).obj
    (((SimplicialObject.whiskering _ _).obj
      { obj := fun S => ModuleCat.of R (S →₀ R)
        map := fun f => ModuleCat.ofHom (Finsupp.lmapDomain R R f) }).obj
      (TopCat.toSSet.obj (TopCat.of X)))

/-- The singular `j`-chains `C_j(X; R)`: finitely supported `R`-valued functions on the singular
`j`-simplices, the terms of `singularChainComplex R X`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
abbrev SingularChains (R : Type v) [CommRing R] (X : Type w) [TopologicalSpace X] (j : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋j⦌ →₀ R

/-- The differential `C_j(X; R) → C_i(X; R)` of `singularChainComplex R X` (zero unless
`i + 1 = j`, where it is `∂ = Σₗ (-1)ˡ dₗ`).

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def singularBoundary (R : Type v) [CommRing R] (X : Type w) [TopologicalSpace X] (j i : ℕ) :
    SingularChains R X j →ₗ[R] SingularChains R X i :=
  ((singularChainComplex R X).d j i).hom

end AlgebraicTopology

namespace Pseudomanifold

open AlgebraicTopology

variable {X : Type w} [TopologicalSpace X] {n : ℕ}

/-- A singular `j`-simplex `σ : Δʲ → X` is `p`-allowable if for every codimension `k ≥ 2`,
`σ⁻¹(X_{n-k})` lies in the `(j - k + p(k))`-skeleton of `Δʲ`: the singular form of
`dim (σ(Δʲ) ∩ X_i) ≤ i + j - n + p(n - i)`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def IsAllowable (P : Pseudomanifold X n) (p : Perversity n) {j : ℕ}
    (σ : C(stdSimplex ℝ (Fin (j + 1)), X)) : Prop :=
  ∀ k : Set.Icc 2 n, ∀ x, σ x ∈ P.skeleton (n - k) →
    x ∈ stdSimplex.skeleton j ((j : ℤ) - (k : ℕ) + (p k : ℤ))

/-- The `p`-allowable singular `j`-simplices of `X`, as simplices of `TopCat.toSSet.obj X`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def allowableSimplices (P : Pseudomanifold X n) (p : Perversity n) (j : ℕ) :
    Set ((TopCat.toSSet.obj (TopCat.of X)) _⦋j⦌) :=
  {τ | P.IsAllowable p (j := j) (TopCat.toSSetObjEquiv _ _ τ)}

variable (R : Type v) [CommRing R]

/-- The `p`-allowable singular `j`-chains: chains `φ` such that every simplex of `φ` and every
simplex of `∂φ` is `p`-allowable.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.5.
Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
def intersectionChains (P : Pseudomanifold X n) (p : Perversity n) (j : ℕ) :
    Submodule R (SingularChains R X j) :=
  Finsupp.supported R R (P.allowableSimplices p j) ⊓
    ⨅ i, (Finsupp.supported R R (P.allowableSimplices p i)).comap (singularBoundary R X j i)

/-- The Goresky–MacPherson intersection chain complex `I^p C_*(X; R)`: the subcomplex of the
singular chain complex formed by the `p`-allowable chains.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.6.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0 (reporting Goresky–MacPherson).
Catalogue: qt-def-intersection-homology-goresky-macpherson. -/
def intersectionChainComplex (P : Pseudomanifold X n) (p : Perversity n) :
    ChainComplex (ModuleCat.{max v w} R) ℕ :=
  have dd : ∀ k j i (φ : SingularChains R X k),
      singularBoundary R X j i (singularBoundary R X k j φ) = 0 := fun k j i φ =>
    congrArg (fun f => f.hom φ) ((singularChainComplex R X).d_comp_d k j i)
  ChainComplex.of (fun j => ModuleCat.of R (P.intersectionChains R p j))
    (fun j => ModuleCat.ofHom ((singularBoundary R X (j + 1) j).restrict fun φ hφ =>
      Submodule.mem_inf.2 ⟨(Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hφ).2 j,
        (Submodule.mem_iInf _).2 fun i => by
          simp only [Submodule.mem_comap, dd]
          exact Submodule.zero_mem _⟩))
    (fun j => ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (dd (j + 2) (j + 1) j φ.1)))

/-- The intersection homology `I^p H_j(X; R)`: the homology of `I^p C_*(X; R)`.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.6.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0 (reporting Goresky–MacPherson).
Catalogue: qt-def-intersection-homology-goresky-macpherson. -/
def intersectionHomology (P : Pseudomanifold X n) (p : Perversity n) (j : ℕ) :
    ModuleCat.{max v w} R :=
  (P.intersectionChainComplex R p).homology j

end Pseudomanifold
