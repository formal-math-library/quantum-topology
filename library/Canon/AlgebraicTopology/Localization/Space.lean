import Canon.Algebra.AbelianGroup.Localization
import Canon.Topology.Homotopy.Cofibration.Based
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open CategoryTheory AlgebraicTopology unitInterval
open scoped Topology

namespace TopCat

/-- A map `f : X → Y` is an *R-homology isomorphism* if `f_* : H_n(X; R) → H_n(Y; R)` is an
isomorphism for every `n ≥ 0`, singular homology with coefficients in the commutative ring `R`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.10(i).
See more: Ronan, Localisations and completions of nilpotent G-spaces, Definition 2.6 (G trivial, A =
R).
Catalogue: ht-def-r-homology-isomorphism. -/
def IsHomologyIso (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f)

/-- A map `f : X → Y` is an `R`-cohomology isomorphism if for every `R`-module `M` and every
`n ≥ 0` the map `f^* : H^n(Y; M) → H^n(X; M)` is an isomorphism, where
`H^n(X; M) = H^n(Hom_R(C_*(X; R), M))`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.10(ii).
See more: Scoccola, Nilpotent types and fracture squares in homotopy type theory, arXiv:1903.03245,
§3.
Catalogue: ht-def-r-cohomology-isomorphism. -/
def IsCohomologyIso (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (M : ModuleCat.{u} R) (n : ℕ), IsIso (HomologicalComplex.homologyMap
    ((((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).map
      ((HomologicalComplex.opFunctor _ _).map
        (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f).op)) n)

/-- A map `ξ : X → Y` is a *`ℤ_T`-equivalence*, for a set of primes `T`, if it is a
`ℤ_T`-homology isomorphism: `ξ_* : H_*(X; ℤ_T) → H_*(Y; ℤ_T)` is an isomorphism.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 5.2.1.
See more: Ronan, Localisations and completions of nilpotent G-spaces, §2.1, before Definition 2.3;
Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 9.1; Malkiewich,
Spectra and stable homotopy theory, Example 5.7.6.
Catalogue: ht-def-t-local-homology-equivalence. -/
def IsTLocalEquiv (T : Set ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  IsHomologyIso (ULift.{u} (Localization (Int.primeToSubmonoid T))) f

end TopCat

open ContinuousMap in
/-- A based space `(Z, z₀)` is *T-local* if for every `ℤ_T`-equivalence `ξ : X → Y` of based
path connected spaces of the usual class `HoT`, `ξ^* : [Y, Z] → [X, Z]` is a bijection of based
homotopy classes of based maps: every based `g : X → Z` is based homotopic to some `h ∘ ξ`, and
`h ∘ ξ ≃ h' ∘ ξ` implies `h ≃ h'` (based homotopies). `X` and `Y` range over Hausdorff CW
complexes (`Topology.CWComplex Set.univ`) at any basepoint; up to based homotopy equivalence
these are the nondegenerately based spaces of CW homotopy type.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 5.2.2.
See more: Ronan, Localisations and completions of nilpotent G-spaces, Lemma 2.13 (i)⇔(iii) (G trivial,
A = ℤ_T) and Definition 2.5; Ronan, Nilpotent Groups, Spaces and G-Spaces.
Catalogue: ht-def-t-local-space. -/
def IsTLocalSpace (T : Set ℕ) {Z : Type u} [TopologicalSpace Z] (z₀ : Z) : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x₀ : X) (y₀ : Y) (ξ : BasedMap x₀ y₀),
    TopCat.IsTLocalEquiv T (TopCat.ofHom ξ.1) →
      (∀ g : BasedMap x₀ z₀, ∃ h : BasedMap y₀ z₀, BasedHomotopic (h.1.comp ξ.1) g.1 x₀ z₀) ∧
      ∀ h h' : BasedMap y₀ z₀, BasedHomotopic (h.1.comp ξ.1) (h'.1.comp ξ.1) x₀ z₀ →
        BasedHomotopic h.1 h'.1 y₀ z₀

namespace ContinuousMap

/-- A based map `φ : X → Y` is a *localization of `X` at `T`* if `Y` is `T`-local and `φ` is a
`ℤ_T`-equivalence. `X` and `Y` are arbitrary based spaces here; the universal property (every
based map `X → Z` to a T-local `Z` extends along `φ`, uniquely up to based homotopy) follows
only when `X` and `Y` are in the test class of `IsTLocalSpace` (path connected Hausdorff CW
complexes), as `X` and `X_T` in the standard setting are up to based homotopy equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 5.2.3.
See more: May, Localization and completion; Barnes–Roitzheim, Stable left and right Bousfield
localisations, arXiv:1204.5384, Definition 1.1 (E = Hℤ_T).
Catalogue: ht-def-localization-of-a-space-at-a-set-of-primes. -/
def IsTLocalization (T : Set ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (φ : BasedMap x₀ y₀) : Prop :=
  IsTLocalSpace T y₀ ∧ TopCat.IsTLocalEquiv T (TopCat.ofHom φ.1)

/-- A map `q : E → B` is a *principal `K(G, n + 1)`-fibration*: `K` is an Eilenberg–MacLane
space `K(G, n + 1)` for an abelian group `G`, and `q` is, up to a homeomorphism over `B`, the
pullback along `k : B → K` of the path-space fibration `PK → K`, `ω ↦ ω 1`. Its fibre is
`K(G, n)`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of
principal refinement of order n; Ronan, Nilpotent Groups, Spaces and G-Spaces, Definition 2.3.6.
Catalogue: ht-def-principal-refinement-of-a-postnikov-tower. -/
structure PrincipalFibration (n : ℕ) {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (q : C(E, B)) where
  /-- The abelian group `G`. -/
  G : Type u
  [addCommGroup : AddCommGroup G]
  /-- The Eilenberg–MacLane space `K = K(G, n + 1)`. -/
  K : Type u
  [topologicalSpace : TopologicalSpace K]
  /-- The basepoint of `K`. -/
  k₀ : K
  /-- `π_{n+1}(K, k₀) ≅ G`. -/
  homotopyGroupEquiv : π_ (n + 1) K k₀ ≃* Multiplicative G
  /-- Every other homotopy group of `K`, `π₀` included, is trivial. -/
  subsingleton_homotopyGroup : ∀ j, j ≠ n + 1 → Subsingleton (π_ j K k₀)
  /-- The classifying map `k : B → K` (a k-invariant). -/
  k : C(B, K)
  /-- `E` is the pullback `{(b, ω) | ω 0 = k₀, ω 1 = k b}` of `PK → K` along `k`. -/
  equiv : E ≃ₜ {p : B × C(I, K) // p.2 0 = k₀ ∧ p.2 1 = k p.1}
  /-- Under `equiv`, `q` is the projection to `B`. -/
  fst_equiv : ∀ x, (equiv x).1.1 = q x

/-- A *principal refinement* of a map `f : E → B` at level `n`: a factorisation
`E ≅ Y_r → Y_{r-1} → ⋯ → Y_1 → Y_0 ≅ B` of `f` in which every `q_i : Y_{i+1} → Y_i`, `i < r`, is
a principal `K(G_i, n + 1)`-fibration. `lift i : E → Y_i` are the partial composites.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of
principal refinement of order n; Ronan, Nilpotent Groups, Spaces and G-Spaces, Definition 2.3.6.
Catalogue: ht-def-principal-refinement-of-a-postnikov-tower. -/
structure PrincipalRefinement (n : ℕ) {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (f : C(E, B)) where
  /-- The number `r` of principal fibrations. -/
  length : ℕ
  /-- The intermediate spaces `Y_i` (only `i ≤ length` matters). -/
  stage : ℕ → Type u
  [topologicalSpace : ∀ i, TopologicalSpace (stage i)]
  /-- The maps `q_i : Y_{i+1} → Y_i`. -/
  proj : ∀ i, C(stage (i + 1), stage i)
  /-- Each `q_i`, `i < r`, is a principal `K(G_i, n + 1)`-fibration. -/
  principal : ∀ i, i < length → PrincipalFibration n (proj i)
  /-- The composites `E → Y_i`. -/
  lift : ∀ i, C(E, stage i)
  /-- `E ≅ Y_r`. -/
  equivTop : E ≃ₜ stage length
  /-- `B ≅ Y_0`. -/
  equivBot : B ≃ₜ stage 0
  /-- The top composite is `E ≅ Y_r`. -/
  lift_length : ∀ x, lift length x = equivTop x
  /-- The bottom composite is `f` followed by `B ≅ Y_0`. -/
  lift_zero : ∀ x, lift 0 x = equivBot (f x)
  /-- The composites are compatible: `q_i ∘ lift (i + 1) = lift i`. -/
  proj_lift : ∀ i, i < length → ∀ x, proj i (lift (i + 1) x) = lift i x

/-- A *principal refinement of a tower* `⋯ → X_{n+1} → X_n → ⋯ → X_0` (a Postnikov tower, in the
source): for each `n` a principal refinement of `p_{n+1} : X_{n+1} → X_n` by pullbacks of path
fibrations over `K(G_i, n + 2)`, with fibres `K(G_i, n + 1)`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5.
Catalogue: ht-def-principal-refinement-of-a-postnikov-tower. -/
abbrev TowerPrincipalRefinement {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    (p : ∀ n, C(X (n + 1), X n)) : Type (u + 1) :=
  ∀ n, PrincipalRefinement (n + 1) (p n)

attribute [instance] PrincipalFibration.addCommGroup PrincipalFibration.topologicalSpace
  PrincipalRefinement.topologicalSpace

end ContinuousMap

namespace HSpace

/-- The *`r`-th power map* `r : Y → Y` of an H-space `Y`: the diagonal followed by the
left-associated `r`-fold product, `y ↦ (⋯((y · y) · y)⋯) · y`; `1` is the identity and `0` the
constant map at the unit. It induces multiplication by `r` on every `π_n(Y)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.6.
See more: Russhard, Power maps on quasi-p-regular SU(n), arXiv:1310.5869, §1.
Catalogue: ht-con-r-th-power-map-on-an-h-space. -/
def powMap (Y : Type u) [TopologicalSpace Y] [HSpace Y] : ℕ → C(Y, Y)
  | 0 => ContinuousMap.const Y HSpace.e
  | 1 => ContinuousMap.id Y
  | r + 2 => HSpace.hmul.comp ((powMap Y (r + 1)).prodMk (ContinuousMap.id Y))

end HSpace
