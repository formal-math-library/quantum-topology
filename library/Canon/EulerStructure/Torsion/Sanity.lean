/-
Tests for the torsion of an Euler structure.
-/
import Canon.EulerStructure.Torsion
import Canon.AlgebraicTopology.ReidemeisterTorsion.Sanity
import Canon.AlgebraicTopology.HomologyOrientationB.Sanity
import Canon.EulerStructure.Combinatorial.Sanity
import Canon.EulerStructure.FundamentalFamily.Sanity
import Canon.Topology.MaximalAbelianCovering.Sanity
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.EulerStructure.ChoiceChange
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.CWComplex.CoveringIso
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.CWComplex.TwistedAugmentation
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.EulerStructure.FamilyChange
import Canon.Lemmas.EulerStructure.VertexShift
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.EulerStructure.TorsionHomology
import Canon.Lemmas.EulerStructure.TorsionSubdivision
import Canon.Lemmas.EulerStructure.TorsionUnique
import Canon.Lemmas.Torsion.Unique

/-!
# Tests for the torsion of an Euler structure

* In a path-connected total space over a finite CW complex whose alternating number of cells
  vanishes, every fundamental family of cells gives rise to an Euler structure.
* In a contractible total space, and in a maximal abelian covering, the Euler structure of a
  fundamental family is unique; so every fundamental family of cells of a maximal abelian
  covering, and of the line over the circle, has exactly one Euler structure.
* A space carrying a value of the torsion is path connected.
* In every covering of a finite CW complex by an action of `H₁(X)`, the torsion of an Euler
  structure of a fundamental family of cells and of a homology orientation determined by a
  graded basis has a value: the cells do give bases of the chain complexes, and the basis of the
  singular homology does correspond to a basis of the cellular homology.
* The real cellular chain complex `C_*(X; ℝ)`, from which the sign of the torsion is read: its
  `n`-chains have the `n`-cells as a basis, and its homology is the real singular homology, the
  correspondence between cellular and singular classes being the graph of a linear isomorphism.
  On the circle its differentials vanish, and its sign-refined torsion, for the chains based by
  the vertex and the edge with signs `ε₀`, `ε₁` and the homology based by `l₀` times the class of
  a point and `l₁` times the fundamental class, is `- ε₀ ε₁ l₁ / l₀`.
* The torsion changes sign with the homology orientation: `τ^φ(X, e, -ω) = -τ^φ(X, e, ω)`.
* The torsion is equivariant: `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for `h` in `H₁(X)`; translating
  the lifted cell of dimension `n` of a fundamental family of cells by `h` moves its Euler
  structure by `(-1) ^ n h`.
* Every Euler structure arises from a fundamental family of cells of a maximal abelian covering;
  so, once `X` has a maximal abelian covering, the torsion has a value for every ring
  homomorphism, Euler structure and homology orientation.
* The circle: for the Euler structure of the family of the vertex `a` and the edge `[b, b + 1]`
  of the line, and a suitable homology orientation, `- t ^ (a - b) (t - 1)⁻¹` is a value of the
  torsion; every value is `± t ^ k (t - 1)⁻¹`; the value `0` occurs exactly when `t = 1`; for
  `t = -1` over the rational numbers the values are `1 / 2` and `-1 / 2`.
* The sign on the circle: for the homology orientation of the class of a point and the
  fundamental class every value is `- t ^ k (t - 1)⁻¹`, and for the opposite one every value is
  `t ^ k (t - 1)⁻¹`; for `t = 2` over the rational numbers the former are negative and the latter
  positive.
* The exact value on the circle: for the homology orientation of the class of a point and the
  fundamental class, the torsion of the Euler structure of the family of the vertex `a` and the
  edge `[b, b + 1]` is `- t ^ (a - b) (t - 1)⁻¹` and nothing else, whatever the covering, the
  family, the orders, the orientations and the homology basis.
* The torsion of the circle is well defined: every Euler structure of the circle is that of a
  family formed by a vertex `a` and the edge `[0, 1]`, and for every ring homomorphism, Euler
  structure and homology orientation the torsion has exactly one value.
* The torsion does not depend on the fundamental family: in a maximal abelian covering, two
  fundamental families of cells with the same Euler structure differ cell by cell by classes of
  `H₁(X)` whose alternating sum vanishes, so they give the same torsion; hence a value of the
  torsion computed in the covering is obtained from every family of the Euler structure.
* The torsion does not depend on the maximal abelian covering: two maximal abelian coverings
  are isomorphic over `X`, compatibly with the translations by `H₁(X)`, and the isomorphism
  carries a family of cells, its Euler structure and its torsion along.  So the values of the
  torsion are the values computed in any one maximal abelian covering, from any one fundamental
  family of cells of the Euler structure.
* The torsion is well defined: it has at most one value, whatever the maximal abelian covering,
  the family of the Euler structure, the order and the orientations of the cells, and the basis
  of the real homology determining the homology orientation; the signs of the two factors
  cancel, and the number of cells is even.  A finite connected CW complex has a maximal abelian
  covering, so its torsion has exactly one value for every ring homomorphism, Euler structure
  and homology orientation.
* The value `0`: a value of the torsion is `0` exactly when the complex `C^φ_*(X)` is not
  acyclic.  If `φ` sends every class of `H₁(X)` to `1`, as the augmentation of the group ring
  does, the torsion of every Euler structure and homology orientation of a finite connected CW
  complex is `0` and nothing else.
* The torsion is invariant under cellular subdivision: the image of an Euler structure in a
  subdivision has, in the subdivision, the torsion of the Euler structure.  On the circle with
  two vertices and two edges, the image of the Euler structure of the family of the vertex `a`
  and the edge `[b, b + 1]` has the torsion `- t ^ (a - b) (t - 1)⁻¹` and nothing else.
* The torsion from the homology of the maximal abelian covering, in every dimension: if `φ`
  factors through a domain `Λ` over which the homology of the covering is `Λ / (a)` in degree
  `0`, the cokernel of a square matrix `P` in degree `1` and zero above, every value of the
  torsion is non-zero and is `det P / a` times a unit of `Λ`, as `Δ(t) / (t - 1)` is for a knot
  exterior.

The general statements are proved in the lemma files `Canon.Lemmas.EulerStructure.TorsionFamily`,
`TorsionSign`, `TorsionAction`, `TorsionUnique`, `TorsionSubdivision` and `TorsionHomology` and
are restated here;
the value `0` and the examples on the circle are proved here.

The statements are written with the abbreviations `homologyOne X` for the group `H₁(X)`,
`realHomology X n` for the real vector space `H_n(X; ℝ)`, `realCellularChainComplex X` for the
real cellular chain complex `C_*(X; ℝ)`, and `mapGenerator φ` for the image `t` under `φ` of the
generator of `H₁(S¹)` of winding number `1`; `Sanity.IsValueOfFamily` is the condition of
`IsEulerTorsion.OfCovering` on one given fundamental family of cells.
-/

namespace Topology.CWComplex.IsEulerTorsion

universe u v

open CategoryTheory AlgebraicTopology

section Abbreviations

/-- The first homology group `H₁(X)` with integer coefficients: Mathlib's singular homology in
degree `1`, written additively. -/
noncomputable abbrev homologyOne (X : Type u) [TopologicalSpace X] : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

/-- The real homology group `H_n(X; ℝ)`: Mathlib's singular homology in degree `n` with real
coefficients. -/
noncomputable abbrev realHomology (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).obj
    (TopCat.of X)

/-- The real cellular chain complex `C_*(X; ℝ)` of a CW complex `X`: the cellular chain complex
of the filtration of `X` by its skeleta, with real coefficients, as it stands in the definition
of the torsion. -/
noncomputable abbrev realCellularChainComplex (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)

/-- The image `t` under the ring homomorphism `φ` of the generator of `H₁(S¹)` of winding
number `1`, for the circle `ℝ / ℤ`. -/
noncomputable abbrev mapGenerator {F : Type v} [NonAssocSemiring F]
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* F) : F :=
  φ (MonoidAlgebra.of ℤ (Multiplicative (homologyOne UnitAddCircle))
    (Multiplicative.ofAdd (UnitAddCircle.homologyOneEquiv.symm 1)))

end Abbreviations

namespace Sanity

section Family

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {E : Type u} [TopologicalSpace E] {p : C(E, X)}

omit [T2Space X] fin in
/-- The alternating sum of the indicator of one cell is its sign. -/
theorem signedCellSum_ite (c₀ : Σ n, cell (Set.univ : Set X) n)
    [DecidableEq (Σ n, cell (Set.univ : Set X) n)] :
    signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => if c = c₀ then (1 : ℤ) else 0) =
      (-1) ^ c₀.1 :=
  Topology.CWComplex.IsEulerTorsion.signedCellSum_ite c₀

omit [T2Space X] in
/-- The points of an Euler chain that is the signed sum of arcs from one point to points of the
open cells are the end points of the arcs. -/
theorem point_eq_of_chain_eq (ξ : EulerChain X) (y : X)
    (τ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X))
    (h0 : ∀ c, τ c (stdSimplex.vertex 0) = y)
    (h1 : ∀ c, τ c (stdSimplex.vertex 1) ∈ openCell c.1 c.2)
    (hξ : ξ.chain = signedCellSum fun c => simplexChain (τ c))
    (c₀ : Σ n, cell (Set.univ : Set X) n) : ξ.point c₀ = τ c₀ (stdSimplex.vertex 1) :=
  Topology.CWComplex.IsEulerTorsion.point_eq_of_chain_eq ξ y τ h0 h1 hξ c₀

omit [T2Space X] in
/-- In a path-connected total space over a finite CW complex whose alternating number of cells
vanishes, every fundamental family of cells gives rise to an Euler structure. -/
theorem exists_isFamilyOf [PathConnectedSpace E]
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (f : FundamentalFamily p) : ∃ e, IsEulerTorsion.IsFamilyOf f e :=
  Topology.CWComplex.IsEulerTorsion.exists_isFamilyOf hχ f

omit [T2Space X] in
/-- If the projection sends every singular 1-chain of the total space with vanishing boundary to
a boundary of the base, then a fundamental family of cells gives rise to at most one Euler
structure: the Euler structure does not depend on the spider. -/
theorem IsFamilyOf.unique_of_forall_exists_d_eq {f : FundamentalFamily p}
    (hmap : ∀ c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom c = 0 →
      ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom c)
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.unique_of_forall_exists_d_eq hmap h h'

omit [T2Space X] in
/-- In a contractible total space, a fundamental family of cells gives rise to at most one
Euler structure: the Euler structure does not depend on the spider. -/
theorem IsFamilyOf.unique [ContractibleSpace E] {f : FundamentalFamily p}
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.unique h h'

omit [T2Space X] in
/-- **A fundamental family of cells of a maximal abelian covering gives rise to exactly one
Euler structure**: the projection of a spider to `X` does not depend on the spider, since the
closed chains of the covering project to boundaries. -/
theorem IsFamilyOf.unique_of_isMaximalAbelianCovering
    [AddAction (homologyOne X) E]
    (hp : IsMaximalAbelianCovering p) {f : FundamentalFamily p}
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.unique_of_isMaximalAbelianCovering hp h h'

omit [T2Space X] in
/-- **Every fundamental family of cells of a maximal abelian covering gives rise to exactly one
Euler structure**, when the alternating number of cells of the finite CW complex vanishes. -/
theorem existsUnique_isFamilyOf_of_isMaximalAbelianCovering
    [AddAction (homologyOne X) E]
    (hp : IsMaximalAbelianCovering p)
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (f : FundamentalFamily p) : ∃! e, IsEulerTorsion.IsFamilyOf f e :=
  Topology.CWComplex.IsEulerTorsion.existsUnique_isFamilyOf_of_isMaximalAbelianCovering hp hχ f

omit [T2Space X] in
/-- Two Euler chains that represent Euler structures of one fundamental family of cells of a
contractible total space have trivial quotient. -/
theorem IsFamilyOf.isQuotient [ContractibleSpace E] {f : FundamentalFamily p}
    {ξ ξ' : EulerChain X} (h : IsEulerTorsion.IsFamilyOf f (EulerStructure.mk ξ))
    (h' : IsEulerTorsion.IsFamilyOf f (EulerStructure.mk ξ')) : ξ.IsQuotient ξ' 0 :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.isQuotient h h'

end Family

section Value

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

/-- A finite CW complex that carries a value of the torsion is path connected. -/
theorem pathConnectedSpace
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t) : PathConnectedSpace X :=
  Topology.CWComplex.IsEulerTorsion.pathConnectedSpace h

/-- For every quotient covering of a finite CW complex `X` by an action of `H₁(X)`, every
fundamental family of cells with an Euler structure `e`, and every homology orientation `ω`
determined by a graded basis, the torsion computed in the covering has a value: the oriented
and ordered cells give bases of both chain complexes, and the graded basis of the singular
homology corresponds to a basis of the cellular homology. -/
theorem exists_ofCovering {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (homologyOne X))
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    {f : FundamentalFamily p} {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    {ω : HomologyOrientation X} {k : ℕ → ℕ}
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ (realHomology X n)}
    (hω : ω.IsPositive hS) : ∃ t, IsEulerTorsion.OfCovering p hp φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.exists_ofCovering p hp φ hf hω

end Value

section RealComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

omit fin in
/-- **The cells form a basis of the real cellular chains.** The space of `n`-chains of the real
cellular chain complex `C_*(X; ℝ)` has a basis indexed by the `n`-cells of `X`: the vector of a
cell is the class of its characteristic map. -/
theorem exists_basis_realCellularChainComplex (n : ℕ) :
    ∃ b : Module.Basis (cell (Set.univ : Set X) n) ℝ ((realCellularChainComplex X).X n),
      ∀ (i : cell (Set.univ : Set X) n) (χ : C(Metric.closedBall (0 : Fin n → ℝ) 1, X)),
        (∀ x, χ x = RelCWComplex.map n i x) →
          b i = RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n χ :=
  RelCWComplex.exists_basis_cellularChainComplex_id ℝ (Set.univ : Set X) n

/-- **The real cellular chain complex computes the real homology.** The homology of
`C_*(X; ℝ)` in degree `n` is the real singular homology `H_n(X; ℝ)`: the correspondence between
cellular and singular homology classes, through which the definition of the torsion bases the
cellular homology, is the graph of a linear isomorphism. -/
theorem exists_linearEquiv_isCellularRepresentative (n : ℕ) :
    ∃ e : (realCellularChainComplex X).homology n ≃ₗ[ℝ] realHomology X n,
      ∀ a ξ, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n a ξ ↔ e a = ξ :=
  RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ n

end RealComplex

section Neg

/-- The class of the negative of a chain is the negative of its class, for every chain: the
negative of a chain that is not a cycle is not a cycle. -/
theorem cycleClass_neg_apply {R : Type v} [CommRing R]
    (K : ChainComplex (ModuleCat.{max u v} R) ℕ) (n : ℕ) (x : K.X n) :
    cycleClass R K n (-x) = -cycleClass R K n x :=
  Topology.CWComplex.IsEulerTorsion.cycleClass_neg_apply K n x

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

omit fin in
/-- The correspondence between cellular and singular homology classes is compatible with
negation. -/
theorem isCellularRepresentative_neg {n : ℕ}
    {a : (RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n}
    {ξ : (singularChainComplexB ℝ X).homology n}
    (h : RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n a ξ) :
    RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (-a) (-ξ) :=
  Topology.CWComplex.IsEulerTorsion.isCellularRepresentative_neg h

/-- **The torsion changes sign with the homology orientation**:
`τ^φ(X, e, -ω) = -τ^φ(X, e, ω)`. -/
theorem neg
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t) : IsEulerTorsion φ e (-ω) (-t) :=
  Topology.CWComplex.IsEulerTorsion.neg h

/-- The values of the torsion for the opposite homology orientation are the negatives of the
values of the torsion. -/
theorem neg_iff
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F} :
    IsEulerTorsion φ e (-ω) t ↔ IsEulerTorsion φ e ω (-t) :=
  Topology.CWComplex.IsEulerTorsion.neg_iff

end Neg

section Vadd

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

omit [T2Space X] in
/-- **Translating a lifted cell moves the Euler structure.** In a maximal abelian covering, let
the fundamental family `f'` of cells be obtained from the family `f` by translating the lift of
one cell of `X`, of dimension `n₀`, by a class `g` of `H₁(X)`. If `e` is an Euler structure of
`f`, then `(-1) ^ n₀ g + e` is an Euler structure of `f'`: the leg of the spider to the cell is
prolonged by a path to the translated cell, which projects to a loop of class `g`, and the leg
counts with the sign `(-1) ^ n₀`. -/
theorem IsFamilyOf.vadd_cell {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {f f' : FundamentalFamily p}
    {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (n₀ : ℕ) (i₀ : cell (Set.univ : Set X) n₀)
    (g : homologyOne X)
    (hf0 : ∀ v, f'.lift n₀ i₀ v = g +ᵥ f.lift n₀ i₀ v)
    (hf' : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨n₀, i₀⟩ →
      f'.lift n i = f.lift n i) :
    IsEulerTorsion.IsFamilyOf f' (((-1 : ℤ) ^ n₀ • g) +ᵥ e) :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.vadd_cell hp hf n₀ i₀ g hf0 hf'

omit [T2Space X] in
/-- **Translating the lifted vertex moves the Euler structure.** If the fundamental family `f'`
is obtained from the family `f` by translating the lift of one vertex of `X` by a class `g` of
`H₁(X)` and `e` is an Euler structure of `f`, then `g + e` is an Euler structure of `f'`. -/
theorem IsFamilyOf.vadd_vertex {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {f f' : FundamentalFamily p}
    {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (i₀ : cell (Set.univ : Set X) 0)
    (g : homologyOne X)
    (hf0 : ∀ v, f'.lift 0 i₀ v = g +ᵥ f.lift 0 i₀ v)
    (hf' : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨0, i₀⟩ →
      f'.lift n i = f.lift n i) :
    IsEulerTorsion.IsFamilyOf f' (g +ᵥ e) :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.vadd_vertex hp hf i₀ g hf0 hf'

/-- **The torsion is equivariant**: `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for every class `h` of
`H₁(X)`. The value for `e` computed from a fundamental family of cells gives the value for
`h e` computed from the family in which the lift of one vertex is translated by `h`. -/
theorem vadd
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t)
    (g : homologyOne X) :
    IsEulerTorsion φ (g +ᵥ e) ω (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) * t) :=
  Topology.CWComplex.IsEulerTorsion.vadd h g

/-- The values of the torsion of the Euler structure `h e` are the products by `φ(h)` of the
values of the torsion of `e`. -/
theorem vadd_iff
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (g : homologyOne X) :
    IsEulerTorsion φ (g +ᵥ e) ω (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) * t) ↔
      IsEulerTorsion φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.vadd_iff g

end Vadd

section Arises

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {E : Type u} [TopologicalSpace E]
  [AddAction (homologyOne X) E] {p : C(E, X)}

omit [T2Space X] fin in
/-- In a quotient covering of a CW complex `X` by an action of `H₁(X)`, the cell of a
fundamental family over one cell of `X` can be translated by any class, the other cells being
kept. -/
theorem exists_family_vadd_cell
    (hp : IsAddQuotientCoveringMap p (homologyOne X))
    (f : FundamentalFamily p) (c₀ : Σ n, cell (Set.univ : Set X) n)
    (g : homologyOne X) :
    ∃ f' : FundamentalFamily p, (∀ v, f'.lift c₀.1 c₀.2 v = g +ᵥ f.lift c₀.1 c₀.2 v) ∧
      ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ c₀ → f'.lift n i = f.lift n i :=
  Topology.CWComplex.IsEulerTorsion.exists_family_vadd_cell hp f c₀ g

omit [T2Space X] in
/-- **Every Euler structure arises from a fundamental family of cells** of a maximal abelian
covering: the Euler structure of any family is moved to the given one by a class of `H₁(X)`, and
the lift of a vertex is translated by this class. -/
theorem exists_isFamilyOf_eq (hp : IsMaximalAbelianCovering p) (e : EulerStructure X) :
    ∃ f : FundamentalFamily p, IsEulerTorsion.IsFamilyOf f e :=
  Topology.CWComplex.IsEulerTorsion.exists_isFamilyOf_eq hp e

/-- The real homology of a finite CW complex has a graded basis with finitely many non-zero
degrees: the homology is finite dimensional in each degree and vanishes above the dimensions of
the cells. -/
theorem exists_gradedBasis :
    ∃ (k : ℕ → ℕ) (_ : ∀ n, Module.Basis (Fin (k n)) ℝ (realHomology X n)), {i | k i ≠ 0}.Finite :=
  Topology.CWComplex.IsEulerTorsion.exists_gradedBasis

/-- **The torsion has a value.** If the finite CW complex `X` has a maximal abelian covering,
then for every ring homomorphism `φ : ℤ[H₁(X)] → F`, every Euler structure `e` and every homology
orientation `ω` of `X`, the torsion `τ^φ(X, e, ω)` has a value: `e` arises from a fundamental
family of cells, and `ω` or `-ω` is determined by a graded basis of the real homology. -/
theorem exists_of_isMaximalAbelianCovering {F : Type v} [Field F]
    (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃ t, IsEulerTorsion φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.exists_of_isMaximalAbelianCovering hp φ e ω

end Arises

section FamilyChange

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E : Type u} [TopologicalSpace E]
  [AddAction (homologyOne X) E] {p : C(E, X)}

omit [T2Space X] in
/-- **Translating lifted cells moves the Euler structure.** In a maximal abelian covering,
translating the lifts of the cells `c` of a finite set `S` by classes `g c` of `H₁(X)` moves the
Euler structure of the family by the alternating sum `∑ c ∈ S, (-1) ^ dim c • g c`. -/
theorem IsFamilyOf.translate (hp : IsMaximalAbelianCovering p)
    {f : FundamentalFamily p} {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (g : (Σ n, cell (Set.univ : Set X) n) → homologyOne X)
    (S : Finset (Σ n, cell (Set.univ : Set X) n)) :
    IsEulerTorsion.IsFamilyOf
      (f.translate hp.1.toMultiplicative (fun c => Multiplicative.ofAdd (g c)) S)
      ((∑ c ∈ S, (-1 : ℤ) ^ c.1 • g c) +ᵥ e) :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.translate hp hf g S

/-- In a maximal abelian covering of a finite CW complex, the torsion of `F ⊗_φ C_*(E)` based
by a fundamental family `f` of cells with Euler structure `e` is also the torsion for every
other family `f'` with Euler structure `e`, for the same orientations and order of the cells:
the lifts of the cells in `f'` are the translates of their lifts in `f` by classes `g c` of
`H₁(X)`, the alternating sum of the `g c` vanishes because `H₁(X)` acts freely on the Euler
structures, and so the factors `φ(g c) ^ ((-1) ^ dim c)` of the torsion cancel. -/
theorem IsFamilyOf.isTorsion_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    {f f' : FundamentalFamily p} {e : EulerStructure X}
    (hf : IsEulerTorsion.IsFamilyOf f e) (hf' : IsEulerTorsion.IsFamilyOf f' e)
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp.1.toMultiplicative φ o ord t) :
    f'.IsTorsion hp.1.toMultiplicative φ o ord t :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.isTorsion_of_isFamilyOf hp hf hf' h

/-- **The torsion does not depend on the fundamental family of an Euler structure.** In a
maximal abelian covering of a finite CW complex, two fundamental families of cells with the
same Euler structure give the same torsion of `F ⊗_φ C_*(E)`, for the same orientations and
order of the cells. -/
theorem IsFamilyOf.isTorsion_iff (hp : IsMaximalAbelianCovering p)
    {f f' : FundamentalFamily p} {e : EulerStructure X}
    (hf : IsEulerTorsion.IsFamilyOf f e) (hf' : IsEulerTorsion.IsFamilyOf f' e)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (t : F) :
    f.IsTorsion hp.1.toMultiplicative φ o ord t ↔
      f'.IsTorsion hp.1.toMultiplicative φ o ord t :=
  Topology.CWComplex.IsEulerTorsion.IsFamilyOf.isTorsion_iff hp hf hf' φ o ord t

/-- The element `t` of `F` is a value of the torsion computed from the fundamental family `f` of
cells of the covering `p` and from the homology orientation `ω`: the condition of
`IsEulerTorsion.OfCovering` on one given family.  For some order `ord` and orientations `ε` of
the cells and some graded basis `hS` of the real homology determining `ω`, the element `t` is the
product of the torsion `t₀` of `F ⊗_φ C_*(E)` based by `f` with the sign of the sign-refined
torsion of the real cellular chain complex of `X`, based by its oriented and ordered cells `cR`
and by the basis `hR` of its homology that corresponds to `hS`. -/
def IsValueOfFamily (hp : IsAddQuotientCoveringMap p (homologyOne X))
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F) (ω : HomologyOrientation X)
    (f : FundamentalFamily p) (t : F) : Prop :=
  ∃ (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
    (ε : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).X n))
    (k : ℕ → ℕ)
    (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n))
    (hS : ∀ n, Module.Basis (Fin (k n)) ℝ (realHomology X n))
    (m : ℕ) (t₀ : F),
    f.IsTorsion hp.toMultiplicative φ ε ord t₀ ∧
    (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n (p.comp (f.lift n (ord n j)))) ∧
    (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (hR n j) (hS n j)) ∧
    ω.IsPositive hS ∧
    (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
    t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀

/-- **Every fundamental family of the Euler structure computes the torsion.** Let `f'` be a
fundamental family of cells of a maximal abelian covering whose Euler structure is `e`. Then `t`
is a value of the torsion of `e` and `ω` computed in this covering if and only if it is obtained
from the family `f'`: for some order and orientations of the cells and some basis of the real
homology determining `ω`, it is the sign of the sign-refined torsion of the real cellular chain
complex times the torsion of `F ⊗_φ C_*(E)` based by `f'`. -/
theorem OfCovering.iff_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    {e : EulerStructure X} (ω : HomologyOrientation X) {f' : FundamentalFamily p}
    (hf' : IsEulerTorsion.IsFamilyOf f' e) (t : F) :
    IsEulerTorsion.OfCovering p hp.1 φ e ω t ↔ IsValueOfFamily hp.1 φ ω f' t :=
  Topology.CWComplex.IsEulerTorsion.OfCovering.iff_of_isFamilyOf hp φ ω hf' t

end FamilyChange

section CoveringChange

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [AddAction (homologyOne X) E]
  [AddAction (homologyOne X) E']
  {p : C(E, X)} {p' : C(E', X)}

/-- **The torsion does not depend on the maximal abelian covering.** A value of the torsion of
`e` and `ω` computed in one maximal abelian covering of the finite CW complex `X` is a value
computed in every other one: the two coverings are isomorphic over `X`, compatibly with the
translations by `H₁(X)`, and the isomorphism carries the fundamental family of cells, its
Euler structure and the torsion of `F ⊗_φ C_*(E)` along. -/
theorem OfCovering.of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p')
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion.OfCovering p hp.1 φ e ω t) :
    IsEulerTorsion.OfCovering p' hp'.1 φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.OfCovering.of_isMaximalAbelianCovering hp hp' h

/-- **The torsion may be computed in any maximal abelian covering.** For a maximal abelian
covering `p` of the finite CW complex `X`, the values of the torsion of `e` and `ω` are the
values computed in `p`. -/
theorem iff_ofCovering (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion φ e ω t ↔ IsEulerTorsion.OfCovering p hp.1 φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.iff_ofCovering hp φ e ω t

/-- **The torsion may be computed in any maximal abelian covering from any fundamental family
of the Euler structure.** Let `p` be a maximal abelian covering of the finite CW complex `X`
and `f'` a fundamental family of cells whose Euler structure is `e`. Then `t` is a value of the
torsion of `e` and `ω` if and only if, for some order and orientations of the cells and some
basis of the real homology determining `ω`, it is the sign of the sign-refined torsion of the
real cellular chain complex times the torsion of `F ⊗_φ C_*(E)` based by `f'`. -/
theorem iff_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    {e : EulerStructure X} (ω : HomologyOrientation X) {f' : FundamentalFamily p}
    (hf' : IsEulerTorsion.IsFamilyOf f' e) (t : F) :
    IsEulerTorsion φ e ω t ↔ IsValueOfFamily hp.1 φ ω f' t :=
  Topology.CWComplex.IsEulerTorsion.iff_of_isFamilyOf hp φ ω hf' t

end CoveringChange

section Choices

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E : Type u} [TopologicalSpace E]
  [AddAction (homologyOne X) E] {p : C(E, X)}

omit [T2Space X] in
/-- A finite CW complex that carries an Euler structure has an even number of cells. -/
theorem even_sum_card_cell (e : EulerStructure X) {N : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    Even (∑ i ∈ Finset.range (m + 1), N i) :=
  Topology.CWComplex.IsEulerTorsion.even_sum_card_cell e ord m hm

/-- **The torsion computed in a maximal abelian covering is well defined.** In a maximal
abelian covering of a finite CW complex, the torsion of an Euler structure and a homology
orientation has at most one value: it does not depend on the fundamental family of cells of the
Euler structure, on the order and the orientations of the cells, on the basis of the real
homology determining the homology orientation, or on the bound for the dimensions of the
cells. -/
theorem OfCovering.unique (hp : IsMaximalAbelianCovering p)
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t t' : F}
    (h : IsEulerTorsion.OfCovering p hp.1 φ e ω t)
    (h' : IsEulerTorsion.OfCovering p hp.1 φ e ω t') : t = t' :=
  Topology.CWComplex.IsEulerTorsion.OfCovering.unique hp h h'

/-- **The torsion of an Euler structure is well defined.** The torsion `τ^φ(X, e, ω)` has at
most one value: it depends neither on the maximal abelian covering, nor on the fundamental
family of cells of the Euler structure, nor on the order and the orientations of the cells, nor
on the basis of the real homology determining the homology orientation. -/
theorem unique
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t t' : F}
    (h : IsEulerTorsion φ e ω t) (h' : IsEulerTorsion φ e ω t') : t = t' :=
  Topology.CWComplex.IsEulerTorsion.unique h h'

/-- **The torsion of an Euler structure exists and is unique** once the finite CW complex `X`
has a maximal abelian covering: for every ring homomorphism `φ : ℤ[H₁(X)] → F`, every Euler
structure `e` and every homology orientation `ω` of `X`, the torsion `τ^φ(X, e, ω)` has exactly
one value. -/
theorem existsUnique_of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃! t, IsEulerTorsion φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.existsUnique_of_isMaximalAbelianCovering hp φ e ω

omit [AddAction (homologyOne X) E] in
/-- **The torsion of an Euler structure is well defined.** For a finite connected CW complex
`X`, every ring homomorphism `φ : ℤ[H₁(X)] → F` to a field, every Euler structure `e` and every
homology orientation `ω` of `X`, exactly one element of `F` is a value of the torsion
`τ^φ(X, e, ω)`: the complex has a maximal abelian covering, and the value does not depend on the
covering, the fundamental family of cells of `e`, the order and the orientations of the cells,
or the basis of the real homology determining `ω`. -/
theorem existsUnique [ConnectedSpace X]
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃! t, IsEulerTorsion φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.existsUnique φ e ω

end Choices

section Subdivision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {F : Type v} [Field F]
  {cw' cw : CWComplex (Set.univ : Set X)}
  {fin' : @RelCWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
  {fin : @RelCWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}

/-- **The torsion is invariant under cellular subdivision.** Let `cw'` be a finite CW structure
of the connected space `X` that subdivides the finite CW structure `cw`, and let the Euler
structure `e'` of `cw'` be the image of the Euler structure `e` of `cw`. For every ring
homomorphism `φ : ℤ[H₁(X)] → F` and every homology orientation `ω` of `X`, neither of which
depends on the CW structure, the torsion `τ^φ(X, e', ω)` computed in `cw'` and the torsion
`τ^φ(X, e, ω)` computed in `cw` have the same values. -/
theorem iff_of_isSubdivisionImage [ConnectedSpace X]
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    {e : EulerStructure X (cw := cw) (fin := fin)}
    {e' : EulerStructure X (cw := cw') (fin := fin')} (ω : HomologyOrientation X)
    (he : EulerStructure.IsSubdivisionImage e e') (t : F) :
    IsEulerTorsion (cw := cw') (fin := fin') φ e' ω t ↔
      IsEulerTorsion (cw := cw) (fin := fin) φ e ω t :=
  Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage he t

end Subdivision

section Zero

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

/-- **When the torsion is `0`.** A value of the torsion `τ^φ(X, e, ω)` is `0` exactly when the
complex `C^φ_*(X) = F ⊗_{ℤ[H₁(X)]} C_*(E)`, formed with any maximal abelian covering `E` of `X`,
is not acyclic. -/
theorem eq_zero_iff_not_acyclic {E : Type u} [TopologicalSpace E] [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p)
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F} (h : IsEulerTorsion φ e ω t) :
    t = 0 ↔ ¬ (twistedCellularChainComplex hp.1.toMultiplicative φ).Acyclic := by
  obtain ⟨s, t₀, h₀, rfl⟩ := ((iff_ofCovering hp φ e ω t).1 h).exists_isReidemeisterTorsion
  have hs : ((s : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [mul_eq_zero, or_iff_right hs]
  exact ⟨fun h0 hC =>
      ReidemeisterTorsionSanity.isReidemeisterTorsion_ne_zero_of_acyclic _ φ hC h₀ h0,
    fun hC => ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ φ hC h₀⟩

/-- **The value `0`.** If the ring homomorphism `φ : ℤ[H₁(X)] → F` sends every class of `H₁(X)`
to `1`, as the augmentation of the group ring does, then the torsion `τ^φ(X, e, ω)` of every
Euler structure and homology orientation of the finite connected CW complex `X` is `0` and
nothing else: the complex `C^φ_*(X)` is not acyclic, its homology in degree `0` not being
zero. -/
theorem iff_eq_zero_of_forall_map_of_eq_one [ConnectedSpace X]
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* F)
    (hφ : ∀ h : homologyOne X,
      φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd h)) = 1)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion φ e ω t ↔ t = 0 := by
  have key : ∀ s : F, IsEulerTorsion φ e ω s → s = 0 := by
    rintro s ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, -, ⟨c, -, rfl⟩, -, -, -, -, rfl⟩
    obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
    have hC := not_acyclic_twistedCellularChainComplex_of_forall_eq_one f
      hp.1.toMultiplicative φ (fun g => hφ (Multiplicative.toAdd g)) i₀
    rw [Torsion.acyclicTorsion_of_not_acyclic c hC, mul_zero]
  refine ⟨key t, ?_⟩
  rintro rfl
  obtain ⟨s, hs, -⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique φ e ω
  exact key s hs ▸ hs

end Zero

end Sanity

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- Every fundamental family of cells of the line over the circle `ℝ / ℤ`, with its CW structure
of one vertex and one edge, gives rise to exactly one Euler structure of the circle. -/
theorem existsUnique_isFamilyOf_circle
    (f : FundamentalFamily
      (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle))) :
    ∃! e, IsEulerTorsion.IsFamilyOf f e := by
  obtain ⟨e, he⟩ := exists_isFamilyOf circleEulerChain.signedCellSum_one f
  exact ⟨e, he, fun e' he' => he'.unique he⟩

end Circle

section CircleReal

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- All the differentials of the real cellular chain complex of the circle `ℝ / ℤ`, with its CW
structure of one vertex and one edge, vanish: the edge is a loop. -/
theorem realCellularChainComplex_circle_d (i j : ℕ) :
    (realCellularChainComplex UnitAddCircle).d i j = 0 :=
  UnitAddCircle.idCellularChainComplex_d ℝ i j

/-- **The sign-refined torsion of the real cellular chain complex of the circle.** Let the
chains of `C_*(S¹; ℝ)` be based by the vertex and the edge with the signs `ε`, and its homology
by classes corresponding to a basis of `H_*(S¹; ℝ)` formed by `l₀` times the class of a point and
`l₁` times the fundamental class. Then the sign-refined torsion of the complex, of any length
`m ≥ 1`, is `- ε₀ ε₁ l₁ / l₀`. -/
theorem signRefinedTorsion_realCellularChainComplex_circle {N k : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set UnitAddCircle) n)
    (ε : ∀ n, cell (Set.univ : Set UnitAddCircle) n → ℤˣ)
    (χ : ∀ n, cell (Set.univ : Set UnitAddCircle) n →
      C(Metric.closedBall (0 : Fin n → ℝ) 1, UnitAddCircle))
    (hχ : ∀ n i v, χ n i v = RelCWComplex.map (C := (Set.univ : Set UnitAddCircle)) n i v)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ ((realCellularChainComplex UnitAddCircle).X n))
    (hcR : ∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : UnitAddCircle → UnitAddCircle) Set.univ n (χ n (ord n j)))
    (hR : ∀ n, Module.Basis (Fin (k n)) ℝ ((realCellularChainComplex UnitAddCircle).homology n))
    (hS : ∀ n, Module.Basis (Fin (k n)) ℝ (realHomology UnitAddCircle n))
    (hRS : ∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : UnitAddCircle → UnitAddCircle) n
      (hR n j) (hS n j))
    (l₀ l₁ : ℝ) (h0 : ∀ j, hS 0 j = l₀ • pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = l₁ • fundamentalClass ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Torsion.signRefinedTorsion m (realCellularChainComplex UnitAddCircle) cR hR =
      -((((ε 0 vertex * ε 1 edge : ℤˣ) : ℤ) : ℝ) * (l₁ * l₀⁻¹)) :=
  UnitAddCircle.signRefinedTorsion_eq ord ε χ hχ cR hcR hR hS hRS l₀ l₁ h0 h1 m hm

end CircleReal

section CircleValue

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

variable {F : Type v} [Field F]
  (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* F)

/-- **The torsion of the circle.** Let `t` be the image under `φ` of the generator of `H₁(S¹)`
of winding number `1`. For a suitable homology orientation `ω` of the circle `ℝ / ℤ`, with its CW
structure of one vertex and one edge, and for all integers `a` and `b`, the Euler structure `e`
of the fundamental family of cells of the line formed by the vertex `a` and the edge
`[b, b + 1]` has the torsion `τ^φ(S¹, e, ω) = - t ^ (a - b) (t - 1)⁻¹`. -/
theorem exists_isEulerTorsion_circle :
    ∃ ω : HomologyOrientation UnitAddCircle, ∀ a b : ℤ, ∃ e : EulerStructure UnitAddCircle,
      IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e ∧
      IsEulerTorsion φ e ω
        (-(mapGenerator φ ^ (a - b) * (mapGenerator φ - 1)⁻¹)) := by
  obtain ⟨hS, ω, h0, h1, hω⟩ := UnitAddCircle.exists_isPositive
  refine ⟨ω, fun a b => ?_⟩
  obtain ⟨e, he, -⟩ := existsUnique_isFamilyOf_circle (fundamentalFamily a b)
  exact ⟨e, he, UnitAddCircle.isEulerTorsion φ a b he hS h0 h1 hω⟩

variable {φ}

/-- The image under `φ` of a class of the first homology group of the circle is a power of the
image of the generator: the exponent is the winding number. -/
theorem map_of_eq_zpow (g : homologyOne UnitAddCircle) :
    φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) =
      mapGenerator φ ^ homologyOneEquiv g := by
  rw [← map_of_zpow, ← ofAdd_zsmul, ← map_zsmul, smul_eq_mul, mul_one,
    LinearEquiv.symm_apply_apply]

/-- **Every value of the torsion of the circle is `± t ^ k (t - 1)⁻¹`** for an integer `k`,
where `t` is the image under `φ` of the generator of `H₁(S¹)`, whatever the Euler structure and
the homology orientation. -/
theorem exists_eq_of_isEulerTorsion_circle {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {x : F} (h : IsEulerTorsion φ e ω x) :
    ∃ (s : ℤˣ) (k : ℤ), x = ((s : ℤ) : F) *
      mapGenerator φ ^ k * (mapGenerator φ - 1)⁻¹ := by
  obtain ⟨s, g, hsg⟩ := UnitAddCircle.exists_eq_of_isEulerTorsion h
  exact ⟨s, homologyOneEquiv g, by rw [hsg, map_of_eq_zpow]⟩

/-- The image under `φ` of the generator of `H₁(S¹)` is not zero: it is a unit. -/
theorem map_generator_ne_zero : mapGenerator φ ≠ 0 :=
  ((Group.isUnit (Multiplicative.ofAdd (homologyOneEquiv.symm 1))).map
    (MonoidAlgebra.of ℤ _) |>.map φ).ne_zero

/-- **A non-example**: if `φ(t) ≠ 1`, then `0` is not a value of the torsion of the circle: the
complex `C^φ_*(S¹)` is acyclic, and the torsion of an acyclic complex is not zero. -/
theorem not_isEulerTorsion_circle_zero
    (hφ : mapGenerator φ ≠ 1)
    (e : EulerStructure UnitAddCircle) (ω : HomologyOrientation UnitAddCircle) :
    ¬ IsEulerTorsion φ e ω 0 := by
  intro h
  obtain ⟨s, k, hsk⟩ := exists_eq_of_isEulerTorsion_circle h
  have hs : ((s : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  exact mul_ne_zero (mul_ne_zero hs (zpow_ne_zero _ map_generator_ne_zero))
    (inv_ne_zero (sub_ne_zero.2 hφ)) hsk.symm

/-- **The non-acyclic case**: if `φ(t) = 1`, then the torsion of the circle is `0`, whatever the
Euler structure and the homology orientation: the complex `C^φ_*(S¹)` is not acyclic. -/
theorem eq_zero_of_isEulerTorsion_circle
    (hφ : mapGenerator φ = 1)
    {e : EulerStructure UnitAddCircle} {ω : HomologyOrientation UnitAddCircle} {x : F}
    (h : IsEulerTorsion φ e ω x) : x = 0 := by
  obtain ⟨s, k, hsk⟩ := exists_eq_of_isEulerTorsion_circle h
  rw [hsk, hφ, sub_self, inv_zero, mul_zero]

/-- **The values for `φ(t) = -1`**: a value `x` of the torsion of the circle, for a ring
homomorphism to the rational numbers sending the generator to `-1`, is `1 / 2` or `-1 / 2`. -/
theorem eq_or_eq_of_isEulerTorsion_circle
    {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* ℚ}
    (hφ : mapGenerator φ = -1)
    {e : EulerStructure UnitAddCircle} {ω : HomologyOrientation UnitAddCircle} {x : ℚ}
    (h : IsEulerTorsion φ e ω x) : x = 1 / 2 ∨ x = -1 / 2 := by
  obtain ⟨s, k, hsk⟩ := exists_eq_of_isEulerTorsion_circle h
  rw [hφ] at hsk
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.even_or_odd k with hk | hk <;>
    · rw [hsk]
      rw [hk.neg_one_zpow]
      norm_num

/-- Every unit `u` of a field is the image of the generator of `H₁(S¹)` under some ring
homomorphism from the group ring of `H₁(S¹)`. -/
theorem exists_ringHom_map_generator (u : Fˣ) :
    ∃ φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* F,
      mapGenerator φ = u := by
  let ψ : Multiplicative (homologyOne UnitAddCircle) →* F :=
    (Units.coeHom F).comp ((zpowersHom Fˣ u).comp
      (AddMonoidHom.toMultiplicative homologyOneEquiv.toAddEquiv.toAddMonoidHom))
  refine ⟨(MonoidAlgebra.lift ℤ F _ ψ).toRingHom, ?_⟩
  show MonoidAlgebra.lift ℤ F _ ψ (MonoidAlgebra.of ℤ _ _) = u
  rw [MonoidAlgebra.lift_of]
  show ((u ^ (homologyOneEquiv (homologyOneEquiv.symm 1) : ℤ) : Fˣ) : F) = u
  rw [LinearEquiv.apply_symm_apply, zpow_one]

/-- **The two torsions of the circle for `φ(t) = -1`**: some ring homomorphism from the group
ring of `H₁(S¹)` to the rational numbers sends the generator to `-1`; for it and a suitable
homology orientation, `1 / 2` and `-1 / 2` are values of the torsion of Euler structures of the
circle, and `1` is not a value of the torsion of any Euler structure. -/
theorem exists_isEulerTorsion_circle_half :
    ∃ (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* ℚ)
      (ω : HomologyOrientation UnitAddCircle) (e e' : EulerStructure UnitAddCircle),
      IsEulerTorsion φ e ω (1 / 2) ∧ IsEulerTorsion φ e' ω (-1 / 2) ∧
      ∀ (e'' : EulerStructure UnitAddCircle) (ω' : HomologyOrientation UnitAddCircle),
        ¬ IsEulerTorsion φ e'' ω' 1 := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_map_generator (F := ℚ) (-1)
  rw [Units.val_neg, Units.val_one] at hφ
  obtain ⟨ω, hω⟩ := exists_isEulerTorsion_circle φ
  obtain ⟨e, -, he⟩ := hω 0 0
  obtain ⟨e', -, he'⟩ := hω 1 0
  rw [hφ] at he he'
  refine ⟨φ, ω, e, e', ?_, ?_, fun e'' ω' h => ?_⟩
  · convert he using 1
    norm_num
  · convert he' using 1
    norm_num
  · rcases eq_or_eq_of_isEulerTorsion_circle hφ h with h1 | h1 <;> norm_num at h1

/-- **The sign of the torsion of the circle.** Let `ω` be the homology orientation of the circle
determined by the class of a point and the fundamental class, and `t` the image under `φ` of the
generator of `H₁(S¹)` of winding number `1`. Every value of the torsion `τ^φ(S¹, e, ω)` is
`- t ^ k (t - 1)⁻¹` for an integer `k`, and every value of `τ^φ(S¹, e, -ω)` is
`t ^ k (t - 1)⁻¹`. -/
theorem exists_eq_neg_of_isEulerTorsion_circle {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {x : F} {k₀ : ℕ → ℕ}
    {hS₀ : ∀ n, Module.Basis (Fin (k₀ n)) ℝ (realHomology UnitAddCircle n)}
    (h0 : ∀ j, hS₀ 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS₀ 1 j = fundamentalClass ℝ) (hω₀ : ω.IsPositive hS₀) :
    (IsEulerTorsion φ e ω x → ∃ k : ℤ, x =
      -(mapGenerator φ ^ k * (mapGenerator φ - 1)⁻¹)) ∧
    (IsEulerTorsion φ e (-ω) x → ∃ k : ℤ, x =
      mapGenerator φ ^ k * (mapGenerator φ - 1)⁻¹) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := UnitAddCircle.exists_eq_neg_of_isEulerTorsion h0 h1 hω₀ h
    exact ⟨homologyOneEquiv g, by rw [hg, map_of_eq_zpow]⟩
  · intro h
    obtain ⟨g, hg⟩ := UnitAddCircle.exists_eq_neg_of_isEulerTorsion h0 h1 hω₀ (neg_iff.1 h)
    exact ⟨homologyOneEquiv g, by rw [← neg_neg x, hg, neg_neg, map_of_eq_zpow]⟩

/-- **The torsions of the circle for `φ(t) = 2`**: some ring homomorphism from the group ring of
`H₁(S¹)` to the rational numbers sends the generator to `2`. For it and the homology orientation
`ω` determined by the class of a point and the fundamental class, `-1` is a value of the torsion
of an Euler structure, every value of the torsion for `ω` is negative and every value of the
torsion for `-ω` is positive: the torsion tells the two homology orientations apart. -/
theorem exists_isEulerTorsion_circle_two :
    ∃ (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* ℚ)
      (ω : HomologyOrientation UnitAddCircle),
      (∃ e : EulerStructure UnitAddCircle, IsEulerTorsion φ e ω (-1)) ∧
      (∀ (e : EulerStructure UnitAddCircle) (x : ℚ), IsEulerTorsion φ e ω x → x < 0) ∧
      ∀ (e : EulerStructure UnitAddCircle) (x : ℚ), IsEulerTorsion φ e (-ω) x → 0 < x := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_map_generator (F := ℚ) (Units.mk0 2 two_ne_zero)
  rw [Units.val_mk0] at hφ
  obtain ⟨hS, ω, h0, h1, hω⟩ := UnitAddCircle.exists_isPositive
  refine ⟨φ, ω, ?_, fun e x h => ?_, fun e x h => ?_⟩
  · obtain ⟨e, he, -⟩ := existsUnique_isFamilyOf_circle (fundamentalFamily 0 0)
    have h : IsEulerTorsion φ e ω (-(mapGenerator φ ^ ((0 : ℤ) - 0) * (mapGenerator φ - 1)⁻¹)) :=
      UnitAddCircle.isEulerTorsion φ 0 0 he hS h0 h1 hω
    rw [hφ] at h
    refine ⟨e, ?_⟩
    convert h using 1
    norm_num
  · obtain ⟨k, hk⟩ := (exists_eq_neg_of_isEulerTorsion_circle (φ := φ) (e := e) (x := x)
      h0 h1 hω).1 h
    rw [hk, hφ]
    have : (0 : ℚ) < 2 ^ k := zpow_pos two_pos k
    norm_num
    exact this
  · obtain ⟨k, hk⟩ := (exists_eq_neg_of_isEulerTorsion_circle (φ := φ) (e := e) (x := x)
      h0 h1 hω).2 h
    rw [hk, hφ]
    have : (0 : ℚ) < 2 ^ k := zpow_pos two_pos k
    norm_num
    exact this

/-- **The torsion of the circle is well defined, and it is `- t ^ (a - b) (t - 1)⁻¹`.** Let `ω`
be the homology orientation of the circle determined by the class of a point and the fundamental
class, `e` the Euler structure of the fundamental family of cells of the line formed by the
vertex `a` and the edge `[b, b + 1]`, and `t` the image under `φ` of the generator of `H₁(S¹)` of
winding number `1`. An element `x` of `F` is a value of the torsion `τ^φ(S¹, e, ω)` if and only
if `x = - t ^ (a - b) (t - 1)⁻¹`, and a value of `τ^φ(S¹, e, -ω)` if and only if
`x = t ^ (a - b) (t - 1)⁻¹`: the value does not depend on the maximal abelian covering, the
fundamental family representing `e`, the order and the orientations of its cells, or the basis
of the real homology determining `ω`. -/
theorem isEulerTorsion_circle_iff (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ (realHomology UnitAddCircle n))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS) (x : F) :
    (IsEulerTorsion φ e ω x ↔ x =
      -(mapGenerator φ ^ (a - b) * (mapGenerator φ - 1)⁻¹)) ∧
    (IsEulerTorsion φ e (-ω) x ↔ x =
      mapGenerator φ ^ (a - b) * (mapGenerator φ - 1)⁻¹) := by
  refine ⟨UnitAddCircle.isEulerTorsion_iff φ a b he hS h0 h1 hω x, ?_⟩
  rw [neg_iff, UnitAddCircle.isEulerTorsion_iff φ a b he hS h0 h1 hω (-x), neg_inj]

/-- **Exactly one value**: for the Euler structure of a fundamental family of cells of the line
and the homology orientation determined by the class of a point and the fundamental class,
the torsion of the circle has exactly one value. -/
theorem existsUnique_isEulerTorsion_circle (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ (realHomology UnitAddCircle n))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS) :
    ∃! x : F, IsEulerTorsion φ e ω x :=
  ⟨_, (isEulerTorsion_circle_iff a b he hS h0 h1 hω _).1.2 rfl,
    fun x hx => (isEulerTorsion_circle_iff a b he hS h0 h1 hω x).1.1 hx⟩

end CircleValue

section CircleUnique

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex
  UnitAddCircle.uniqueCellZero UnitAddCircle.homologyAddAction

variable {F : Type v} [Field F]
  (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* F)

/-- Every Euler structure of the circle is the Euler structure of a fundamental family of cells
of the line formed by a vertex `a` and the edge `[0, 1]`. -/
theorem exists_isFamilyOf_circle (e : EulerStructure UnitAddCircle) :
    ∃ a : ℤ, IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a 0) e := by
  obtain ⟨e₀, he₀, -⟩ := existsUnique_isFamilyOf_circle (fundamentalFamily 0 0)
  obtain ⟨h, rfl⟩ := EulerStructure.exists_vadd_eq e₀ e
  refine ⟨homologyOneEquiv h, IsFamilyOf.vadd_vertex (p := coeMap)
    isMaximalAbelianCovering_coeMap he₀ vertex h (fun v => ?_) (fun n i hne => ?_)⟩
  · show vertexLift (homologyOneEquiv h) v = vertexLift 0 v + ((homologyOneEquiv h : ℤ) : ℝ)
    rw [vertexLift_apply, vertexLift_apply, Int.cast_zero, zero_add]
  · match n, i with
    | 0, i => exact absurd (congrArg _ (Subsingleton.elim i vertex)) hne
    | 1, i => rfl
    | n + 2, i => exact (isEmpty_cell_add_two n).elim i

/-- **The torsion of the circle is well defined**: for every ring homomorphism `φ`, every Euler
structure `e` and every homology orientation `ω` of the circle, the torsion `τ^φ(S¹, e, ω)` has
exactly one value. -/
theorem existsUnique_isEulerTorsion_circle_of (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) : ∃! x : F, IsEulerTorsion φ e ω x := by
  obtain ⟨a, he⟩ := exists_isFamilyOf_circle e
  obtain ⟨hS, ω₀, h0, h1, hω₀⟩ := UnitAddCircle.exists_isPositive
  rcases hω₀.eq_or_eq_neg ω with rfl | rfl
  · exact existsUnique_isEulerTorsion_circle a 0 he hS h0 h1 hω₀
  · exact ⟨_, (isEulerTorsion_circle_iff a 0 he hS h0 h1 hω₀ _).2.2 rfl,
      fun x hx => (isEulerTorsion_circle_iff a 0 he hS h0 h1 hω₀ x).2.1 hx⟩

end CircleUnique

section CircleSubdivision

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

variable {F : Type v} [Field F]
  {φ : MonoidAlgebra ℤ (Multiplicative (homologyOne UnitAddCircle)) →+* F}

/-- **The torsion of the circle with two vertices and two edges.** Let `e` be the Euler
structure, for the circle with one vertex and one edge, of the fundamental family of cells of the
line formed by the vertex `a` and the edge `[b, b + 1]`, let `ω` be the homology orientation
determined by the class of a point and the fundamental class, and let `t` be the image under `φ`
of the generator of `H₁(S¹)` of winding number `1`. The Euler structure `e` has an image among
the Euler structures of the circle with two vertices and two edges, and for every such image
`e'` an element `x` of `F` is a value of the torsion `τ^φ(S¹, e', ω)` computed in the subdivided
circle if and only if `x = - t ^ (a - b) (t - 1)⁻¹`: the subdivision does not change the
torsion. -/
theorem isEulerTorsion_subdividedCircle_iff (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ (realHomology UnitAddCircle n))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS) :
    (∃ e' : @EulerStructure UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex,
      EulerStructure.IsSubdivisionImage e e') ∧
    ∀ e' : @EulerStructure UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex,
      EulerStructure.IsSubdivisionImage e e' → ∀ x : F,
        (IsEulerTorsion (cw := subdividedCWComplex) (fin := finite_subdividedCWComplex)
          φ e' ω x ↔ x =
        -(mapGenerator φ ^ (a - b) * (mapGenerator φ - 1)⁻¹)) := by
  refine ⟨EulerStructure.exists_isSubdivisionImage isSubdivision_circle e, fun e' he' x => ?_⟩
  rw [Sanity.iff_of_isSubdivisionImage φ ω he' x]
  exact (isEulerTorsion_circle_iff a b he hS h0 h1 hω x).1

end CircleSubdivision

namespace Sanity

section Homology

variable {X : Type} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type} [Field F] {Λ : Type} [CommRing Λ] [IsDomain Λ]
  {E : Type} [TopologicalSpace E] [AddAction (homologyOne X) E] {p : C(E, X)}

/-- **The torsion from the homology of the maximal abelian covering**, in every dimension. Let
`p : E → X` be a maximal abelian covering of the finite CW complex `X` and let the ring
homomorphism `φ = ι ∘ ψ : ℤ[H₁(X)] → Λ → F` factor through a domain `Λ`. If the homology of the
complex `Λ ⊗_ψ C_*(E)` is `Λ / (a)` in degree `0`, the cokernel of a square matrix `P` over `Λ`
in degree `1` and zero in the degrees at least `2`, with `ι a ≠ 0` and `ι (det P) ≠ 0`, then
every value of the torsion `τ^φ(X, e, ω)` is non-zero and equal to `ι (det P) / ι a` times the
image of a unit of `Λ`: Turaev's formula for the torsion as the alternating product of the
orders of the homology modules, in the case that gives the torsion `Δ(t) / (t - 1)` of a knot
exterior, with `Λ = ℤ[t, t⁻¹]`, `a = t - 1` and `P` a presentation matrix of the Alexander
module. -/
theorem exists_unit_eq_det_div_of_homology (hp : IsMaximalAbelianCovering p)
    (ψ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* Λ) (ι : Λ →+* F)
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion (ι.comp ψ) e ω t) (a : Λ) (ha : ι a ≠ 0) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) Λ) (hP : ι P.det ≠ 0)
    (h0 : Nonempty ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology 0 ≃ₗ[Λ]
        Λ ⧸ Ideal.span {a}))
    (h1 : Nonempty ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology 1 ≃ₗ[Λ]
        (Fin n → Λ) ⧸ LinearMap.range P.mulVecLin))
    (h2 : ∀ i, 2 ≤ i → Subsingleton ((ExtendScalars.complex ψ
      (coveringCellularChainComplex hp.1.toMultiplicative)).homology i)) :
    t ≠ 0 ∧ ∃ u : Λˣ, t = ι u * ι P.det / ι a :=
  Topology.CWComplex.IsEulerTorsion.exists_unit_eq_det_div_of_homology hp h a ha P hP h0 h1 h2

end Homology

end Sanity

end Topology.CWComplex.IsEulerTorsion
