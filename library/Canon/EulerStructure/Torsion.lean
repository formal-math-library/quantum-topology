/-
Turaev's torsion of a combinatorial Euler structure and a homology orientation.
-/
import Canon.AlgebraicTopology.HomologyOrientationB
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.EulerStructure.Combinatorial
import Canon.Topology.MaximalAbelianCovering
import Canon.Torsion.SignRefined
import Mathlib.Data.Sign.Basic

/-!
# The torsion of an Euler structure

Let `X` be a finite connected CW complex with `χ(X) = 0`, let `H = H₁(X)`, let `F` be a field
and `φ : ℤ[H] → F` a ring homomorphism.  For a combinatorial Euler structure `e` and a homology
orientation `ω` of `X`, Turaev defines a torsion `τ^φ(X, e, ω) ∈ F` from the cellular chain
complex of the maximal abelian covering of `X`, based by a fundamental family of cells that
represents `e`, and from a sign read off the real cellular chain complex of `X`.

The construction involves choices (the covering, the family, an order and orientations of its
cells, a basis of the real homology), so it is stated here as a relation: `t` is a value of the
torsion for some admissible choices.  That the value does not depend on the choices is a
theorem.

The group ring `ℤ[H]` is Mathlib's `MonoidAlgebra ℤ (Multiplicative H)`, with `H = H₁(X)`
Mathlib's singular homology group, written additively.

## Main definitions

* `Topology.CWComplex.IsEulerTorsion φ e ω t`: `t` is a value of `τ^φ(X, e, ω)`.
* `Topology.CWComplex.IsEulerTorsion.IsFamilyOf f e`: the Euler structure `e` arises from the
  fundamental family `f` of cells, by projecting a spider.
* `Topology.CWComplex.IsEulerTorsion.OfCovering p hp φ e ω t`: `t` is a value of the torsion
  computed in the given covering `p`.
-/

universe u v

open CategoryTheory AlgebraicTopology

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

/-- The Euler structure `e` of the finite CW complex `X` arises from the fundamental family `f`
of cells in `E`: there are a point `x` of `E` and, for every cell `c` of `X`, an arc `σ c` in `E`
(a singular 1-simplex, running from its vertex `0` to its vertex `1`) from `x` to a point of the
open cell of the family over `c`, such that the projection to `X` of the spider
`∑ c, (-1) ^ dim c • σ c` is an Euler chain representing `e`. The sign orients the arcs to the
cells of even dimension out of `x` and the arcs to the cells of odd dimension towards `x`. -/
def IsEulerTorsion.IsFamilyOf {E : Type u} [TopologicalSpace E] {p : C(E, X)}
    (f : FundamentalFamily p) (e : EulerStructure X) : Prop :=
  ∃ (x : E) (σ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), E))
    (ξ : EulerChain X),
    (∀ c, σ c (stdSimplex.vertex 0) = x) ∧
    (∀ c, σ c (stdSimplex.vertex 1) ∈
      f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1}) ∧
    ξ.chain = ∑ᶠ c : Σ n, cell (Set.univ : Set X) n,
      ((-1) ^ c.1 : ℤ) • simplexChain (p.comp (σ c)) ∧
    e = EulerStructure.mk ξ

/-- The element `t` of the field `F` is a value of the torsion of the Euler structure `e` and
the homology orientation `ω` of the finite CW complex `X`, computed in the quotient covering
`p : E → X` of an action of `H = H₁(X)` on `E` (in `IsEulerTorsion`, a maximal abelian
covering). There are

* a fundamental family `f` of cells in `E` whose Euler structure is `e`;
* an order `ord n` of the cells of each dimension `n` and orientations `ε n` of the cells, given
  as signs relative to the orientation carried by the characteristic maps;

such that, with the following bases,

* the oriented and ordered cells of the family `f` give a basis of the complex
  `C^φ = F ⊗_{ℤ[H]} C_*(E)` of vector spaces over `F`, where `C_*(E)` is the cellular chain
  complex of `E` over the group ring `ℤ[H]` and `ℤ[H]` acts on `F` through `φ`, and `t₀` is the
  torsion of this based complex if it is acyclic, and `t₀ = 0` if it is not
  (`FundamentalFamily.IsTorsion`);
* their projections, the oriented and ordered cells of `X`, give a basis `cR` of the real
  cellular chain complex `C_*(X; ℝ)`;
* `hR` is a basis of the homology of `C_*(X; ℝ)` that corresponds, under the comparison of
  cellular and singular homology, to a graded basis `hS` of `H_*(X; ℝ)` determining `ω`;
* all cells have dimension at most `m`;

the value is `t = τ̌₀ · t₀`, where `τ̌₀ = ±1` is the sign of the sign-refined torsion of the based
complex `C_*(X; ℝ)` of length `m` with based homology. -/
def IsEulerTorsion.OfCovering {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) : Prop :=
  ∃ (f : FundamentalFamily p) (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
    (ε : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).X n))
    (k : ℕ → ℕ)
    (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n))
    (hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (m : ℕ) (t₀ : F),
    IsEulerTorsion.IsFamilyOf f e ∧
    f.IsTorsion hp.toMultiplicative φ ε ord t₀ ∧
    (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n (p.comp (f.lift n (ord n j)))) ∧
    (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (hR n j) (hS n j)) ∧
    ω.IsPositive hS ∧
    (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
    t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀

/-- The element `t` of the field `F` is a value of Turaev's torsion `τ^φ(X, e, ω)` of the
combinatorial Euler structure `e` and the homology orientation `ω` of the finite CW complex `X`,
for the ring homomorphism `φ : ℤ[H₁(X)] → F`: for some maximal abelian covering `p : E → X`,
some fundamental family of cells in `E` that represents `e`, some order and orientations of its
cells, and some basis of `H_*(X; ℝ)` determining `ω`, the element `t` is the product of the sign
`τ̌₀ = ±1` of the sign-refined torsion of the real cellular chain complex `C_*(X; ℝ)`, based by
the oriented and ordered cells of `X` and by the chosen homology basis, with the torsion of the
complex `C^φ_*(X) = F ⊗_{ℤ[H₁(X)]} C_*(E)`, based by the cells of the family, if this complex is
acyclic; and `t = 0` if it is not acyclic.

See more: standard; turaev-surgery-formula-torsions-sw p.15
Convention: a relation, since the source's construction involves choices; the source's torsion is the value `t`, which the source asserts not to depend on them. No `t` is a value when `X` is not connected, since it then has no maximal abelian covering. -/
def IsEulerTorsion
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E)
    (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E)
    (p : C(E, X)) (hp : IsMaximalAbelianCovering p),
    IsEulerTorsion.OfCovering p hp.1 φ e ω t

end Topology.CWComplex
