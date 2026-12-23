/-
Reidemeister torsion of a finite CW complex with respect to a ring homomorphism of the group ring
of a regular covering.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.EulerStructure.FundamentalFamily
import Canon.Algebra.ExtendScalars
import Canon.Torsion.Acyclic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Reidemeister torsion of a CW complex

Let `X` be a finite CW complex and `p : E → X` a regular covering with group of covering
transformations `G`, for instance the universal covering with `G` the fundamental group of `X`,
or the maximal abelian covering with `G = H₁(X)`.  The cellular chain complex `C_*(E)` of `E`,
with the CW structure lifted from `X`, is a complex of free modules over the group ring `ℤ[G]`:
lifts to `E` of the cells of `X`, one for each cell, form a basis.  A ring homomorphism
`φ : ℤ[G] → F` to a field gives the complex `F ⊗_φ C_*(E)` of vector spaces over `F` with the
induced basis.  Its torsion, if the complex is acyclic, and `0` otherwise, is the Reidemeister
torsion of `X` with respect to `φ`.  It depends on the lifts, the orientations and the order of
the cells, but only up to a sign and a factor `φ(g)`, `g ∈ G`.

Here `X` is a space with a CW structure in the sense of Mathlib (`Topology.CWComplex` on
`Set.univ`), the covering is given as in Mathlib by an action of `G` on `E` for which `p` is a
quotient covering map, and `C_*(E)` is `Topology.CWComplex.coveringCellularChainComplex`.

## Main definitions

* `Topology.CWComplex.twistedCellularChainComplex hp φ`: the complex `F ⊗_φ C_*(E)`.
* `Topology.CWComplex.FundamentalFamily.IsTorsion`: the torsion of `F ⊗_φ C_*(E)` with the
  basis given by a fundamental family of cells with chosen orientations and order.
* `Topology.CWComplex.IsReidemeisterTorsion hp φ τ`: `τ` is a Reidemeister torsion of `X` with
  respect to `φ`.
-/

open CategoryTheory

universe u v w

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- The chain complex `F ⊗_φ C_*(E)` over a field `F`, for a regular covering `p : E → X` of a
CW complex `X` with group of covering transformations `G`, and a ring homomorphism
`φ : ℤ[G] → F`: the cellular chain complex `C_*(E)` of the covering, a complex of modules over
the group ring `ℤ[G]` with `g` acting through the covering transformation `e ↦ g • e`,
tensored over `ℤ[G]` with `F`, a right module over `ℤ[G]` through `φ`.  For the universal
covering, `G` is the fundamental group of `X`; for the maximal abelian covering, `G = H₁(X)`.

See more: turaev-surgery-formula-torsions-sw p.15
See more: friedl-vidussi-survey-twisted-alexander p.3
Convention: stated for every regular covering with group `G`; Turaev's is the maximal abelian one, `G = H₁(X)`, Friedl and Vidussi's the universal one. The group ring acts on `F` by `a ⊗ (g c) = (a φ(g)) ⊗ c`, as in Turaev; Friedl and Vidussi let `g` act through its inverse, giving `φ(g⁻¹)`. -/
noncomputable def twistedCellularChainComplex (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) : ChainComplex (ModuleCat.{max v u} F) ℕ :=
  ExtendScalars.complex φ (coveringCellularChainComplex hp)

/-- The vector `1 ⊗ (± ẽ)` of `F ⊗_φ C_n(E)` given by the cell `ẽ` of a fundamental family `f`
over the `n`-cell `i` of `X`, with the orientation of the characteristic map if the sign
`o n i` is `1` and the opposite orientation if it is `-1`.  A lift of a characteristic map
meets the conditions of `Topology.RelCWComplex.cellClass`, whose default value `0` does not
occur here. -/
noncomputable def FundamentalFamily.twistedCellClass (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    (twistedCellularChainComplex hp φ).X n :=
  haveI := hp.toContinuousConstSMul
  ExtendScalars.mk _
    (o n i • RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n i))

/-- `t` is the torsion of the complex `F ⊗_φ C_*(E)` with the basis given by a fundamental
family `f` of cells of the covering space `E`, oriented by the signs `o` and ordered by the
numberings `ord n` of the `n`-cells of `X`: the vectors `1 ⊗ (± ẽ)`, for `ẽ` in the family,
form a basis of `F ⊗_φ C_*(E)` in every degree, and `t` is the torsion
`Torsion.acyclicTorsion` of this based complex: the torsion of the based acyclic complex if the
complex is acyclic, and `0` if it is not.

See more: turaev-surgery-formula-torsions-sw p.15
See more: friedl-vidussi-survey-twisted-alexander p.3
Convention: stated for every regular covering with group `G`; Turaev's is the maximal abelian one, Friedl and Vidussi's the universal one, in rank one. A complex that is not acyclic has torsion `0`, as in both sources; so has, by default, one with cells in infinitely many dimensions, outside the sources. -/
def FundamentalFamily.IsTorsion (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (t : F) : Prop :=
  ∃ c : ∀ n, Module.Basis (Fin (k n)) F ((twistedCellularChainComplex hp φ).X n),
    (∀ n j, c n j = f.twistedCellClass hp φ o n (ord n j)) ∧
      t = Torsion.acyclicTorsion (twistedCellularChainComplex hp φ) c

/-- `τ` is a Reidemeister torsion of the finite CW complex `X` with respect to the ring
homomorphism `φ : ℤ[G] → F` to a field, where `G` is the group of covering transformations of a
regular covering `p : E → X`: it is the torsion of the based complex `F ⊗_φ C_*(E)` for some
choice of a fundamental family of cells in `E` (one lift of every cell of `X`), of
orientations, and of an order of the cells.  The torsion is `0` when the complex is not
acyclic.  Two Reidemeister torsions differ by a sign and a factor `φ(g)`, `g ∈ G`.

See more: turaev-surgery-formula-torsions-sw p.15
See more: friedl-vidussi-survey-twisted-alexander p.3
Convention: stated for every regular covering with group `G`; Turaev's is the maximal abelian one, Friedl and Vidussi's the universal one, in the case `k = 1` of their representation `α`, with `α(g) = φ(g⁻¹)`. A based complex `F → F` with differential `a` has torsion `a⁻¹`, and `a ⊗ (g c) = (a φ(g)) ⊗ c`. -/
def IsReidemeisterTorsion [Finite (Set.univ : Set X)] (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (τ : F) : Prop :=
  ∃ (f : FundamentalFamily p) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (k : ℕ → ℕ)
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n), f.IsTorsion hp φ o ord τ

end Topology.CWComplex
