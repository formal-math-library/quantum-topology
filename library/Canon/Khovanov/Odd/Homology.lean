/-
The odd Khovanov complex and its homology.
-/
import Canon.Khovanov.Odd.ChainGroup
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Odd Khovanov homology

The differential on the chains `OddKhovanov.ChainGroup` of a diagram is the sum of the edge
maps, each with its sign, and it respects the bigrading by height and quantum degree.  Homology
is taken bidegree by bidegree, as cycles modulo boundaries.

## Main definitions

* `OddKhovanov.chainPiece R D o i j`: the chains of one bidegree.
* `OddKhovanov.differential R a ε`: the differential for the arrows `a` and the signs `ε`.
* `OddKhovanov.homology R D o a ε i j`: cycles modulo boundaries in one bidegree, which is
  odd Khovanov homology for an edge assignment `ε`.
-/

noncomputable section

namespace OddKhovanov

open Diagram

universe u

/-- The map of an edge as an endomorphism of the chain group: it takes the component at the
source, applies the edge map and puts the result at the target. -/
def edgeHom (R : Type u) [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    ChainGroup R D →ₗ[R] ChainGroup R D :=
  LinearMap.single R (CircleExterior R D) e.target ∘ₗ edgeMap R a e ∘ₗ LinearMap.proj e.source

/-- The differential `∂_ε` of the odd Khovanov complex for the arrows `a` and the signs `ε` on
the edges: the sum over the edges `e` of the cube of `ε e` times the map of `e`.  It acts on the
chain group `C(D)` and squares to zero when the signs make every square face anticommute, as
an assignment of type X or Y does.

See more: ors-odd-khovanov-homology p.6
Convention: total in `ε`; for signs that do not make every square face anticommute, which are outside the source's domain, the value is the same signed sum. -/
def differential (R : Type u) [CommRing R] {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) :
    ChainGroup R D →ₗ[R] ChainGroup R D :=
  ∑ e : Edge D, ((ε e : ℤ) : R) • edgeHom R a e

/-- The chains of homological degree `i` and quantum degree `j` of an oriented diagram: at the
vertex `s`, a wedge of `k` circles has homological degree `|s| - n₋` and quantum degree
`#circles - 2 k + |s| + n₊ - 2 n₋`, where `|s|` is the number of 1-resolutions and `n₊`, `n₋`
count the positive and negative crossings.

See more: ors-odd-khovanov-homology p.6
Convention: the differential raises the homological degree by one, and we read the source's `drops` as a likely misprint, given its own grading; `ExteriorAlgebra.exteriorPower` gives the degree `k`. -/
def chainPiece (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ) :
    Submodule R (ChainGroup R D) :=
  Submodule.pi Set.univ fun s =>
    ⨆ (k : ℕ) (_ :
      ((Finset.univ.filter fun c => s c = true).card : ℤ) -
          (Finset.univ.filter fun c => D.sign o c = -1).card = i ∧
        (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c => s c = true).card +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j),
      ⋀[R]^k (D.Circle s →₀ R)

/-- The cycles of bidegree `(i, j)` of the complex of the oriented diagram `(D, o)` with the
arrows `a` and the signs `ε`, with coefficients in `R`, modulo those that are boundaries of chains
of bidegree `(i - 1, j)`.  For signs that make every square face anticommute, in particular for
an edge assignment of type X or Y, this is the homology of the complex: over `ℤ` it is the odd
Khovanov homology `Kh'`, and over another ring the one with coefficients in it.

See more: ors-odd-khovanov-homology p.6
See more: ors-odd-khovanov-homology p.7
Convention: with coefficients in a commutative ring `R`, the homology of the source's complex tensored with `R` (`R = ℤ`: `Kh'`); total in `ε`, and for signs without all square faces anticommuting, outside the source's domain, the value is this subquotient by default, not a homology. -/
def homology (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (i j : ℤ) : Type u :=
  ↥(LinearMap.ker (differential R a ε) ⊓ chainPiece R D o i j) ⧸
    ((chainPiece R D o (i - 1) j).map (differential R a ε)).comap
      (LinearMap.ker (differential R a ε) ⊓ chainPiece R D o i j).subtype
deriving AddCommGroup, Module R

end OddKhovanov
