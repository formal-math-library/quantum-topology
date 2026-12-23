import Canon.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Weak homotopy equivalences of simplicial sets

The weak equivalences of the Kan–Quillen model structure, in the form that needs neither
homotopy groups nor geometric realisation: a map `f : X ⟶ Y` of simplicial sets is a weak
homotopy equivalence when, for every Kan complex `W`, precomposition with `f` is a bijection
from the homotopy classes of maps `Y ⟶ W` to the homotopy classes of maps `X ⟶ W`.

## Main definitions

* `HigherCat.IsWeakEquivalence f`: `f` is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {X Y : SSet.{u}}

/-- A map `f : X ⟶ Y` of simplicial sets is a weak homotopy equivalence (a weak equivalence
of the Kan–Quillen model structure) when, for every Kan complex `W`, precomposition with `f`
is a bijection `[Y, W] → [X, W]` between sets of homotopy classes of maps.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.73.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.4(iv), 5.1.2(ii); Lurie, Kerodon
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.93.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
5.1.2(ii); Theorem 5.1.10
Convention: the test objects `W` are the Kan complexes of the universe of `X` and `Y`. -/
def IsWeakEquivalence (f : X ⟶ Y) : Prop :=
  ∀ (W : SSet.{u}) [SSet.KanComplex W], Function.Bijective (HomotopyClass.precomp f W)

end HigherCat
