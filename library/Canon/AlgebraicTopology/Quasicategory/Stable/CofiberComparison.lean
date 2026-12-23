import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare

/-!
# The map out of a cofibre given by a square

A square `F` with corners `a`, `b`, `0`, `c` is a pair of maps `a ⟶ b ⟶ c` together with a
null-homotopy of the composite. It induces a map from the cofibre of `a ⟶ b` to `c`. This map
depends on the null-homotopy and not only on the two maps: for `b = 0` the square is a map
`Σ a ⟶ c`, and the two maps carry no information.

## Main definitions

* `ComplementaryLemmas.IsNullHomotopy`: the square `F` is a null-homotopy of the composite of two maps.
* `ComplementaryLemmas.IsCofiberComparison`: the edge `s` is the map out of the cofibre given by `F`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable (X : SSet.{u})

/-- The square `F` is **a null-homotopy of the composite** of the maps `f : a ⟶ b` and `g : b ⟶ c`:
its upper side is `f`, its right side is `g`, and its lower left corner is a zero object. -/
def IsNullHomotopy (F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌) {a b c : X _⦋0⦌} (f : Edge a b)
    (g : Edge b c) : Prop :=
  ((unitSquareEdge 0 0 1 0).map (homOfVertex F)).edge = f.edge ∧
    ((unitSquareEdge 1 0 1 1).map (homOfVertex F)).edge = g.edge ∧
    IsZeroVertex X (squareCorner X F 0 1)

/-- The edge `s` is **the map out of the cofibre** of the upper side of the square `F` which `F`
induces: there are a pushout square `P` with zero lower left corner and a map of squares `P ⟶ F`
which is invertible at the three corners other than `(1, 1)` and is `s` at `(1, 1)`.

The lower left corner of `F` is then zero as well. The edge `s` is determined up to equivalence,
since a map between pushout squares is determined by its values at the three other corners.
We state this for every simplicial set `X`; it is meant for ∞-categories. -/
def IsCofiberComparison (F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌) (s : X _⦋1⦌) : Prop :=
  ∃ (P : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌) (t : Edge P F), IsCoexactTriangle X P ∧
    (∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) →
      IsEquivalenceEdge ((evalAt X (unitSquareVertex i j)).app _ t.edge)) ∧
    (evalAt X (unitSquareVertex 1 1)).app _ t.edge = s

end ComplementaryLemmas
