import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare

/-!
# Suspension squares, loop squares and the shift functors

A square in a simplicial set `C` is a vertex of `Fun(Δ¹ × Δ¹, C)`. We read the first factor from
left to right and the second one downwards, so `(1, 0)` is the upper right corner and `(0, 1)` the
lower left one. A square is cut by its diagonal into the triangle through `(0, 1)` and the
triangle through `(1, 0)`; these two `2`-simplices are the data on which `SSet.IsPushoutSquare`
and `SSet.IsPullbackSquare` are stated.

## Main definitions

* `SSet.IsCoexactTriangle`, `SSet.IsExactTriangle`: pushout, resp. pullback, squares with a zero
  object in the lower left corner.
* `SSet.suspensionDiagrams`, `SSet.loopDiagrams`: the full simplicial subsets `C_Σ` and `C_Ω` of
  `Fun(Δ¹ × Δ¹, C)` on those coexact, resp. exact, triangles that are also zero at the upper
  right.
* `SSet.AreShiftFunctors`: the suspension and loop functors `Σ = [1]`, `Ω = [-1]`, as sections
  of evaluation on `C_Σ` and `C_Ω` followed by evaluation at the opposite corner.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

variable (C : SSet.{u})

/-- The object of `C` at the corner `(i, j)` of a square `F`. -/
abbrev squareCorner (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) (i j : Fin 2) : C _⦋0⦌ :=
  (homOfVertex F).app _ (unitSquareVertex i j)

/-- A **coexact triangle** of `C`: a square which is a pushout and has a zero object as its lower
left corner `(0, 1)`.
We state this for every simplicial set `C`. -/
def IsCoexactTriangle (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) : Prop :=
  IsZeroVertex C (squareCorner C F 0 1) ∧
    IsPushoutSquare ((unitSquareTriangle 0 1).map (homOfVertex F))
      ((unitSquareTriangle 1 0).map (homOfVertex F))

/-- An **exact triangle** of `C`: a square which is a pullback and has a zero object as its lower
left corner `(0, 1)`.
We state this for every simplicial set `C`. -/
def IsExactTriangle (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) : Prop :=
  IsZeroVertex C (squareCorner C F 0 1) ∧
    IsPullbackSquare ((unitSquareTriangle 0 1).map (homOfVertex F))
      ((unitSquareTriangle 1 0).map (homOfVertex F))

/-- The simplicial set `C_Σ`: the full simplicial subset of `Fun(Δ¹ × Δ¹, C)` whose vertices are
the coexact triangles with a zero object also at the upper right corner `(1, 0)`. Its vertices are
thus the pushout squares on spans `0 ⟵ x ⟶ 0'`. In a quasicategory with a zero object and pushouts,
evaluation at the upper left corner is an acyclic fibration from it onto `C`, so these squares are
determined by that corner up to a contractible choice
(`InfinityCat.hasLiftingProperty_suspensionFirstCorner`).

See more: groth-short-course p.60
See more: groth-short-course p.60
Convention: defined for every simplicial set C; the source's regime is a pointed, finitely complete and finitely cocomplete quasi-category. -/
def suspensionDiagrams : ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)

/-- The simplicial set `C_Ω`: the full simplicial subset of `Fun(Δ¹ × Δ¹, C)` whose vertices are
the exact triangles with a zero object also at the upper right corner `(1, 0)`. Its vertices are
thus the pullback squares on cospans `0 ⟶ y ⟵ 0'`. In a quasicategory with a zero object and fibre
products, evaluation at the lower right corner is an acyclic fibration from it onto `C`, so these
squares are determined by that corner
(`InfinityCat.hasLiftingProperty_loopLastCorner_of_hasColimitsOfShape`).

See more: groth-short-course p.60
See more: groth-short-course p.60
Convention: defined for every simplicial set C; the source's regime is a pointed, finitely complete and finitely cocomplete quasi-category. -/
def loopDiagrams : ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsExactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)

/-- The endomorphisms `S` and `L` of `C` are the **shift functors** `Σ = [1]` and `Ω = [-1]`.
`S` sends `c` to the last corner of a pushout square `c → 0, c → 0'` which depends functorially on
`c`: a map `C ⟶ C_Σ` is followed by evaluation at `(1, 1)`, and evaluation at `(0, 0)` takes it
back to the identity. `L` sends `c` to the first corner of a pullback square `0 → c, 0' → c`,
functorially in `c`, in the same way.

See more: gaitsgory-rozenblyum-vol1 p.87
See more: gaitsgory-rozenblyum-vol1 p.87
Convention: a value of either functor is any object with the universal square, chosen functorially; stated for every simplicial set C, the source's C being a stable ∞-category. -/
def AreShiftFunctors (S L : C ⟶ C) : Prop :=
  (∃ s : C ⟶ (suspensionDiagrams C : SSet.{u}),
    s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C ∧
      s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1) = S) ∧
  ∃ l : C ⟶ (loopDiagrams C : SSet.{u}),
    l ≫ (loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1) = 𝟙 C ∧
      l ≫ (loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = L

end SSet
