/-
The identification of the first homology of a surface with the first cohomology of the closure.
-/
import Canon.HomologyCylinder.Closure

/-!
# Inclusion and Poincaré duality on the surface

Let `T` be the closure of a homology cylinder over the surface `Σ`, such as the mapping torus of a
mapping class with a solid torus glued in.  A class of `H¹(T; ℤ)` restricts to the surface, and
Poincaré duality on the surface turns classes of `H¹(Σ; ℤ)` into classes of `H₁(Σ; ℤ)`.

## Main definitions

* `FurtherTheorems.TreeLevel.IsClosureDuality N D`: `D` is this identification of `H₁(Σ; ℤ)` with
  `H¹(T; ℤ)`.
-/

open AlgebraicTopology

namespace FurtherTheorems.TreeLevel

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- The isomorphism `D` of `H₁(Σ; ℤ)` with `H¹(T; ℤ)`, where `T` is the closure of the homology
cylinder `N`, is the **identification by the inclusion of `Σ` in `T` and Poincaré duality on `Σ`**:
the class `D a` restricts on `Σ` to the Poincaré dual of `a`, whose value on a class `h` is the
intersection number `ω(h, a)`.

See more: garoufalidis-levine-tree-level-invariants p.26
Convention: the dual of a takes the value h · a on h, as for the cap product that evaluates cochains on front faces; a homology cylinder and its closure in place of a mapping class and its filled mapping torus. -/
def IsClosureDuality (N : HomologyCylinder S)
    (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
      singularCohomologyB ℤ N.Closure ℤ 1) : Prop :=
  ∃ ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
    S.IsIntersectionForm ω ∧
    ∀ a h, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus h) = ω h a

end FurtherTheorems.TreeLevel
