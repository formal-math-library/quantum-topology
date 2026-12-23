/-
The intersection pairing of a closed oriented surface, on its first integral homology.
-/
import Canon.Bordism.Lagrangian
import Canon.Bordism.PoincareDual

/-!
# The intersection pairing of a closed oriented surface

Two closed curves on an oriented surface have an algebraic intersection number, which depends
only on their homology classes: this is the intersection pairing of the first integral homology
of the surface.  It is skew-symmetric, and for a closed surface it is unimodular.  With it the
first homology of a closed oriented surface of genus `g` is the standard symplectic lattice of
rank `2g`, on which the mapping class group acts; marked surfaces in the sense of Walker and of
Andersen and Ueno carry a Lagrangian subgroup for it.

The intersection number of two homology classes is taken through Poincaré duality: it is the
cup product of the two cohomology classes dual to them, evaluated on the fundamental class.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsIntersectionPairing S ω`: the bilinear form `ω` on
  `H₁(S; ℤ)` is the intersection pairing of the closed oriented surface `S`.
-/

open CategoryTheory AlgebraicTopology

namespace BordismB

/-- The integral bilinear form `ω` on the first integral homology of the closed oriented surface
`S` is the **intersection pairing** of `S`: its value on two classes `c` and `d` is their
algebraic intersection number `c · d`, for the orientation of `S`.  The intersection number is
taken through Poincaré duality: `c` and `d` are the Poincaré duals of two classes `a` and `b` of
the first integral cohomology, and `c · d = ⟨a ∪ b, [S]⟩`, the cup product of `a` and `b`
evaluated on the fundamental class given by the orientation.

The number `⟨a ∪ b, [S]⟩` is the value of `a` on `d`, and it depends on `a` and `b` through `c`
and `d` only, so that a surface has at most one intersection pairing.  On the torus `ℝ² / ℤ²`
the two circles, in this order, have the intersection number `1`.

See more: andersen-ueno-rt-from-cft p.4
Convention: the algebraic intersection number of two homology classes is the cup product, on the fundamental class, of the cohomology classes Poincaré dual to them; a relation: `ω` is the intersection pairing, and a surface has at most one; the surface may be disconnected or empty, the source taking a surface of genus `g`. -/
def ClosedOrientedManifold.IsIntersectionPairing (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier))) : Prop :=
  ∃ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
    S.IsCupPairing (p := 1) (q := 1) ℤ β ∧
      ∀ c d, ∃ a b, S.IsPoincareDual (q := 1) (p := 1) a c ∧
        S.IsPoincareDual (q := 1) (p := 1) b d ∧ ω c d = β a b

end BordismB
