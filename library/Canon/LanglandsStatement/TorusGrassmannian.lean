import Canon.ClassicalLanglands.LoopQuotientSheaf
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The discrete points of the affine Grassmannian of a torus

A locally constant map from `Spec R` to the cocharacters of a torus gives a point of `Gr_T` with
values in `R`: the point that is `t^λ` wherever the map is `λ`.

## Main definitions

* `LanglandsStatement.TorusGrassmannianAt`: the points of `Gr_T` with values in an algebra.
* `LanglandsStatement.IsCocharacterValued`: a point of `Gr_T` is given by such a map.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement

/-- The points of the affine Grassmannian `Gr_T = LT/L⁺T` of the torus with character lattice `M`
with values in a `k`-algebra `R`.

See more: zhu-intro-affine-grassmannians p.14
Convention: the quotient is the fppf sheaf of cosets. -/
def TorusGrassmannianAt (k : Type u) [Field k] (M : Type u) [AddCommGroup M]
    (R : CommAlgCat.{u} k) : Type (u + 1) :=
  (loopQuotient k (AddMonoidAlgebra k M)).obj R

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R : CommAlgCat.{u} k}

/-- The point `y` of `Gr_T` with values in `R`, `T` the torus with character lattice `M`, is the
point of the disjoint union of the points `t^λ` given by the locally constant map `l`: on every
basic open of `Spec R` on which `l` has the value `λ` it is `t^λ`.

See more: zhu-intro-affine-grassmannians p.64
Convention: the points of the disjoint union of copies of `Spec k` indexed by a set are the locally constant maps to that set. -/
def IsCocharacterValued (y : TorusGrassmannianAt k M R)
    (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) : Prop :=
  ∀ (f : R) (lam : M →+ ℤ), (∀ p : PrimeSpectrum R, f ∉ p.asIdeal → l p = lam) →
    (loopQuotient k (AddMonoidAlgebra k M)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))) y =
      (loopQuotient k (AddMonoidAlgebra k M)).map
        (CommAlgCat.ofHom (Algebra.ofId k (Localization.Away f)))
        (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
          (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
            (AddMonoidAlgebra.mapDomainBialgHom k lam)))

end LanglandsStatement
