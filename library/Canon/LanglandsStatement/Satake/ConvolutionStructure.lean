import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Intersection cohomology objects and the convolution product

The Satake category is monoidal for the convolution `A ⋆ B = m_! (A ⊠~ B)`, and its simple objects
are the objects `IC_l`.  In place of the source's perverse sheaves its objects are systems of
holonomic D-modules on the ambient varieties of a lattice model.

## Main definitions

* `MatrixRealisation.IsIntersectionCohomologySystem`: the objects `IC_l`.
* `MatrixRealisation.IsSumOfIntersectionCohomology`: finite sums of such objects.
* `MatrixRealisation.IsConvolutionProduct`: the product is that of convolution.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient_prod SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- An object of the Satake category is `IC_l` when from some level on its members are.  The
cocharacter `l` is any; the source's is dominant.

See more: zhu-intro-affine-grassmannians p.58 -/
def IsIntersectionCohomologySystem (l : X →+ ℤ) : ObjectProperty (ρ.SatakeCategory P) :=
  fun A => ∃ m, ∀ n, m ≤ n → ρ.IsIntersectionCohomology P n l (StableSystem.obj A.obj n)

/-- An object of the Satake category is a finite direct sum of objects `IC_l`, `l` dominant.

See more: zhu-intro-affine-grassmannians p.58 -/
def IsSumOfIntersectionCohomology : ObjectProperty (ρ.SatakeCategory P) :=
  fun A => ∃ (r : ℕ) (l : Fin r → X →+ ℤ) (B : Fin r → ρ.SatakeCategory P),
    (∀ i, P.IsDominant (l i) ∧ ρ.IsIntersectionCohomologySystem P (l i) (B i)) ∧
      ∃ b : Bicone B, b.pt = A ∧ Nonempty b.IsBilimit

/-- The product `T` of objects of the Satake category is the **convolution product** `⋆`: it is the
tensor product of the monoidal category, and this is the Satake category with convolution.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60
Convention: perverse sheaves are read as holonomic D-modules on the windows of a lattice model; the associativity of the threefold product is expressed on the torsors of loops, where the pullback of `A ⋆ B` pairs universally with the lifts of `A` and `B`; a test of a given monoidal structure and product `T`. -/
def IsConvolutionProduct [M : MonoidalCategory (ρ.SatakeCategory P)]
    (T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P) : Prop :=
  (∃ c : ρ.ConvolutionStructure P, c.toMonoidalCategory = M) ∧ ∀ A B, T A B = A ⊗ B

end LanglandsStatement.MatrixRealisation

end
