import Canon.Lemmas.RefinedNotions.SatakeTorus.ConvolutionExists

/-!
# Convolution on the Satake category of a torus

The `L⁺T`-equivariant holonomic D-modules with finite support on the affine Grassmannian
`Gr_T = LT/L⁺T` of a torus form a monoidal category under convolution, the direct image of the
twisted external product along the convolution map.  Its simple objects are the delta modules at the
rational points.

## Main definitions

* `RefinedNotions.TorusDModule.convolutionMonoidal`: convolution as a monoidal structure.
* `RefinedNotions.TorusDModule.delta`: the delta module at a rational point.
* `RefinedNotions.TorusDModule.deRhamCohomology`: de Rham cohomology.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open StatementNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

open scoped Classical

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (M : Type u) [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The convolution of equivariant D-modules with the monoidal structure that is carried over from
the convolution of stalks at the rational points. -/
def stalksConvolution : ConvolutionStructure k M :=
  SatakeTorus.withMonoidal _ (SatakeTorus.exists_convolutionStructure k M).choose_spec

/-- **Convolution** on the category of equivariant D-modules on the affine Grassmannian of a torus,
constructed as a monoidal structure: the product is `A ⋆ B = m_!(A ⊠̃ B)`, and the associativity
constraint identifies `(a ⋆ b) ⋆ c` with `a ⋆ (b ⋆ c)`.  The value of `A ⋆ B` at a rational point
`y` is the sum of the `A_a ⊗ B_b` over the pairs with `a + b = y`.  With it these D-modules are the
**Satake category** of the torus.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60
Convention: the group is a torus, and D-modules in degree zero stand for the source's equivariant perverse ℓ-adic sheaves, as it allows in characteristic zero (p. 57). -/
@[instance_reducible]
def convolutionMonoidal : MonoidalCategory (TorusDModule k M) :=
  (stalksConvolution k M).toMonoidalCategory

/-- Convolution with products `A ⋆ B = m_!(A ⊠̃ B)` such that the constraint of fusion takes
`a ⋆ b` to `b ⋆ a`. -/
def convolution : ConvolutionStructure k M where
  toMonoidalCategory := (stalksConvolution k M).toMonoidalCategory
  product := (SatakeTorus.exists_products k M).choose
  natural := (SatakeTorus.exists_products k M).choose_spec.1
  mul_assoc := (SatakeTorus.exists_products k M).choose_spec.2.1

variable {k M}

/-- The **delta module** at a rational point `y` of the affine Grassmannian of a torus: the
equivariant D-module whose value at `y` is the field `k` and which is zero at every other rational
point.

See more: zhu-intro-affine-grassmannians p.64 -/
def delta (y : TorusGrassmannianPoints k M) : TorusDModule k M :=
  TorusDModule.ofFamily ⟨(GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k)),
    TorusSatakeCat.isTorusSatakeFamily_single y⟩

variable (k M) in
/-- **De Rham cohomology** of the equivariant D-modules on the affine Grassmannian of a torus: the
direct image to the point (`RefinedNotions.TorusDModule.deRhamDirectImage`).  For a D-module in degree
zero with finite support it is the sum of the values at the rational points, in degree zero.

See more: zhu-intro-affine-grassmannians p.64
Convention: the source's hypercohomology, for D-modules: as the reduced Grassmannian is discrete, a D-module in degree zero with finite support has it in degree zero only, as the sum of its values. -/
def deRhamCohomology : TorusDModule k M ⥤ ModuleCat.{u} k where
  obj A := ∐ fun y : TorusGrassmannianPoints k M => (TorusDModule.fibre y).obj A
  map φ := Limits.Sigma.map fun y => (TorusDModule.fibre y).map φ

end RefinedNotions.TorusDModule

end
