/-
The basic line bundle on the moduli stack of bundles.
-/
import Canon.ClassicalLanglands.BunDeterminant
import Canon.ClassicalLanglands.Representation.Weight
import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lie.Complexification
import Canon.Lie.RootLength
import Canon.StatementNotions.AmpleGeneratorProduct
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# The basic line bundle

The stack of bundles of a simple simply connected group on a curve has a basic line bundle, the
ample generator of its group of line bundles. A representation `V` of the group has a trace form on
the Lie algebra, and a line bundle on the stack, the inverse of its normalised determinant of
cohomology. It is a theorem that this is the power of the basic line bundle by the ratio of the
trace form to the basic form.

## Main definitions

* `FDComod.traceForm V`: the trace form of a representation.
* `ClassicalLanglands.Bun.IsBasicLineBundle C b L`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace FDComod

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

attribute [local instance] LieRing.ofAssociativeRing

/-- The **trace form** `(ξ, η) ↦ tr (ξ_V η_V)` of a representation `V` of an affine group on
its Lie algebra, that of the differential of `V`. For the representation with matrix coefficients
`cᵢⱼ` it is the trace of the product of the matrices `ξ(cᵢⱼ)` and `η(cᵢⱼ)`
(`BundleQuotient.traceForm_ofMatrix`).

See more: standard textbooks -/
def traceForm (V : FDComod.{u, u} k H) :
    LinearMap.BilinForm k (HopfAlgebra.PointDerivation k H) :=
  letI := LieRingModule.compLieHom V (HopfAlgebra.PointDerivation.differential V)
  letI := LieModule.compLieHom V (HopfAlgebra.PointDerivation.differential V)
  LieModule.traceForm k (HopfAlgebra.PointDerivation k H) V

end FDComod

namespace ClassicalLanglands.Bun

/-- The module `L` on the stack `Bun_G` of `G`-bundles on the smooth projective complex curve `C` is
a **basic line bundle**, or `O(1)`. For simple `G` it is the line bundle to which the ample
generator of the affine Grassmannian `Gr_{G,x}` descends: `L` is basic if and only if its inverse
image under the map `Gr_{G,x} ⟶ Bun_G` is that generator
(`ClassicalLanglands.CurveGrassmannian.isBasicLineBundle_iff_nonempty_pullback_iso`). Equivalently,
`L` generates the group of line bundles on `Bun_G` and is ample on `Gr_{G,x}`
(`ClassicalLanglands.Bun.isBasicLineBundle_iff_isAmple_pointGrassmannian`).

Here `G = Spec H` is the complexification of a simply connected compact group `K`. For a product of
simple groups `L` is the external product of ample generators over the factors. With it goes `b`,
the basic form on the Lie algebra: the invariant form in which long roots have square length `2`.
For simple `G` these are the line bundles that generate all others on `Bun_G` and are ample on the
affine Grassmannian of a point (`ClassicalLanglands.Bun.isBasicLineBundle_iff_isAmple_pullback`).

See more: zhu-intro-affine-grassmannians p.51 ; standard (Beauville–Laszlo; Kumar–Narasimhan–Ramanathan; Laszlo–Sorger, determinant bundles and the Dynkin index)
Convention: the page takes `G` simple, over any algebraically closed field; here the field is `ℂ`, and `G` may have several simple factors. `K` is given by unitary matrices, as every compact Lie group is up to isomorphism. `b` is determined by `G`; that determinant bundles are powers of `L` by minus Dynkin indices is a theorem. -/
def IsBasicLineBundle {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    (C : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve C.hom]
    (b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ H))
    (L : StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))) :
    Prop :=
  StatementNotions.IsProductOfAmpleGenerators L ∧
    (∃ T : LieSubalgebra ℂ (HopfAlgebra.PointDerivation ℂ H), T.IsLongRootNormalized b) ∧
    ∃ (n : ℕ) (K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (ι : K →* WithConv (H →ₐ[ℂ] ℂ)),
      CompactSpace K ∧ SimplyConnectedSpace K ∧ HopfAlgebra.IsComplexification ι

end ClassicalLanglands.Bun

end
