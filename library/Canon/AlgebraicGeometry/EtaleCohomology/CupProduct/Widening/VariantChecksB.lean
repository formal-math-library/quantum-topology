import Canon.AlgebraicGeometry.Morphisms.FlatEtale
import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.AlgebraicGeometry.EtaleCohomology.CompactSupport
import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.BettiNumber
import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace AlgebraicGeometry.Scheme

/-- Not the library's main version. The coefficient `(r+s-1)!/((r-1)!(s-1)!)` of `H^•(X)′` without the
leading minus, in `ℕ`, `1` if `r = 0` or `s = 0`. -/
def rescaledCupCoeffOld (r s : ℕ) : ℕ :=
  if r = 0 ∨ s = 0 then 1 else (r + s - 1).factorial / ((r - 1).factorial * (s - 1).factorial)

namespace CupProductSanity

/-- As it stood:
`(r+s-1)!/((r-1)!(s-1)!)` at `(1,1)`, `(2,1)`, `(2,2)`, `(3,2)`: `1, 2, 6, 12`.
Fails for the binomial `(r+s)!/(r!s!)` or for `(r+s)!/((r-1)!(s-1)!)`. -/
theorem rescaledCupCoeff_values_old :
    rescaledCupCoeffOld 1 1 = 1 ∧ rescaledCupCoeffOld 2 1 = 2 ∧ rescaledCupCoeffOld 2 2 = 6 ∧
      rescaledCupCoeffOld 3 2 = 12 := by
  decide

end CupProductSanity

end AlgebraicGeometry.Scheme
