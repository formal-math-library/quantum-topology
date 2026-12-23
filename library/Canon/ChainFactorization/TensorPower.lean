import Canon.Algebra.Homology.TensorProduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Tensor powers of chain complexes and of their homology

The state space of a field theory at `C` circles is compared with the `C`-fold tensor power of a
complex, and its homology with the tensor power of a graded module.

## Main definitions

* `ChainFactorization.chainTensorPower`: the tensor powers of a chain complex.
* `ChainFactorization.homologyComplex`: the homology as a complex with zero differential.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable {K : Type u} [CommRing K]

/-- The `n`-fold tensor power of a chain complex of `K`-modules, with the differential given by
the Koszul rule: the power zero is `K` in degree zero and the power `n + 1` is `X` tensored with
the power `n`.

See more: costello-tcft-calabi-yau p.8
Convention: the power is bracketed to the right and ends in the unit; its index set is `0, …, n - 1` in place of a finite set, which changes it only by a canonical isomorphism. -/
def chainTensorPower (X : ChainComplex (ModuleCat.{u} K) ℤ) :
    ℕ → ChainComplex (ModuleCat.{u} K) ℤ
  | 0 => HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ)
  | n + 1 => HomologicalComplex.tensorObj X (chainTensorPower X n)

/-- The homology `H_*(X)` of a complex as a graded module, put as a complex with differential
zero: its module in degree `n` is the homology of `X` in degree `n`.

See more: costello-tcft-calabi-yau p.21 -/
def homologyComplex (X : ChainComplex (ModuleCat.{u} K) ℤ) : ChainComplex (ModuleCat.{u} K) ℤ :=
  ChainComplex.of (fun n => X.homology n) (fun _ => 0) fun _ => Limits.zero_comp

end ChainFactorization
