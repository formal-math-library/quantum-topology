/-
The induction and restriction functors of a parabolic inclusion of Khovanov–Lauda–Rouquier
algebras.
-/
import Canon.GradedModule.Restriction
import Canon.KLR.Grading
import Canon.KLR.Juxtaposition
import Canon.Lemmas.GradedModule.TensorGrading
import Canon.Lemmas.KLR.ParabolicGrading

/-!
# Induction and restriction along a parabolic inclusion

The tensor product `R(ν) ⊗ R(ν')` of two Khovanov–Lauda–Rouquier algebras is graded by the
total degree, and the parabolic inclusion `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` is a
homomorphism of graded rings that need not preserve the unit. The functors `Ind_{ν,ν'}` and
`Res_{ν,ν'}` are the induction and the restriction of graded modules along it.

## Main definitions

* `KLRAlgebra.parabolicInd c Q ν ν'`: the functor `Ind_{ν,ν'}`.
* `KLRAlgebra.parabolicRes c Q ν ν'`: the functor `Res_{ν,ν'}`.
-/

universe u v

open CategoryTheory
open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (ν ν' : Multiset I)

/-- The induction functor `Ind_{ν,ν'}` from the graded modules over `R(ν) ⊗ R(ν')` to the
graded modules over `R(ν + ν')`: the induction along the parabolic inclusion `ι_{ν,ν'}`, which
sends a module `M` to `R(ν + ν') ⊗ M`, the tensor product over `R(ν) ⊗ R(ν')`, on which
`R(ν + ν')` acts on the left factor and in which the class of `b ⊗ m` has degree `i + j` when
`b` has degree `i` and `m` has degree `j`.

See more: khovanov-lauda-i p.32
See more: khovanov-lauda-i p.31
See more: khovanov-lauda-i p.31
Convention: modules are graded left modules, not required to be finitely generated; the tensor product of `R(ν)` and `R(ν')` over the ground ring is graded by the total degree; the functor does not shift the grading; the ground ring is any commutative ring and `Q` any homogeneous matrix, which is wider than the source. -/
noncomputable def parabolicInd :
    GradedModuleCatB (Submodule.tensorGrading (grading c Q ν) (grading c Q ν')) ⥤
      GradedModuleCatB (grading c Q (ν + ν')) :=
  GradedModuleCatB.induce
    (juxt Q ν ν' : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙ+* KLRAlgebra Q (ν + ν'))
    fun _ _ ht => juxt_mem_tensorGrading c Q ν ν' ht

/-- The restriction functor `Res_{ν,ν'}` from the graded modules over `R(ν + ν')` to the
graded modules over `R(ν) ⊗ R(ν')`: the restriction along the parabolic inclusion `ι_{ν,ν'}`,
which sends a module `N` to `e N` for the idempotent `e = ι_{ν,ν'}(1)`, with the degrees of
`N`, an element `t` of `R(ν) ⊗ R(ν')` acting as `ι_{ν,ν'}(t)`. It is right adjoint to
`Ind_{ν,ν'}`.

See more: khovanov-lauda-i p.32
See more: khovanov-lauda-i p.31
See more: khovanov-lauda-i p.31
Convention: modules are graded left modules, not required to be finitely generated; the tensor product of `R(ν)` and `R(ν')` over the ground ring is graded by the total degree; the functor does not shift the grading; the ground ring is any commutative ring and `Q` any homogeneous matrix, which is wider than the source. -/
noncomputable def parabolicRes :
    GradedModuleCatB (grading c Q (ν + ν')) ⥤
      GradedModuleCatB (Submodule.tensorGrading (grading c Q ν) (grading c Q ν')) :=
  GradedModuleCatB.restrict
    (juxt Q ν ν' : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙ+* KLRAlgebra Q (ν + ν'))
    fun _ _ ht => juxt_mem_tensorGrading c Q ν ν' ht

end KLRAlgebra
