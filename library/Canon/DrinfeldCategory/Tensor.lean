import Mathlib.Algebra.Lie.TensorProduct
import Canon.Lemmas.DrinfeldCategory.FormalAction
import Canon.Lie.EnvelopingTensorPower

/-!
# Tensor products of topologically free modules of a Lie algebra

For topologically free modules `V[[ℏ]]`, `W[[ℏ]]` of a Lie algebra `g`, the tensor product is
`(V ⊗ W)[[ℏ]]`, on which `g` acts through the coproduct of `U(g)`.  The tensor square of `U(g)`
acts on it factor by factor.

## Main definitions

* `TopologicallyFreeLieModule.act₂`: the action of `U(g) ⊗ U(g)` on `(V ⊗ W)[[ℏ]]`.
* `TopologicallyFreeLieModule.tensorObj`: the tensor product of two modules.
-/

universe u

open CategoryTheory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action of the enveloping algebra of `g` on `V[[ℏ]]`. -/
noncomputable def act (X : TopologicallyFreeLieModule k g) :
    UniversalEnvelopingAlgebra k g →ₐ[k] PowerSeries (Module.End k X.V) :=
  UniversalEnvelopingAlgebra.lift k X.ρ

theorem act_ι (X : TopologicallyFreeLieModule k g) (x : g) :
    X.act (UniversalEnvelopingAlgebra.ι k x) = X.ρ x :=
  UniversalEnvelopingAlgebra.lift_ι_apply k X.ρ x

/-- The two commuting actions of `U(g)` on `(V ⊗ W)[[ℏ]]`: through `V` and through `W`. -/
noncomputable def actLeg₂ (X Y : TopologicallyFreeLieModule k g) :
    Fin 2 → (UniversalEnvelopingAlgebra k g →ₐ[k] PowerSeries (Module.End k (X.V ⊗[k] Y.V))) :=
  ![(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)).comp X.act,
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V)).comp Y.act]

theorem actLeg₂_commute (X Y : TopologicallyFreeLieModule k g) :
    Pairwise fun i j => ∀ a b, Commute (actLeg₂ X Y i a) (actLeg₂ X Y j b) := by
  have key : ∀ a b, Commute (actLeg₂ X Y 0 a) (actLeg₂ X Y 1 b) := fun a b =>
    FormalHom.commute_mapAlgHom_rTensor_lTensor _ _
  intro i j hij a b
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key a b
  · exact (key b a).symm
  · exact absurd rfl hij

/-- The action of `U(g) ⊗ U(g)` on `(V ⊗ W)[[ℏ]]`: the first factor acts on `V` and the second
on `W`. -/
noncomputable def act₂ (X Y : TopologicallyFreeLieModule k g) :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      PowerSeries (Module.End k (X.V ⊗[k] Y.V)) :=
  PiTensorProduct.liftCommute (actLeg₂ X Y) (actLeg₂_commute X Y)

/-- The tensor product of two topologically free `g`-modules `V[[ℏ]]` and `W[[ℏ]]`: the module
`(V ⊗ W)[[ℏ]]` on which `x` in `g` acts through the coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`, that is by
`ρ_V(x) ⊗ 1 + 1 ⊗ ρ_W(x)`.  Modules are given by their `k`-modules of constant terms, so that
the completed tensor product of `V[[ℏ]]` and `W[[ℏ]]` is given by the tensor product over `k`
of the constant terms.

See more: egno-tensor-categories p.44
Convention: the source's tensor product of representations of g, where a acts by ρ_V(a) ⊗ id + id ⊗ ρ_W(a), for topologically free modules over the power series in ℏ over k: a module is given by its k-module of constant terms, and the one given by V ⊗ W is the completed tensor product of those given by V and W. -/
noncomputable def tensorObj (X Y : TopologicallyFreeLieModule k g) :
    TopologicallyFreeLieModule k g :=
  ofFormalAction (X.V ⊗[k] Y.V) ((act₂ X Y).toLieHom.comp (UniversalEnvelopingAlgebra.diag k g _))

theorem tensorObj_ρ (X Y : TopologicallyFreeLieModule k g) :
    (tensorObj X Y).ρ = (act₂ X Y).toLieHom.comp (UniversalEnvelopingAlgebra.diag k g _) :=
  ρ_ofFormalAction _ _

theorem tensorObj_ρ_apply (X Y : TopologicallyFreeLieModule k g) (x : g) :
    (tensorObj X Y).ρ x =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x) +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x) := by
  refine (LieHom.congr_fun (tensorObj_ρ X Y) x).trans ?_
  change act₂ X Y (UniversalEnvelopingAlgebra.diag k g 2 x) = _
  rw [UniversalEnvelopingAlgebra.diag, UniversalEnvelopingAlgebra.legSum_apply,
    Fin.sum_univ_two, map_add, UniversalEnvelopingAlgebra.legι_apply,
    UniversalEnvelopingAlgebra.legι_apply, act₂, PiTensorProduct.liftCommute_single,
    PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)
      (X.act (UniversalEnvelopingAlgebra.ι k x)) +
    PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V)
      (Y.act (UniversalEnvelopingAlgebra.ι k x)) = _
  rw [act_ι, act_ι]

end TopologicallyFreeLieModule
