/-
The values of 2-morphisms at graded modules and at the underlying modules with a weight.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WeightLift
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Lowering

/-!
# Forgetting the degrees

The value of a 2-morphism of `U` at a graded module of a weight is its value at the module with a
weight, as both evaluate the same representative.

* `Canon.Stendhal.Components.toWeightObj`: the module with a weight of a graded module.
* `Canon.Stendhal.Components.evalHom_toWeightObj`: the values agree.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (act Letter Gen leftReg leftDom leftCod coreRel extendedRel)
open KacMoody.ActionBridge (model weightLift weightObj evalHom Kills)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {hw : IsHighestWeight C lam α h Λ} {c : X → I → kˣ}
  {a : X}

/-- A graded module of a weight, without its degrees. -/
abbrev toWeightObj (M : (gradedLift (P := P) hw).Modules a) : WeightModules hw P a :=
  weightObj (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted M.module
    M.isGraded.inWeight

/-- The value at a graded module is the value at the module with its weight. -/
theorem evalHom_toWeightObj (hkill : Kills (gradedLift (P := P) hw) P.Q c)
    (hkill' : Kills (weightLift (D := C)
      (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted) P.Q c)
    (M : (gradedLift (P := P) hw).Modules a) (p q : List (Letter I))
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a p q) :
    evalHom hkill' (toWeightObj M) p q η = evalHom hkill M p q η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rfl

end Canon.Stendhal.Components

end
