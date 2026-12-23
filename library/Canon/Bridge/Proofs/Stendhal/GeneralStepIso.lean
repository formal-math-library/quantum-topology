/-
The strand `E i` on the graded modules of a content is restriction.
-/
import Canon.Bridge.Proofs.KacMoody.ActionEval
import Canon.Bridge.Proofs.Stendhal.GeneralAction
import Canon.Bridge.Proofs.Stendhal.GeneralModules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Normalisation

/-!
# The letter `E i` of a graded action on all contents

In a graded lift of the action of all colours on the modules over all contents, in which the
letter `E i` keeps the degree of an element of the fixed part, that letter with a shift is
restriction along the addition of a strand of colour `i`, shifted.

## Main definitions

* `Canon.Stendhal.Components.weightStepIso`: the isomorphism.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody.ActionBridge (model)
open TensorProductAlgebra (degreePiece addStrand restrictAt)
open GradedLeftModule (finiteShiftFunctor)
open TwoKacMoody.Strand (fixedPart)
open KacMoody (Letter)

universe u v w

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X] {α : I → X} {Λ : X}
  {h : I → X →+ ℤ} {letterAct : Letter I → X → X} {reg : _ → X} {gdeg : _ → ℤ}
  {S : (model (action P lam) h).GradedLift letterAct reg gdeg}

/-- The elements of an extended module that the added strand fixes. -/
lemma mem_fixedPart_extendModule {ν : I →₀ ℕ} {i : I}
    (N : GradedLeftModule.{max u v} (degreePiece P lam (ν + Finsupp.single i 1)))
    (m : extendModule N) :
    shift P lam i 1 • m = m ↔ addStrand ν P lam i 1 • extendVal N m = extendVal N m := by
  show shift P lam i 1 (ν + Finsupp.single i 1) • extendVal N m = extendVal N m ↔ _
  rw [shift_apply_add, Pi.one_apply]

variable (hS : ∀ x M Pc, S.IsGraded x M Pc ↔ IsWeightGraded P lam α Λ x M Pc)
  (hroot : LinearIndependent ℤ α)
  (hpiece : ∀ (i : I) (y : X) (M : ModuleCat.{max u v} (Components P lam))
    (Pc : ℤ → Submodule k M) (p : ℤ) (m : fixedPart (shift P lam i) M),
    (m : (((model (action P lam) h).map ((1 : ℤˣ), i)).obj M : ModuleCat.{max u v} _)) ∈
      S.piece ((1 : ℤˣ), i) y Pc p ↔ (m : M) ∈ Pc p)
  {ν : I →₀ ℕ} {i : I} {x x' : X}
  (hx : generalWeight α Λ (contentBlock (ν + Finsupp.single i 1)) = x)
  (hx' : generalWeight α Λ (contentBlock ν) = x')

include hpiece in
/-- `E i` with a shift is restriction along the addition of a strand of colour `i`, shifted. -/
def weightStepIso (hu : wordAct letterAct [((1 : ℤˣ), i)] x = x') (t : ℤ) :
    (weightEquivalence hS hroot hx).inverse ⋙ S.wordFunctor [((1 : ℤˣ), i)] hu t ⋙
        (weightEquivalence hS hroot hx').functor ≅
      restrictAt P lam ν i ⋙ finiteShiftFunctor t :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => ⟨((m : fixedPart (shift P lam i) (extendModule N.obj)).1 :
                  N.obj.carrier), (mem_fixedPart_extendModule N.obj _).1
                    (m : fixedPart (shift P lam i) (extendModule N.obj)).2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => Subtype.ext <| congrArg
                (fun c => c • (show N.obj.carrier from
                  (m : fixedPart (shift P lam i) (extendModule N.obj)).1))
                (shift_single_apply (i := i) a) }
          map_mem := fun hm => (hpiece i _ _ _ _ _).1 hm }
      inv :=
        { toLinearMap :=
            { toFun := fun m => (⟨(m.1 : N.obj.carrier),
                (mem_fixedPart_extendModule N.obj _).2 m.2⟩ :
                  fixedPart (shift P lam i) (extendModule N.obj))
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => Subtype.ext <| congrArg
                (fun c => c • (show N.obj.carrier from m.1)) (shift_single_apply (i := i) a).symm }
          map_mem := fun hm => (hpiece i _ _ _ _ _).2 hm } })
    fun f => rfl

end Canon.Stendhal.Components

end
