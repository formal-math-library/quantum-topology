import Canon.HigherFusion.Condensation.Proofs.Locality.Interface

/-!
# Suspended monad inclusions are monomorphisms

## Main results

* `HigherFusion.Condensation.IsSuspendedMonadInclusion.mono`
-/

universe u

open CategoryTheory Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The suspension of a monomorphism is one. -/
instance mono_suspension_map {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) [Mono f] :
    Mono (suspension.map f) := by
  have : ∀ K, Mono ((suspension.map f).app K) := fun K => by
    have : ∀ j, Mono (((suspension.map f).app K).app j) := fun j => by
      refine (mono_iff_injective _).2 fun p q h => SuspensionSimplex.ext
        (congrArg (fun r : SuspensionSimplex B K.unop j => r.1.1.down) h :)
        (Option.map_injective ((mono_iff_injective _).1 inferInstance)
          (congrArg (fun r : SuspensionSimplex B K.unop j => r.1.2) h :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- A full subobject is included by a monomorphism. -/
instance mono_fullSubι (X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) : Mono (fullSubι X S) :=
  have : ∀ K, Mono ((fullSubι X S).app K) := fun _ =>
    inferInstanceAs (Mono (fullSubLevel X S _).ι)
  NatTrans.mono_of_mono_app _

/-- Suspended monad inclusions are monomorphisms. -/
theorem IsSuspendedMonadInclusion.mono {A B : NUpleSimplicialSpace.{u} n} {f : A ⟶ B}
    (hf : IsSuspendedMonadInclusion f) : Mono f := by
  induction hf with
  | monad hi => exact mono_fullSubι _ _
  | suspend hf ih => exact mono_suspension_map _

end HigherFusion.Condensation
