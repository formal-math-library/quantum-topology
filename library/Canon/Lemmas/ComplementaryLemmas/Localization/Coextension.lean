import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Coextension of scalars to a quotient of a ring

For a surjective map of rings, restriction of scalars followed by coextension is the identity.

## Main results

* `ComplementaryLemmas.coextendRestrictIso`
-/

universe u

noncomputable section

open CategoryTheory

namespace ComplementaryLemmas

/-- Over a quotient of a ring, restriction followed by coextension of scalars is the identity. -/
def coextendRestrictIso {A A' : Type u} [Ring A] [Ring A'] (f : A →+* A')
    (hf : Function.Surjective f) (M : ModuleCat.{u} A') :
    M ≅ (ModuleCat.restrictScalars f ⋙ ModuleCat.coextendScalars f).obj M :=
  (LinearEquiv.ofBijective (ModuleCat.RestrictionCoextensionAdj.app' f M)
    ⟨fun x y h ↦ by
      have e := congrArg (fun g ↦ ModuleCat.CoextendScalars.equiv f _ g (1 : A')) h
      exact (one_smul A' x).symm.trans (e.trans (one_smul A' y)), fun g ↦
      ⟨ModuleCat.CoextendScalars.equiv f _ g (1 : A'), ModuleCat.CoextendScalars.ext <|
        LinearMap.ext fun s ↦ by
          obtain ⟨r, rfl⟩ := hf s
          refine ((ModuleCat.CoextendScalars.equiv f _ g).map_smul r (1 : A')).symm.trans ?_
          exact congrArg _ (mul_one (f r))⟩⟩).toModuleIso

end ComplementaryLemmas
