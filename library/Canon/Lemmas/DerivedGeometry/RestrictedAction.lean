import Canon.DerivedGeometry.IntegralTransforms
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback

/-!
# Restriction of the action on sheaves

Let `f : X ⟶ V` and `w : V ⟶ V'` be maps of prestacks.  Sheaves on `X` are a module over those on
`V` and, by restriction, over those on `V'`.

## Main results

* `IntegralKernel.isPullback_restrictedAction`: the module over sheaves on `V'` is the base change
  of the module over sheaves on `V` along pullback by `w`.
-/

universe u

open CategoryTheory Limits InfinityCat InfinityCat.leftModuleOfFunctor DerivedGeometry
  DerivedGeometry.Prestack

namespace IntegralKernel

variable {k : Type u} [CommRing k] {X V V' : Prestack k}

/-- **Restriction of the action**: an object of the module over sheaves on `V'` is an object of the
module over sheaves on `V` together with a family of acting sheaves on `V'` whose pullback is the
family that acts. -/
theorem isPullback_restrictedAction (f : X ⟶ V) (w : V ⟶ V') :
    IsPullback (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (f ≫ w)))
      (qcRestriction f w) (qcMonoidalPullback w)
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)) := by
  have h : qcRestriction f w ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (qcMonoidalPullback f) _)
  rw [h, ← qcMonoidalPullback_comp]
  exact IsPullback.of_hasPullback _ _

end IntegralKernel
