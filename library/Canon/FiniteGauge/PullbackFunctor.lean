/-
Pulling back principal bundles with discrete structure group along a continuous map, as a
functor.
-/
import Canon.FiniteGauge.Pullback
import Mathlib.CategoryTheory.Functor.Basic

/-!
# The pull-back functor of principal bundles

A continuous map `f : Y → X` pulls a morphism of principal `Γ`-bundles over `X` back to a
morphism of the pulled-back bundles over `Y`, and this makes the pull-back a functor from the
bundles over `X` to the bundles over `Y`.  For the inclusion of a subspace it is the restriction
of bundles and of their morphisms to the subspace.

## Main definitions

* `FiniteGauge.PrincipalBundleB.Hom.pullback φ f`: the pull-back of a morphism of bundles.
* `FiniteGauge.PrincipalBundleB.pullbackFunctor Γ f`: pulling back as a functor from the bundles
  over `X` to the bundles over `Y`.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pull-back of a morphism `φ : P ⟶ P'` of principal bundles over `X` along a continuous
map `f : Y → X`: the morphism `f^*P ⟶ f^*P'` that sends `(y, e)` to `(y, φ e)`. -/
def Hom.pullback {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P') (f : C(Y, X)) :
    P.pullback f ⟶ P'.pullback f where
  toFun := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} =>
    (⟨(q.1.1, φ.toFun q.1.2), q.2.trans (φ.proj_toFun _).symm⟩ :
      {q : Y × P'.TotalSpace // f q.1 = P'.proj q.2})
  continuous_toFun := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (φ.continuous_toFun.comp (continuous_snd.comp continuous_subtype_val))) _
  map_smul' := fun g _ => Subtype.ext (Prod.ext rfl (φ.map_smul' g _))
  proj_toFun := fun _ => rfl

/-- Pulling back along a continuous map `f : Y → X`, as a functor from the principal bundles
over `X` to the principal bundles over `Y`. -/
def pullbackFunctor (Γ : Type v) [Group Γ] (f : C(Y, X)) :
    PrincipalBundleB Γ X ⥤ PrincipalBundleB Γ Y where
  obj P := P.pullback f
  map φ := φ.pullback f
  map_id _ := rfl
  map_comp _ _ := rfl

end PrincipalBundleB

end FiniteGauge
