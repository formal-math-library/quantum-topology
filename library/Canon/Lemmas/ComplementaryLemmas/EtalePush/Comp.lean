import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Derived

/-!
# Direct images compose

## Main definitions

* `ComplementaryLemmas.etalePushId`: `id_* ≅ id`.
* `ComplementaryLemmas.etalePushComp`: `a_* q_* ≅ (a ∘ q)_*`.
* `ComplementaryLemmas.etalePushDerivedIso`: the derived functors of the direct image are the higher
  direct images.
* `ComplementaryLemmas.higherDirectImagePushIso`: `R^n a_* (q_* G) ≅ R^n (a ∘ q)_* G` if `q_*` is exact and
  preserves injectives.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-- Base change along the identity is the identity. -/
def etaleBaseChangeId (X : Scheme.{u}) : (𝟙 X : X ⟶ X).etaleBaseChange ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun V ↦ MorphismProperty.Over.isoMk
      (@asIso _ _ _ _ (pullback.fst V.hom (𝟙 X)) (pullback_fst_iso_of_right_iso _ _))
      (pullback.condition.trans (Category.comp_id _)))
    fun _ ↦ MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

/-- The direct image along the identity is the identity. -/
def etalePushId (X : Scheme.{u}) : etalePush (𝟙 X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (etaleBaseChangeId X) AddCommGrpCat.{u} _

/-- Base change along `c = a ∘ q` is base change along `a`, then along `q`. -/
def etaleBaseChangeComp (q : Y ⟶ X) (a : X ⟶ S) (c : Y ⟶ S) (h : q ≫ a = c) :
    a.etaleBaseChange ⋙ q.etaleBaseChange ≅ c.etaleBaseChange :=
  (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) q a c h.symm).symm

/-- Direct images compose: `a_* q_* ≅ c_*` for `c = a ∘ q`. -/
def etalePushComp (q : Y ⟶ X) (a : X ⟶ S) (c : Y ⟶ S) (h : q ≫ a = c) :
    etalePush q ⋙ etalePush a ≅ etalePush c :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeComp q a c h) AddCommGrpCat.{u} _ _ _

instance (q : Y ⟶ X) : (etalePush q).Additive where
  map_add := by intros; rfl

/-- The direct image is the presheaf direct image, sheafified. -/
def etalePushIso (a : X ⟶ S) :
    etalePush a ≅ sheafToPresheaf _ _ ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj a.etaleBaseChange.op ⋙
      presheafToSheaf _ _ :=
  Functor.isoWhiskerLeft (etalePush a) (asIso (sheafificationAdjunction _ _).counit).symm

instance (a : X ⟶ S) : (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj a.etaleBaseChange.op ⋙
      presheafToSheaf S.smallEtaleTopology _).Additive := inferInstance

/-- The derived functors of the direct image are the higher direct images. -/
def etalePushDerivedIso (a : X ⟶ S) (n : ℕ) :
    (etalePush a).rightDerived n ≅ a.etaleHigherDirectImage n :=
  rightDerivedMapIso (etalePushIso a) n

/-- `R^n a_* (q_* G) ≅ R^n (a q)_* G` if `q_*` is exact and preserves injectives. -/
def higherDirectImagePushIso (q : Y ⟶ X) (a : X ⟶ S) (c : Y ⟶ S) (h : q ≫ a = c)
    [PreservesFiniteLimits (etalePush q)] [PreservesFiniteColimits (etalePush q)]
    [(etalePush q).PreservesInjectiveObjects] (n : ℕ) :
    etalePush q ⋙ a.etaleHigherDirectImage n ≅ c.etaleHigherDirectImage n :=
  Functor.isoWhiskerLeft _ (etalePushDerivedIso a n).symm ≪≫
    rightDerivedCompIso (etalePush q) (etalePush a) n ≪≫
    rightDerivedMapIso (etalePushComp q a c h) n ≪≫ etalePushDerivedIso c n

end ComplementaryLemmas
