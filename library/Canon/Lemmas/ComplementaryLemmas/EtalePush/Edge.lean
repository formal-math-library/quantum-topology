import Canon.Lemmas.ComplementaryLemmas.EtalePush.Comp
import Canon.Lemmas.ComplementaryLemmas.EtalePush.DerivedEdge
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Injective

/-!
# The edge maps of a composite of morphisms of schemes

## Main definitions

* `ComplementaryLemmas.higherDirectImageEdge`: the edge maps `R^n a_* (q_* G) ⟶ R^n (a ∘ q)_* G`.

## Main results

* `ComplementaryLemmas.higherDirectImageEdge_eq_higherDirectImagePushIso`: they are isomorphisms if `q_*`
  is exact.
* `ComplementaryLemmas.mono_higherDirectImageEdge_app_one`: they are monomorphisms for `n = 1`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}} (q : Y ⟶ X) (a : X ⟶ S) (c : Y ⟶ S) (h : q ≫ a = c)

/-- The edge maps `R^n a_* (q_* G) ⟶ R^n c_* G` for `c = a ∘ q`, natural in `G`. -/
def higherDirectImageEdge (n : ℕ) :
    etalePush q ⋙ a.etaleHigherDirectImage n ⟶ c.etaleHigherDirectImage n :=
  Functor.whiskerLeft _ (etalePushDerivedIso a n).inv ≫
    rightDerivedEdge (etalePush q) (etalePush a) n ≫
    (rightDerivedMapIso (etalePushComp q a c h) n ≪≫ etalePushDerivedIso c n).hom

/-- If `q_*` is exact, the edge maps are the isomorphisms `R^n a_* (q_* G) ≅ R^n c_* G`. -/
theorem higherDirectImageEdge_eq_higherDirectImagePushIso [PreservesFiniteColimits (etalePush q)]
    (n : ℕ) :
    higherDirectImageEdge q a c h n = (higherDirectImagePushIso q a c h n).hom := by
  rw [higherDirectImageEdge, rightDerivedEdge_eq_rightDerivedCompIso]
  rfl

/-- The edge map `R^1 a_* (q_* G) ⟶ R^1 c_* G` is a monomorphism. -/
instance mono_higherDirectImageEdge_app_one (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    Mono ((higherDirectImageEdge q a c h 1).app G) := by
  rw [higherDirectImageEdge, NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

end ComplementaryLemmas
