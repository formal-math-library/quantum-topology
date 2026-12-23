/-
Classes of 2-morphisms whiskered by an arrow, then acted on.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionImages

/-!
# Classes at images of a witness and an action

Whiskering by an arrow and then acting sends the identity of the first arrow to the action, and an
arrow whose composite the action undoes to the identity.

## Main results

* `HigherFusion.homMk_moduleAction_idFst`
* `HigherFusion.homMk_moduleAction_of_comp_eq_id`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

/-- The class of the image of a composite that is an identity is the identity. -/
theorem homMk_image_comp_eq_id {m : ℕ} {S X : NUpleSimplicialSpace.{0} (m + 1)} (φ : S ⟶ X)
    {a b : S.Obj} {A B A' : X.Obj} (hA : objMap φ a = A) (hB : objMap φ b = B)
    (hA' : objMap φ a = A') (r : (S.homSpace a b).Obj) (e : (S.homSpace b a).Obj)
    (h : hoCat.homMk r ≫ hoCat.homMk e = 𝟙 (hoCat.mk a)) :
    hoCat.homMk (objMap (homSpaceMapOfEq φ hA hB) r) ≫
        hoCat.homMk (objMap (homSpaceMapOfEq φ hB hA') e) =
      eqToHom (congrArg hoCat.mk (hA.symm.trans hA')) := by
  subst hA hB hA'
  refine Eq.trans ?_ ((congrArg (hoCat.map φ).map h).trans ((hoCat.map φ).map_id _))
  exact ((hoCat.map φ).map_comp _ _).symm ▸
    (congrArg₂ (· ≫ ·) (hoCat.map_map_homMk φ r) (hoCat.map_map_homMk φ e)).symm

/-- The class of the image of an identity followed by an arrow is that of the arrow. -/
theorem homMk_image_id_comp {m : ℕ} {S X : NUpleSimplicialSpace.{0} (m + 1)} (φ : S ⟶ X)
    {a b : S.Obj} {A A' B : X.Obj} (hA : objMap φ a = A) (hA' : objMap φ a = A')
    (hB : objMap φ b = B) (e : (S.homSpace a b).Obj) :
    hoCat.homMk (objMap (homSpaceMapOfEq φ hA hA') (S.idHom a)) ≫
        hoCat.homMk (objMap (homSpaceMapOfEq φ hA' hB) e) =
      hoCat.homMk (objMap (homSpaceMapOfEq φ hA hB) e) := by
  subst hA hA' hB
  rw [homSpaceMapOfEq_rfl, objMap_homSpaceMap_idHom, hoCat.homMk_idHom, Category.id_comp]

variable {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (f : S ⟶ X) {o₁ o₂ : S.Obj} {o l : (S.homSpace o₁ o₁).Obj} {g d : (S.homSpace o₁ o₂).Obj}
  {act : ((S.homSpace o₁ o₂).homSpace d g).Obj}
  {A A' : (X.homSpace (objMap f o₁) (objMap f o₁)).Obj}
  {B D D' : (X.homSpace (objMap f o₁) (objMap f o₂)).Obj}
  (hA' : objMap (homSpaceMap f o₁ o₁) l = A') (hB : objMap (homSpaceMap f o₁ o₂) g = B)
  (hD' : objMap (homSpaceMap f o₁ o₂) d = D')
  (τ : SpanPoint (X.compFirst (objMap f o₁) (objMap f o₁) (objMap f o₂))
    (X.compSecond (objMap f o₁) (objMap f o₁) (objMap f o₂))
    (X.compComposite (objMap f o₁) (objMap f o₁) (objMap f o₂)) A B D)
  (τ' : SpanPoint (X.compFirst (objMap f o₁) (objMap f o₁) (objMap f o₂))
    (X.compSecond (objMap f o₁) (objMap f o₁) (objMap f o₂))
    (X.compComposite (objMap f o₁) (objMap f o₁) (objMap f o₂)) A' B D')
  {wt : (S.compSpace o₁ o₁ o₂).Obj} (ha' : objMap (S.compFirst o₁ o₁ o₂) wt = l)
  (hb' : objMap (S.compSecond o₁ o₁ o₂) wt = g) (hd' : objMap (S.compComposite o₁ o₁ o₂) wt = d)
  (hτ' : τ'.pt = objMap (compSpaceMap f o₁ o₁ o₂) wt)

include ha' hb' hd' hτ' in
/-- **The identity of the first arrow acts as the action.** -/
theorem homMk_moduleAction_idFst (hA : objMap (homSpaceMap f o₁ o₁) l = A)
    (hD : objMap (homSpaceMap f o₁ o₂) d = D)
    (hτ : τ.pt = objMap (compSpaceMap f o₁ o₁ o₂) wt) :
    hoCat.homMk ((moduleAction hX
        (isCompleteNFoldSegal_homSpace hX (objMap f o₁) (objMap f o₂)) τ τ'
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap f o₁ o₂) hD' hB) act))).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap f o₁ o₁) hA hA')
          ((S.homSpace o₁ o₁).idHom l)))).as =
      hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap f o₁ o₂) hD hB) act) := by
  refine (homMk_moduleAction_image hX f wt wt ha' hb' hd' ha' hb' hd'
    ((S.compSpace o₁ o₁ o₂).idHom wt) (objMap_homSpaceMapOfEq_idHom _ ha')
    (objMap_homSpaceMapOfEq_idHom _ hb') (objMap_homSpaceMapOfEq_idHom _ hd') hA hA' hD hD' hB τ τ'
    hτ hτ' rfl rfl _).trans ?_
  exact homMk_image_id_comp (homSpaceMap f o₁ o₂) hD hD' hB act

include ha' hb' hd' hτ' in
/-- **An arrow whose image the action undoes acts as the identity.** -/
theorem homMk_moduleAction_of_comp_eq_id {tu : (S.compSpace o₁ o₁ o₂).Obj}
    (ha : objMap (S.compFirst o₁ o₁ o₂) tu = o) (hb : objMap (S.compSecond o₁ o₁ o₂) tu = g)
    (hd : objMap (S.compComposite o₁ o₁ o₂) tu = g)
    {u : ((S.compSpace o₁ o₁ o₂).homSpace tu wt).Obj} {η : ((S.homSpace o₁ o₁).homSpace o l).Obj}
    {r : ((S.homSpace o₁ o₂).homSpace g d).Obj}
    (ua : objMap (homSpaceMapOfEq (S.compFirst o₁ o₁ o₂) ha ha') u = η)
    (ub : objMap (homSpaceMapOfEq (S.compSecond o₁ o₁ o₂) hb hb') u =
      (S.homSpace o₁ o₂).idHom g)
    (ud : objMap (homSpaceMapOfEq (S.compComposite o₁ o₁ o₂) hd hd') u = r)
    (hr : hoCat.homMk r ≫ hoCat.homMk act = 𝟙 (hoCat.mk g))
    (hA : objMap (homSpaceMap f o₁ o₁) o = A) (hD : objMap (homSpaceMap f o₁ o₂) g = D)
    (hτ : τ.pt = objMap (compSpaceMap f o₁ o₁ o₂) tu) :
    hoCat.homMk ((moduleAction hX
        (isCompleteNFoldSegal_homSpace hX (objMap f o₁) (objMap f o₂)) τ τ'
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap f o₁ o₂) hD' hB) act))).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap f o₁ o₁) hA hA') η))).as =
      eqToHom (congrArg hoCat.mk (hD.symm.trans hB)) := by
  refine (homMk_moduleAction_image hX f tu wt ha hb hd ha' hb' hd' u ua ub ud hA hA' hD hD' hB τ τ'
    hτ hτ' rfl rfl _).trans ?_
  exact homMk_image_comp_eq_id (homSpaceMap f o₁ o₂) hD hD' hB r act hr

end HigherFusion

end
