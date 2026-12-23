/-
Actions of a composable pair of pairs, seen by a map.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerClasses
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedCornerSquares

/-!
# The action of a pair, seen by a map

The action at the image of a witness in pairs is carried by each map out of the pairs to the action
at the image along the composite.

## Main results

* `HigherFusion.homMk_imageAction_idFst`, `HigherFusion.homMk_imageAction_of_comp_eq_id`
* `HigherFusion.isEquivalence_imageAction`
* `HigherFusion.exists_iso_map_of_squares`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- An image of an image is the image along the composite. -/
theorem objMap_homSpaceMap_image {m : ℕ} {S Y X : NUpleSimplicialSpace.{0} (m + 1)} (φ : S ⟶ Y)
    (ψ : Y ⟶ X) {χ : S ⟶ X} (hχ : χ = φ ≫ ψ) {x y : S.Obj} {x' y' : Y.Obj}
    (hx : objMap φ x = x') (hy : objMap φ y = y') (hx' : objMap χ x = objMap ψ x')
    (hy' : objMap χ y = objMap ψ y') (u : (S.homSpace x y).Obj) :
    objMap (homSpaceMap ψ x' y') (objMap (homSpaceMapOfEq φ hx hy) u) =
      objMap (homSpaceMapOfEq χ hx' hy') u := by
  subst hχ
  rw [homSpaceMapOfEq_comp φ ψ hx hy rfl rfl hx' hy', homSpaceMapOfEq_rfl]
  rfl

variable {n : ℕ} {X Y S : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (hY : IsCompleteNFoldSegal Y) (a : S ⟶ Y) (F : Y ⟶ X) {o₁ o₂ : S.Obj}
  {o l : (S.homSpace o₁ o₁).Obj} {g d : (S.homSpace o₁ o₂).Obj}
  {act : ((S.homSpace o₁ o₂).homSpace d g).Obj}
  {f f₁ : (Y.homSpace (objMap a o₁) (objMap a o₁)).Obj}
  {g₂ d₂ d₁ : (Y.homSpace (objMap a o₁) (objMap a o₂)).Obj}
  (τ : (arrowSpan hY (objMap a o₁) (objMap a o₁) (objMap a o₂)).Point f g₂ d₂)
  (τ' : (arrowSpan hY (objMap a o₁) (objMap a o₁) (objMap a o₂)).Point f₁ g₂ d₁)
  {wt : (S.compSpace o₁ o₁ o₂).Obj}
  (hd' : objMap (homSpaceMap a o₁ o₂) d = d₁) (hg : objMap (homSpaceMap a o₁ o₂) g = g₂)
  (hA' : objMap (homSpaceMap (a ≫ F) o₁ o₁) l =
    objMap (homSpaceMap F (objMap a o₁) (objMap a o₁)) f₁)
  (hB : objMap (homSpaceMap (a ≫ F) o₁ o₂) g =
    objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) g₂)
  (hD' : objMap (homSpaceMap (a ≫ F) o₁ o₂) d =
    objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₁)
  (ha' : objMap (S.compFirst o₁ o₁ o₂) wt = l) (hb' : objMap (S.compSecond o₁ o₁ o₂) wt = g)
  (hw : objMap (S.compComposite o₁ o₁ o₂) wt = d)
  (hτ' : τ'.pt = objMap (compSpaceMap a o₁ o₁ o₂) wt)

/-- The action of the pair, as seen by the map. -/
abbrev imageAction : hoCat ((X.homSpace (objMap F (objMap a o₁)) (objMap F (objMap a o₁))).homSpace
      (objMap (homSpaceMap F _ _) f) (objMap (homSpaceMap F _ _) f₁)) ⥤
    hoCat ((X.homSpace (objMap F (objMap a o₁)) (objMap F (objMap a o₂))).homSpace
      (objMap (homSpaceMap F _ _) d₂) (objMap (homSpaceMap F _ _) g₂)) :=
  moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _) (pointImage hY hX F τ)
    (pointImage hY hX F τ')
    ((hoCat.map (homSpaceMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₁ g₂)).obj
      (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap a o₁ o₂) hd' hg) act)))

include hB hD' in
/-- The action of an image is the image along the composite. -/
theorem map_action_eq :
    (hoCat.map (homSpaceMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₁ g₂)).obj
      (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap a o₁ o₂) hd' hg) act)) =
      hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ F) o₁ o₂) hD' hB) act) :=
  congrArg hoCat.mk (objMap_homSpaceMap_image _ _ (homSpaceMap_comp a F o₁ o₂) hd' hg hD' hB act)

include hB hD' hA' ha' hb' hw hτ' in
/-- **In an image the identity of the letter acts as the action.** -/
theorem homMk_imageAction_idFst
    (hA : objMap (homSpaceMap (a ≫ F) o₁ o₁) l =
      objMap (homSpaceMap F (objMap a o₁) (objMap a o₁)) f)
    (hD : objMap (homSpaceMap (a ≫ F) o₁ o₂) d =
      objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₂)
    (hτ : objMap (compSpaceMap F (objMap a o₁) (objMap a o₁) (objMap a o₂)) τ.pt =
      objMap (compSpaceMap (a ≫ F) o₁ o₁ o₂) wt) :
    hoCat.homMk ((imageAction hX hY a F τ τ' hd' hg (act := act)).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ F) o₁ o₁) hA hA')
          ((S.homSpace o₁ o₁).idHom l)))).as =
      hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ F) o₁ o₂) hD hB) act) := by
  unfold imageAction
  rw [map_action_eq a F hd' hg hB hD']
  exact homMk_moduleAction_idFst hX (a ≫ F) hA' hB hD' (pointImage hY hX F τ)
    (pointImage hY hX F τ') ha' hb' hw
    ((congrArg (objMap (compSpaceMap F _ _ _)) hτ').trans
      (congrArg (fun φ => objMap φ wt) (compSpaceMap_comp o₁ o₁ o₂ a F)).symm) hA hD hτ

include hB hD' hA' ha' hb' hw hτ' in
/-- **In an image an arrow whose image the action undoes acts as the identity.** -/
theorem homMk_imageAction_of_comp_eq_id {tu : (S.compSpace o₁ o₁ o₂).Obj}
    (ha : objMap (S.compFirst o₁ o₁ o₂) tu = o) (hb : objMap (S.compSecond o₁ o₁ o₂) tu = g)
    (hd : objMap (S.compComposite o₁ o₁ o₂) tu = g)
    {u : ((S.compSpace o₁ o₁ o₂).homSpace tu wt).Obj} {η : ((S.homSpace o₁ o₁).homSpace o l).Obj}
    {r : ((S.homSpace o₁ o₂).homSpace g d).Obj}
    (ua : objMap (homSpaceMapOfEq (S.compFirst o₁ o₁ o₂) ha ha') u = η)
    (ub : objMap (homSpaceMapOfEq (S.compSecond o₁ o₁ o₂) hb hb') u =
      (S.homSpace o₁ o₂).idHom g)
    (ud : objMap (homSpaceMapOfEq (S.compComposite o₁ o₁ o₂) hd hw) u = r)
    (hr : hoCat.homMk r ≫ hoCat.homMk act = 𝟙 (hoCat.mk g))
    (hA : objMap (homSpaceMap (a ≫ F) o₁ o₁) o =
      objMap (homSpaceMap F (objMap a o₁) (objMap a o₁)) f)
    (hD : objMap (homSpaceMap (a ≫ F) o₁ o₂) g =
      objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₂)
    (hτ : objMap (compSpaceMap F (objMap a o₁) (objMap a o₁) (objMap a o₂)) τ.pt =
      objMap (compSpaceMap (a ≫ F) o₁ o₁ o₂) tu) :
    hoCat.homMk ((imageAction hX hY a F τ τ' hd' hg (act := act)).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ F) o₁ o₁) hA hA') η))).as =
      eqToHom (congrArg hoCat.mk (hD.symm.trans hB)) := by
  unfold imageAction
  rw [map_action_eq a F hd' hg hB hD']
  exact homMk_moduleAction_of_comp_eq_id hX (a ≫ F) hA' hB hD' (pointImage hY hX F τ)
    (pointImage hY hX F τ') ha' hb' hw
    ((congrArg (objMap (compSpaceMap F _ _ _)) hτ').trans
      (congrArg (fun φ => objMap φ wt) (compSpaceMap_comp o₁ o₁ o₂ a F)).symm)
    ha hb hd ua ub ud hr hA hD hτ

include hA' hB hD' hτ' in
/-- **In an image whiskering, then acting, is an equivalence**, if it is one at the witness of a
read adjunction. -/
theorem isEquivalence_imageAction {gr : (S.homSpace o₂ o₁).Obj}
    (adj : Bicategory.Adjunction ((readHom hX (a ≫ F) o₁ o₂).obj (hoCat.mk g))
      ((readHom hX (a ≫ F) o₂ o₁).obj (hoCat.mk gr)))
    (ψ : (readHom hX (a ≫ F) o₁ o₁).obj (hoCat.mk l) ≅
      (readHom hX (a ≫ F) o₁ o₂).obj (hoCat.mk g) ≫
        (readHom hX (a ≫ F) o₂ o₁).obj (hoCat.mk gr))
    (h : (readHom hX (a ≫ F) o₁ o₂).map (hoCat.homMk act) =
      (readIso hX (a ≫ F) wt ha' hb' hw).hom ≫
        ψ.hom ▷ (readHom hX (a ≫ F) o₁ o₂).obj (hoCat.mk g) ≫ (α_ _ _ _).hom ≫
          (readHom hX (a ≫ F) o₁ o₂).obj (hoCat.mk g) ◁ adj.counit ≫ (ρ_ _).hom)
    {y : (X.homSpace (objMap F (objMap a o₁)) (objMap F (objMap a o₁))).Obj}
    {p : (X.homSpace (objMap F (objMap a o₁)) (objMap F (objMap a o₂))).Obj}
    (σ : SpanPoint (X.compFirst (objMap F (objMap a o₁)) (objMap F (objMap a o₁))
        (objMap F (objMap a o₂)))
      (X.compSecond (objMap F (objMap a o₁)) (objMap F (objMap a o₁)) (objMap F (objMap a o₂)))
      (X.compComposite (objMap F (objMap a o₁)) (objMap F (objMap a o₁)) (objMap F (objMap a o₂)))
      y (objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) g₂) p) :
    (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _) σ (pointImage hY hX F τ')
      ((hoCat.map (homSpaceMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) d₁ g₂)).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap a o₁ o₂) hd' hg) act)))).IsEquivalence := by
  rw [map_action_eq a F hd' hg hB hD']
  exact isEquivalence_moduleAction_read hX (a ≫ F) ha' hb' hw adj ψ h hA' hB hD'
    (pointImage hY hX F τ') ((congrArg (objMap (compSpaceMap F _ _ _)) hτ').trans
      (congrArg (fun φ => objMap φ wt) (compSpaceMap_comp o₁ o₁ o₂ a F)).symm) σ

/-- **Squares of actions and an endomorphism of a product give one at the folded step.** -/
theorem exists_iso_map_of_squares {P₁ P₂ Q Q₁ Q₂ R : Type*} [Category P₁] [Category P₂]
    [Category Q] [Category Q₁] [Category Q₂] [Category R] {Φ : P₁ × P₂ ⥤ Q} {Ψ : Q₁ × Q₂ ⥤ R}
    {T₁ : P₁ ⥤ Q₁} {T₂ : P₂ ⥤ Q₂} {T : Q ⥤ R} (J : T₁.prod T₂ ⋙ Ψ ≅ Φ ⋙ T) {q₁ : P₁} {q₂ : P₂}
    {s₁ : Q₁} {s₂ : Q₂} (j₁ : T₁.obj q₁ ≅ s₁) (j₂ : T₂.obj q₂ ≅ s₂) (φ : q₂ ⟶ q₂) {s : R}
    {ε : s ⟶ s} (K : Ψ.obj (s₁, s₂) ≅ s)
    (hK : Ψ.map (Prod.mkHom (𝟙 s₁) (j₂.inv ≫ T₂.map φ ≫ j₂.hom)) ≫ K.hom = K.hom ≫ ε) :
    ∃ k : T.obj (Φ.obj (q₁, q₂)) ≅ s,
      T.map (Φ.map (Prod.mkHom (𝟙 q₁) φ)) ≫ k.hom = k.hom ≫ ε := by
  refine ⟨(J.app (q₁, q₂)).symm ≪≫ Ψ.mapIso (j₁.prod j₂) ≪≫ K, ?_⟩
  have hn := J.inv.naturality (Prod.mkHom (𝟙 q₁) φ : (q₁, q₂) ⟶ (q₁, q₂))
  have hm : (T₁.prod T₂).map (Prod.mkHom (𝟙 q₁) φ) ≫ (j₁.prod j₂).hom =
      (j₁.prod j₂).hom ≫ Prod.mkHom (𝟙 s₁) (j₂.inv ≫ T₂.map φ ≫ j₂.hom) :=
    Prod.ext (by simp) (by simp)
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc]
  simp only [Functor.comp_map] at hn
  have hm' := (Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map hm).trans (Ψ.map_comp _ _))
  rw [← hK, reassoc_of% hn, reassoc_of% hm']

end HigherFusion

end
