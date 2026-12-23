/-
Whiskered classes at witnesses are kept by maps.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ExactSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness

/-!
# Whiskering at a witness and maps

Whiskering a class at a witness gives a class at the composite. Its image under a map is given by
whiskering the image of the class at the image of the witness. So equal whiskered endomorphisms
have equal images.

## Main results

* `HigherFusion.SplitColimits.exists_class_whiskerLeft`
* `HigherFusion.SplitColimits.whiskerLeft_map_eq`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

namespace HigherFusion.SplitColimits

/-- An arrow from a point over two arrows to itself whose first image is an identity and whose
second has a given class. -/
theorem exists_witnessArrow_of_class {m : ℕ} {P A B : NUpleSimplicialSpace.{0} (m + 2)} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) {t : P.Obj} {a : A.Obj} {b : B.Obj} (ha : objMap α t = a)
    (hb : objMap β t = b) (φ : hoCat.mk b ⟶ hoCat.mk b) :
    ∃ u : (P.homSpace t t).Obj,
      hoCat.homMk (objMap (homSpaceMapOfEq α ha ha) u) = 𝟙 (hoCat.mk a) ∧
      hoCat.homMk (objMap (homSpaceMapOfEq β hb hb) u) = φ := by
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq h.snd_complete.1.isSegalSpace_zeroSlice φ
  let τ : SpanPoint α β α a b a := ⟨t, ha, hb, ha⟩
  obtain ⟨u, hu₁, hu₂, -⟩ := exists_witness_arrowComp h τ τ (hoCat.mk (A.idHom a)) (hoCat.mk c)
  exact ⟨u, hu₁.trans (hoCat.homMk_idHom a), hu₂.trans hc⟩

section General

variable {n : ℕ} {X Z : NUpleSimplicialSpace.{0} (n + 3)}

/-- A class whiskered at a witness is the reading of a class at the composite, compatibly with a
map. -/
theorem exists_class_whiskerLeft (hX : IsCompleteNFoldSegal X) (hZ : IsCompleteNFoldSegal Z)
    (f : X ⟶ Z) {x y w : X.Obj} (t : (X.compSpace x y w).Obj) {A : (X.homSpace x y).Obj}
    {B : (X.homSpace y w).Obj} {D : (X.homSpace x w).Obj}
    (ha : objMap (X.compFirst x y w) t = A) (hb : objMap (X.compSecond x y w) t = B)
    (hd : objMap (X.compComposite x y w) t = D)
    (ka : objMap (Z.compFirst _ _ _) (objMap (compSpaceMap f x y w) t) =
      objMap (homSpaceMap f x y) A)
    (kb : objMap (Z.compSecond _ _ _) (objMap (compSpaceMap f x y w) t) =
      objMap (homSpaceMap f y w) B)
    (kd : objMap (Z.compComposite _ _ _) (objMap (compSpaceMap f x y w) t) =
      objMap (homSpaceMap f x w) D)
    (φ : hoCat.mk B ⟶ hoCat.mk B) :
    ∃ δ : hoCat.mk D ⟶ hoCat.mk D,
      (readHom hX (𝟙 X) x w).map δ = (readIso hX (𝟙 X) t ha hb hd).hom ≫
        _ ◁ (readHom hX (𝟙 X) y w).map φ ≫ (readIso hX (𝟙 X) t ha hb hd).inv ∧
      (readHom hZ (𝟙 Z) (objMap f x) (objMap f w)).map ((hoCat.map (homSpaceMap f x w)).map δ) =
        (readIso hZ (𝟙 Z) (objMap (compSpaceMap f x y w) t) ka kb kd).hom ≫
          _ ◁ (readHom hZ (𝟙 Z) (objMap f y) (objMap f w)).map
            ((hoCat.map (homSpaceMap f y w)).map φ) ≫
          (readIso hZ (𝟙 Z) (objMap (compSpaceMap f x y w) t) ka kb kd).inv := by
  refine Exists.elim (by with_reducible exact exists_witnessArrow_of_class (isPairSpan_comp hX x y w) ha hb φ :
    ∃ u : ((X.compSpace x y w).homSpace t t).Obj,
      hoCat.homMk (objMap (homSpaceMapOfEq (X.compFirst x y w) ha ha) u) = 𝟙 (hoCat.mk A) ∧
      hoCat.homMk (objMap (homSpaceMapOfEq (X.compSecond x y w) hb hb) u) = φ) fun u hu => ?_
  have h₁ := hu.1
  have h₂ := hu.2
  refine ⟨hoCat.homMk (objMap (homSpaceMapOfEq (X.compComposite x y w) hd hd) u), ?_, ?_⟩
  · have h := readHom_map_named hX (𝟙 X) ha hb hd ha hb hd u
    rw [h₁, h₂, CategoryTheory.Functor.map_id, Bicategory.id_whiskerRight, Category.id_comp,
      ← Iso.eq_comp_inv, Category.assoc] at h
    exact h
  · have h₁' : hoCat.homMk (objMap (homSpaceMap (homSpaceMap f x y) A A)
        (objMap (homSpaceMapOfEq (X.compFirst x y w) ha ha) u)) =
        𝟙 (hoCat.mk (objMap (homSpaceMap f x y) A)) :=
      (hoCat.map_map_homMk (homSpaceMap f x y) _).symm.trans
        ((congrArg (hoCat.map (homSpaceMap f x y)).map h₁).trans
          ((hoCat.map (homSpaceMap f x y)).map_id _))
    have h := readHom_map_named hZ (𝟙 Z) ka kb kd ka kb kd
      (objMap (homSpaceMap (compSpaceMap f x y w) t t) u)
    rw [objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compFirst f x y w) ha ha ka ka u,
      objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compSecond f x y w) hb hb kb kb u,
      objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compComposite f x y w) hd hd kd kd u,
      h₁', ← hoCat.map_map_homMk (homSpaceMap f x w),
      ← hoCat.map_map_homMk (homSpaceMap f y w), h₂, CategoryTheory.Functor.map_id,
      Bicategory.id_whiskerRight, Category.id_comp,
      ← Iso.eq_comp_inv, Category.assoc] at h
    exact h

/-- Equal whiskered endomorphisms have equal images, in any dimension. -/
theorem whiskerLeft_map_eq_of_witness (hX : IsCompleteNFoldSegal X)
    (hZ : IsCompleteNFoldSegal Z) (f : X ⟶ Z) {x y y' w : X.Obj}
    [(readHom hX (𝟙 X) x w).Faithful]
    {t : (X.compSpace x y w).Obj} {A : (X.homSpace x y).Obj} {B : (X.homSpace y w).Obj}
    {t' : (X.compSpace x y' w).Obj} {A' : (X.homSpace x y').Obj} {B' : (X.homSpace y' w).Obj}
    {D : (X.homSpace x w).Obj}
    {ha : objMap (X.compFirst x y w) t = A} {hb : objMap (X.compSecond x y w) t = B}
    {hd : objMap (X.compComposite x y w) t = D}
    {ha' : objMap (X.compFirst x y' w) t' = A'} {hb' : objMap (X.compSecond x y' w) t' = B'}
    {hd' : objMap (X.compComposite x y' w) t' = D}
    {φ : hoCat.mk B ⟶ hoCat.mk B} {φ' : hoCat.mk B' ⟶ hoCat.mk B'}
    (h : (readIso hX (𝟙 X) t ha hb hd).hom ≫ _ ◁ (readHom hX (𝟙 X) y w).map φ ≫
        (readIso hX (𝟙 X) t ha hb hd).inv =
      (readIso hX (𝟙 X) t' ha' hb' hd').hom ≫ _ ◁ (readHom hX (𝟙 X) y' w).map φ' ≫
        (readIso hX (𝟙 X) t' ha' hb' hd').inv)
    {t₁ : (Z.compSpace (objMap f x) (objMap f y) (objMap f w)).Obj}
    {A₁ : (Z.homSpace (objMap f x) (objMap f y)).Obj}
    {B₁ : (Z.homSpace (objMap f y) (objMap f w)).Obj}
    {t₁' : (Z.compSpace (objMap f x) (objMap f y') (objMap f w)).Obj}
    {A₁' : (Z.homSpace (objMap f x) (objMap f y')).Obj}
    {B₁' : (Z.homSpace (objMap f y') (objMap f w)).Obj}
    {D₁ : (Z.homSpace (objMap f x) (objMap f w)).Obj}
    (ht : objMap (compSpaceMap f x y w) t = t₁) (ht' : objMap (compSpaceMap f x y' w) t' = t₁')
    (hA : objMap (homSpaceMap f x y) A = A₁) (hA' : objMap (homSpaceMap f x y') A' = A₁')
    (hB : objMap (homSpaceMap f y w) B = B₁) (hB' : objMap (homSpaceMap f y' w) B' = B₁')
    (hD : objMap (homSpaceMap f x w) D = D₁)
    (ka : objMap (Z.compFirst _ _ _) t₁ = A₁) (kb : objMap (Z.compSecond _ _ _) t₁ = B₁)
    (kd : objMap (Z.compComposite _ _ _) t₁ = D₁)
    (ka' : objMap (Z.compFirst _ _ _) t₁' = A₁') (kb' : objMap (Z.compSecond _ _ _) t₁' = B₁')
    (kd' : objMap (Z.compComposite _ _ _) t₁' = D₁)
    {ψ : hoCat.mk B₁ ⟶ hoCat.mk B₁} {ψ' : hoCat.mk B₁' ⟶ hoCat.mk B₁'}
    (hψ : ψ = eqToHom (congrArg hoCat.mk hB.symm) ≫ (hoCat.map (homSpaceMap f y w)).map φ ≫
      eqToHom (congrArg hoCat.mk hB))
    (hψ' : ψ' = eqToHom (congrArg hoCat.mk hB'.symm) ≫
      (hoCat.map (homSpaceMap f y' w)).map φ' ≫ eqToHom (congrArg hoCat.mk hB')) :
    (readIso hZ (𝟙 Z) t₁ ka kb kd).hom ≫ _ ◁ (readHom hZ (𝟙 Z) _ _).map ψ ≫
        (readIso hZ (𝟙 Z) t₁ ka kb kd).inv =
      (readIso hZ (𝟙 Z) t₁' ka' kb' kd').hom ≫ _ ◁ (readHom hZ (𝟙 Z) _ _).map ψ' ≫
        (readIso hZ (𝟙 Z) t₁' ka' kb' kd').inv := by
  subst ht ht' hA hA' hB hB' hD
  obtain rfl : ψ = (hoCat.map (homSpaceMap f y w)).map φ :=
    hψ.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : ψ' = (hoCat.map (homSpaceMap f y' w)).map φ' :=
    hψ'.trans ((Category.id_comp _).trans (Category.comp_id _))
  refine Exists.elim (exists_class_whiskerLeft hX hZ f t ha hb hd ka kb kd φ) fun δ hδ => ?_
  refine Exists.elim (exists_class_whiskerLeft hX hZ f t' ha' hb' hd' ka' kb' kd' φ')
    fun δ' hδ' => ?_
  obtain rfl : δ = δ' := (readHom hX (𝟙 X) x w).map_injective (hδ.1.trans (h.trans hδ'.1.symm))
  exact hδ.2.symm.trans hδ'.2

end General

/-- **Equal whiskered endomorphisms have equal images.** -/
theorem whiskerLeft_map_eq {X Z : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (hZ : IsCompleteNFoldSegal Z) (f : X ⟶ Z) {x y y' w : X.Obj}
    {t : (X.compSpace x y w).Obj} {A : (X.homSpace x y).Obj} {B : (X.homSpace y w).Obj}
    {t' : (X.compSpace x y' w).Obj} {A' : (X.homSpace x y').Obj} {B' : (X.homSpace y' w).Obj}
    {D : (X.homSpace x w).Obj}
    {ha : objMap (X.compFirst x y w) t = A} {hb : objMap (X.compSecond x y w) t = B}
    {hd : objMap (X.compComposite x y w) t = D}
    {ha' : objMap (X.compFirst x y' w) t' = A'} {hb' : objMap (X.compSecond x y' w) t' = B'}
    {hd' : objMap (X.compComposite x y' w) t' = D}
    {φ : hoCat.mk B ⟶ hoCat.mk B} {φ' : hoCat.mk B' ⟶ hoCat.mk B'}
    (h : (readIso₃ hX t ha hb hd).hom ≫ _ ◁ (readHom hX (𝟙 X) y w).map φ ≫
        (readIso₃ hX t ha hb hd).inv =
      (readIso₃ hX t' ha' hb' hd').hom ≫ _ ◁ (readHom hX (𝟙 X) y' w).map φ' ≫
        (readIso₃ hX t' ha' hb' hd').inv)
    {t₁ : (Z.compSpace (objMap f x) (objMap f y) (objMap f w)).Obj}
    {A₁ : (Z.homSpace (objMap f x) (objMap f y)).Obj}
    {B₁ : (Z.homSpace (objMap f y) (objMap f w)).Obj}
    {t₁' : (Z.compSpace (objMap f x) (objMap f y') (objMap f w)).Obj}
    {A₁' : (Z.homSpace (objMap f x) (objMap f y')).Obj}
    {B₁' : (Z.homSpace (objMap f y') (objMap f w)).Obj}
    {D₁ : (Z.homSpace (objMap f x) (objMap f w)).Obj}
    (ht : objMap (compSpaceMap f x y w) t = t₁) (ht' : objMap (compSpaceMap f x y' w) t' = t₁')
    (hA : objMap (homSpaceMap f x y) A = A₁) (hA' : objMap (homSpaceMap f x y') A' = A₁')
    (hB : objMap (homSpaceMap f y w) B = B₁) (hB' : objMap (homSpaceMap f y' w) B' = B₁')
    (hD : objMap (homSpaceMap f x w) D = D₁)
    (ka : objMap (Z.compFirst _ _ _) t₁ = A₁) (kb : objMap (Z.compSecond _ _ _) t₁ = B₁)
    (kd : objMap (Z.compComposite _ _ _) t₁ = D₁)
    (ka' : objMap (Z.compFirst _ _ _) t₁' = A₁') (kb' : objMap (Z.compSecond _ _ _) t₁' = B₁')
    (kd' : objMap (Z.compComposite _ _ _) t₁' = D₁)
    {ψ : hoCat.mk B₁ ⟶ hoCat.mk B₁} {ψ' : hoCat.mk B₁' ⟶ hoCat.mk B₁'}
    (hψ : ψ = eqToHom (congrArg hoCat.mk hB.symm) ≫ (hoCat.map (homSpaceMap f y w)).map φ ≫
      eqToHom (congrArg hoCat.mk hB))
    (hψ' : ψ' = eqToHom (congrArg hoCat.mk hB'.symm) ≫
      (hoCat.map (homSpaceMap f y' w)).map φ' ≫ eqToHom (congrArg hoCat.mk hB')) :
    (readIso₃ hZ t₁ ka kb kd).hom ≫ _ ◁ (readHom hZ (𝟙 Z) _ _).map ψ ≫
        (readIso₃ hZ t₁ ka kb kd).inv =
      (readIso₃ hZ t₁' ka' kb' kd').hom ≫ _ ◁ (readHom hZ (𝟙 Z) _ _).map ψ' ≫
        (readIso₃ hZ t₁' ka' kb' kd').inv := by
  have := (full_and_faithful_readHom hX x w).2
  with_reducible
    exact whiskerLeft_map_eq_of_witness hX hZ f h ht ht' hA hA' hB hB' hD ka kb kd ka' kb' kd'
      hψ hψ'

end HigherFusion.SplitColimits

end
