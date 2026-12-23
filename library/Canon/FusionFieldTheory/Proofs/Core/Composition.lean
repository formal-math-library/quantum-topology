/-
Composition of arrows as a functor of two variables on homotopy categories.
-/
import Canon.HigherCat.CompositionFunctor
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Composition on the homotopy categories of spaces of arrows

In a complete 2-fold Segal space the composition witnesses of arrows from `f` to `g` and from `g`
to `h` have the homotopy category of pairs of such arrows, so the long side of a witness is a
functor of the pair.

* `FusionFieldTheory.Core.isEquivalence_hoCatPair`: the homotopy category of a product of two
  Segal spaces is the product of theirs.
* `FusionFieldTheory.Core.isEquivalence_prod'_map`: maps that are levelwise pairs.
* `FusionFieldTheory.Core.isEquivalence_witnessPair`: witnesses are pairs.
* `FusionFieldTheory.Core.compositionFunctor`, `FusionFieldTheory.Core.compositionFunctorIso`:
  composition, and its value on the two short sides of a witness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory.Core

open HigherCat NUpleSimplicialSpace

/-- The pair of functors that the two projections of a product induce on homotopy categories. -/
noncomputable abbrev hoCatPair {n : ℕ} (Y Z : NUpleSimplicialSpace.{u} (n + 1)) :
    hoCat (Y ⊗ Z) ⥤ hoCat Y × hoCat Z :=
  (hoCat.map (fst Y Z)).prod' (hoCat.map (snd Y Z))

/-- The homotopy category of a product of two Segal spaces is the product of their homotopy
categories. -/
theorem isEquivalence_hoCatPair {n : ℕ} {Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) : (hoCatPair Y Z).IsEquivalence := by
  have hS : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W → IsSegalSpace W.zeroSlice :=
    fun {W} h => h.isSegalSpace_zeroSlice
  have hP := hS (isNFoldSegal_tensor hY hZ)
  have hcone : ∀ x y : (Y ⊗ Z).Obj, IsIso (lift ((homSpaceMap (fst Y Z) x y).app
      (op (zeroIndex n))) ((homSpaceMap (snd Y Z) x y).app (op (zeroIndex n)))) := fun x y =>
    isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app Y Z) x y _
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hP g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hP g₂
    have h₁ := (HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hY _ _).1
      ((hoCat.map_map_homMk _ a).symm.trans
        ((congrArg Prod.fst hg).trans (hoCat.map_map_homMk _ b)))
    have h₂ := (HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hZ _ _).1
      ((hoCat.map_map_homMk _ a).symm.trans
        ((congrArg Prod.snd hg).trans (hoCat.map_map_homMk _ b)))
    exact hoCat.homMk_congr (Quot.sound (IsEquivalentObj.of_isIso_lift (homSpaceMap (fst Y Z) x y)
      (homSpaceMap (snd Y Z) x y) (fun _ => isIso_lift_homSpaceMap_app _ _
        (isIso_lift_fst_snd_app Y Z) x y _) h₁ h₂))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (hS hY) (x := objMap (fst Y Z) x)
      (y := objMap (fst Y Z) y) φ.1
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (hS hZ) (x := objMap (snd Y Z) x)
      (y := objMap (snd Y Z) y) φ.2
    obtain ⟨c, rfl, rfl⟩ := exists_objMap_eq_of_isIso_lift (homSpaceMap (fst Y Z) x y)
      (homSpaceMap (snd Y Z) x y) (hcone x y) a b
    exact ⟨hoCat.homMk c,
      Prod.ext ((hoCat.map_map_homMk _ c).trans ha) ((hoCat.map_map_homMk _ c).trans hb)⟩
  · obtain ⟨y, hy⟩ := hoCat.mk_bijective.2 v.1
    obtain ⟨z, hz⟩ := hoCat.mk_bijective.2 v.2
    obtain ⟨c, h₁, h₂⟩ := exists_objMap_eq_of_isIso_lift (fst Y Z) (snd Y Z)
      (isIso_lift_fst_snd_app Y Z _) y z
    exact ⟨hoCat.mk c, ⟨eqToIso (Prod.ext ((congrArg hoCat.mk h₁).trans hy)
      ((congrArg hoCat.mk h₂).trans hz))⟩⟩

/-- Two maps that are levelwise an equivalence to pairs give the homotopy category of pairs. -/
theorem isEquivalence_prod'_map {n : ℕ} {C Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hC : IsNFoldSegal C) (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) (φ : C ⟶ Y) (ψ : C ⟶ Z)
    (h : ∀ K, IsWeakEquivalence ((lift φ ψ).app K)) :
    ((hoCat.map φ).prod' (hoCat.map ψ)).IsEquivalence := by
  have kan : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W →
      ∀ K, SSet.KanComplex (W.obj K) := fun hW K => hW.1.kanComplex_obj (Fin.last _) K.unop
  have := isEquivalence_hoCatPair hY hZ
  have : (hoCat.map (lift φ ψ)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hC (isNFoldSegal_tensor hY hZ) _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kan hC)
        (kan (isNFoldSegal_tensor hY hZ)) h)
  have e : hoCat.map (lift φ ψ) ⋙ hoCatPair Y Z = (hoCat.map φ).prod' (hoCat.map ψ) := by
    have e₁ : hoCat.map (lift φ ψ) ⋙ hoCat.map (fst _ _) = hoCat.map φ := by
      rw [← hoCat.map_comp, lift_fst]
    have e₂ : hoCat.map (lift φ ψ) ⋙ hoCat.map (snd _ _) = hoCat.map ψ := by
      rw [← hoCat.map_comp, lift_snd]
    exact congrArg₂ Functor.prod' e₁ e₂
  rw [← e]
  infer_instance

variable {X : NUpleSimplicialSpace.{u} 2} (f g h : X.Obj)

/-- The two short sides of a composition witness, as a functor to pairs. -/
noncomputable abbrev witnessPair :
    hoCat (X.compSpace f g h) ⥤ hoCat (X.homSpace f g) × hoCat (X.homSpace g h) :=
  (hoCat.map (X.compFirst f g h)).prod' (hoCat.map (X.compSecond f g h))

/-- In a complete 2-fold Segal space the two short sides of composition witnesses are levelwise
an equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges_app (hX : IsCompleteNFoldSegal X)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((X.compEdges f g h).app k) := by
  have hS := hX.1.1.isSegalSpace_curry_comp_evaluation k.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj k) (e f) (e g) (e h))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj k) (e f) (e g) (e h))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj k)
      hS.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- In a complete 2-fold Segal space composition witnesses have the homotopy category of pairs
of composable arrows. -/
theorem isEquivalence_witnessPair (hX : IsCompleteNFoldSegal X) :
    (witnessPair f g h).IsEquivalence := by
  exact isEquivalence_prod'_map (hX.1.compSpace f g h) (hX.1.homSpace f g) (hX.1.homSpace g h) _ _
    fun k => isWeakEquivalence_compEdges_app f g h hX k

variable (hX : IsCompleteNFoldSegal X)

/-- Composition of arrows, as a functor of the two arrows. -/
noncomputable def compositionFunctor :
    hoCat (X.homSpace f g) × hoCat (X.homSpace g h) ⥤ hoCat (X.homSpace f h) :=
  have := isEquivalence_witnessPair f g h hX
  (witnessPair f g h).inv ⋙ hoCat.map (X.compComposite f g h)

/-- The composite of the two short sides of a witness is its long side, naturally. -/
noncomputable def compositionFunctorIso :
    witnessPair f g h ⋙ compositionFunctor f g h hX ≅ hoCat.map (X.compComposite f g h) :=
  have := isEquivalence_witnessPair f g h hX
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (witnessPair f g h).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

end FusionFieldTheory.Core
