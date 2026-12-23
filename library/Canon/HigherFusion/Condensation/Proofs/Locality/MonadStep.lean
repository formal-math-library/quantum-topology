import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness
import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Forward
import Canon.HigherFusion.Condensation.Proofs.Calculus.Products
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects

/-!
# Restriction along the walking condensation monad

The objects of a freely generated higher category are, up to equivalence, those of its
generators, so every object of the walking condensation is equivalent to `X` or to `Y` and is a
condensate of `X`. The inclusion of the walking condensation monad, also after multiplying by a
higher category, is thus a fully faithful map of which condensates exhaust the target, and the
restriction equivalence for such maps applies to it.

## Main results

* `HigherFusion.Condensation.condenses_X_of_isFreeOn`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_whiskerLeft_monadι`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- In a walking condensation every object is a condensate of `X`. -/
theorem condenses_X_of_isFreeOn {R : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} (hi : IsFreeOn i) (r : R.Obj) :
    Condenses R (objMap i (condensationPresentationX (n + 1))) r := by
  obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn hi r
  refine condenses_congr hi.1.1 (fun K => hi.1.2.1 K.unop) rfl hp ?_
  rcases eq_X_or_eq_Y_condensationShape n p with rfl | rfl
  · exact condenses_refl R _
  · exact condenses_map i (condenses_condensationShape _)

/-- The arrows of a product project to the arrows of the first factor. -/
theorem homPairIso_hom_fst {A B : NUpleSimplicialSpace.{u} (n + 1)} (x y : A.Obj) (p q : B.Obj) :
    (homPairIso x y p q).hom ≫ fst _ _ =
      homSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q) (x' := x) (y' := y)
        rfl rfl :=
  lift_fst _ _

/-- The arrows of a product project to the arrows of the second factor. -/
theorem homPairIso_hom_snd {A B : NUpleSimplicialSpace.{u} (n + 1)} (x y : A.Obj) (p q : B.Obj) :
    (homPairIso x y p q).hom ≫ snd _ _ =
      homSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (x' := p) (y' := q)
        rfl rfl :=
  lift_snd _ _

/-- Multiplying an isomorphism of spaces of arrows by a higher category gives one. -/
theorem isIso_homSpaceMap_whiskerLeft {A B B' : NUpleSimplicialSpace.{u} (n + 1)} (f : B ⟶ B')
    (x y : A.Obj) (p q : B.Obj) [IsIso (homSpaceMap f p q)] :
    IsIso (homSpaceMap (A ◁ f) (objPair x p) (objPair y q)) := by
  let k : (A ⊗ B).homSpace (objPair x p) (objPair y q) ⟶
      (A ⊗ B').homSpace (objPair x (objMap f p)) (objPair y (objMap f q)) :=
    homSpaceMapOfEq (A ◁ f) rfl rfl
  have h : k ≫ (homPairIso x y (objMap f p) (objMap f q)).hom =
      (homPairIso x y p q).hom ≫ (A.homSpace x y ◁ homSpaceMap f p q) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, homPairIso_hom_fst, Category.assoc, whiskerLeft_fst, homPairIso_hom_fst]
      refine (homSpaceMapOfEq_comp (A ◁ f) (fst A B') rfl rfl rfl rfl rfl rfl).symm.trans ?_
      congr 1
    · rw [Category.assoc, homPairIso_hom_snd, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, homPairIso_hom_snd, ← homSpaceMapOfEq_rfl f]
      refine (homSpaceMapOfEq_comp (A ◁ f) (snd A B') rfl rfl rfl rfl rfl rfl).symm.trans
        (Eq.trans ?_ (homSpaceMapOfEq_comp (snd A B) f rfl rfl rfl rfl rfl rfl))
      congr 1
  have : IsIso (A.homSpace x y ◁ homSpaceMap f p q) :=
    ((tensorLeft (A.homSpace x y)).mapIso (asIso (homSpaceMap f p q))).isIso_hom
  have := (homPairIso x y (objMap f p) (objMap f q)).isIso_hom
  have := (homPairIso x y p q).isIso_hom
  have : IsIso k := IsIso.of_isIso_fac_right h
  exact this

variable {R : NUpleSimplicialSpace.{u} (n + 1)} (i : condensationPresentation.{u} (n + 1) ⟶ R)
  (P : NUpleSimplicialSpace.{u} (n + 1))

/-- Multiplied by a higher category, the inclusion of the walking condensation monad is fully
faithful. -/
theorem isFullyFaithful_whiskerLeft_monadι :
    IsFullyFaithful (P ◁ modelMonadι i) := fun ⟨x, p⟩ ⟨y, q⟩ =>
  have : IsIso (homSpaceMap (modelMonadι i) p q) :=
    isIso_homSpaceMap_fullSubι R _ p q
  @isDwyerKanEquivalence_of_isIso _ _ _ _
    (isIso_homSpaceMap_whiskerLeft (modelMonadι i) x y p q)

/-- Multiplied by a higher category, every object of the walking condensation is a condensate of
one of the walking condensation monad. -/
theorem condensatesExhaust_whiskerLeft_monadι (hi : IsFreeOn i) :
    CondensatesExhaust (P ◁ modelMonadι i) := fun ⟨x, r⟩ => by
  let m : (modelMonad i).Obj :=
    ⟨objMap i (condensationPresentationX (n + 1)), fun v => mem_componentsSubcomplex_zero.2 (by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      exact rfl)⟩
  refine ⟨objPair x m, ?_⟩
  have h := condenses_map (lift (toObj R x) (𝟙 R)) (condenses_X_of_isFreeOn hi r)
  have e : ∀ s : R.Obj, objMap (lift (toObj R x) (𝟙 R)) s = objPair x s := fun s =>
    Prod.ext (objMap_toObj x s) rfl
  rw [e, e] at h
  exact h

/-- **The monad step.** Given the restriction equivalence along fully faithful maps whose
condensates exhaust the target, restriction along the walking condensation monad, multiplied by
a higher category, is an equivalence for every condensation complete target. -/
theorem isWeakEquivalence_precomp_whiskerLeft_monadι
    (hU : ∀ {W T D : NUpleSimplicialSpace.{u} (n + 1)} (j : W ⟶ T), IsCompleteNFoldSegal W →
      IsCompleteNFoldSegal T → IsCompleteNFoldSegal D → IsCondensationComplete D →
      IsFullyFaithful j → CondensatesExhaust j → IsWeakEquivalence (coherentNat.precomp j D))
    (hi : IsFreeOn i) (hP : IsCompleteNFoldSegal P) {G : NUpleSimplicialSpace.{u} (n + 1)}
    (hG : IsCompleteNFoldSegal G) (cG : IsCondensationComplete G) :
    IsWeakEquivalence (coherentNat.precomp (P ◁ modelMonadι i) G) :=
  hU _ (isCompleteNFoldSegal_tensor hP (isCompleteNFoldSegal_fullSub hi.1 _))
    (isCompleteNFoldSegal_tensor hP hi.1) hG cG (isFullyFaithful_whiskerLeft_monadι i P)
    (condensatesExhaust_whiskerLeft_monadι i P hi)

end HigherFusion.Condensation
