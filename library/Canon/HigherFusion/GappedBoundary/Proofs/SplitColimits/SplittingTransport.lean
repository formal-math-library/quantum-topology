/-
Splitting after a map moves along invertible classes at the ends.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.GeneratingObject
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SplitTranspose

/-!
# Moving a splitting

An idempotent splits when its image under an equivalence does, and when a conjugate does. So
splitting of classes of retracts of identities after a map passes from an arrow to any arrow
whose class differs from its class by invertible classes at the ends.

## Main definitions

* `HigherFusion.SplitColimits.SplitsAt`: splitting of one idempotent in a category.

## Main results

* `HigherFusion.SplitColimits.splitsAt_map_of_conj`: moving along invertible classes.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion.SplitColimits

/-- An endomorphism is the idempotent of a retraction. -/
def SplitsAt {C : Type*} [Category C] {X : C} (e : X ⟶ X) : Prop :=
  ∃ (Y : C) (π : X ⟶ Y) (j : Y ⟶ X), j ≫ π = 𝟙 _ ∧ π ≫ j = e

/-- Images of split endomorphisms split. -/
theorem SplitsAt.map {C D : Type*} [Category C] [Category D] {X : C} {e : X ⟶ X}
    (h : SplitsAt e) (G : C ⥤ D) : SplitsAt (G.map e) := by
  obtain ⟨Y, π, j, h₁, rfl⟩ := h
  exact ⟨G.obj Y, G.map π, G.map j, by rw [← G.map_comp, h₁, G.map_id],
    (G.map_comp π j).symm⟩

/-- Splitting passes to conjugates. -/
theorem SplitsAt.conj {C : Type*} [Category C] {X X' : C} {e : X ⟶ X} (h : SplitsAt e)
    (i : X' ≅ X) : SplitsAt (i.hom ≫ e ≫ i.inv) := by
  obtain ⟨Y, π, j, h₁, rfl⟩ := h
  exact ⟨Y, i.hom ≫ π, j ≫ i.inv, by simp [h₁], by simp⟩

/-- An image of an endomorphism splits when that of a conjugate does. -/
theorem SplitsAt.map_of_conj {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {X X' : C}
    (κ : X ≅ X') {e : X ⟶ X} (h : SplitsAt (G.map (κ.inv ≫ e ≫ κ.hom))) : SplitsAt (G.map e) := by
  have e₁ : G.map e = (G.mapIso κ).hom ≫ G.map (κ.inv ≫ e ≫ κ.hom) ≫ (G.mapIso κ).inv := by
    rw [Functor.mapIso_hom, Functor.mapIso_inv, ← G.map_comp, ← G.map_comp]; simp
  rw [e₁]
  exact h.conj _

/-- An endomorphism splits when its image under an equivalence does. -/
theorem SplitsAt.of_map {C D : Type*} [Category C] [Category D] (G : C ⥤ D) [G.IsEquivalence]
    {X : C} {e : X ⟶ X} (h : SplitsAt (G.map e)) : SplitsAt e := by
  obtain ⟨Y, π, j, h₁, h₂⟩ := h
  refine ⟨G.objPreimage Y, G.preimage (π ≫ (G.objObjPreimageIso Y).inv),
    G.preimage ((G.objObjPreimageIso Y).hom ≫ j), G.map_injective ?_, G.map_injective ?_⟩
  · rw [G.map_comp, G.map_preimage, G.map_preimage, Category.assoc, reassoc_of% h₁,
      Iso.hom_inv_id, G.map_id]
  · rw [G.map_comp, G.map_preimage, G.map_preimage, Category.assoc, Iso.inv_hom_id_assoc, h₂]

/-- **A splitting after a map moves along invertible classes at the ends.** If every class of a
retract of the identity of `R` splits after `f`, so does every one of `l`, when the class of `R`
is that of `l` composed with invertible classes at both ends. -/
theorem splitsAt_map_of_conj {X Z : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (hZ : IsCompleteNFoldSegal Z) (f : X ⟶ Z) {z d z' d' : X.Obj}
    {l : (X.homSpace z d).Obj} {R : (X.homSpace z' d').Obj} (j : hoCat.mk z' ≅ hoCat.mk z)
    (i : hoCat.mk d ≅ hoCat.mk d') (hR : hoCat.homMk R = j.hom ≫ hoCat.homMk l ≫ i.hom)
    (h : ∀ φ : hoCat.mk R ⟶ hoCat.mk R, IsIdRetractClass φ →
      SplitsAt ((hoCat.map (homSpaceMap f z' d')).map φ))
    (e : hoCat.mk l ⟶ hoCat.mk l) (he : IsIdRetractClass e) :
    SplitsAt ((hoCat.map (homSpaceMap f z d)).map e) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice j.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice i.hom
  have : IsIso (hoCat.homMk a) := by rw [ha]; infer_instance
  have : IsIso (hoCat.homMk b) := by rw [hb]; infer_instance
  let W := compRight (n := 1) hX z (hoCat.mk b) ⋙ compLeft (n := 1) hX d' (hoCat.mk a)
  have hkW : KeepsIdRetracts W :=
    (keepsIdRetracts_compRight (n := 0) hX z (hoCat.mk b)).comp
      (keepsIdRetracts_sectR_spanComp (isPairSpan_comp (n := 1) hX z' z d') (hoCat.mk a))
  have hW : hoCat.homMk (W.obj (hoCat.mk l)).as = hoCat.homMk R := by
    refine ((homMk_compFunctor_obj (n := 1) hX (hoCat.mk a) _).trans ?_).trans hR.symm
    exact congrArg₂ (· ≫ ·) ha ((homMk_compFunctor_obj (n := 1) hX (hoCat.mk l) (hoCat.mk b)).trans
      (congrArg (hoCat.homMk l ≫ ·) hb))
  obtain ⟨κ⟩ := nonempty_iso_of_homMk_eq (n := 1) hX hW
  let G := hoCat.map (homSpaceMap f z' d')
  have hY := isCompleteNFoldSegal_homSpace hX z' d'
  have h₁ := h _ ((hkW _ e he).conj hY κ)
  have h₂ : SplitsAt (G.map (W.map e)) := SplitsAt.map_of_conj G κ h₁
  let g := fun x y => hoCat.map (homSpaceMap f x y)
  let W' := compRight (n := 1) hZ (objMap f z) ((g d d').obj (hoCat.mk b)) ⋙
    compLeft (n := 1) hZ (objMap f d') ((g z' z).obj (hoCat.mk a))
  let q : W ⋙ G ≅ g z d ⋙ W' := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (compLeftMapIso hX hZ f (hoCat.mk a) d') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (compRightMapIso hX hZ f z (hoCat.mk b)) _ ≪≫
    Functor.associator _ _ _
  have h₃ : SplitsAt (W'.map ((g z d).map e)) := by
    have e₂ : W'.map ((g z d).map e) = (q.symm.app (hoCat.mk l)).hom ≫ G.map (W.map e) ≫
        (q.symm.app (hoCat.mk l)).inv := (NatIso.naturality_1 q e).symm
    rw [e₂]
    exact h₂.conj _
  have : IsIso (hoCat.homMk (objMap (homSpaceMap f d d') b)) :=
    hoCat.map_map_homMk f b ▸ Functor.map_isIso (hoCat.map f) _
  have : IsIso (hoCat.homMk (objMap (homSpaceMap f z' z) a)) :=
    hoCat.map_map_homMk f a ▸ Functor.map_isIso (hoCat.map f) _
  have h₄ : (compRight (n := 1) hZ (objMap f z) ((g d d').obj (hoCat.mk b))).IsEquivalence :=
    isEquivalence_compRight hZ (objMap (homSpaceMap f d d') b)
  have h₅ : (compLeft (n := 1) hZ (objMap f d') ((g z' z).obj (hoCat.mk a))).IsEquivalence :=
    isEquivalence_compLeft hZ (objMap (homSpaceMap f z' z) a)
  have : W'.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₄ h₅
  exact h₃.of_map W'

end HigherFusion.SplitColimits

end
