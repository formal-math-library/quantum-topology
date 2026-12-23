/-
1-categories are equivalent to the nerves of their homotopy categories.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveHoCat
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringCats
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.ToComponents

/-!
# A 1-category is the nerve of its homotopy category

A natural map from 1-uple simplicial spaces to the nerves of their homotopy categories that is the
equivalence on homotopy categories is a Dwyer–Kan equivalence at a 1-category, because its spaces of
arrows are homotopically discrete. Both sides are complete, so it is a levelwise equivalence.

## Main results

* `FurtherProofs.CatC.isCompleteNFoldSegal_chainNerve`
* `FurtherProofs.CatC.isWeakEquivalence_toChains`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- The nerve of a category is a complete Segal space. -/
theorem isCompleteNFoldSegal_chainNerve (A : Cat.{u, u}) :
    IsCompleteNFoldSegal (chainNerve.obj A) :=
  (isCompleteNFoldSegal_ofSimplicial_iff (X := classifyingSpace A)).2
    (Bridge.isCompleteSegalSpace_of_canon (isCompleteSegalSpace_classifyingSpace A))

/-- A map of homotopically discrete spaces is a weak equivalence when it is bijective on path
components. -/
theorem isWeakEquivalence_of_bijective {K L : SSet.{u}} (hK : IsHomotopicallyDiscrete K)
    (hL : IsHomotopicallyDiscrete L) {f : K ⟶ L} (h : Function.Bijective (SSet.mapπ₀ f)) :
    IsWeakEquivalence f := by
  refine IsWeakEquivalence.of_comp_right hL ?_
  have e : f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L) =
      discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ discrete.map (↾(SSet.mapπ₀ f)) := by
    apply discrete_hom_ext
    intro x
    change (discreteHomEquiv.symm id).app (op ⦋0⦌) (f.app _ x) =
      SSet.mapπ₀ f ((discreteHomEquiv.symm id).app (op ⦋0⦌) x)
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    rfl
  rw [e]
  exact hK.comp ((isWeakEquivalence_discrete_map_iff _).2 h)

/-- The space of arrows between two objects of the nerve of a category is homotopically discrete. -/
theorem isHomotopicallyDiscrete_homSpace_chainNerve {A : Cat.{u, u}}
    (x y : (chainNerve.obj A).Obj) :
    IsHomotopicallyDiscrete (((chainNerve.obj A).homSpace x y).obj (op (zeroIndex 0))) := by
  obtain ⟨a, rfl⟩ := chainVertex_surjective x
  obtain ⟨b, rfl⟩ := chainVertex_surjective y
  exact (isWeakEquivalence_toComponents_iff_exists _).2
    (isHomotopyDiscrete_core_homSpace_chainVertex a b)

/-- A functor of homotopy categories that is fully faithful gives weak equivalences of
homotopically discrete spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (hX : IsSegalSpace X.zeroSlice) (hY : IsSegalSpace Y.zeroSlice) [(hoCat.map f).Full]
    [(hoCat.map f).Faithful] (x y : X.Obj)
    (dX : IsHomotopicallyDiscrete ((X.homSpace x y).obj (op (zeroIndex 0))))
    (dY : IsHomotopicallyDiscrete ((Y.homSpace (objMap f x) (objMap f y)).obj
      (op (zeroIndex 0)))) :
    IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex 0))) := by
  refine isWeakEquivalence_of_bijective dX dY ⟨fun c d h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective d
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine hoCat.π₀_mk_eq_of_homMk_eq hX ((hoCat.map f).map_injective ?_)
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk]
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h)
  · obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨u, hu⟩ := (hoCat.map f).map_surjective (X := hoCat.mk x) (Y := hoCat.mk y)
      (hoCat.homMk b)
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX u
    rw [hoCat.map_map_homMk] at hu
    exact ⟨SSet.π₀.mk a, (SSet.mapπ₀_mk _ _).trans (hoCat.π₀_mk_eq_of_homMk_eq hY hu)⟩

/-- An essentially surjective map of complete Segal spaces that is a weak equivalence on spaces of
arrows is a levelwise equivalence. -/
private theorem isWeakEquivalence_app_of_homSpaceMap {X Y : NUpleSimplicialSpace.{u} 1} {f : X ⟶ Y}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hobj : ∀ y : Y.Obj, ∃ x : X.Obj, IsEquivalentObj Y (objMap f x) y)
    (hmap : ∀ x y : X.Obj, IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex 0))))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (f.app K) :=
  have h : IsDwyerKanEquivalence f := ⟨hobj, hmap⟩
  h.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY K

/-- A 1-category is levelwise equivalent to the nerve of its homotopy category. -/
theorem isWeakEquivalence_toChains
    {η : 𝟭 (NUpleSimplicialSpace.{u} 1) ⟶ hoCatFunctor 0 ⋙ chainNerve}
    (hη : ∀ W, Nonempty (hoCat.map (η.app W) ≅ toHoCat (Cat.of (hoCat W))))
    {W : NUpleSimplicialSpace.{u} 1} (hW : IsNCategory W) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((η.app W).app K) := by
  let A : Cat.{u, u} := Cat.of (hoCat W)
  let f : W ⟶ chainNerve.obj A := η.app W
  obtain ⟨θ⟩ : Nonempty (hoCat.map f ≅ toHoCat A) := hη W
  have sW : IsSegalSpace W.zeroSlice := isSegalSpace_zeroSlice_of_isNFoldSegal hW.1.1
  have h₁ : (toHoCat A).Full := inferInstance
  have h₂ : (toHoCat A).Faithful := inferInstance
  have h₃ : (hoCat.map f).Full := @Functor.Full.of_iso _ _ _ _ _ _ h₁ θ.symm
  have h₄ : (hoCat.map f).Faithful := @Functor.Faithful.of_iso _ _ _ _ _ _ h₂ θ.symm
  have dW (x y : W.Obj) : IsHomotopicallyDiscrete ((W.homSpace x y).obj (op (zeroIndex 0))) :=
    (hW.2 x y).2
  have dA (x y : W.Obj) : IsHomotopicallyDiscrete
      (((chainNerve.obj A).homSpace (objMap f x) (objMap f y)).obj (op (zeroIndex 0))) :=
    isHomotopicallyDiscrete_homSpace_chainNerve _ _
  have hmap (x y : W.Obj) : IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex 0))) :=
    @isWeakEquivalence_homSpaceMap W (chainNerve.obj A) f sW (isSegalSpace_zeroSlice_chainNerve A)
      h₃ h₄ x y (dW x y) (dA x y)
  have hobj (y : (chainNerve.obj A).Obj) :
      ∃ x : W.Obj, IsEquivalentObj (chainNerve.obj A) (objMap f x) y := by
    obtain ⟨b, rfl⟩ := chainVertex_surjective y
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 b
    obtain ⟨a, ha⟩ := chainVertex_surjective (objMap f x)
    have i : (toHoCat A).obj a ≅ (toHoCat A).obj (hoCat.mk x) :=
      eqToIso (congrArg hoCat.mk ha) ≪≫ θ.app (hoCat.mk x)
    have h : IsEquivalentObj (chainNerve.obj A) (chainVertex a) (chainVertex (hoCat.mk x : A)) :=
      isEquivalentObj_chainVertex_iff.2 ⟨(toHoCat A).preimageIso i⟩
    exact ⟨x, ha ▸ h⟩
  exact isWeakEquivalence_app_of_homSpaceMap hW.1 (isCompleteNFoldSegal_chainNerve A) hobj hmap K

end FurtherProofs.CatC
