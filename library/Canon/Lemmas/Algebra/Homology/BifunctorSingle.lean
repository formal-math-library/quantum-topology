/-
Bifunctors at an object in one degree.
-/
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Bifunctors at an object in degree zero

The total complex of a bifunctor at an object placed in degree `0` and a complex is the functor
of one variable applied termwise, naturally in the complex.

## Main definitions

* `CochainComplex.mapBifunctorLeftSingleIso`
-/

open CategoryTheory Limits ComplexShape HomologicalComplex

noncomputable section

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [HasZeroObject C₁] [HasZeroObject C₂]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ M, (F.obj M).Additive]
  [∀ N, (F.flip.obj N).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The summand that survives when the first complex is an object in degree `0`. -/
def leftSingleInv (M : C₁) (L : CochainComplex C₂ ℤ) :
    ((F.obj M).mapHomologicalComplex (up ℤ)).obj L ⟶
      mapBifunctor ((single C₁ (up ℤ) 0).obj M) L F (up ℤ) where
  f n := (F.map (singleObjXSelf (up ℤ) 0 M).inv).app (L.X n) ≫
    ιMapBifunctor _ L F (up ℤ) 0 n n (zero_add n)
  comm' n m h := by
    dsimp
    rw [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
      mapBifunctor.ι_D₂, mapBifunctor.d₂_eq _ _ _ _ _ h _ (by simp [π])]
    have h₁ : mapBifunctor.d₁ ((single C₁ (up ℤ) 0).obj M) L F (up ℤ) 0 n m = 0 := by
      rw [mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel 0 ((up ℤ).next 0) by simp) _ _
        (by have : n + 1 = m := h; simp [π]; omega), single_obj_d, Functor.map_zero, zero_app,
        zero_comp, smul_zero]
    rw [h₁, zero_add]
    simp [← NatTrans.naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The inverse in each degree: zero on the other summands. -/
def leftSingleHom (M : C₁) (L : CochainComplex C₂ ℤ) (n : ℤ) :
    (mapBifunctor ((single C₁ (up ℤ) 0).obj M) L F (up ℤ)).X n ⟶ (F.obj M).obj (L.X n) :=
  mapBifunctorDesc fun p q h => if hp : p = 0 then
      (F.map (singleObjXIsoOfEq (up ℤ) 0 M p hp).hom).app (L.X q) ≫
        eqToHom (by subst hp; rw [show q = n by simpa [π] using h])
    else 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
instance isIso_leftSingleInv (M : C₁) (L : CochainComplex C₂ ℤ) : IsIso (leftSingleInv F M L) := by
  suffices ∀ n, IsIso ((leftSingleInv F M L).f n) from Hom.isIso_of_components _
  intro n
  refine ⟨leftSingleHom F M L n, ?_, mapBifunctor.hom_ext fun p q h => ?_⟩
  · show ((F.map _).app (L.X n) ≫ ιMapBifunctor _ _ _ _ _ _ _ _) ≫ mapBifunctorDesc _ = _
    rw [Category.assoc, ι_mapBifunctorDesc, dif_pos rfl, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, singleObjXSelf]
    simp
  · rw [leftSingleHom, ι_mapBifunctorDesc_assoc]
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = n := by simpa [π] using h
      rw [dif_pos rfl]
      simp only [eqToHom_refl, Category.comp_id]
      show (F.map _).app (L.X q) ≫ (F.map _).app (L.X q) ≫ _ = _
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp]
      simp [singleObjXSelf]
    · exact ((F.flip.obj (L.X q)).map_isZero
        (isZero_single_obj_X (up ℤ) 0 M p hp)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The total complex at an object in degree `0` and a complex, naturally in the complex. -/
def mapBifunctorLeftSingleIso (M : C₁) :
    (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))).obj
          ((single C₁ (up ℤ) 0).obj M) ≅
      (F.obj M).mapHomologicalComplex (up ℤ) :=
  (NatIso.ofComponents (fun L => asIso (leftSingleInv F M L)) fun {L L'} g => by
    ext n
    show (F.obj M).map (g.f n) ≫ (leftSingleInv F M L').f n = (leftSingleInv F M L).f n ≫
      (HomologicalComplex₂.total.map
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
          ((single C₁ (up ℤ) 0).obj M)).map g) (up ℤ)).f n
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomologicalComplex₂.ιTotal_map _ _
      (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
        ((single C₁ (up ℤ) 0).obj M)).map g) (up ℤ) 0 n n (zero_add n)).symm)
    show (F.obj M).map (g.f n) ≫ (F.map _).app _ ≫ _ =
      (F.map _).app _ ≫ (F.obj _).map (g.f n) ≫ _
    rw [← NatTrans.naturality_assoc]).symm

end CochainComplex
