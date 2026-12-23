import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors from a functorial resolution

Let `L` be a localisation at `W`, `ε : R ⟶ 𝟭` a natural transformation with components in `W`,
and `F` a functor that inverts the components of `ε` at the objects `R X`. A lift of `R ⋙ F`
along `L` is then a left derived functor of `F`. Also, adjunctions pass along equivalences of
both categories.
-/

namespace CategoryTheory

variable {C D E : Type*} [Category C] [Category D] [Category E]

namespace Functor

variable (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {F : C ⥤ E} {R : C ⥤ C}

/-- A natural transformation `α : L ⋙ LF ⟶ F` that is an isomorphism at the resolved objects
`R X` makes `LF` a left derived functor. -/
theorem isLeftDerivedFunctor_of_isIso_app (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X)) (LF : D ⥤ E)
    (α : L ⋙ LF ⟶ F) (hα : ∀ X, IsIso (α.app (R.obj X))) :
    LF.IsLeftDerivedFunctor α W := by
  have hLε : ∀ X, IsIso (L.map (ε.app X)) := fun X => Localization.inverts L W _ (hε X)
  have key : ∀ (G : D ⥤ E) (β : L ⋙ G ⟶ F),
      ∃! γ : G ⟶ LF, whiskerLeft L γ ≫ α = β := by
    intro G β
    have hβ : ∀ {X Y : C} (f : X ⟶ Y), G.map (L.map f) ≫ β.app Y = β.app X ≫ F.map f :=
      fun f => β.naturality f
    have hαn : ∀ {X Y : C} (f : X ⟶ Y), LF.map (L.map f) ≫ α.app Y = α.app X ≫ F.map f :=
      fun f => α.naturality f
    have hεL : ∀ {X Y : C} (f : X ⟶ Y), L.map (R.map f) ≫ L.map (ε.app Y) =
        L.map (ε.app X) ≫ L.map f := fun f => by
      rw [← L.map_comp, ε.naturality f, L.map_comp]
      rfl
    have hαinv : ∀ {X Y : C} (f : X ⟶ Y), F.map (R.map f) ≫ CategoryTheory.inv (α.app (R.obj Y)) =
        CategoryTheory.inv (α.app (R.obj X)) ≫ LF.map (L.map (R.map f)) := fun f => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (hαn (R.map f)).symm
    have hεn : ∀ {X Y : C} (f : X ⟶ Y), G.map (L.map f) ≫ CategoryTheory.inv
        (G.map (L.map (ε.app Y))) =
          CategoryTheory.inv (G.map (L.map (ε.app X))) ≫ G.map (L.map (R.map f)) := by
      intro X Y f
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact ((G.map_comp _ _).symm.trans
        ((congrArg G.map (hεL f).symm).trans (G.map_comp _ _)))
    let τ : L ⋙ G ⟶ L ⋙ LF :=
      { app := fun X => CategoryTheory.inv (G.map (L.map (ε.app X))) ≫ β.app (R.obj X) ≫
          CategoryTheory.inv (α.app (R.obj X)) ≫ LF.map (L.map (ε.app X))
        naturality := fun X Y f => by
          dsimp
          rw [← Category.assoc, hεn f, Category.assoc, reassoc_of% hβ (R.map f),
            reassoc_of% hαinv f, ← Functor.map_comp, hεL f, Functor.map_comp]
          simp }
    refine ⟨Localization.liftNatTrans L W (L ⋙ G) (L ⋙ LF) G LF τ, ?_, fun γ hγ => ?_⟩
    · ext X
      simp only [NatTrans.comp_app, whiskerLeft_app, Localization.liftNatTrans_app]
      dsimp [τ]
      simp only [Category.comp_id, Category.id_comp, Category.assoc]
      have hn : LF.map (L.map (ε.app X)) ≫ α.app X = α.app (R.obj X) ≫ F.map (ε.app X) :=
        hαn (ε.app X)
      rw [hn, IsIso.inv_hom_id_assoc, IsIso.inv_comp_eq]
      exact (hβ (ε.app X)).symm
    · refine Localization.natTrans_ext L W fun X => ?_
      have hR : γ.app (L.obj (R.obj X)) ≫ α.app (R.obj X) = β.app (R.obj X) :=
        congr_app hγ (R.obj X)
      have hn : G.map (L.map (ε.app X)) ≫ γ.app (L.obj X) =
          γ.app (L.obj (R.obj X)) ≫ LF.map (L.map (ε.app X)) := γ.naturality _
      simp only [Localization.liftNatTrans_app]
      dsimp [τ]
      simp only [Category.comp_id, Category.id_comp]
      rw [IsIso.eq_inv_comp, hn, ← hR]
      simp
  exact (isLeftDerivedFunctor_iff_isRightKanExtension _ _ W).2
    ⟨⟨Limits.IsTerminal.ofUniqueHom
      (fun G => CostructuredArrow.homMk (key G.left G.hom).choose
        (key G.left G.hom).choose_spec.1)
      fun G m => CostructuredArrow.hom_ext _ _
        ((key G.left G.hom).choose_spec.2 m.left (CostructuredArrow.w m))⟩⟩

/-- A lift along the localisation of the functor on resolutions is a left derived functor. -/
theorem isLeftDerivedFunctor_of_resolution (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X))
    (hF : ∀ X, IsIso (F.map (ε.app (R.obj X)))) (LF : D ⥤ E) (e : L ⋙ LF ≅ R ⋙ F) :
    LF.IsLeftDerivedFunctor (e.hom ≫ whiskerRight ε F : L ⋙ LF ⟶ F) W :=
  isLeftDerivedFunctor_of_isIso_app L W ε hε LF _ fun X => by
    have := hF X
    simp only [NatTrans.comp_app, whiskerRight_app]
    infer_instance

end Functor

/-- An adjunction transported along equivalences of both categories. -/
def Adjunction.transport {C' D' : Type*} [Category C'] [Category D'] (eC : C' ≌ C) (eD : D' ≌ D)
    {S : C ⥤ D} {T : D ⥤ C} (adj : S ⊣ T) {R : D' ⥤ C'}
    (i : eD.functor ⋙ T ⋙ eC.inverse ≅ R) : (eC.functor ⋙ S ⋙ eD.inverse) ⊣ R :=
  ((eC.toAdjunction.comp (adj.comp eD.symm.toAdjunction))).ofNatIsoRight
    ((Functor.associator _ _ _) ≪≫ i)

end CategoryTheory
