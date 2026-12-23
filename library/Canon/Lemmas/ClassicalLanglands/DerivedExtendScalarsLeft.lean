import Canon.ClassicalLanglands.DerivedExtendScalars
import Canon.Lemmas.ClassicalLanglands.DerivedExtendScalarsFlat
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Derived extension of scalars is a left derived functor

`ModuleCat.derivedExtendScalars φ` is the left adjoint of restriction of scalars on derived
categories. It is the left derived functor of `- ⊗_A A'` on complexes of modules, in Mathlib's
sense of `CategoryTheory.Functor.IsLeftDerivedFunctor`.

## Main results

* `CategoryTheory.Functor.isLeftDerivedFunctor_of_exists_resolution`: a natural transformation
  that is an isomorphism at enough objects, between which all maps lift, makes a functor left
  derived.
* `CategoryTheory.Adjunction.exists_isLeftDerivedFunctor_of_isKProjective`: a left adjoint of the
  functor that an exact functor `G` induces on derived categories is the left derived functor of
  the left adjoint of `G`.
* `ModuleCat.exists_isLeftDerivedFunctor_derivedExtendScalars`: the case of extension of scalars.
-/

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory

namespace Functor

variable {C D E : Type*} [Category C] [Category D] [Category E] (L : C ⥤ D)
  (W : MorphismProperty C) [L.IsLocalization W] {F : C ⥤ E}

/-- Let every object `X` have a map `p X : P X ⟶ X` in `W`, such that every map `X ⟶ Y` lifts to
`P X ⟶ P Y` after localisation. Then a natural transformation `α : L ⋙ LF ⟶ F` that is an
isomorphism at all `P X` makes `LF` a left derived functor of `F`. -/
theorem isLeftDerivedFunctor_of_exists_resolution {P : C → C} (p : ∀ X, P X ⟶ X)
    (hp : ∀ X, W (p X))
    (hl : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : P X ⟶ P Y, L.map g ≫ L.map (p Y) = L.map (p X) ≫ L.map f)
    (LF : D ⥤ E) (α : L ⋙ LF ⟶ F) (hα : ∀ X, IsIso (α.app (P X))) :
    LF.IsLeftDerivedFunctor α W := by
  have hLp : ∀ X, IsIso (L.map (p X)) := fun X => Localization.inverts L W _ (hp X)
  have key : ∀ (G : D ⥤ E) (β : L ⋙ G ⟶ F), ∃! γ : G ⟶ LF, whiskerLeft L γ ≫ α = β := by
    intro G β
    let t (X : C) : G.obj (L.obj X) ⟶ LF.obj (L.obj X) :=
      CategoryTheory.inv (G.map (L.map (p X))) ≫ β.app (P X) ≫
        CategoryTheory.inv (α.app (P X)) ≫ LF.map (L.map (p X))
    have ht (X : C) : G.map (L.map (p X)) ≫ t X =
        β.app (P X) ≫ CategoryTheory.inv (α.app (P X)) ≫ LF.map (L.map (p X)) := by
      simp [t]
    have hn ⦃X Y : C⦄ (f : X ⟶ Y) : G.map (L.map f) ≫ t Y = t X ≫ LF.map (L.map f) := by
      obtain ⟨g, hg⟩ := hl f
      rw [← cancel_epi (G.map (L.map (p X))), ← Category.assoc, ← G.map_comp, ← hg, G.map_comp,
        Category.assoc, ht, reassoc_of% ht]
      have h₁ : G.map (L.map g) ≫ β.app (P Y) = β.app (P X) ≫ F.map g := β.naturality g
      have h₂ : LF.map (L.map g) ≫ α.app (P Y) = α.app (P X) ≫ F.map g := α.naturality g
      rw [reassoc_of% h₁, ← LF.map_comp, ← hg, LF.map_comp]
      have h₃ : F.map g ≫ CategoryTheory.inv (α.app (P Y)) =
          CategoryTheory.inv (α.app (P X)) ≫ LF.map (L.map g) := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h₂]
      rw [reassoc_of% h₃]
    refine ⟨Localization.liftNatTrans L W (L ⋙ G) (L ⋙ LF) G LF ⟨t, hn⟩, ?_, fun γ hγ => ?_⟩
    · ext X
      simp only [NatTrans.comp_app, whiskerLeft_app, Localization.liftNatTrans_app]
      dsimp
      simp only [Category.comp_id, Category.id_comp]
      have h₁ : G.map (L.map (p X)) ≫ β.app X = β.app (P X) ≫ F.map (p X) := β.naturality (p X)
      have h₂ : LF.map (L.map (p X)) ≫ α.app X = α.app (P X) ≫ F.map (p X) := α.naturality (p X)
      rw [← cancel_epi (G.map (L.map (p X))), reassoc_of% ht, h₂, IsIso.inv_hom_id_assoc, h₁]
    · refine Localization.natTrans_ext L W fun X => ?_
      have hR : γ.app (L.obj (P X)) ≫ α.app (P X) = β.app (P X) := congr_app hγ (P X)
      have h₁ : G.map (L.map (p X)) ≫ γ.app (L.obj X) =
          γ.app (L.obj (P X)) ≫ LF.map (L.map (p X)) := γ.naturality _
      simp only [Localization.liftNatTrans_app]
      dsimp
      simp only [Category.comp_id, Category.id_comp]
      rw [← cancel_epi (G.map (L.map (p X))), ht, h₁, ← hR]
      simp
  exact (isLeftDerivedFunctor_iff_isRightKanExtension _ _ W).2
    ⟨⟨Limits.IsTerminal.ofUniqueHom
      (fun G => CostructuredArrow.homMk (key G.left G.hom).choose
        (key G.left G.hom).choose_spec.1)
      fun G m => CostructuredArrow.hom_ext _ _
        ((key G.left G.hom).choose_spec.2 m.left (CostructuredArrow.w m))⟩⟩

end Functor

namespace Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [HasDerivedCategory.{w} C]
  [HasDerivedCategory.{w'} D]

/-- The map from a complex to the restriction of its extension is natural. -/
theorem Q_map_comp_derivedUnitAt {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Q.map f ≫ derivedUnitAt adj L = derivedUnitAt adj K ≫
      G.mapDerivedCategory.map (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map f)) := by
  rw [derivedUnitAt_comp, derivedUnitAt, ← Category.assoc, ← Functor.map_comp]
  congr 2
  ext n : 1
  change f.f n ≫ adj.homEquiv _ _ (𝟙 _) = adj.homEquiv _ _ (F.map (f.f n))
  rw [← adj.homEquiv_naturality_left, Category.comp_id]

/-- A left adjoint `F'` of the functor that an exact functor `G` induces on derived categories is
the left derived functor of a left adjoint `F` of `G`, if complexes have K-projective
resolutions. -/
theorem exists_isLeftDerivedFunctor_of_isKProjective (adj : F ⊣ G)
    (h : ∀ K : CochainComplex C ℤ,
      ∃ (P : CochainComplex C ℤ) (p : P ⟶ K), P.IsKProjective ∧ QuasiIso p)
    {F' : DerivedCategory C ⥤ DerivedCategory D} (adj' : F' ⊣ G.mapDerivedCategory) :
    ∃ α : DerivedCategory.Q ⋙ F' ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q,
      F'.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  choose P p hP hp using h
  let α : DerivedCategory.Q ⋙ F' ⟶
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    { app K := (adj'.homEquiv _ _).symm (derivedUnitAt adj K)
      naturality K L f := by
        dsimp
        rw [← adj'.homEquiv_naturality_left_symm, ← adj'.homEquiv_naturality_right_symm,
          Q_map_comp_derivedUnitAt] }
  refine ⟨α, Functor.isLeftDerivedFunctor_of_exists_resolution DerivedCategory.Q _ p hp ?_ F' α ?_⟩
  · intro K L f
    obtain ⟨g, hg⟩ := Q_map_surjective (K := P K) (L := P L)
      (DerivedCategory.Q.map (p K) ≫ DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map (p L)))
    exact ⟨g, by simpa using congrArg (· ≫ DerivedCategory.Q.map (p L)) hg⟩
  · intro K
    have hη := bijective_derivedUnitAt_comp adj (P K)
    obtain ⟨b, hb⟩ := (hη (F'.obj (DerivedCategory.Q.obj (P K)))).surjective
      (adj'.homEquiv _ _ (𝟙 _))
    refine ⟨b, ?_, ?_⟩
    · apply (adj'.homEquiv _ _).injective
      rw [adj'.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact hb
    · apply (hη _).injective
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (G.mapDerivedCategory.map_id _)).trans
        (Category.comp_id _)).symm
      refine (congrArg (_ ≫ ·) (G.mapDerivedCategory.map_comp b _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
      rw [← adj'.homEquiv_naturality_right, Category.id_comp]
      exact Equiv.apply_symm_apply _ _

end Adjunction

end CategoryTheory

namespace ModuleCat

variable {A A' : CommRingCat.{u}} (φ : A ⟶ A') [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A')]

/-- Extension of scalars is additive. -/
local instance : (extendScalars.{u, u, u} φ.hom).Additive :=
  (extendRestrictScalarsAdj.{u, u, u} φ.hom).left_adjoint_additive

/-- `- ⊗^L_A A'` is the left derived functor of `- ⊗_A A'` on complexes of modules. -/
theorem exists_isLeftDerivedFunctor_derivedExtendScalars :
    ∃ α : DerivedCategory.Q ⋙ derivedExtendScalars φ ⟶
        (extendScalars.{u, u, u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q,
      (derivedExtendScalars φ).IsLeftDerivedFunctor α
        (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) :=
  (extendRestrictScalarsAdj.{u, u, u} φ.hom).exists_isLeftDerivedFunctor_of_isKProjective
    (fun K ↦ CochainComplex.exists_isKProjective_quasiIso K) (derivedExtendScalarsAdj φ)

end ModuleCat
