import Canon.Lemmas.EtaleDuality.Engine.GermStalk
import Canon.Lemmas.EtaleDuality.Engine.UnitSheaf
import Canon.Lemmas.StatementNotions.EtaleCohomology.Flasque

/-!
# The units of base changes commute with filtered colimits

Let `κ` be a finite ring. The additive maps from `κ` to the units of rings commute with filtered
colimits. So do those to the units of the functions on the base changes along a morphism of affine
schemes.

## Main definitions

* `EtaleDuality.unitPresheaf κ x`: the maps to the units of the functions on base changes along `x`.
* `EtaleDuality.unitPresheafIso`: the base changes of spectra are given by tensor products.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
  MonoidalCategory

noncomputable section

namespace EtaleDuality

/-- Ring homomorphisms from a finitely presented ring commute with filtered colimits. -/
theorem preservesFilteredColimits_coyoneda (S : CommRingCat.{u})
    (hS : (Int.castRingHom S).FinitePresentation) :
    PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op S)) where
  preserves_filtered_colimits J _ _ := ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨by
    let R : CommRingCat.{u} := .of (ULift.{u} ℤ)
    let i (T : CommRingCat.{u}) : R ⟶ T := CommRingCat.isInitial.to T
    have hi {T : CommRingCat.{u}} (a b : R ⟶ T) : a = b := CommRingCat.isInitial.hom_ext a b
    let α : (Functor.const J).obj R ⟶ F := { app j := i _, naturality _ _ _ := hi _ _ }
    have hS : (i S).hom.FinitePresentation := by
      rw [hi (i S) (CommRingCat.ofHom ((Int.castRingHom S).comp
        (ULift.ringEquiv (R := ℤ)).toRingHom))]
      exact hS.comp (.of_bijective (ULift.ringEquiv (R := ℤ)).bijective)
    refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
    · intro f
      obtain ⟨j, g, -, h⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit R F α (i S) c
        hc hS f fun _ ↦ hi _ _
      exact ⟨j, g, h⟩
    · intro j j' f f' h
      exact (RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit R F α (i S) c hc
        (RingHom.FiniteType.of_finitePresentation hS).essFiniteType f (hi _ _) f' (hi _ _) h)⟩⟩⟩

variable (κ : Type u) [CommRing κ]

/-- The additive maps from `κ` to units commute with filtered colimits of rings if `κ` is finite. -/
instance [Finite κ] : PreservesFilteredColimitsOfSize.{u, u} (unitFunctor κ) where
  preserves_filtered_colimits J _ _ := by
    have h : Algebra.FinitePresentation ℤ (MonoidAlgebra ℤ (Multiplicative κ)) :=
      .of_finiteType.1 inferInstance
    have := preservesFilteredColimits_coyoneda (.of (MonoidAlgebra ℤ (Multiplicative κ))) (by
      have h₁ := RingHom.finitePresentation_algebraMap.2 h
      rwa [RingHom.ext_int (algebraMap ℤ _) (Int.castRingHom _)] at h₁)
    let e : coyoneda.obj (op (.of (MonoidAlgebra ℤ (Multiplicative κ)))) ≅
        unitFunctor κ ⋙ forget _ :=
      NatIso.ofComponents (fun R ↦ Equiv.toIso (ConcreteCategory.homEquiv.trans
        (unitEquiv κ R).symm)) fun {R S} f ↦ by
          ext x
          refine (unitEquiv κ S).injective (((unitEquiv κ S).apply_symm_apply _).trans
            (Eq.symm ((unitEquiv_map κ f _).trans ?_)))
          exact congrArg f.hom.comp ((unitEquiv κ R).apply_symm_apply x.hom)
    have := preservesColimitsOfShape_of_natIso (J := J) e
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{u} κ))

/-- The additive maps from `κ` to the units of the functions on base changes along `x : Y ⟶ X`. -/
def unitPresheaf {X Y : Scheme.{u}} (x : Y ⟶ X) : (Over X)ᵒᵖ ⥤ ModuleCat.{u} κ :=
  (Over.pullback x).op ⋙ (Over.forget Y).op ⋙ Scheme.Γ ⋙ unitFunctor κ

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]

/-- Base changes of spectra and tensor products of algebras. -/
theorem pullbackSpecIso_inv_comp_map {E E' : CommAlgCat.{u} A} (f : E ⟶ E') :
    (pullbackSpecIso A E' C).inv ≫
        ((Over.pullback (specMap A C)).map ((specOver A).map f).unop).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map f.hom (.id A C)).toRingHom) ≫
        (pullbackSpecIso A E C).inv := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullbackSpecIso_inv_fst A E C)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pullbackSpecIso_inv_fst A E' C)).trans ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))).trans (Spec.map_comp _ _))))
    exact ((Algebra.TensorProduct.map_tmul f.hom (.id A C) x 1).trans
      (congrArg (f.hom x ⊗ₜ[A] ·) (map_one _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullbackSpecIso_inv_snd A E C)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (pullbackSpecIso_inv_snd A E' C).trans ((congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ ?_))).trans (Spec.map_comp _ _))
    exact ((Algebra.TensorProduct.map_tmul f.hom (.id A C) 1 x).trans
      (congrArg (· ⊗ₜ[A] x) (map_one f.hom))).symm

/-- The functions on affine schemes are natural. -/
theorem gamma_map_comp_gammaSpecIso {P P' : Scheme.{u}} {R R' : CommRingCat.{u}} (i : P ≅ Spec R)
    (i' : P' ≅ Spec R') {a : P' ⟶ P} {φ : R ⟶ R'} (h : i'.inv ≫ a = Spec.map φ ≫ i.inv) :
    Scheme.Γ.map a.op ≫ (Scheme.Γ.mapIso i'.symm.op ≪≫ ΓSpecIso R').hom =
      (Scheme.Γ.mapIso i.symm.op ≪≫ ΓSpecIso R).hom ≫ φ := by
  have h₁ : (Spec.map φ).appTop ≫ (ΓSpecIso R').hom = (ΓSpecIso R).hom ≫ φ := ΓSpecIso_naturality φ
  have h₂ : a.appTop ≫ i'.inv.appTop = i.inv.appTop ≫ (Spec.map φ).appTop := by
    rw [← Hom.comp_appTop, ← Hom.comp_appTop, h]
  change a.appTop ≫ i'.inv.appTop ≫ _ = (i.inv.appTop ≫ _) ≫ φ
  rw [Category.assoc, ← h₁, reassoc_of% h₂]

/-- The functions on the base change of the spectrum of an algebra are a tensor product. -/
def functionsPullbackIso :
    specOver A ⋙ (Over.pullback (specMap A C)).op ⋙ (Over.forget _).op ⋙ Scheme.Γ ≅
      tensorRight (.of A C) ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} :=
  NatIso.ofComponents (fun E ↦ Scheme.Γ.mapIso (pullbackSpecIso A E C).symm.op ≪≫
    ΓSpecIso (.of (E ⊗[A] C))) fun {E E'} f ↦ gamma_map_comp_gammaSpecIso (pullbackSpecIso A E C)
      (pullbackSpecIso A E' C) (pullbackSpecIso_inv_comp_map A C f)

/-- The additive maps from `κ` to the units of the functions on base changes of spectra. -/
def unitPresheafIso : specOver A ⋙ unitPresheaf κ (specMap A C) ≅
    tensorRight (.of A C) ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ unitFunctor κ :=
  Functor.isoWhiskerRight (functionsPullbackIso A C) (unitFunctor κ)

instance [Finite κ] : PreservesFilteredColimitsOfSize.{u, u}
    (specOver A ⋙ unitPresheaf κ (specMap A C)) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesColimitsOfShape J (tensorRight (CommAlgCat.of A C) ⋙
      forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ unitFunctor κ) := inferInstance
    exact preservesColimitsOfShape_of_natIso (unitPresheafIso κ A C).symm

end EtaleDuality
