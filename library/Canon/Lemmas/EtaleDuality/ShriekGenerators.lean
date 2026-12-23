import Canon.Lemmas.Algebra.Homology.DerivedCategory.Separating
import Canon.Lemmas.EtaleDuality.DualConstant
import Canon.Lemmas.EtaleDuality.Engine.AffineGenerators

/-!
# Extensions by zero of constant sheaves detect isomorphisms

The extensions by zero of the constant sheaf from the affine étale schemes over `X` separate the
morphisms of étale sheaves on `X`. So their shifts detect isomorphisms in the derived category.

## Main results

* `EtaleDuality.isSeparating_shriek_unitConstant`: these sheaves separate the morphisms.
* `EtaleDuality.isIso_of_bijective_shriek`: they detect isomorphisms of complexes.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open DerivedCategory

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- The extensions by zero of the constant sheaf from affine étale schemes separate the morphisms of
étale sheaves. -/
theorem isSeparating_shriek_unitConstant {κ : Type u} [CommRing κ] {X : Scheme.{u}}
    {P : ObjectProperty (EtaleSheaf κ X)} (hP : ∀ {V : Scheme.{u}} (j : V ⟶ X) [Etale j]
      [IsAffine V], P ((EtaleSheaf.shriek κ j).obj (unitConstant κ V))) : P.IsSeparating := by
  refine fun F G f g h ↦ isSeparating_affineFreeSheaves _ _ ?_
  rintro _ ⟨V⟩ t
  let W := (AffineEtale.Spec X).obj V
  have : Etale W.hom := W.prop
  have : IsAffine W.left := inferInstanceAs (IsAffine (Spec _))
  let T : W.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 W.left) inferInstance
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let adj := (constantSheafAdj W.left.smallEtaleTopology (ModuleCat.{u} κ) hT).comp
    (EtaleSheaf.shriekRestrictAdj κ W.hom)
  let i : W.hom.etaleCompose.obj T ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  let s : F.obj.obj (op W) := t.hom.app _ (freeSection W)
  let a : ModuleCat.of κ κ ⟶ F.obj.obj (op (W.hom.etaleCompose.obj T)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton κ _ (F.obj.map i.hom.op s))
  have h₁ := congrArg (adj.homEquiv (.of κ κ) G)
    (h _ (hP (V := W.left) W.hom) ((adj.homEquiv (.of κ κ) F).symm a))
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply] at h₁
  have h₂ : f.hom.app _ ((1 : κ) • F.obj.map i.hom.op s) =
    g.hom.app _ ((1 : κ) • F.obj.map i.hom.op s) := congr(($h₁).hom (1 : κ))
  rw [one_smul, NatTrans.naturality_apply, NatTrans.naturality_apply] at h₂
  exact freeSheaf_hom_ext ((ConcreteCategory.bijective_of_isIso (G.obj.map i.hom.op)).injective h₂)

attribute [local instance] Sheaf.monoidalCategory

/-- A morphism of complexes of étale sheaves is an isomorphism if composition with it is a bijection
for the morphisms from the shifts of the extensions by zero of the constant sheaf from affine étale
schemes. -/
theorem isIso_of_bijective_shriek {κ : Type u} [Field κ] {X : Scheme.{u}}
    {K L : DerivedCategory (EtaleSheaf κ X)} (ψ : K ⟶ L)
    (h : ∀ {V : Scheme.{u}} (j : V ⟶ X) [Etale j] [IsAffine V] (n : ℤ), Function.Bijective fun φ :
      (EtaleSheaf.shriek κ j).mapDerivedCategory.obj ((singleFunctor _ n).obj (𝟙_ _)) ⟶ K ↦
        φ ≫ ψ) : IsIso ψ := by
  refine isIso_of_isSeparating (P := fun A ↦ ∀ n, Function.Bijective
    fun φ : (singleFunctor _ n).obj A ⟶ K ↦ φ ≫ ψ) (isSeparating_shriek_unitConstant
      fun {V} j _ _ n ↦ ?_) ψ fun _ h ↦ h
  let e := (singleFunctor _ n).mapIso ((EtaleSheaf.shriek κ j).mapIso (constantUnitIso κ V)) ≪≫
    ((EtaleSheaf.shriek κ j).mapDerivedCategorySingleFunctor n).symm.app (𝟙_ (EtaleSheaf κ V))
  refine ⟨fun a b hab ↦ (cancel_epi e.inv).1 ((h j n).1 ?_), fun t ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hab).trans (Category.assoc _ _ _).symm)
  · obtain ⟨φ, hφ⟩ := (h j n).2 (e.inv ≫ t)
    exact ⟨e.hom ≫ φ, (Category.assoc _ _ _).trans
      ((congrArg (e.hom ≫ ·) hφ).trans (e.hom_inv_id_assoc t))⟩

end EtaleDuality
