import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Canon.Lemmas.EtaleDuality.Dual
import Canon.Lemmas.EtaleDuality.LocalVanishing
import Canon.Lemmas.EtaleDuality.SelfDual

/-!
# Constant étale sheaves are reflexive

Let `κ` be a finite field and `X` a noetherian scheme. The constant sheaf `κ` is the unit of the
derived tensor product. So it is its own dual, and the constant sheaves of finite vector spaces are
constructible complexes that are isomorphic to the duals of their duals.

## Main results

* `EtaleDuality.nonempty_dual_unitConstant_iso`: the constant sheaf `κ` is its own dual.
* `EtaleDuality.isReflexive_constantSheaf`: constant sheaves are reflexive.
-/

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory MonoidalClosed AlgebraicGeometry
  AlgebraicGeometry.Scheme DerivedCategory Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

attribute [local instance 2000] CommRing.toRing

/-- Let `F` be an additive functor from vector spaces to a triangulated category. If the value of
`F` at `κ` belongs to a triangulated subcategory, then so do those at finite-dimensional spaces. -/
theorem prop_obj_moduleCat {κ : Type u} [Field κ] {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯]
    [HasZeroObject 𝒯] [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
    (P : ObjectProperty 𝒯) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (F : ModuleCat.{u} κ ⥤ 𝒯) [F.Additive] (h : P (F.obj (.of κ κ))) (M : ModuleCat.{u} κ)
    [Module.Finite κ M] : P (F.obj M) := by
  let Z (_ : Fin (Module.finrank κ M)) : ModuleCat.{u} κ := .of κ κ
  let e : M ≅ .of κ (∀ i, Z i) := (Module.finBasis κ M).equivFun.toModuleIso
  have : (P.inverseImage F).IsClosedUnderFiniteProducts := ⟨fun J _ ↦ inferInstance⟩
  exact (P.inverseImage F).prop_of_iso (e ≪≫ (ModuleCat.piIsoPi Z).symm).symm
    ((P.inverseImage F).prop_product fun _ ↦ h)

variable (κ : Type u) (X : Scheme.{u})

section

variable [CommRing κ]

attribute [local instance] Sheaf.monoidalCategory

/-- The constant sheaf `κ` is the unit of the tensor product. -/
def constantUnitIso : unitConstant κ X ≅ 𝟙_ (EtaleSheaf κ X) :=
  (Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} κ))).symm

variable {κ} in
/-- The constant sheaf of a finite ring on a noetherian scheme is noetherian. -/
instance [Finite κ] [IsNoetherian X] : IsNoetherianObject (unitConstant κ X) := by
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ X
  have : CompactSpace T.left := inferInstanceAs (CompactSpace X)
  let adj := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} κ) hT
  let s := (adj.unit.app (.of κ κ)).hom (1 : κ)
  have : Epi (sectionHom s) := ⟨fun {F} a b h ↦ by
    have h' := congr(($h).hom.app (op T) (freeSection T))
    rw [sectionHom_comp, sectionHom_comp, sectionHom_app_freeSection,
      sectionHom_app_freeSection] at h'
    refine (adj.homEquiv _ _).injective (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    rw [adj.homEquiv_unit, adj.homEquiv_unit]
    exact h'⟩
  exact ⟨isNoetherianObject.prop_of_epi (sectionHom s)
    (isNoetherianObject.prop_of_is (freeSheaf κ T))⟩

end

section

variable [Field κ]

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory derivedMonoidal

/-- The constant sheaf `κ` is the unit of the derived tensor product. -/
theorem nonempty_single_iso_unit : Nonempty ((singleFunctor _ 0).obj (unitConstant κ X) ≅
    𝟙_ (DerivedCategory (EtaleSheaf κ X))) :=
  ⟨(singleFunctor _ 0).mapIso (constantUnitIso κ X) ≪≫
    (DerivedTensor.unitIso (EtaleSheaf κ X)).symm⟩

/-- The constant sheaf `κ` is its own dual. -/
theorem nonempty_dual_unitConstant_iso :
    Nonempty ((dual κ X).obj (op ((singleFunctor _ 0).obj (unitConstant κ X))) ≅
      (singleFunctor _ 0).obj (unitConstant κ X)) := by
  obtain ⟨e⟩ := nonempty_single_iso_unit κ X
  exact ⟨((dual κ X).mapIso e.op).symm ≪≫ (unitNatIso.app _).symm ≪≫ e.symm⟩

/-- The unit of the derived tensor product is reflexive if it is constructible. -/
theorem isReflexive_unit (h : isConstructible (𝟙_ (DerivedCategory (EtaleSheaf κ X)))) :
    isReflexive isConstructible (toBidual κ X) (𝟙_ _) :=
  isReflexive_of_iso_dual (bidualUnit_app_comp _) h (unitNatIso.app _)
    MonoidBimodules.unit_end_comm

/-- The constant sheaf `κ` on a noetherian scheme is a constructible complex. -/
theorem isConstructible_unitConstant [Finite κ] [IsNoetherian X] :
    isConstructible ((singleFunctor _ 0).obj (unitConstant κ X)) :=
  isConstructible_ι_iff.2 (EtaleComplex.isConstructible_single
    (isNoetherianObject.prop_of_is (unitConstant κ X)) 0)

/-- The constant sheaves of finite vector spaces on a noetherian scheme are reflexive. -/
theorem isReflexive_constantSheaf [Finite κ] [IsNoetherian X] (M : ModuleCat.{u} κ) [Finite M] :
    isReflexive isConstructible (toBidual κ X)
      ((singleFunctor _ 0).obj ((constantSheaf X.smallEtaleTopology _).obj M)) := by
  obtain ⟨e⟩ := nonempty_single_iso_unit κ X
  have : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ)).Additive :=
    inferInstanceAs (Functor.const _ ⋙ presheafToSheaf X.smallEtaleTopology _).Additive
  exact prop_obj_moduleCat _
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ) ⋙ singleFunctor (EtaleSheaf κ X) 0)
    ((isReflexive isConstructible _).prop_of_iso e.symm
      (isReflexive_unit κ X (isConstructible.prop_of_iso e (isConstructible_unitConstant κ X)))) M

end

end EtaleDuality
