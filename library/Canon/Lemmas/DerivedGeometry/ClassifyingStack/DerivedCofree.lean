import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.InjectiveHomology
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.Triangulated.AdamsResolution
import Mathlib.CategoryTheory.Retract

/-!
# Cofree objects in the derived category of comodules

The forgetful functor from the derived category of comodules to that of vector spaces has a
right adjoint, the derived cofree functor.  The unit is a monomorphism in cohomology and an
object with injective cohomology is a retract of a cofree one.  So, when comodules have bounded
injective dimension, every object is built from cofree objects in finitely many steps.

## Main results

* `Comod.derivedAdjunction`: the adjunction on derived categories.
* `Comod.exists_retract_cofree`: objects with injective cohomology are retracts of cofree ones.
* `Comod.prop_of_cofree`: induction from cofree objects.
-/

open CategoryTheory Limits Pretriangulated

universe w u

noncomputable section

namespace Comod

variable (k : Type u) [Field k] (A : Type u) [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The underlying space of a cofree comodule is the tensor product with `A`. -/
def cofreeForgetIso : cofree k A ⋙ forget k A ≅ tensorFunctor k A :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

instance : PreservesFiniteLimits (cofree k A) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{u, u} _

instance : PreservesFiniteColimits (tensorFunctor k A) :=
  have h : (∀ S : ShortComplex (ModuleCat.{u} k), S.Exact → (S.map (tensorFunctor k A)).Exact) ↔
      (PreservesFiniteLimits (tensorFunctor k A) ∧ PreservesFiniteColimits (tensorFunctor k A)) :=
    (Functor.exact_tfae (tensorFunctor k A)).out 1 3
  (h.1 (exact_map_tensorFunctor k A)).2

instance : PreservesFiniteColimits (cofree k A) :=
  ⟨fun J _ _ => by
    have : PreservesColimitsOfShape J (cofree k A ⋙ forget k A) :=
      preservesColimitsOfShape_of_natIso (cofreeForgetIso k A).symm
    have : ReflectsColimitsOfShape J (forget k A) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves (cofree k A) (forget k A)⟩

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- The forgetful functor on derived categories. -/
abbrev forgetDerived : DerivedCategory (Comod.{u, u, u} k A) ⥤ DerivedCategory (ModuleCat.{u} k) :=
  (forget k A).mapDerivedCategory

/-- The cofree functor on derived categories. -/
abbrev cofreeDerived : DerivedCategory (ModuleCat.{u} k) ⥤ DerivedCategory (Comod.{u, u, u} k A) :=
  (cofree k A).mapDerivedCategory

/-- On derived categories too, cofree comodules are right adjoint to forgetting. -/
def derivedAdjunction : forgetDerived k A ⊣ cofreeDerived k A :=
  (forgetCofreeAdj k A).mapDerived

variable {k A}

/-- Cofree objects have injective cohomology. -/
theorem injective_homology_cofreeDerived (Z : DerivedCategory (ModuleCat.{u} k)) (n : ℤ) :
    Injective ((DerivedCategory.homologyFunctor _ n).obj ((cofreeDerived k A).obj Z)) :=
  Injective.of_iso (((cofree k A).mapDerivedHomologyIso n).app Z).symm (injective_cofree _)

/-- The map to the cofree object is a monomorphism in cohomology. -/
theorem mono_homology_unit (X : DerivedCategory (Comod.{u, u, u} k A)) (n : ℤ) :
    Mono ((DerivedCategory.homologyFunctor _ n).map ((derivedAdjunction k A).unit.app X)) := by
  set f := (derivedAdjunction k A).unit.app X
  have : IsSplitMono ((forgetDerived k A).map f) :=
    IsSplitMono.mk' ⟨_, (derivedAdjunction k A).left_triangle_components X⟩
  have h : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) n).map
      ((forgetDerived k A).map f)) := inferInstance
  have e := ((Functor.mapArrowFunctor _ _).mapIso
    ((forget k A).mapDerivedHomologyIso n)).app (Arrow.mk f)
  exact (forget k A).mono_of_mono_map
    (((MorphismProperty.monomorphisms (ModuleCat.{u} k)).arrow_iso_iff e).1 h)

/-- An object with injective cohomology is a retract of a cofree object. -/
theorem exists_retract_cofree (X : DerivedCategory (Comod.{u, u, u} k A))
    (h : ∀ n : ℤ, Injective ((DerivedCategory.homologyFunctor _ n).obj X)) :
    ∃ Z, Nonempty (Retract X ((cofreeDerived k A).obj Z)) := by
  let K := DerivedCategory.Q.objPreimage X
  let eX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have : ∀ n, Injective (K.homology n) := fun n => Injective.of_iso
    (((DerivedCategory.homologyFunctor _ n).mapIso eX).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app K) (h n)
  have := K.quasiIso_toInjectiveHomology
  let M : CochainComplex (Comod.{u, u, u} k A) ℤ :=
    HomologicalComplex.zeroDifferential _ K.homologyObjects
  let M' := ((forget k A).mapHomologicalComplex _).obj M
  let η : M ⟶ ((cofree k A).mapHomologicalComplex _).obj M' :=
    (forgetCofreeAdj k A).mapComplexes.unit.app M
  have hη : ∀ i, Mono (η.f i) := fun i => inferInstanceAs (Mono (coactHom k A (M.X i)))
  have hM : ∀ i, Injective (M.X i) := fun i => inferInstanceAs (Injective (K.homology i))
  let r : ((cofree k A).mapHomologicalComplex _).obj M' ⟶ M :=
    { f := fun i => Injective.factorThru (𝟙 (M.X i)) (η.f i)
      comm' := fun i j _ => by
        change _ ≫ (0 : M.X i ⟶ M.X j) = (cofree k A).map ((forget k A).map 0) ≫ _
        rw [Functor.map_zero, Functor.map_zero]
        exact comp_zero.trans zero_comp.symm }
  have hr : η ≫ r = 𝟙 M := by
    ext i
    exact Injective.comp_factorThru (𝟙 (M.X i)) (η.f i)
  refine ⟨DerivedCategory.Q.obj M', ⟨?_⟩⟩
  exact (Retract.ofIso (eX.symm ≪≫ asIso (DerivedCategory.Q.map K.toInjectiveHomology))).trans
    (((⟨η, r, hr⟩ : Retract M _).map DerivedCategory.Q).trans
      (Retract.ofIso (((cofree k A).mapDerivedCategoryFactors).app M').symm))

/-- Induction from cofree objects, for families of objects, when comodules have injective
dimension at most `N`. -/
theorem prop_of_cofree {J : Type*} (P : (J → DerivedCategory (Comod.{u, u, u} k A)) → Prop)
    (hext : ∀ T : J → Triangle (DerivedCategory (Comod.{u, u, u} k A)),
      (∀ j, T j ∈ distTriang _) →
      P (fun j => (T j).obj₁) → P (fun j => (T j).obj₃) → P fun j => (T j).obj₂)
    (hretract : ∀ X Y, (∀ j, Nonempty (Retract (X j) (Y j))) → P Y → P X)
    (hcofree : ∀ Z : J → _, P fun j => (cofreeDerived k A).obj (Z j))
    (N : ℕ) (hdim : ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1))
    (X : J → DerivedCategory (Comod.{u, u, u} k A)) : P X := by
  refine (DerivedCategory.homologyFunctor _ 0).prop_of_hasInjectiveDimensionLT P hext
    (fun Y => ⟨_, (derivedAdjunction k A).unit.app Y,
      fun n => injective_homology_cofreeDerived _ n, mono_homology_unit Y⟩)
    (fun Y hY => ?_) N X fun j n => hdim _
  choose Z hZ using fun j => exists_retract_cofree (Y j) (hY j)
  exact hretract Y _ hZ (hcofree Z)

end Comod
