import Canon.Lemmas.DerivedGeometry.ClassifyingStack.CofreeCriterion
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Functors from the derived category of comodules to stable homotopy categories

The criterion `Comod.isEquivalence_of_cofree` for a functor to the homotopy category of a stable
∞-category, with suspension as shift and cofibre triangles as distinguished triangles.

## Main results

* `Comod.isEquivalence_of_isStableCategory`.
-/

open CategoryTheory Limits Pretriangulated SSet InfinityCat InfinityFoundations
open scoped ZeroObject

universe w u' u

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k A)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- A functor that keeps zero objects and is the forgetful functor after one that does keeps zero
maps. -/
theorem preservesZeroMorphisms_of_forgetDerived {S : Type*} [Category S] [Preadditive S]
    {Φ : DerivedCategory (Comod.{u, u, u} k A) ⥤ S} [Φ.Additive]
    {U : S ⥤ DerivedCategory (ModuleCat.{u} k)} (α : Φ ⋙ U ≅ forgetDerived k A) :
    U.PreservesZeroMorphisms where
  map_zero X Y := by
    have h₀ : IsZero (0 : DerivedCategory (Comod.{u, u, u} k A)) := isZero_zero _
    have hU : IsZero (U.obj (Φ.obj 0)) :=
      ((forgetDerived k A).map_isZero h₀).of_iso (α.app _)
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ Φ.obj 0) ≫ (0 : Φ.obj 0 ⟶ Y) from zero_comp.symm,
      U.map_comp]
    exact hU.eq_of_tgt (U.map (0 : X ⟶ Φ.obj 0)) 0 ▸ zero_comp

/-- **The criterion in a stable ∞-category.** -/
theorem isEquivalence_of_isStableCategory {C : SSet.{u'}} (hC : IsStableCategory C)
    (Φ : DerivedCategory (Comod.{u, u, u} k A) ⥤ hoFunctor.obj C)
    {U : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} k)} (α : Φ ⋙ U ≅ forgetDerived k A)
    (hP : ∀ (X : hoFunctor.obj C) (W : DerivedCategory (ModuleCat.{u} k)),
      Function.Bijective (valueAtCofree Φ α : (X ⟶ Φ.obj ((cofreeDerived k A).obj W)) → _))
    (hcons : ∀ {X Y : hoFunctor.obj C} (f : X ⟶ Y), IsIso (U.map f) → IsIso f)
    (hdim : ∃ N : ℕ, ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1))
    (hsum : ∀ [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
      (_ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))), Φ.Additive ∧
      (∀ T : Triangle (DerivedCategory (Comod.{u, u, u} k A)), T ∈ distTriang _ →
        ∀ (X : hoFunctor.obj C) (f : X ⟶ Φ.obj T.obj₂),
          f ≫ Φ.map T.mor₂ = 0 → ∃ g, g ≫ Φ.map T.mor₁ = f) ∧
      ∀ Y : DerivedCategory (Comod.{u, u, u} k A),
        Nonempty ((Φ.obj (Y⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ Φ.obj Y)) :
    Φ.IsEquivalence := by
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  let := hoPreadditive hC
  let := suspensionHasShift hC
  let φ := suspensionShiftIso hC
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC φ
  obtain ⟨hadd, hexact, hshift⟩ := hsum φ
  have := preservesZeroMorphisms_of_forgetDerived α
  obtain ⟨N, hN⟩ := hdim
  exact isEquivalence_of_cofree hP hexact N hN hshift hcons

end Comod
