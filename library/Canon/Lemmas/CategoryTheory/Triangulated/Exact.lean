import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Exact functors of triangulated categories

We call a functor between triangulated categories exact if it takes distinguished triangles to
distinguished triangles for some connecting morphisms. This follows from the existence of a
compatible isomorphism with shifts, but it does not need the choice of such an isomorphism.

## Main definitions

* `CategoryTheory.Functor.IsTriangleExact`: exact functors.

## Main results

* Inverse images of triangulated subcategories under exact functors are triangulated.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory.Functor

variable {𝒯 𝒮 : Type*} [Category* 𝒯] [Category* 𝒮] [Preadditive 𝒯] [Preadditive 𝒮]
  [HasZeroObject 𝒯] [HasZeroObject 𝒮] [HasShift 𝒯 ℤ] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒮]

/-- A functor between triangulated categories is exact if it is additive and takes distinguished
triangles to distinguished triangles, for some connecting morphisms. -/
class IsTriangleExact (D : 𝒯 ⥤ 𝒮) : Prop extends D.Additive where
  exists_distinguished (T : Triangle 𝒯) (hT : T ∈ distTriang 𝒯) :
    ∃ δ : D.obj T.obj₃ ⟶ (D.obj T.obj₁)⟦(1 : ℤ)⟧,
      Triangle.mk (D.map T.mor₁) (D.map T.mor₂) δ ∈ distTriang 𝒮

variable (D : 𝒯 ⥤ 𝒮)

section

variable [D.IsTriangleExact]

/-- An exact functor takes the shift of an object to the shift of its value. -/
theorem nonempty_obj_shift_one_iso (K : 𝒯) :
    Nonempty (D.obj (K⟦(1 : ℤ)⟧) ≅ (D.obj K)⟦(1 : ℤ)⟧) := by
  obtain ⟨δ, h⟩ := IsTriangleExact.exists_distinguished (D := D) _ (contractible_distinguished₂ K)
  have : IsIso δ := (Triangle.isZero₂_iff_isIso₃ _ h).1 (D.map_isZero (isZero_zero 𝒯))
  exact ⟨@asIso _ _ _ _ δ this⟩

/-- The objects whose values under an exact functor belong to a triangulated subcategory form a
triangulated subcategory. -/
theorem IsTriangleExact.isTriangulated_inverseImage (P : ObjectProperty 𝒮) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : (P.inverseImage D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero 𝒯, P.prop_of_isZero (D.map_isZero (isZero_zero 𝒯))⟩
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    obtain ⟨h⟩ : Nonempty (∀ K, D.obj (K⟦(1 : ℤ)⟧) ≅ (D.obj K)⟦(1 : ℤ)⟧) :=
      ⟨fun K ↦ (D.nonempty_obj_shift_one_iso K).some⟩
    induction n using Int.induction_on with
    | zero => exact P.prop_of_iso (D.mapIso ((shiftFunctorZero 𝒯 ℤ).symm.app K)) hK
    | succ n ih =>
      exact P.prop_of_iso ((h _).symm ≪≫ D.mapIso
        ((shiftFunctorAdd' 𝒯 (n : ℤ) 1 (n + 1) rfl).symm.app K)) (P.le_shift (1 : ℤ) _ ih)
    | pred n ih =>
      exact (P.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).1 (P.prop_of_iso (D.mapIso
        ((shiftFunctorAdd' 𝒯 (-n - 1 : ℤ) 1 (-n) (by lia)).app K) ≪≫ h _) ih)⟩
  ext₂' T hT h₁ h₃ := by
    obtain ⟨δ, h⟩ := IsTriangleExact.exists_distinguished (D := D) T hT
    exact ObjectProperty.le_isoClosure _ _ (P.ext_of_isTriangulatedClosed₂ _ h h₁ h₃)

end

variable {𝒰 : Type*} [Category* 𝒰] [Preadditive 𝒰] [HasZeroObject 𝒰] [HasShift 𝒰 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive] [Pretriangulated 𝒰]

/-- The composition of a triangulated functor and an exact one is exact. -/
instance (V : 𝒰 ⥤ 𝒯) [V.CommShift ℤ] [V.IsTriangulated] [D.IsTriangleExact] :
    (V ⋙ D).IsTriangleExact where
  exists_distinguished T hT := by
    obtain ⟨δ, h⟩ := IsTriangleExact.exists_distinguished (D := D) _ (V.map_distinguished T hT)
    exact ⟨δ, h⟩

/-- Exactness can be checked after a fully faithful triangulated functor. -/
theorem isTriangleExact_of_comp (V : 𝒮 ⥤ 𝒰) [V.CommShift ℤ] [V.IsTriangulated] [V.Full] [V.Faithful]
    [(D ⋙ V).IsTriangleExact] : D.IsTriangleExact where
  toAdditive := ⟨fun {_ _ f g} ↦ V.map_injective (by
    rw [V.map_add]
    exact (D ⋙ V).map_add)⟩
  exists_distinguished T hT := by
    obtain ⟨δ, h⟩ := IsTriangleExact.exists_distinguished (D := D ⋙ V) T hT
    obtain ⟨δ', hδ⟩ := V.map_surjective (δ ≫ (V.commShiftIso (1 : ℤ)).inv.app _)
    obtain rfl : V.map δ' ≫ (V.commShiftIso (1 : ℤ)).hom.app _ = δ := by simp [hδ]
    exact ⟨δ', (V.map_distinguished_iff _).1 h⟩

end CategoryTheory.Functor
