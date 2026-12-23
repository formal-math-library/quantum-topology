import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Exact contravariant functors

We call a contravariant functor between triangulated categories exact if it takes distinguished
triangles to distinguished triangles for some connecting morphisms. This follows from the existence
of a compatible isomorphism with shifts, but it does not need the choice of such an isomorphism.

## Main definitions

* `CategoryTheory.Functor.IsOpExact`: exact contravariant functors.

## Main results

* `CategoryTheory.Functor.nonempty_obj_shift_iso`: they take shifts to shifts.
* `CategoryTheory.NatTrans.isTriangulated_shiftInvertible_of_isOpExact`: reflexive objects form a
  triangulated subcategory.
-/

open CategoryTheory Limits Pretriangulated Opposite ZeroObject

namespace CategoryTheory.Functor

variable {𝒯 𝒮 : Type*} [Category* 𝒯] [Category* 𝒮] [Preadditive 𝒯] [Preadditive 𝒮]
  [HasZeroObject 𝒯] [HasZeroObject 𝒮] [HasShift 𝒯 ℤ] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒮]

/-- A contravariant functor between triangulated categories is exact if it is additive and takes
distinguished triangles to distinguished triangles, for some connecting morphisms. -/
class IsOpExact (D : 𝒯ᵒᵖ ⥤ 𝒮) : Prop extends D.Additive where
  exists_distinguished (T : Triangle 𝒯) (hT : T ∈ distTriang 𝒯) :
    ∃ δ : D.obj (op T.obj₁) ⟶ (D.obj (op T.obj₃))⟦(1 : ℤ)⟧,
      Triangle.mk (D.map T.mor₂.op) (D.map T.mor₁.op) δ ∈ distTriang 𝒮

variable (D : 𝒯ᵒᵖ ⥤ 𝒮)

instance (priority := 100) [D.CommShift ℤ] [D.IsTriangulated] : D.IsOpExact where
  exists_distinguished T hT := ⟨_, D.map_distinguished _ (op_distinguished T hT)⟩

variable [D.IsOpExact]

/-- The third object of a triangle has no dual if and only if the dual of the first morphism is an
isomorphism. -/
theorem isZero_obj₃_iff_isIso_map {T : Triangle 𝒯} (hT : T ∈ distTriang 𝒯) :
    IsZero (D.obj (op T.obj₃)) ↔ IsIso (D.map T.mor₁.op) := by
  obtain ⟨δ, h⟩ := IsOpExact.exists_distinguished (D := D) T hT
  exact Triangle.isZero₁_iff_isIso₂ _ h

/-- An exact contravariant functor takes shifts to shifts. -/
theorem nonempty_obj_shift_iso (K : 𝒯) (m n : ℤ) (h : m + n = 0) :
    Nonempty (D.obj (op (K⟦m⟧)) ≅ (D.obj (op K))⟦n⟧) := by
  have h₁ (K : 𝒯) : Nonempty (D.obj (op K) ≅ (D.obj (op (K⟦(1 : ℤ)⟧)))⟦(1 : ℤ)⟧) := by
    obtain ⟨δ, h⟩ := IsOpExact.exists_distinguished (D := D) _
      (rot_of_distTriang _ (contractible_distinguished K))
    have : IsIso δ := (Triangle.isZero₂_iff_isIso₃ _ h).1 (D.map_isZero (isZero_zero 𝒯).op)
    exact ⟨@asIso _ _ _ _ δ this⟩
  obtain rfl : n = -m := by lia
  induction m using Int.induction_on generalizing K with
  | zero => exact ⟨D.mapIso ((shiftFunctorZero 𝒯 ℤ).symm.app K).op ≪≫
      (shiftFunctorZero' 𝒮 (-0 : ℤ) neg_zero).symm.app _⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih K (by lia)
    obtain ⟨b⟩ := h₁ (K⟦(n : ℤ)⟧)
    exact ⟨D.mapIso ((shiftFunctorAdd' 𝒯 (n : ℤ) 1 (n + 1) rfl).symm.app K).op ≪≫
      (shiftShiftNeg _ (1 : ℤ)).symm ≪≫ (shiftFunctor 𝒮 (-1 : ℤ)).mapIso (b.symm ≪≫ a) ≪≫
        (shiftFunctorAdd' 𝒮 (-n : ℤ) (-1) (-(n + 1)) (by lia)).symm.app _⟩
  | pred n ih =>
    obtain ⟨a⟩ := ih K (by lia)
    obtain ⟨b⟩ := h₁ (K⟦(-n - 1 : ℤ)⟧)
    exact ⟨b ≪≫ (shiftFunctor 𝒮 (1 : ℤ)).mapIso
      (D.mapIso ((shiftFunctorAdd' 𝒯 (-n - 1 : ℤ) 1 (-n) (by lia)).app K).op ≪≫ a) ≪≫
        (shiftFunctorAdd' 𝒮 (- -n : ℤ) 1 (-(-n - 1)) (by lia)).symm.app _⟩

/-- The objects whose duals belong to a triangulated subcategory form a triangulated subcategory. -/
instance (P : ObjectProperty 𝒮) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (P.inverseImage D).unop.IsTriangulated where
  exists_zero := ⟨0, isZero_zero 𝒯, P.prop_of_isZero (D.map_isZero (isZero_zero 𝒯).op)⟩
  isStableUnderShiftBy n :=
    { le_shift K hK := P.prop_of_iso
        (D.nonempty_obj_shift_iso K n (-n) (add_neg_cancel n)).some.symm (P.le_shift _ _ hK) }
  ext₂' T hT h₁ h₃ := by
    obtain ⟨δ, h⟩ := IsOpExact.exists_distinguished (D := D) T hT
    exact ObjectProperty.le_isoClosure _ _ (P.ext_of_isTriangulatedClosed₂ _ h h₃ h₁)

section

variable {𝒰 : Type*} [Category* 𝒰] [Preadditive 𝒰] [HasZeroObject 𝒰] [HasShift 𝒰 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive] [Pretriangulated 𝒰]

/-- The composition of a triangulated functor and an exact contravariant one is exact. -/
instance (V : 𝒰 ⥤ 𝒯) [V.CommShift ℤ] [V.IsTriangulated] : (V.op ⋙ D).IsOpExact where
  exists_distinguished T hT := by
    obtain ⟨δ, h⟩ := IsOpExact.exists_distinguished (D := D) _ (V.map_distinguished T hT)
    exact ⟨δ, h⟩

omit [D.IsOpExact] in
/-- Exactness can be checked after a fully faithful triangulated functor. -/
theorem isOpExact_of_comp (V : 𝒮 ⥤ 𝒰) [V.CommShift ℤ] [V.IsTriangulated] [V.Full] [V.Faithful]
    [(D ⋙ V).IsOpExact] : D.IsOpExact where
  toAdditive := ⟨fun {_ _ f g} ↦ V.map_injective (by
    rw [V.map_add]
    exact (D ⋙ V).map_add)⟩
  exists_distinguished T hT := by
    obtain ⟨δ, h⟩ := IsOpExact.exists_distinguished (D := D ⋙ V) T hT
    obtain ⟨δ', hδ⟩ := V.map_surjective (δ ≫ (V.commShiftIso (1 : ℤ)).inv.app _)
    obtain rfl : V.map δ' ≫ (V.commShiftIso (1 : ℤ)).hom.app _ = δ := by simp [hδ]
    exact ⟨δ', (V.map_distinguished_iff _).1 h⟩

end

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] {D : 𝒯ᵒᵖ ⥤ 𝒯} [D.IsOpExact]
  (η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D)

/-- The objects all of whose shifts are reflexive form a triangulated subcategory. -/
instance isTriangulated_shiftInvertible_of_isOpExact : η.shiftInvertible.IsTriangulated where
  exists_zero := ⟨0, isZero_zero 𝒯, fun n ↦ by
    have h : IsZero ((0 : 𝒯)⟦n⟧) := (shiftFunctor 𝒯 n).map_isZero (isZero_zero 𝒯)
    exact h.isIso (D.map_isZero (D.map_isZero h.op).op) _⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        (NatTrans.isIso_app_iff_of_iso η ((shiftFunctorAdd 𝒯 m n).app X)).1 (h (m + n)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have hS := Triangle.shift_distinguished T hT n
    refine η.isIso_app_obj₂_of_exact (fun T hT Z g hg ↦ Triangle.coyoneda_exact₂ _ hT g hg)
      (fun T hT Z g hg ↦ ?_) hS ?_ (h₁ n) (h₃ n) ?_
    · obtain ⟨δ, h⟩ := Functor.IsOpExact.exists_distinguished (D := D) T hT
      obtain ⟨δ', h'⟩ := Functor.IsOpExact.exists_distinguished (D := D) _ h
      exact Triangle.coyoneda_exact₂ _ h' g hg
    · exact (NatTrans.isIso_app_iff_of_iso η ((shiftFunctorAdd 𝒯 n (-1)).app _)).1 (h₃ _)
    · exact (NatTrans.isIso_app_iff_of_iso η ((shiftFunctorAdd 𝒯 n 1).app _)).1 (h₁ _)

end CategoryTheory.NatTrans
