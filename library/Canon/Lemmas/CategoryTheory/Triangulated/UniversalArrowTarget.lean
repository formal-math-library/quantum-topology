import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Where an arrow to an exact functor is universal

Let `F : D ⥤ C` be triangulated and `η : X ⟶ F.obj L`.  The objects `Y` of `D` such that every
arrow from `X` to a shift of `F.obj Y` factors uniquely through `η` form a triangulated
subcategory.  So an arrow is universal as soon as it is so at the terms of a Mayer–Vietoris
triangle of every object: this is how left adjoints of pullback are glued from two charts.

## Main definitions and results

* `CategoryTheory.Functor.universalAt F η`: the property.
* `CategoryTheory.Functor.bijective_comp_map_of_triangle`: universality from a cover.
-/

namespace CategoryTheory.Functor

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : D ⥤ C) {X : C} {L : D} (η : X ⟶ F.obj L)

/-- The objects at all shifts of which the arrow `η` is universal. -/
def universalAt : ObjectProperty D :=
  fun Y => ∀ n : ℤ, Function.Bijective fun φ : L ⟶ Y⟦n⟧ => η ≫ F.map φ

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
variable {F η} in
theorem bijective_comp_map_of_iso {Y Y' : D} (e : Y ≅ Y')
    (h : Function.Bijective fun φ : L ⟶ Y => η ≫ F.map φ) :
    Function.Bijective fun φ : L ⟶ Y' => η ≫ F.map φ := by
  refine ⟨fun φ ψ hφ => (cancel_mono e.inv).1 (h.1 ?_), fun g => ?_⟩
  · dsimp only at hφ ⊢
    rw [F.map_comp, F.map_comp, ← assoc, hφ, assoc]
  · obtain ⟨φ, hφ⟩ := h.2 (g ≫ F.map e.inv)
    refine ⟨φ ≫ e.hom, ?_⟩
    dsimp only at hφ ⊢
    rw [F.map_comp, ← assoc, hφ, assoc, ← F.map_comp, e.inv_hom_id, F.map_id, comp_id]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- An arrow is universal at an object at all shifts of which it is universal. -/
theorem bijective_comp_map_of_universalAt {Y : D} (h : F.universalAt η Y) :
    Function.Bijective fun φ : L ⟶ Y => η ≫ F.map φ :=
  bijective_comp_map_of_iso ((shiftFunctorZero D ℤ).app Y) (h 0)

instance : (F.universalAt η).IsClosedUnderIsomorphisms where
  of_iso e h n := bijective_comp_map_of_iso ((shiftFunctor D n).mapIso e) (h n)

variable [F.CommShift ℤ] [F.IsTriangulated]

/-- The third vertex of a distinguished triangle inherits universality from the first two. -/
theorem universalAt_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : F.universalAt η T.obj₁) (h₂ : F.universalAt η T.obj₂) : F.universalAt η T.obj₃ := by
  intro n
  -- it suffices to treat the shifted triangle `S`
  have hS := Triangle.shift_distinguished T hT n
  have e₁ : Function.Bijective fun φ : L ⟶ ((shiftFunctor (Triangle D) n).obj T).obj₁ =>
      η ≫ F.map φ := h₁ n
  have e₂ : Function.Bijective fun φ : L ⟶ ((shiftFunctor (Triangle D) n).obj T).obj₂ =>
      η ≫ F.map φ := h₂ n
  have e₁' : Function.Bijective
      fun φ : L ⟶ ((shiftFunctor (Triangle D) n).obj T).obj₁⟦(1 : ℤ)⟧ => η ≫ F.map φ :=
    bijective_comp_map_of_iso ((shiftFunctorAdd D n 1).app T.obj₁) (h₁ (n + 1))
  have e₂' : Function.Bijective
      fun φ : L ⟶ ((shiftFunctor (Triangle D) n).obj T).obj₂⟦(1 : ℤ)⟧ => η ≫ F.map φ :=
    bijective_comp_map_of_iso ((shiftFunctorAdd D n 1).app T.obj₂) (h₂ (n + 1))
  change Function.Bijective fun φ : L ⟶ ((shiftFunctor (Triangle D) n).obj T).obj₃ => η ≫ F.map φ
  revert hS e₁ e₂ e₁' e₂'
  generalize (shiftFunctor (Triangle D) n).obj T = S
  intro hS e₁ e₂ e₁' e₂'
  have hFS := F.map_distinguished S hS
  refine ⟨fun φ₁ φ₂ hφ => ?_, fun ρ => ?_⟩
  · dsimp only at hφ
    rw [← sub_eq_zero]
    have hφ' : η ≫ F.map (φ₁ - φ₂) = 0 := by
      rw [F.map_sub, Preadditive.comp_sub, hφ, sub_self]
    generalize φ₁ - φ₂ = φ at hφ'
    have hc : φ ≫ S.mor₃ = 0 := e₁'.1 (by
      dsimp only
      rw [F.map_comp, reassoc_of% hφ', zero_comp, F.map_zero, comp_zero])
    obtain ⟨a, rfl⟩ := Triangle.coyoneda_exact₃ S hS φ hc
    obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₂ _ hFS (η ≫ F.map a)
      ((assoc _ _ _).trans ((congrArg (η ≫ ·) (F.map_comp a S.mor₂).symm).trans hφ'))
    obtain ⟨b, hb⟩ := e₁.2 σ
    dsimp only at hb
    have hab : a = b ≫ S.mor₁ := e₂.1 (by
      dsimp only
      rw [F.map_comp, ← assoc, hb]
      exact hσ)
    rw [hab, assoc, comp_distTriang_mor_zero₁₂ S hS, comp_zero]
  · obtain ⟨c, hc⟩ := e₁'.2 (ρ ≫ F.map S.mor₃)
    dsimp only at hc
    have hc₀ : c ≫ S.mor₁⟦(1 : ℤ)⟧' = 0 := e₂'.1 (by
      dsimp only
      rw [F.map_comp, reassoc_of% hc, ← F.map_comp, comp_distTriang_mor_zero₃₁ S hS, F.map_zero,
        comp_zero, F.map_zero, comp_zero])
    obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₁ S hS c hc₀
    have h0 : (ρ - η ≫ F.map φ) ≫ F.map S.mor₃ = 0 := by
      rw [Preadditive.sub_comp, assoc, ← F.map_comp, ← hφ, hc, sub_self]
    obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₃ _ hFS (ρ - η ≫ F.map φ)
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp))
    obtain ⟨a, ha⟩ := e₂.2 σ
    refine ⟨φ + a ≫ S.mor₂, ?_⟩
    dsimp only at ha ⊢
    change ρ - η ≫ F.map φ = σ ≫ F.map S.mor₂ at hσ
    rw [F.map_add, Preadditive.comp_add, F.map_comp, ← assoc, ha]
    exact (congrArg (η ≫ F.map φ + ·) hσ.symm).trans (add_sub_cancel _ _)

/-- The objects at which an arrow is universal form a triangulated subcategory. -/
instance isTriangulated_universalAt : (F.universalAt η).IsTriangulated := by
  have : (F.universalAt η).ContainsZero := ⟨⟨0, isZero_zero D, fun n =>
    ⟨fun φ ψ _ => ((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_tgt _ _,
      fun g => ⟨0, (F.map_isZero ((shiftFunctor D n).map_isZero (isZero_zero D))).eq_of_tgt _ _⟩⟩⟩⟩
  have : (F.universalAt η).IsStableUnderShift ℤ := ⟨fun n => ⟨fun Y h m =>
    bijective_comp_map_of_iso ((shiftFunctorAdd D n m).app Y) (h (n + m))⟩⟩
  have : (F.universalAt η).IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT => F.universalAt_obj₃ η T hT
  have : (F.universalAt η).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact {}

variable {F η} in
/-- An arrow universal at the two parts and at the overlap of a cover is universal at every
object which sits in their Mayer–Vietoris triangle. -/
theorem bijective_comp_map_of_triangle {Y Y₀ Y₁ Y₀₁ : D} [HasBinaryBiproduct Y₀ Y₁]
    {u : Y ⟶ Y₀ ⊞ Y₁} {v : Y₀ ⊞ Y₁ ⟶ Y₀₁} {δ : Y₀₁ ⟶ Y⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v δ ∈ distTriang D) (h₀ : F.universalAt η Y₀) (h₁ : F.universalAt η Y₁)
    (h₀₁ : F.universalAt η Y₀₁) : Function.Bijective fun φ : L ⟶ Y => η ≫ F.map φ := by
  have h : F.universalAt η (Y₀ ⊞ Y₁) :=
    (F.universalAt η).ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished Y₀ Y₁)
      h₀ h₁
  exact F.bijective_comp_map_of_universalAt η
    ((F.universalAt η).ext_of_isTriangulatedClosed₁ _ hT h h₀₁)

end CategoryTheory.Functor
