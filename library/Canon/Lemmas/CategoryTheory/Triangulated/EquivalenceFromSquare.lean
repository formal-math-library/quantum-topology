import Canon.Lemmas.CategoryTheory.Adjunction.SquareHomBijective
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence

/-!
# Equivalences of triangulated categories from squares of adjunctions

Let `L ⊣ R` and `L' ⊣ R'` be adjunctions between triangulated categories, `Φ` an equivalence and
`τ : R ⋙ Φ ⟶ F ⋙ R'` a transformation. If `τ` is invertible at the objects `L X`, its mates
`L' (Φ X) ⟶ F (L X)` are invertible and the images of `L` and `L'` generate, then `F` is an
equivalence.

## Main results

* `CategoryTheory.Functor.isEquivalence_of_square`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']

namespace Adjunction

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  {Φ : C ⥤ C'} {F : D ⥤ D'} (τ : R ⋙ Φ ⟶ F ⋙ R')

omit [HasShift C ℤ] in
/-- The component at `X` of the mate of a transformation of right adjoints. -/
def squareMate (X : C) : L'.obj (Φ.obj X) ⟶ F.obj (L.obj X) :=
  (adj'.homEquiv _ _).symm (Φ.map (adj.unit.app X) ≫ τ.app (L.obj X))

omit [HasShift C ℤ] in
/-- The mate is natural. -/
theorem squareMate_naturality {X Y : C} (f : X ⟶ Y) :
    L'.map (Φ.map f) ≫ squareMate adj adj' τ Y =
      squareMate adj adj' τ X ≫ F.map (L.map f) := by
  rw [squareMate, squareMate, ← homEquiv_naturality_left_symm, ← homEquiv_naturality_right_symm]
  congr 1
  have h₁ : f ≫ adj.unit.app Y = adj.unit.app X ≫ R.map (L.map f) := adj.unit.naturality f
  have h₂ := τ.naturality (L.map f)
  simp only [Functor.comp_map] at h₂
  rw [← Φ.map_comp_assoc, h₁, Φ.map_comp_assoc, h₂, Category.assoc]

omit [HasShift C ℤ] in
/-- The exchange map of an invertible mate is the transformation. -/
theorem exchangeMap_squareMate (α : L ⋙ F ≅ Φ ⋙ L')
    (hα : ∀ X, α.inv.app X = squareMate adj adj' τ X) (Z : D) :
    exchangeMap adj adj' α.inv Z = τ.app Z := by
  have h := τ.naturality (adj.counit.app Z)
  simp only [Functor.comp_map] at h
  simp only [Functor.id_obj, Functor.comp_obj] at h
  rw [exchangeMap, hα, squareMate, homEquiv_naturality_right]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Equiv.apply_symm_apply, Category.assoc, ← h, ← Φ.map_comp_assoc, adj.right_triangle_components]
  simp

end Adjunction

namespace Functor

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [CategoryTheory.IsTriangulated D]
  [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [CategoryTheory.IsTriangulated D']
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ] {L' : C' ⥤ D'} {R' : D' ⥤ C'}
  (adj' : L' ⊣ R') {Φ : C ⥤ C'} [Φ.IsEquivalence] {F : D ⥤ D'} [F.CommShift ℤ] [F.IsTriangulated]
  (τ : R ⋙ Φ ⟶ F ⋙ R')

include adj adj' in
/-- A triangulated functor is an equivalence if it fits into a square of adjunctions with an
equivalence which is invertible at free objects, on both sides, and free objects generate. -/
theorem isEquivalence_of_square (hmate : ∀ X, IsIso (adj.squareMate adj' τ X))
    (hτ : ∀ X, IsIso (τ.app (L.obj X))) (hL : ObjectProperty.TriangulatedGenerates L.essImage)
    (hL' : ObjectProperty.TriangulatedGenerates L'.essImage) : F.IsEquivalence := by
  let α : L ⋙ F ≅ Φ ⋙ L' :=
    (NatIso.ofComponents (fun X => @asIso _ _ _ _ (adj.squareMate adj' τ X) (hmate X))
      fun f => adj.squareMate_naturality adj' τ f).symm
  have hα : ∀ X, α.inv.app X = adj.squareMate adj' τ X := fun X => rfl
  refine F.isEquivalence_of_triangulatedGenerates hL (fun A B hA hB n => ?_) hL' ?_
  · obtain ⟨X, ⟨eA⟩⟩ := hA
    obtain ⟨Y, ⟨eB⟩⟩ := hB
    have : IsIso (Adjunction.exchangeMap adj adj' α.inv (L.obj (Y⟦n⟧))) := by
      rw [adj.exchangeMap_squareMate adj' τ α hα]
      exact hτ _
    exact F.map_bijective_of_iso eA
      ((L.commShiftIso n).app Y ≪≫ (shiftFunctor D n).mapIso eB)
      (Adjunction.map_bijective_of_isIso_exchangeMap adj adj' α X (L.obj (Y⟦n⟧)))
  · rintro _ ⟨X', ⟨e⟩⟩
    exact ⟨L.obj (Φ.objPreimage X'),
      ⟨α.app _ ≪≫ L'.mapIso (Φ.objObjPreimageIso X') ≪≫ e⟩⟩

end Functor

end CategoryTheory
