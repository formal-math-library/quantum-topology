import Canon.Lemmas.CategoryTheory.Triangulated.CharacterDual
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Maps dual to the maps from the unit

Let `N` be an object of a compactly generated monoidal triangulated category with a compact unit.
There is an object `M` such that the maps to `M` are dual to the maps from the unit to tensor
products with `N`: one kind vanishes if the other one does.  So upper bounds for `N` are lower
bounds for `M`.

## Main results

* `CategoryTheory.Triangulated.exists_forall_subsingleton_hom_iff`: the object `M`.
* `CategoryTheory.Triangulated.subsingleton_hom_tensor_iff`: maps from objects with duals to tensor
  products with such objects.
-/

universe w

namespace CategoryTheory.Triangulated

open Limits MonoidalCategory CompactThick

section

variable {C : Type*} [Category* C] [HasShift C ℤ] [MonoidalCategory C]
  [∀ M : C, (tensorRight M).CommShift ℤ] {M N : C}
  (hM : ∀ B, Subsingleton (B ⟶ M) ↔ Subsingleton (𝟙_ C ⟶ B ⊗ N))

include hM

/-- Maps from shifts to the dual. -/
theorem subsingleton_shift_hom_iff (B : C) (i : ℤ) :
    Subsingleton (B⟦i⟧ ⟶ M) ↔ Subsingleton ((𝟙_ C)⟦-i⟧ ⟶ B ⊗ N) :=
  (hM _).trans ((((tensorRight N).commShiftIso i).app B).homToEquiv.trans
    ((shiftEquiv C i).symm.toAdjunction.homEquiv (𝟙_ C) _).symm).subsingleton_congr

/-- **Maps to tensor products with the dual** are dual to maps to tensor products with `N`. -/
theorem subsingleton_hom_tensor_iff [BraidedCategory C] [∀ M : C, (tensorLeft M).CommShift ℤ]
    (K K' V V' : C) [ExactPairing K K'] [ExactPairing V V'] (i : ℤ) :
    Subsingleton (K⟦i⟧ ⟶ V ⊗ M) ↔ Subsingleton (K'⟦-i⟧ ⟶ V' ⊗ N) := by
  let e : (V' ⊗ K) ⊗ N ≅ K ⊗ V' ⊗ N := whiskerRightIso (β_ V' K) N ≪≫ α_ K V' N
  let j : K' ⊗ (𝟙_ C)⟦-i⟧ ≅ K'⟦-i⟧ := ((tensorLeft K').commShiftIso (-i)).app (𝟙_ C) ≪≫
    (shiftFunctor C (-i)).mapIso (ρ_ K')
  exact (((tensorLeftAdjunction V V').homEquiv _ M).symm.trans
    (((tensorLeft V').commShiftIso i).app K).homFromEquiv).subsingleton_congr.trans
      ((subsingleton_shift_hom_iff hM _ i).trans (e.homToEquiv.trans
        (((tensorLeftAdjunction K K').homEquiv _ _).symm.trans j.homFromEquiv)).subsingleton_congr)

end

variable {C : Type*} [Category* C] [Preadditive C]

/-- Maps to the character dual vanish if the maps from the object do. -/
theorem IsCharacterDual.subsingleton_hom_iff {E T : C} {ε : (E ⟶ T) →+ AddCircle (1 : ℚ)}
    (h : IsCharacterDual ε) (Z : C) : Subsingleton (Z ⟶ T) ↔ Subsingleton (E ⟶ Z) := by
  refine ⟨fun hZ => ⟨fun f g => sub_eq_zero.1 ?_⟩, fun hZ => ⟨fun m n => h.hom_ext fun f => ?_⟩⟩
  · refine CharacterModule.eq_zero_of_character_apply fun χ => ?_
    obtain ⟨m, hm⟩ := h.exists_eq χ
    refine (hm (f - g)).symm.trans ?_
    rw [hZ.elim m 0, comp_zero, map_zero]
  · rw [hZ.elim f 0, zero_comp, zero_comp]

/-- **The dual of an object** for the maps from the unit. -/
theorem exists_forall_subsingleton_hom_iff [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [MonoidalCategory C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
    [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]
    [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight M)] {ι : Type w}
    (G : ι → C) (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (h : factorsFiniteSums.{w} C (𝟙_ C)) (N : C) :
    ∃ M : C, ∀ B, Subsingleton (B ⟶ M) ↔ Subsingleton (𝟙_ C ⟶ B ⊗ N) := by
  obtain ⟨T, ε, hε⟩ := exists_isCharacterDual G hG hdetect h
  obtain ⟨M, μ, hM⟩ := exists_corepresentation (F := tensorRight N) G hG hdetect T
  exact ⟨M, fun B => (Equiv.ofBijective _ (hM B)).subsingleton_congr.trans
    (hε.subsingleton_hom_iff _)⟩

end CategoryTheory.Triangulated
