/-
Morita equivalence of fusion categories through indecomposable semisimple module categories.
-/
import Canon.Lemmas.Agreement.Morita.ModuleModel

/-!
# Morita equivalence by indecomposable semisimple module categories

For fusion categories `C` and `D` the library's Morita equivalence, which asks for an exact module
category in the universes of `C`, is the relation of Etingof–Nikshych–Ostrik, which asks for an
indecomposable semisimple one there with `D` the dual category with the opposite composition
(`RefAgreement.Morita.isMoritaEquivalent_iff_exists_indecomposable`).
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open TensorCat

namespace RefAgreement.Morita

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D]

variable (k C D) in
/-- Fusion categories `C` and `D` are Morita equivalent if and only if `D` is, with the opposite
composition, the dual category of an indecomposable semisimple `C`-module category in the universes
of `C`. -/
theorem isMoritaEquivalent_iff_exists_indecomposable :
    TensorCat.IsMoritaEquivalent k C D ↔
      ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
        (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
        TensorCat.IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
          IsTensorEquivalent k D (oppositeDualCat k C M) := by
  refine ⟨fun h => ?_, fun ⟨M, _, _, _, _, _, _, _, hDM⟩ =>
    isMoritaEquivalent_of_isTensorEquivalent_oppositeDualCat hDM⟩
  obtain ⟨M, _, _, _, _, _, -, hss, hI, hDM⟩ := exists_of_isMoritaEquivalent_universe.{w, v₁, u₁,
    v₂, u₂, u₁} h
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hss, hI,
    hDM⟩

end RefAgreement.Morita
