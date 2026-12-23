/-
Nonzero labels.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Underlying

/-!
# Objects of labels

* `DefectTQFT.Walls.isZero_bimodulesOverPair_iff`: an object of bimodules over a pair is zero
  exactly when its underlying object is.
-/

universe v u

open CategoryTheory Limits MonObj ComonObj
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

omit [BraidedCategory E] [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- A bimodule over a pair is zero exactly when its object is. -/
theorem isZero_bimodulesOverPair_iff [Preadditive E] [MonoidalPreadditive E]
    (P : BimodulesOverPair hA hB) :
    IsZero P ↔ IsZero (underlyingBimod hA hB P).X := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h => congrArg Bimod.Hom.hom h, fun h => Bimod.hom_ext _ _ h⟩

end DefectTQFT.Walls
