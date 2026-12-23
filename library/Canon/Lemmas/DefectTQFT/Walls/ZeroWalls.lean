/-
Zero walls and zero module categories.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusInclusion
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusTrace
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.CentralIdempotent
import Canon.Lemmas.DefectTQFT.Walls.Labels.Objects
import Canon.TensorCat.ModuleEquivalent

/-!
# Zero walls

* `DefectTQFT.Walls.isZero_iff_forall_isZero`: an algebra is zero exactly when a module category
  equivalent to its right modules is.
* `DefectTQFT.Walls.isZero_wallLabel_iff`: a wall whose algebra of bimodules is Morita equivalent
  to the inclusion of an algebra of a component is zero exactly when that algebra is.
-/

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj
open TensorCat (componentSubcategory RightMod IsModuleEquivalent)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open BimodulesOverPair (underlyingAlgebra)

section Modules

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory.{v₁} C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An algebra is zero exactly when a module category equivalent to its right modules is. -/
theorem isZero_iff_forall_isZero {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (F : C) [MonObj F]
    (h : IsModuleEquivalent k C N (RightMod F)) : IsZero F ↔ ∀ n : N, IsZero n := by
  obtain ⟨G, -, -, -, hG⟩ := h
  refine ⟨fun hF n => ?_, fun hN => by_contra fun hF => ?_⟩
  · exact (IsZero.iff_id_eq_zero n).2
      (G.map_injective ((isZero_rightMod_of_isZero hF (G.obj n)).eq_of_src _ _))
  · obtain ⟨M, hM⟩ := exists_rightMod_not_isZero hF
    exact hM ((G.map_isZero (hN (G.objPreimage M))).of_iso (G.objObjPreimageIso M).symm)

end Modules

variable {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] [IsIdempotentComplete E]
  [Preadditive E] [MonoidalPreadditive E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {U : BimodulesOverPair hA hB} (R : Retract U (𝟙_ (BimodulesOverPair hA hB)))

/-- A wall whose algebra of bimodules is Morita equivalent to the inclusion of an algebra `F` of
a component is zero exactly when `F` is. -/
theorem isZero_wallLabel_iff (Φ : WallLabel A B) (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]
    (hΨ : Φ.algebra = underlyingAlgebra hA hB Ψ)
    (F : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [MonObj F]
    (hΨF : Nonempty (Bicategory.Equivalence (AlgebraBicat.of Ψ)
      (AlgebraBicat.of ((componentInclusion R).obj F)))) :
    IsZero Φ.algebra.obj ↔ IsZero F := by
  obtain ⟨i⟩ := hΨF
  have h₁ : IsZero Φ.algebra.obj ↔ IsZero Ψ := by
    rw [hΨ]
    exact (isZero_bimodulesOverPair_iff hA hB Ψ).symm
  have h₂ : IsZero ((componentInclusion R).obj F) ↔ IsZero F := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
    exact ⟨fun h => ObjectProperty.hom_ext _ h, fun h => congrArg InducedCategory.Hom.hom h⟩
  refine h₁.trans (Iff.trans ?_ h₂)
  exact ⟨fun h => isZero_of_equivalence i h, fun h => isZero_of_equivalence
    (Bicategory.Equivalence.mkOfAdjointifyCounit i.counit.symm i.unit.symm) h⟩

end DefectTQFT.Walls
