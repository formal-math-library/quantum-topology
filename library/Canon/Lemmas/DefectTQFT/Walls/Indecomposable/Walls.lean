/-
Indecomposable walls and indecomposable module categories.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.LabelSum
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.Transport
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.TensorCat.ModuleEquivalent

/-!
# Indecomposable walls

* `DefectTQFT.Walls.wallLabel_isIndecomposable_iff_moduleCategory`: a wall whose algebra of
  bimodules is Morita equivalent to the inclusion of an algebra `F` of a fusion component is
  indecomposable exactly when a module category equivalent to the right modules of `F` is.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj
open TensorCat (componentSubcategory RightMod IsFusion IsModuleEquivalent)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E]
  [BraidedCategory E] [RightRigidCategory E] [PivotalCategoryB E] [IsIdempotentComplete E]
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive E] [MonoidalPreadditive E] [Linear k E] [MonoidalLinear k E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {U : BimodulesOverPair hA hB} (R : Retract U (𝟙_ (BimodulesOverPair hA hB)))

/-- The component of the category of bimodules cut out by a retract of the unit. -/
abbrev RetractComponent {T : Type*} [Category T] [MonoidalCategory T] {X : T}
    (R : Retract X (𝟙_ T)) :=
  (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A wall whose algebra of bimodules is Morita equivalent to the inclusion of a separable algebra
`F` of a fusion component is indecomposable exactly when a module category equivalent to the
right modules of `F` is. -/
theorem wallLabel_isIndecomposable_iff_moduleCategory [MonoidalPreadditive (RetractComponent R)]
    [MonoidalLinear k (RetractComponent R)] [IsFusion k (RetractComponent R)] (Φ : WallLabel A B)
    (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]
    (hΨ : Φ.algebra = BimodulesOverPair.underlyingAlgebra hA hB Ψ)
    (F : RetractComponent R) [MonObj F]
    (hF : TensorCat.IsSeparableAlgebra F) (hzero : IsZero Φ.algebra.obj ↔ IsZero F)
    (hΨF : Nonempty (Bicategory.Equivalence (AlgebraBicat.of Ψ)
      (AlgebraBicat.of ((componentInclusion R).obj F))))
    (N : Type max u v) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction (RetractComponent R) N]
    [TensorCat.ActionLinear k (RetractComponent R) N]
    (hN : IsModuleEquivalent k (RetractComponent R) N (RightMod F)) :
    WallLabel.IsIndecomposable Φ ↔ IsIndecomposableModuleCategory (RetractComponent R) N := by
  obtain ⟨Φ, hΦ⟩ := Φ
  dsimp only at hΨ
  subst hΨ
  rw [wallLabel_isIndecomposable_iff, hzero,
    forall_idempotent_iff_of_underlying (BimodulesOverPair.underlyingAlgebra hA hB Ψ) Ψ (Iso.refl _)
      ((Category.comp_id _).trans ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
        (Category.id_comp _)).symm)
      ((Category.comp_id _).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        (Category.id_comp _)).symm)
      ((Category.comp_id _).trans ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
        (Category.id_comp _)).symm)]
  refine Iff.trans (and_congr_right fun _ =>
    (forall_idempotent_iff_of_algebra_equivalence hΨF).trans
    (forall_idempotent_iff_of_included R (Mon.mk F))) ?_
  obtain ⟨G, hG, _, _, _⟩ := hN
  have hiff := isIndecomposableModuleCategory_rightMod_iff k hF
  constructor
  · intro h
    have : G.asEquivalence.functor.LeftLinear (RetractComponent R) := hG
    let := TensorCat.inverseLeftLinear (C := (RetractComponent R)) G.asEquivalence
    exact isIndecomposableModuleCategory_of_equivalence G.asEquivalence.inverse
      (hiff.2 h)
  · intro h
    exact hiff.1 (isIndecomposableModuleCategory_of_equivalence G h)

end DefectTQFT.Walls
