/-
The dual of a fusion category is a fusion category: the proof.
-/
import Canon.Agreement.Morita.DualIsFusion.Statements
import Canon.Lemmas.Agreement.Morita.CentreDualFusion
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Proof that the dual category is fusion

An indecomposable semisimple module category has a retraction generator, so its dual category
is fusion by the library; linear endofunctors of a semisimple category are exact.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v₁ u₁ v₂ u₂

namespace RefAgreement

/-- **The dual of a fusion category is fusion**, proved.

Route: the source takes abelianness and rigidity as known and cites semisimplicity from its theory
of weak Hopf algebras. Rigidity by adjoint functors is
`TensorCat.ModuleEnd.nonempty_rigidCategory`; semisimplicity and finiteness are
`TensorCat.RetractGenerator.isMultifusion_moduleEnd`; the simple unit comes from scalar
endomorphisms of the identity module functor, a simple object generating by
`TensorCat.isGeneratedBy_of_isIndecomposableModuleCategory`, as assembled in
`TensorCat.FullCentre.isFusion_moduleEnd_mop` and read without the opposite in
`RefAgreement.isFusion_moduleEnd`, with `TensorCat.IsFusion.simple_unit`. Departure: regularity of
morphisms of module functors through a retraction generator replaces weak Hopf algebras. Right
exactness of linear endofunctors is
`TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite`. -/
theorem dualIsFusion_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ F : M ⥤ M, F.Additive → F.Linear k → PreservesFiniteColimits F) ∧
      (∃ a : Abelian (dualTensorCat k C M),
          a.toPreadditive = (inferInstance : Preadditive (dualTensorCat k C M))) ∧
      IsSemisimple (dualTensorCat k C M) ∧
      (∀ F : dualTensorCat k C M, Nonempty (HasLeftDual F) ∧ Nonempty (HasRightDual F)) ∧
      (∃ (n : ℕ) (S : Fin n → dualTensorCat k C M), (∀ i, Simple (S i)) ∧
        ∀ F : dualTensorCat k C M, Simple F → ∃ i, Nonempty (F ≅ S i)) ∧
      (∀ F G : dualTensorCat k C M, Module.Finite k (F ⟶ G)) ∧
      Simple (𝟙_ (dualTensorCat k C M)) := by
  have h : IsFusion k (dualTensorCat k C M) := isFusion_moduleEnd k C M hM
  obtain ⟨R⟩ := h.rigid
  exact ⟨fun F _ _ => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F,
    h.abelian, h.toIsSemisimple, fun F => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩,
    h.finite_simples, h.finite_hom, IsFusion.simple_unit k _⟩

end RefAgreement
