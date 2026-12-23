/-
Proof: compact-preserving cocontinuous functors between ind-semisimple categories have left
adjoints.
-/
import Canon.Bridge.Proofs.Export.Category.IndFiniteSemisimple
import Canon.Export.Category.IsRightAdjoint.Statements
import Canon.Lemmas.Export.Category.IndCompletionCompact

/-!
# Left adjoints of compact-preserving functors: proof

The compact objects are read off the completion functor and off the decomposition into simples;
the adjoint comes from the other part of the library's theorem.
-/

open CategoryTheory Limits

namespace Export

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]

/-- Both descriptions of the compact objects of the ind-completion of a finite semisimple
category. -/
theorem compact_iff_of_isIndCompletion
    (hC : TensorCat.IsFiniteAbelian k C) (hCs : TensorCat.IsSemisimple C)
    (I : C ⥤ M) [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) (X : M) :
    (IsFinitelyPresentable.{u} X ↔ ∃ A : C, Nonempty (I.obj A ≅ X)) ∧
      (IsFinitelyPresentable.{u} X ↔ TensorCat.IsSemisimpleObject X) := by
  obtain ⟨a, -⟩ := hC.abelian
  have : IsIdempotentComplete C := by
    let := a
    infer_instance
  have hM : PrTensor.IsFiniteSemisimple k M :=
    ⟨⟨C, _, _, _, I, ‹_›, hC, hCs, ‹_›, hI⟩⟩
  refine ⟨(isFinitelyPresentable_iff_exists_iso_obj hI X).trans ?_,
    (isFinitelyPresentable_iff_exists_simple_bicone hM X).trans ?_⟩
  · exact ⟨fun ⟨A, ⟨e⟩⟩ ↦ ⟨A, ⟨e.symm⟩⟩, fun ⟨A, ⟨e⟩⟩ ↦ ⟨A, ⟨e.symm⟩⟩⟩
  · exact ⟨fun ⟨n, f, b, hf, hb, ⟨e⟩⟩ ↦ ⟨n, f, b, hf, hb, ⟨e.symm⟩⟩,
      fun ⟨n, f, b, hf, hb, ⟨e⟩⟩ ↦ ⟨n, f, b, hf, hb, ⟨e.symm⟩⟩⟩

/-- Proof of `Export.isRightAdjoint_of_preservesCompactObjects`.

Route: the left adjoint is `Canon.IsIndFiniteSemisimple.isRightAdjoint`, carried over by
`Export.exists_leftAdjoint_of_preservesCompactObjects`; compact objects are values of the
completion functor by `Export.isFinitelyPresentable_iff_exists_iso_obj` (idempotents split in an
abelian category) and finite sums of simples by
`Export.isFinitelyPresentable_iff_exists_simple_bicone`. The sketched matrix argument is not
used. -/
theorem isRightAdjoint_of_preservesCompactObjects_proved
    (hC : TensorCat.IsFiniteAbelian k C) (hCs : TensorCat.IsSemisimple C)
    (hD : TensorCat.IsFiniteAbelian k D) (hDs : TensorCat.IsSemisimple D)
    (I : C ⥤ M) [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I)
    (J : D ⥤ N) [J.Additive] [J.Linear k] (hJ : PrTensor.IsIndCompletion J) :
    (∀ X : M, (IsFinitelyPresentable.{u} X ↔ ∃ A : C, Nonempty (I.obj A ≅ X)) ∧
        (IsFinitelyPresentable.{u} X ↔ TensorCat.IsSemisimpleObject X)) ∧
      (∀ Y : N, (IsFinitelyPresentable.{u} Y ↔ ∃ B : D, Nonempty (J.obj B ≅ Y)) ∧
        (IsFinitelyPresentable.{u} Y ↔ TensorCat.IsSemisimpleObject Y)) ∧
      ∀ F : M ⥤ N, F.Additive → F.Linear k → PreservesColimitsOfSize.{u, u} F →
        PrTensor.PreservesCompactObjects F → F.IsRightAdjoint :=
  ⟨compact_iff_of_isIndCompletion hC hCs I hI, compact_iff_of_isIndCompletion hD hDs J hJ,
    fun F _ _ _ hF ↦ exists_leftAdjoint_of_preservesCompactObjects (k := k)
      ⟨⟨C, _, _, _, I, ‹_›, hC, hCs, ‹_›, hI⟩⟩ ⟨⟨D, _, _, _, J, ‹_›, hD, hDs, ‹_›, hJ⟩⟩ F hF⟩

end Export
