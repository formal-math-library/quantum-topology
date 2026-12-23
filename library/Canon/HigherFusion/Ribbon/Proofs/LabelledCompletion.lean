import Canon.HigherFusion.Ribbon.Proofs.LabelledConstancy
import Canon.TangleGeneral.Free.Proofs.Adjoints.CellAdjoints
import Canon.TangleGeneral.Free.Proofs.Completion.Basic
import Canon.TangleGeneral.Free.Proofs.Segal.SegalSpace

/-!
# Labelled tangles present a higher category with duals

For every map of a space of labels to the planes the labelled tangles are weakly equivalent at
every level to a Segal space of Kan complexes, the continuous families of labelled members, which
is connected in the first directions and has adjoints at all cells, hence maps by a Dwyer–Kan
equivalence to a monoidal complete Segal space with adjoints.  With frames of the normal planes as
labels this presents oriented framed tangles.

## Main results

* `HigherFusion.exists_completion_labelled`
-/

open CategoryTheory Simplicial Opposite HigherCat
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled labelModel pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- Behind an index `0` the continuous families of labelled tangles are essentially constant. -/
theorem isEssentiallyConstant_freeze_labelDiagram (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i K).op ⋙ (labelModel π).diagram) := by
  intro x
  let τ := Functor.whiskerLeft (freezeFunctor i K).op (toLabelDiagram π)
  have hτ : ∀ y, IsWeakEquivalence (τ.app y) := fun y ↦ isWeakEquivalence_toLabelDiagram π _
  refine IsWeakEquivalence.of_comp_left (hτ (op (zeroIndex (k + n)))) ?_
  rw [← τ.naturality]
  exact (isEssentiallyConstant_freeze_labelled (pathStart π) i K x).comp (hτ _)

/-- The continuous families of labelled tangles are connected in the first directions. -/
theorem isJConnected_labelDiagram (j : ℕ) (hj : j + 1 = k) :
    IsJConnected j (labelModel π).diagram := fun i hi K ↦ by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLabelDiagram π _) ?_
  rw [Subsingleton.elim ((toLabelDiagram π).app _ ≫ _) (CartesianMonoidalCategory.toUnit _)]
  exact isWeakEquivalence_toUnit_labelled (pathStart π) _ i (by omega) (by simp [freezeFunctor])

/-- The continuous families of labelled tangles form a Segal space in all directions. -/
theorem isNFoldSegal_labelDiagram : IsNFoldSegal (labelModel π).diagram :=
  ⟨fun i K ↦ Segal.isSegalSpace_slice_diagram π i K,
    fun i K ↦ isEssentiallyConstant_freeze_labelDiagram π i K⟩

/-- **Labelled tangles present a monoidal higher category with duals**, their inner
completion. -/
theorem exists_completion_labelled :
    ∃ (T₀ T : NUpleSimplicialSpace.{0} (k + n)) (i : Labelled (r := 0) (pathStart π) ⟶ T₀)
      (c : T₀ ⟶ T), (∀ K, IsWeakEquivalence (i.app K)) ∧ (∀ K, SSet.KanComplex (T₀.obj K)) ∧
        IsNFoldSegal T₀ ∧ (∀ j, j + 1 = k → IsJConnected j T₀) ∧
          Canon.MultiSimplicialSpace.IsInnerCompletion c ∧
            IsDwyerKanEquivalence c ∧ IsKMonoidal k 0 T ∧ HasAdjoints T := by
  have hS := isNFoldSegal_labelDiagram π
  have hK := Segal.kanComplex_diagram π
  have h0 : ∀ (L : Fin (k + n) → SimplexCategory) (i : Fin (k + n)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((labelModel π).diagram.obj (op L))) :=
    fun L i hi hLi ↦ Free.isWeakEquivalence_toUnit_of_zero hS (isJConnected_labelDiagram π)
      (Nat.le_add_right k n) L hi hLi
  obtain ⟨T, c, hc, hT⟩ := Free.exists_innerCompletion hS hK h0
  refine ⟨(labelModel π).diagram, T, toLabelDiagram π, c, isWeakEquivalence_toLabelDiagram π,
    hK, hS, isJConnected_labelDiagram π, hc, ?_, hT, Free.hasAdjoints_of_innerCompletion hc hT
      fun R Φ hR j hj hjn x ↦ Free.hasAdjointsAt_map_labelDiagram hj hjn hR Φ x⟩
  exact Free.isDwyerKanEquivalence_of_isInnerCompletion hc hK (fun K ↦ hT.1.2.1 K.unop) h0
    fun L i hi hLi ↦ Free.isWeakEquivalence_toUnit_of_zero hT.1.1 hT.2
      (Nat.le_add_right k n) L hi hLi

end HigherFusion

end
