/-
The walls of one region that are evaluated by graphs.
-/
import Canon.DefectTQFT.RTDefect.Proofs

/-!
# Walls inside one region

The Reshetikhin–Turaev theory of a modular category `C` extends to a defect theory with a wall for
every Δ-separable symmetric Frobenius algebra of `C`.  The value of a bordism with such walls is the
value of the graphs dual to their triangulations.

## Main results

* `DefectTQFT.RTDefect.exists_isEvaluatedByGraphs_iff`: the walls of all these algebras.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v

namespace DefectTQFT.RTDefect

/-- **Walls evaluated by graphs.**  Let `Z` be a Reshetikhin–Turaev theory of a modular category
`C`.  Some defect theory agrees with `Z` in the regions of a label `r`, and the graphs of a
Frobenius algebra `A` of `C` evaluate the walls of some label exactly when `A` is Δ-separable and
symmetric. -/
theorem exists_isEvaluatedByGraphs_iff {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) {d : k} (hd : d ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ d) :
    ∃ (D : DefectData.{v + 1} 3) (Zdef : DefectTheory k D) (r : D.Label 3)
      (η : BulkIdentification Zdef Z r), ∀ (A : C) [FrobeniusObj A],
        (∃ x, IsEvaluatedByGraphs η A x) ↔
          ∃ h : IsTwist θ, @IsDeltaSeparableSymmetric C _ _ _ (twistPivotal θ h) A _ := by
  obtain ⟨-, hP, hE, h⟩ := exists_rtDefectTheory_proved (ι := PUnit.{v + 2}) (C := fun _ => C)
    (fun _ => θ) (fun _ => hθ) fun i j hij => (hij (Subsingleton.elim i j)).elim
  let P := fun i j => (hP i j).some
  let E := fun {n : ℕ} (f : Fin n → PUnit.{v + 2}) => (hE n f).some
  obtain ⟨-, -, h⟩ := h P E (fun _ => d) (fun _ => hd) fun _ _ => rfl
  obtain ⟨Zdef, η, T, -, hA, -⟩ := h fun _ => Z
  obtain ⟨AC, -, hA⟩ := hA PUnit.unit
  refine ⟨_, Zdef, _, η PUnit.unit, fun A _ => ⟨fun ⟨x, hx⟩ => hx.1, fun ⟨_, hA'⟩ => ?_⟩⟩
  obtain ⟨hx, h⟩ := hA A ‹_› hA'
  exact ⟨_, h⟩

end DefectTQFT.RTDefect
