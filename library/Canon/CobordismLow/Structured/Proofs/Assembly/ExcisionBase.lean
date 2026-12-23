import Canon.CobordismLow.Structured.Proofs.Assembly.OverBase
import Canon.CobordismLow.Structured.Proofs.Opens.Excision

/-!
# Excision over two subsets of the base

For the bordisms with fields of classes over a subset `T` of the base, excision of the restricted
fields says that the bordisms over the traces of two subsets include locally in those over `T`.

## Main definitions

* `CobordismLow.fieldsOverType π hπ T`: the classes over `T`, as a kind of fields.
* `CobordismLow.coverValues π hπ U V`: the conditions of lying over `U` or over `V`.

## Main results

* `CobordismLow.isOpen_coverValues`, `CobordismLow.exists_coverValues`: the inputs of the last
  stage.
* `CobordismLow.isLocal_valuesOver_cover_le`: the form used by gluing.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon Canon.Bordism

noncomputable section

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (π : C(P, X))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

/-- The classes over a subset of the base, as a kind of fields. -/
abbrev fieldsOverType (T : Set X) : FieldType n :=
  Opens.restrictType (structureClassType n P) (fun v => classBase π hπ v ∈ T) fun L v h =>
    (classBase_map π hπ L v).symm ▸ h

/-- The conditions that a class lie over the first or over the second of two subsets. -/
def coverValues (U V : Set X) : Fin 2 → (structureClassType n P).Value → Prop :=
  ![fun v => classBase π hπ v ∈ U, fun v => classBase π hπ v ∈ V]

/-- Lying over an open set is an open condition on classes. -/
theorem isOpen_coverValues {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (i : Fin 2) :
    IsOpen {v | coverValues π hπ U V i v} := by
  fin_cases i
  · exact hU.preimage (classBase π hπ).continuous
  · exact hV.preimage (classBase π hπ).continuous

/-- A class over a covered set lies over one of the two sets. -/
theorem exists_coverValues {U V T : Set X} (hT : T ⊆ U ∪ V)
    {v : (structureClassType n P).Value} (hv : classBase π hπ v ∈ T) :
    ∃ i, coverValues π hπ U V i v :=
  (hT hv).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩

/-- **Excision in the form used by gluing.** If the last stage over the locally small bordisms
with classes over `T` includes locally in all of them, then the bordisms over the traces of `U`
and `V` include locally in those over `T`. -/
theorem isLocal_valuesOver_cover_le (U V T : Set X)
    (htop : Local.IsLocal (Stage.stageTower
      (Opens.locallySmallSub (fieldsOverType π hπ T) (coverValues π hπ U V)) n).ι) :
    Local.IsLocal
      (Local.Sub.homOfLE (valuesOver_cover_le (π := π) (hπ := hπ) U V T)) := by
  have h := Opens.isLocal_iUnion_valueSub_le (structureClassType n P)
    (fun v => classBase π hπ v ∈ T) (fun L v h => (classBase_map π hπ L v).symm ▸ h)
    (coverValues π hπ U V)
    (fun i L v hv => by
      have e := (classBase_map π hπ L v).symm
      fin_cases i
      · exact Eq.mp (congrArg (· ∈ U) e) hv
      · exact Eq.mp (congrArg (· ∈ V) e) hv)
    htop
  have e : Local.Sub.iUnion (fun i => Opens.valueSub (structureClassType n P) fun v =>
      classBase π hπ v ∈ T ∧ coverValues π hπ U V i v) =
      Local.Sub.union (valuesOver π hπ (U ∩ T)) (valuesOver π hπ (V ∩ T)) := by
    refine Local.Sub.ext fun z => ⟨fun ⟨i, hi⟩ => ?_, fun hz => ?_⟩
    · fin_cases i
      · exact Or.inl fun p => ⟨(hi p).2, (hi p).1⟩
      · exact Or.inr fun p => ⟨(hi p).2, (hi p).1⟩
    · exact hz.elim (fun hz => ⟨0, fun p => ⟨(hz p).2, (hz p).1⟩⟩)
        fun hz => ⟨1, fun p => ⟨(hz p).2, (hz p).1⟩⟩
  have key : ∀ {a b : Local.Sub (Opens.fieldBord (structureClassType n P))}
      (hab : a ≤ valuesOver π hπ T) (hbb : b ≤ valuesOver π hπ T), a = b →
      Local.IsLocal (Local.Sub.homOfLE hab) → Local.IsLocal (Local.Sub.homOfLE hbb) := by
    rintro a b hab hbb rfl hl
    exact hl
  exact key (Opens.iUnion_valueSub_le _ _ _) _ e h

end CobordismLow
