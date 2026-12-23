import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig

/-!
# Class configurations without points

A family without points obeys all clauses of class configurations: its collars hold since the
cones over no points are empty.

## Main results

* `CobordismSingularities.Collar.valueSub_false_le_classConfigSub`,
  `valueSub_false_le_classLowerSub`.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- A family without points is a class configuration. -/
theorem IsClassConfig.of_isEmpty {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (h : IsEmpty σ.family.total) : IsClassConfig σ := fun β ↦
  { standIn := fun p ↦ h.elim p
    invariant := fun p ↦ h.elim p
    support := fun p ↦ h.elim p
    frame := fun p ↦ h.elim p
    collar := fun i q₀ _ ↦ by
      refine ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ _ _ ↦ ?_⟩
      constructor
      · rintro ⟨p, hp, -⟩
        exact (h.false ⟨p, σ.family.mem_total_of_mem_part hp⟩).elim
      · rintro ⟨zS, ⟨p, hp, -⟩, -⟩
        exact (h.false ⟨p, σ.family.mem_total_of_mem_part hp⟩).elim }

variable (X P)

/-- Families without points are class configurations. -/
theorem valueSub_false_le_classConfigSub :
    (valueSub (classType X P) fun _ ↦ False) ≤ classConfigSub X P :=
  fun _ _ z hz ↦ IsClassConfig.of_isEmpty
    (z : StructuredFamily (fieldStructure (classType X P)) _ _ _) ⟨fun p ↦ hz p⟩

/-- Families without points are class configurations without wall. -/
theorem valueSub_false_le_classLowerSub :
    (valueSub (classType X P) fun _ ↦ False) ≤ classLowerSub X P :=
  fun _ _ z hz ↦ ⟨valueSub_false_le_classConfigSub X P z hz, fun p ↦ (hz p).elim⟩

end CobordismSingularities.Collar
