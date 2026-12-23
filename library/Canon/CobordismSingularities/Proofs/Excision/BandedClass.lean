import Canon.CobordismSingularities.Proofs.Excision.BandConditions
import Canon.CobordismSingularities.Proofs.Excision.Class

/-!
# Classes given by members and bands

A class of families with fields is banded when a family lies in it exactly when each of its members
satisfies a condition and it has bands for each of a family of band conditions.  Such a class is
kept by pullbacks, is decided near each parameter and is glued over horns: these are three of the
properties of a class for excision.

## Main definitions

* `CobordismSingularities.Excision.IsBandedClass Z`.

## Main results

* `CobordismSingularities.Excision.IsBandedClass.pull`, `IsBandedClass.localParameter`,
  `IsBandedClass.horn`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.DimensionOne (pullField)

variable {n : ℕ} {D : FieldType n}

/-- A class is banded when membership says a condition of every member and bands for each of a
family of band conditions, which pass to smaller widths. -/
def IsBandedClass (Z : Local.Sub (fieldBord D)) : Prop :=
  ∃ (Q : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (ι : Type) (Φ : ι → BandCondition D),
    (∀ (i : ι) {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) t c c',
      c' ≤ c → Φ i y t c → Φ i y t c') ∧
    ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d).obj L),
      Z.Mem x ↔ (∀ s, Q (atParam (x : StructuredFamily (fieldStructure D) _ _ _) s)) ∧
        ∀ i, HasBands (Φ i) (x : StructuredFamily (fieldStructure D) _ _ _)

variable {Z : Local.Sub (fieldBord D)} (hZ : IsBandedClass Z)

include hZ

/-- A banded class is kept by pullbacks. -/
theorem IsBandedClass.pull {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    {x : ((fieldBord D).obj d) _⦋l⦌} (hx : Z.Mem x) :
    Z.Mem ((Stage.fieldPullbacks D).pull u x) := by
  obtain ⟨Q, ι, Φ, -, hiff⟩ := hZ
  exact (hiff _).2 ⟨fun s ↦ ((hiff x).1 hx).1 (u s),
    fun i ↦ (((hiff x).1 hx).2 i).pull (b := ⦋l'⦌) u⟩

/-- A banded class is decided near each parameter. -/
theorem IsBandedClass.localParameter : Tower.IsLocalInParameter Z := by
  intro d l x h
  obtain ⟨Q, ι, Φ, hmono, hiff⟩ := hZ
  refine (hiff x).2 ⟨fun s ↦ ?_, fun i ↦ HasBands.of_nhds (hmono i) fun s ↦ ?_⟩
  · obtain ⟨O, -, hs, hu⟩ := h s
    exact ((hiff _).1 (hu (ContinuousMap.const (TopologicalSimplex 0) s)
      (by rintro _ ⟨_, rfl⟩; exact hs))).1 (stdSimplex.vertex 0)
  · obtain ⟨O, hO, hs, hu⟩ := h s
    exact ⟨O, hO, hs, fun u hru ↦ ((hiff _).1 (hu u hru)).2 i⟩

/-- **A banded class is glued over horns**: a pullback along a map into faces lying in the class is
in it. -/
theorem IsBandedClass.horn {d : Local.Index n} {l : ℕ}
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (x : ((fieldBord D).obj d) _⦋l + 1⦌)
    (h : ∀ s, ∃ j, Z.Mem (((fieldBord D).obj d).map (SimplexCategory.δ j).op x) ∧
      ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    Z.Mem ((Stage.fieldPullbacks D).pull ρ x) := by
  obtain ⟨Q, ι, Φ, hmono, hiff⟩ := hZ
  have hface : ∀ j, Z.Mem (((fieldBord D).obj d).map (SimplexCategory.δ j).op x) →
      Z.Mem ((Stage.fieldPullbacks D).pull (TopologicalSimplex.map (SimplexCategory.δ j)) x) :=
    fun j hj ↦ by rwa [(Stage.fieldPullbacks D).pull_map]
  refine (hiff _).2 ⟨fun s ↦ ?_, fun i ↦ HasBands.of_horn (hmono i) ρ fun s ↦ ?_⟩
  · obtain ⟨j, hj, t, ht⟩ := h s
    have h' := ((hiff _).1 (hface j hj)).1 t
    show Q (atParam (x : StructuredFamily (fieldStructure D) _ _ ⦋l + 1⦌) (ρ s))
    rw [ht]
    exact h'
  · obtain ⟨j, hj, ht⟩ := h s
    exact ⟨j, ((hiff _).1 (hface j hj)).2 i, ht⟩

end CobordismSingularities.Excision
