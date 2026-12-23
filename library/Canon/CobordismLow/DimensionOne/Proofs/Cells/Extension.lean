import Canon.CobordismLow.DimensionOne.Proofs.Cells.Closure
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Outer
import Canon.CobordismLow.DimensionOne.Proofs.Cells.StageSteps
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Stages

/-!
# Extension from straight components and caps to all families

At each stage above that of the cap the families with one component of the stage are attached to
the earlier ones, by a local inclusion or along outer cells, and the closure lemma adds those with
several components.  So maps out of the straight components and caps into a target extend over
good data to all families.

## Main results

* `CobordismLow.DimensionOne.Cells.stagesExtend_step`: the step at one stage.
* `CobordismLow.DimensionOne.Cells.extendsOn_full`: extension to all families.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

section

variable {G : Diagram} (hG : IsTarget G) {P : (mapSpace baseClass.sub.toDiagram G) _⦋0⦌ → Prop}

include hG

/-- A stage extends when a class between the earlier families and those up to it does and
contains the families of one component. -/
theorem stagesExtend_of_class {σ : Stage} (V : FamilyClass) (hbelow : stageBelow σ ≤ V)
    (hup : V ≤ stageUpTo σ)
    (hone : ∀ {m k} (F : Family m k), (stageUpTo σ).Mem F → F.size ≤ 1 → V.Mem F)
    (hmerge : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')), 2 ≤ F.size →
      (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F)
    (hext : ∀ h₀, ExtendsOn P h₀ (FamilyClass.sub_mono hbelow)) :
    StagesExtend P (LowerSet.Iio σ) (LowerSet.Iic σ) :=
  fun h₀ _ ↦ (hext h₀).trans (ExtendsOn.of_isLocal hG _ (h := FamilyClass.sub_mono hup)
    (isLocal_closure hup hone hmerge fun _ φ _ hφ hF ↦ mem_stageClass_of_pull_labels φ hφ hF))

variable (hP : ∀ q, P q → IsUniversalPairing ((mapSpace.precomp capDatum G).app _ q) ∧
  IsUniversalPairing ((mapSpace.precomp capStrandDatum G).app _ q))

include hP

/-- Every stage above that of the cap extends over good data. -/
theorem stagesExtend_step {σ : Stage} (hσ : mkStage 1 1 1 < σ) :
    StagesExtend P (LowerSet.Iio σ) (LowerSet.Iic σ) := by
  rcases exists_stage_or_isLocal σ with ⟨k, l, hl, rfl⟩ | hlocal
  · rcases stage_cases hl with h | ⟨n, c, a, hn, ha, e⟩
    · exact absurd hσ (not_lt.2 h)
    rw [e]
    rcases Nat.lt_or_eq_of_le ha with ha' | rfl
    · have ha : a ≤ c := Nat.lt_succ_iff.1 ha'
      exact stagesExtend_of_class hG (innerClass hn ha) (stageBelow_le_innerClass hn ha)
        (innerClass_le_stageUpTo hn ha)
        (fun F hF h ↦ mem_innerClass_of_size_le_one hn ha h hF)
        (fun _ φ h hφ hF ↦ mem_innerClass_of_pull_labels hn ha φ h hφ hF)
        fun _ ↦ ExtendsOn.of_isLocal hG _ (isLocal_stageBelow_le_innerClass hn ha)
    · exact stagesExtend_of_class hG (outerClass n c) (stageBelow_le_outerClass n c)
        (outerClass_le_stageUpTo n c) (fun F hF h ↦ mem_outerClass_of_size_le_one hn h hF)
        (fun _ φ h hφ hF ↦ mem_outerClass_of_pull_labels hn φ h hφ hF)
        fun h₀ ↦ extendsOn_outerClass hG hP h₀
  · exact fun h₀ _ ↦ ExtendsOn.of_isLocal hG h₀ hlocal

/-- Maps out of the straight components and caps into a target extend over good data to all
families, uniquely up to contractible choice. -/
theorem extendsOn_full (h : baseClass.sub ≤ Sub.full listsDiagram) : ExtendsOn P le_rfl h :=
  extendsOn_stages (fun _ hσ ↦ stagesExtend_step hG hP hσ) le_rfl h

end

end CobordismLow.DimensionOne.Cells
