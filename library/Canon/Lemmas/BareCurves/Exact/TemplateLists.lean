/-
Two lists of templates are a list of templates.
-/
import Canon.Lemmas.BareCurves.Exact.Basic

/-!
# Lists of templates

## Main results

* `BareCurves.IsTemplate.append`: two lists of templates are a list of templates.
* `BareCurves.IsWindowed.append`: the same for templates with windows.
* `BareCurves.movedField_append_zero`: new templates without coefficients do not move the structure.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {N N' : ℕ} {R : Fin N → EndoField E X} {R' : Fin N' → EndoField E X}

/-- Combinations of two lists of fields. -/
theorem sum_append_smul (c : Fin N → ℝ) (c' : Fin N' → ℝ) (x : X) :
    ∑ j, Fin.append c c' j • structureAt (Fin.append R R' j) x =
      ∑ j, c j • structureAt (R j) x + ∑ j, c' j • structureAt (R' j) x := by
  simp [Fin.sum_univ_add]

/-- New templates without coefficients do not move the structure. -/
theorem movedField_append_zero (R : Fin N → EndoField E X) (R' : Fin N' → EndoField E X)
    (J' : EndoField E X) (c : Fin N → ℝ) :
    movedField (Fin.append R R') J' (Fin.append c 0) = movedField R J' c := by
  funext x
  rw [movedField, sum_append_smul]
  simp [movedField]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X] {L O : Set X}

/-- Two lists of templates are a list of templates. -/
theorem IsTemplate.append (hR : IsTemplate L R) (hR' : IsTemplate L R') :
    IsTemplate L (Fin.append R R') := by
  obtain ⟨C, hC, hCL, hRC⟩ := hR.exists_support
  obtain ⟨C', hC', hCL', hRC'⟩ := hR'.exists_support
  refine ⟨fun j x => ?_, C ∪ C', hC.union hC', hCL.union_left hCL', fun j x hx => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hR.isSmoothEndoAt j x
    · simpa using hR'.isSmoothEndoAt j x
  · rw [mem_union, not_or] at hx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hRC j x hx.1
    · simpa using hRC' j x hx.2

/-- Two lists of templates with their windows. -/
theorem IsWindowed.append {W : Fin N → Set X} {W' : Fin N' → Set X} (h : IsWindowed L O R W)
    (h' : IsWindowed L O R' W') : IsWindowed L O (Fin.append R R') (Fin.append W W') :=
  ⟨h.isTemplate.append h'.isTemplate, fun j => Fin.addCases (fun j => by simpa using h.isOpen j)
    (fun j => by simpa using h'.isOpen j) j, fun j => Fin.addCases
      (fun j => by simpa using h.exists_support j) (fun j => by simpa using h'.exists_support j) j⟩

end BareCurves
