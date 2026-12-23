/-
The standard markings of the pair of pants are decided by three numbers.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Pants
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsWords
import Canon.Lemmas.Surface.PantsType

/-!
# The standard markings of the pair of pants

A standard marking of the pair of pants has no curves.  Up to isotopy it is decided by the numbers
of turns of its three seams.

## Main results

* `AdditionalLemmas.Lego.toClass_eq_of_hasTurns`: the numbers decide the class.
-/

open scoped Manifold
open Surface hiding holeCentre
open Metric Set Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {M N : Marking eSurface} {φ : ℂ → Pants} {v u : Fin 3 → ℤ}

/-- The interior of the pair of pants is connected. -/
theorem isConnected_interior_pants : IsConnected ((𝓡∂ 2).interior Pants) :=
  isConnected_interior eSurface isOfType_pantsSurface

/-- The interior of the pair of pants is a sphere with three ends. -/
theorem isOfType_interior_pants : IsOfType ((𝓡∂ 2).interior Pants) 0 0 3 :=
  isOfType_pantsSurface.interior (𝓡∂ 2) (by simp)

/-- A marking of the pair of pants has no curves. -/
theorem curves_eq_empty (M : Marking eSurface) : M.curves = ∅ := by
  have h : IsPants M ((𝓡∂ 2).interior Pants) :=
    isPants_of_isOfType (isAdapted_interior isConnected_interior_pants M) isOfType_interior_pants
  refine eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨x, hx⟩ := curve_nonempty M hc
  exact (mem_region.1 (subset_region h (curve_subset_interior M hc hx))).2 c hc hx

/-- It has no points either. -/
theorem points_eq_empty (M : Marking eSurface) : M.points = ∅ :=
  subset_empty_iff.1 (by simpa [curves_eq_empty M] using M.points_subset)

/-- A standard chart of a marking is a chart of the pair of pants and gives all seams. -/
theorem isPantsChart_of_isStandardChart (h : M.IsStandardChart φ) :
    IsPantsChart φ ∧ M.seams = chartSeams φ := by
  obtain ⟨h', e⟩ := chart_of_curves_eq_empty (curves_eq_empty M) h.1
  exact ⟨h', e ▸ h.2⟩

/-- A standard marking has a standard chart. -/
theorem exists_isStandardChart (hM : M.IsStandard) : ∃ φ, M.IsStandardChart φ := by
  obtain ⟨x, hx⟩ := isConnected_interior_pants.nonempty
  obtain ⟨φ, hφ, -⟩ := hM x (by
    rwa [curves_eq_empty M, sUnion_empty, union_empty, ModelWithCorners.compl_boundary])
  exact ⟨φ, hφ⟩

/-- The numbers of turns of a standard marking exist. -/
theorem exists_hasTurns_seams (hM : M.IsStandard) : ∃ v, HasTurns M.seams v := by
  obtain ⟨φ, h⟩ := exists_isStandardChart hM
  obtain ⟨hφ, e⟩ := isPantsChart_of_isStandardChart h
  exact e ▸ exists_hasTurns hφ

/-- The numbers of turns of a standard marking are unique. -/
theorem hasTurns_seams_unique (hM : M.IsStandard) (hv : HasTurns M.seams v)
    (hu : HasTurns M.seams u) : v = u := by
  obtain ⟨φ, h⟩ := exists_isStandardChart hM
  obtain ⟨hφ, e⟩ := isPantsChart_of_isStandardChart h
  exact hasTurns_unique hφ (e ▸ hv) (e ▸ hu)

/-- Isotopic markings have the same numbers of turns. -/
theorem hasTurns_of_toClass_eq (h : M.toClass = N.toClass) (hv : HasTurns M.seams v) :
    HasTurns N.seams v := by
  obtain ⟨g, hg, hi⟩ := Quotient.exact h
  rw [hi.2.2]
  exact hv.image (Homeomorph.mem_isotopicToOne.1 hg).symm

/-- **The numbers of turns decide the class** of a standard marking. -/
theorem toClass_eq_of_hasTurns (hM : M.IsStandard) (hN : N.IsStandard)
    (hv : HasTurns M.seams v) (hv' : HasTurns N.seams v) : M.toClass = N.toClass := by
  obtain ⟨χ, hχ, w, hw, hφ, e⟩ := exists_word isOfType_interior_pants hM hN
    (agreeOutside_interior isConnected_interior_pants M N)
  obtain ⟨hχ', eM⟩ := isPantsChart_of_isStandardChart hχ
  have eC := (isPantsChart_of_isStandardChart (isStandardChart_chartSeamMarking hφ)).2
  have h1 := eq_one_of_hasTurns hχ' (map_pantsConj ▸ Subgroup.mem_map_of_mem _ hw) (eM ▸ hv)
    (eC ▸ hasTurns_of_toClass_eq e.symm hv')
  rw [← e, chartSeamMarking_eq_of_eq hφ hχ.1 (by rw [h1]; rfl), chartSeamMarking_self hχ]

end AdditionalLemmas.Lego
