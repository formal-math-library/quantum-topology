/-
Knot complexes all of whose hooks are lines.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedClass
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.KnotFloer.HatCone.HookRank
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LSpaceEndgame

/-!
# Complexes with lines as hooks

A knot complex whose hooks all have the homology of a point is a staircase of its knot.  The least
level of the filtration induced on the homology is a level of the associated graded homology, so
it is zero when that homology is concentrated at zero.

## Main results

* `FarFloer.Cosmetic.isStaircaseOf_of_finrank_hatSpace_eq_one`
* `FarFloer.Cosmetic.mem_levelSupport_of_isLeast`
-/

noncomputable section

open scoped Manifold
open Metric (sphere)

open HeegaardFloer FloerAnalysis KnotFloer GridConcordance FloerAnalysis.Grid
open FurtherProofs.RationalSurgery

namespace FarFloer.Cosmetic

/-- **A knot complex whose hooks are lines is a staircase.** -/
theorem isStaircaseOf_of_finrank_hatSpace_eq_one
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {G : Type} [Fintype G]
    {C : KnotComplex G} (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (hline : ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) :
    FloerAnalysis.Surgery.IsStaircaseOf K (infinityDifferential C.differential) C.alexander
      C.maslov where
  sq := C.infinityDifferential_sq
  fil := infinityDifferential_le C
  shift := infinityDifferential_translate C
  deg := infinityDifferential_grading C
  hook := fun s => (HatCone.regionRank_hook_eq_finrank s).trans (hline s)
  model := hmodel

/-- **The least level with a class is a level of the associated graded homology.** -/
theorem mem_levelSupport_of_isLeast {C : GridConcordance.FilteredComplex} {t : ℤ}
    (h : IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t) :
    t ∈ levelSupport C := by
  obtain ⟨e, v, hv, hl, hd, hr⟩ := (inducedFiltration_ne_bot_iff_exists_hasClass C t).1 h.1
  have hmem : v ∈ gradedPieceCycles C.grading C.filtration C.d e t := by
    rw [mem_gradedPieceCycles, hd]
    exact ⟨⟨hv, hl⟩, zero_mem _⟩
  refine ⟨e, Submodule.Quotient.nontrivial_iff.2 fun htop => ?_⟩
  have h1 : (⟨v, hmem⟩ : gradedPieceCycles C.grading C.filtration C.d e t) ∈
      (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
  rw [← htop] at h1
  obtain ⟨_, ⟨u, -, rfl⟩, w, ⟨-, hw⟩, huw⟩ := Submodule.mem_sup.1 h1
  have huw' : C.d u + w = v := huw
  have hvw : v - C.d u = w := by rw [← huw', add_sub_cancel_left]
  have := h.2 ((_root_.FilteredComplex.inducedFiltration_ne_bot_iff C.d C.filtration (t - 1)).2
    ⟨w, hw, ?_, fun hwr => hr ?_⟩)
  · omega
  · rw [← hvw, map_sub, hd, show C.d (C.d u) = 0 from LinearMap.congr_fun C.d_comp_d u, sub_zero]
  · exact huw' ▸ add_mem (LinearMap.mem_range_self C.d u) hwr

end FarFloer.Cosmetic

end
