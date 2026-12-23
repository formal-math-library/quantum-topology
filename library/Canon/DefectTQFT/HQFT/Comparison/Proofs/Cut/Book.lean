/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Lift
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Segment
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.BookMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Glued
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Binding

/-!
# The turned book cut along some triangles

The open book of a word with its turned layering, squeezed off a region of the page into the book
cut along a smaller set, is the book cut along the triangles in the region, and its system is
glued.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.turnedBook`: the book map of the turned layering.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.isCutMap_turnedLayering`: the cut book of the turned layering.
* `DefectTQFT.SurgeryHQFT.OpenBook.isGlued_turnedLayering`: its book is glued.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open Stages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The book map of the turned layering**, into the book that is cut nowhere. -/
abbrev turnedBook : C(page n × Icc (0 : ℝ) 1, CutBook w ∅) :=
  (cutQuot w ∅).comp (isotopyMap (bookSchedule w).isotopy)

/-- The turned book is the open book. -/
theorem isBookMap_turnedBook :
    IsBookMap (innerPage n) (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))
      (turnedBook w) :=
  have h := (bookSchedule w).isFixedIsotopy_isotopy
  isBookMap_of_isotopy w (Quotient.mk''_surjective)
    (fun _ _ => (cutQuot_eq_iff w ∅).trans (eqvGen_glueOff_empty w)) _ h.bijective h.apply_zero
    h.fixed

/-- A point of a lower face is known from its projection. -/
theorem eq_of_proj_lowerFace_eq' {ρ : Equiv.Perm (Fin 4)} {r : Ratios} {b : Bool}
    {q q' : stdSimplex ℝ (Fin 3)}
    (e : proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) =
      proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q')) : q = q' :=
  stdSimplex.ext (funext fun l =>
    ((stdSimplex.map_succAbove_apply _ q l).symm.trans
      (congrArg (fun y : stdSimplex ℝ (Fin 4) => y ((lowerFace ρ b).succAbove l))
        (Model.eq_of_proj_eq_of_weight e
          (by rw [Model.lowWeight_face, Model.lowWeight_face])))).trans
      (stdSimplex.map_succAbove_apply _ q' l))

/-- A triangle of the turned first stage has no point twice. -/
theorem turnedLayering_tri_injective (i : Fin (4 * (n + 1)))
    (q q' : stdSimplex ℝ (Fin 3))
    (e : (turnedLayering w).tri 0 i q = (turnedLayering w).tri 0 i q') : q = q' := by
  by_cases h : ∀ g b, (gapFlip g).pair b ≠ i
  · rw [(turnedLayering_of_notGap w h).1] at e
    have e' : (bookSchedule w).tri 0 i q = (bookSchedule w).tri 0 i q' := e
    rw [tri_zero_eq, tri_zero_eq] at e'
    simpa [stdSimplex.map_comp_apply, stdSimplex.map_id_apply] using
      congrArg (stdSimplex.map (turnover (rowTable n i).2).symm) (Model.eq_of_stage_eq _ e')
  push Not at h
  obtain ⟨g, b, rfl⟩ := h
  rw [(turnedLayering_gap w g b).1, (turnedLayering_gap w g b).1] at e
  exact eq_of_proj_lowerFace_eq' ((gapQuad_spec w g).1 e)

/-- **The turned book cut along some triangles**: squeezed into the book cut along `R` off a
region `K` whose open triangles of the first stage are these. -/
theorem isCutMap_turnedLayering {R K : Set (page n)} {d : C(page n, ℝ)}
    (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4) (hd₀ : ∀ p, d p = 0 ↔ p ∉ K) (hRK : R ⊆ K)
    (hKR : ∀ p ∈ K, p ∉ innerPage n → p ∈ R) {S : Set (Fin (turnedLayering w).size)}
    (hS : ∀ i (q : stdSimplex ℝ (Fin 3)), (∀ l, 0 < q l) →
      ((turnedLayering w).tri 0 ((turnedLayering w).closing i) q ∈ K ↔ i ∈ S)) :
    (turnedLayering w).IsCutMap S (turnedBook w) (cutBookMap w R d (bookSchedule w).isotopy) :=
  isCutMap_cutBookMap w hd hd₀ hRK hKR (bookSchedule w).isotopy
    (bookSchedule w).isFixedIsotopy_isotopy.apply_zero
    (bookSchedule w).isFixedIsotopy_isotopy.fixed (turnedLayering w) hS

/-- **The turned book is glued.** -/
theorem isGlued_turnedLayering [T2Space (CutBook w ∅)] :
    ((turnedLayering w).system (isBookMap_turnedBook w)).IsGlued :=
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  (turnedLayering w).isGlued_system (isBookMap_turnedBook w) (Model.mapsTo_boundary hH)
    (fun _ _ _ _ e hp => Model.eqvGen_isNear (fun i => (turnedLayering w).tri 0 i)
      (exists_turned_tri_eq w) (turnedLayering_tri_injective w)
      (fun i q hq => (turnedLayering w).tri_mem 0 (Nat.zero_le _) i q hq) e hp)
    (fun p _ => exists_turned_tri_eq w p)
    fun _ hp p' t t' e => Model.eqvGen_boundary
      (fun _ _ => (cutQuot_eq_iff w ∅).trans (eqvGen_glueOff_empty w)) hH hp p' t t' e

end DefectTQFT.SurgeryHQFT.OpenBook

end
