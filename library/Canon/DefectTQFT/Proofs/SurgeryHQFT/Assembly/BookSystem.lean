/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Glued
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.WithHeights
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Labelling

/-!
# The system of a presentation

The layering of the book of the word of a presentation gives the manifold a system of tetrahedra
without free faces for any heights over its quadrilaterals, glued as the manifold is.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bookMap`: the book map of the layering.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.system`: the system.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.isGlued_system`: it is glued.
-/

open scoped Manifold ContDiff
open Set

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t d o g)

/-- The quotient map after the isotopy of the run of the word. -/
def bookMap : C(page n × Icc (0 : ℝ) 1, M) :=
  P.quot.comp ⟨fun x => ((bookSchedule w).isotopy (x.2, x.1), x.2), by fun_prop⟩

theorem isBookMap_bookMap :
    IsBookMap (innerPage n)
      (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) P.bookMap :=
  have h := (bookSchedule w).isFixedIsotopy_isotopy
  isBookMap_of_isotopy w P.quot_surjective P.quot_eq_iff _ h.bijective h.apply_zero h.fixed

variable {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)

/-- **The system of tetrahedra of a presentation** with the heights `h`. -/
def system [T2Space M] {B : Set M} (hB : B = ∅) : TetraSystem M B :=
  (((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map (Homeomorph.refl M)
    (by simp [hB])

/-- **The system of a presentation is glued.** -/
theorem isGlued_system [T2Space M] {B : Set M} (hB : B = ∅) : (P.system hh hB).IsGlued := by
  set L := (bookLayering w).withHeights hh
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  have htri : ∀ p, ∃ i q, L.tri 0 i q = p :=
    (bookSchedule w).exists_tri_eq (Nat.zero_le _)
  have hinj : ∀ (i : Fin (4 * (n + 1))) q q', L.tri 0 i q = L.tri 0 i q' → q = q' :=
    fun i q q' e => by
    let hr := bookSchedule w
    have e' : hr.motion 0 (1, hr.tri 0 i q) = hr.motion 0 (1, hr.tri 0 i q') :=
      congrArg (fun p => hr.motion 0 (1, p)) e
    rw [hr.motion_tri (Nat.zero_le _), hr.motion_tri (Nat.zero_le _)] at e'
    set σ := turnover (after (rowTable n) ((bookFlips w).take 0) i).2
    simpa [stdSimplex.map_comp_apply, stdSimplex.map_id_apply] using
      congrArg (stdSimplex.map σ.symm) (Model.eq_of_stage_eq _ e')
  have hglue := L.isGlued_system P.isBookMap_bookMap
    (Model.mapsTo_boundary hH)
    (fun i i' q q' e hp => Model.eqvGen_isNear (fun i => L.tri 0 i) htri hinj
      (fun i q hq => L.tri_mem 0 (Nat.zero_le _) i q hq) e hp)
    (fun p _ => htri p) fun p hp p' t t' e => Model.eqvGen_boundary P.quot_eq_iff hH hp p' t t' e
  exact fun y y' e => hglue y y' e

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
