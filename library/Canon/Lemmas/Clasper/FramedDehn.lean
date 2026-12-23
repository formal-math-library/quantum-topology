/-
Surgery along the solid tori of a tube of a link and Dehn surgery with coefficient `0 / 1`.
-/
import Canon.Lemmas.Clasper.FramedDehnExists
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Surgery along framed solid tori is Dehn surgery with coefficient `0 / 1`

For a tube `T` of a link in an oriented 3-manifold, the oriented manifolds presented as the
result of the surgery along the solid tori of `T` (`Clasper.IsFramedSurgery`) are the results
of the oriented Dehn surgery along `T` with coefficient `0 / 1` on every component
(`Manifold3.IsOrientedDehnSurgery`).

## Main results

* `Manifold3.SurgeryData.preservesAt_shear`: the shear of `ℝ × ℂ` preserves orientation.
* `Clasper.IsFramedSurgery.isOrientedDehnSurgery`: a result of the surgery along the solid tori
  of a tube is a result of the Dehn surgery with coefficient `0 / 1`.
* `Clasper.exists_isFramedSurgery_of_isOrientedDehnSurgery`: a result of the Dehn surgery with
  coefficient `0 / 1` is presented by a map and new solid tori.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y}
  {oN : Manifold.Orientation (𝓡 3) N} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}

/-- A result of the surgery along the solid tori of a tube of a link is a result of the oriented
Dehn surgery along the tube with coefficient `0 / 1` on every component. -/
theorem IsFramedSurgery.isOrientedDehnSurgery {f : Y → N} {ν : Fin n → ℝ × ℂ → N}
    (h : IsFramedSurgery oY (fun i => T i) oN f ν) :
    IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oN := by
  have : T2Space N := h.t2Space
  have hT : T.PreservesOrientation oY := fun i =>
    T.preserves_of_preservesAt i (h.1.2.2.1 i (0, 0) ⟨mem_univ _, by simp⟩)
  obtain ⟨-, hsm, hinj, hor, hνs, hνo, -, -, hcov, hglue⟩ := h
  rw [tubeCores_tube] at hsm hinj hor hcov
  exact TubeSurgery.isOrientedDehnSurgery_of_exchange T hT hsm hinj hor hνs hνo hcov hglue

/-- For a tube of a link in an oriented 3-manifold, the results of the oriented Dehn surgery with
coefficient `0 / 1` on every component are the oriented manifolds presented as results of the
surgery along the solid tori of the tube. -/
theorem isOrientedDehnSurgery_iff_exists_isFramedSurgery (T : Knot.Tube L) :
    IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oN ↔
      ∃ (f : Y → N) (ν : Fin n → ℝ × ℂ → N), IsFramedSurgery oY (fun i => T i) oN f ν :=
  ⟨exists_isFramedSurgery_of_isOrientedDehnSurgery, fun ⟨_, _, h⟩ => h.isOrientedDehnSurgery⟩

end Clasper
