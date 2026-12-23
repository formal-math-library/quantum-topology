import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The width of the walls inside the fibres along a family of labels

Near every label the walls inside the fibres have a common width, so along a continuous family of
labels they have a positive continuous one.  Read at a slice time of a frame, an identification
of a wall inside a fibre projects to the point and vector it starts from and has no radial
component.

## Main results

* `CobordismSingularities.StrataSmoothing.exists_fibreWidth`: the width.
* `CobordismSingularities.StrataSmoothing.linkWall_facts`: the projection of an identification.
-/

open Set Filter HigherBord
open scoped Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}

variable (X) in
/-- Below `c` the fibre over `x`, read through any frame, is collared and nested. -/
def IsWallWidth (x : X.topBundle.Base) (c : ℝ) : Prop :=
  ∀ α : X.TopFrame, α.proj = x →
    (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
      (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ ↦ c)
        (X.toStructuredShape.frameCylinder (Fin.last k) α i.succ)
        (X.toStructuredShape.frameCylinder (Fin.last k) α
          (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (X.toStructuredShape.frameWalls (Fin.last k) α i j)) ∧
    ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
      (X.toStructuredShape.truncate k (Nat.le_succ k)).IsNested i i' j (fun _ ↦ c)
        (X.toStructuredShape.frameCylinder (Fin.last k) α i.succ)
        (X.toStructuredShape.frameWalls (Fin.last k) α i
          (j.castLE (Nat.succ_le_succ i'.isLt.le)))
        (X.toStructuredShape.frameWalls (Fin.last k) α i i'.succ)
        (X.toStructuredShape.frameWalls (Fin.last k) α (i'.castLE i.isLt.le) j)

/-- A smaller width is a width. -/
theorem IsWallWidth.mono {x : X.topBundle.Base} {c c' : ℝ} (h : IsWallWidth X x c)
    (hc : c' ≤ c) : IsWallWidth X x c' := by
  intro α hα
  refine ⟨fun i j z hz ↦ (h α hα).1 i j z (hz.trans_le hc),
    fun i i' j zS hS eS heS y e' p p' a a' b b' ha0 ha ha0' ha' ↦ ?_⟩
  exact (h α hα).2 i i' j zS hS eS heS y e' p p' a a' b b' ha0 (ha.trans_le hc) ha0'
    (ha'.trans_le hc)

variable (X) in
/-- **Along a continuous family of labels the walls inside the fibres have a continuous width.** -/
theorem exists_fibreWidth {u : ExtSimplex l → X.topBundle.Base} (hu : Continuous u) :
    ∃ c : C(ExtSimplex l, ℝ), ∀ s, 0 < c s ∧ IsWallWidth X (u s) (c s) := by
  choose U r ε hU hmem hε htriv hcol using fun x ↦ (X.isLinkBundle (Fin.last k)).2.2.2 x
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun s ↦ {c | 0 < c ∧ IsWallWidth X (u s) c}) (fun s ↦ ?_) fun s ↦ ⟨ε (u s), ?_⟩
  · exact OrdConnected.convex (ordConnected_iff.2 fun a ha b hb _ c hc ↦
      ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩)
  · filter_upwards [hu.continuousAt.preimage_mem_nhds ((hU (u s)).mem_nhds (hmem (u s)))] with t ht
    exact ⟨hε _, fun α hα ↦ ⟨(hcol (u s) α (hα ▸ ht)).1, (hcol (u s) α (hα ▸ ht)).2⟩⟩

/-- An identification of a wall inside a fibre projects to the point and vector of the wall and
has no radial component. -/
theorem linkWall_facts {x : X.topBundle.Base} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {eS e p : PointVector}
    (hW : (((x, eS), e), p) ∈ X.toStructuredShape.linkWall (Fin.last k) i j) :
    (stratumCoords k ((i : ℕ) + 1)).indicator p.1 = eS.1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator p.2 = eS.2 ∧
      p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 := by
  obtain ⟨α, hα⟩ := Extend.exists_frame (i := Fin.last k) (X.bundle (Fin.last k).succ) x
  obtain ⟨ι, hι, -, -, hproj, -⟩ := (X.isLink (Fin.last k) α).2.2.1 i j 0
  have hw : ((((eS.1, (Collar.sliceTime n k, ExtSimplex.vertex 0)), (eS.2, 0)), e), p) ∈
      X.toStructuredShape.frameWalls (Fin.last k) α i j :=
    ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ ⟨if_neg hd.ne, rfl⟩, by rw [hα]; exact hW⟩
  rw [show X.toStructuredShape.frameWalls (Fin.last k) α i j = _ from hι] at hw
  obtain ⟨d, hd, hde⟩ := hw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hde
  obtain ⟨ha, hb, hc, he⟩ := hproj d hd
  rw [h2, h1] at ha hb
  rw [h2] at hc he
  exact ⟨ha, hb, hc, he⟩

end CobordismSingularities.StrataSmoothing
