/-
Every disc of a dual foam has an admissible skeleton.
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Filling
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Drawing

/-!
# Existence of admissible skeleta

The simplest skeleton of a disc is one line, from the boundary of the disc through its point and
back to the boundary.

## Main results

* `DefectTQFT.DiscSkeleton.exists_isAdmissible`: every disc has an admissible skeleton.
-/

open BordismB

noncomputable section

namespace DefectTQFT

open scoped Classical in
/-- A corner without strands from or to other corners: near it there is one line through the point
of the disc if `P` holds, and nothing otherwise. -/
def SkeletonCorner.line (P : Prop) (positive : Bool) : SkeletonCorner.Between positive 0 0 :=
  let c : SkeletonCorner 0 0 :=
    ⟨0, if P then .comp (.start 0) (.comp (.point 0) (.stop 0)) else .strands 0, .strands 0⟩
  match positive with
  | true => c
  | false => c

open scoped Classical in
theorem SkeletonCorner.points_line (P : Prop) (positive : Bool) :
    (SkeletonCorner.line P positive).points = if P then 1 else 0 := by
  cases positive <;> by_cases h : P <;>
    simp [SkeletonCorner.line, SkeletonCorner.points, SkeletonPart.points, h]

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- **Every disc of a dual foam has an admissible skeleton**: one line from the boundary of the disc
through its point and back. -/
theorem DiscSkeleton.exists_isAdmissible (e : t.toTriangulation.Simplex 1) :
    ∃ S : DiscSkeleton t e, S.IsAdmissible := by
  obtain ⟨s₀, h₀⟩ := t.exists_tetrahedron e.2.1
  refine ⟨⟨fun _ => 0, fun s i j _ _ => .line (s = s₀) _⟩, ?_, ⟨s₀, h₀, fun s i j h he => ?_⟩,
    fun _ _ => rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, s₀.vertex i ∉ e.1 := by
      by_contra! h
      have := Fintype.card_le_of_injective (fun i => (⟨s₀.vertex i, h i⟩ : e.1)) fun i j h => by
        simpa using h
      simp [e.2.2] at this
    exact ⟨s₀.face i, Finset.subset_erase.2 ⟨h₀, hi⟩, rfl⟩
  · exact ⟨fun h => (SkeletonCorner.points_line _ _).trans (if_pos h),
      fun h => (SkeletonCorner.points_line _ _).trans (if_neg h)⟩

end DefectTQFT

end
