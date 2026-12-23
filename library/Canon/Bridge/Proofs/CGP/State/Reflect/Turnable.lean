import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Pictures that can be turned over

A drawing asks nothing of a strand at the height where two slices meet, where it may be horizontal;
turned over, it then draws nothing. This does not occur when the ribbons are strands running
monotonically between heights none of which begins at a height where one ends.

## Main definitions

* `Canon.Skein.IsTurnable`.

## Main results

* `Canon.Skein.IsBranched.isTurnable`, `Canon.Skein.isTurnable_of_isDrawing_id`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ribbons of the picture are strands running monotonically between heights, and no strand
begins at a height where one ends. -/
def IsTurnable (P : SpacePicture κ Coupon) : Prop :=
  ∃ (n : ℕ) (e : Fin n → TangleEnd κ) (lo hi : Fin n → ℝ)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
    IsStrands P e lo hi γ ∧ ∀ i j, hi i ≠ lo j

/-- A picture made of branches none of which begins at a height where one ends can be turned. -/
theorem IsBranched.isTurnable {ι : Type*} {P : SpacePicture κ Coupon} {β : ι → Branch κ}
    (h : IsBranched P β) (hne : ∀ i j, (β i).hi ≠ (β j).lo) : IsTurnable P := by
  obtain ⟨n, ε, hε⟩ := h
  exact ⟨n, _, _, _, _, hε, fun i j ↦ hne (ε i) (ε j)⟩

/-- A drawing of vertical strands can be turned. -/
theorem isTurnable_of_isDrawing_id {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    (h : IsDrawing P (SlicedTangle.id s)) : IsTurnable P := by
  obtain ⟨hbox, hv, -⟩ := h
  obtain ⟨-, γ, hγ, -⟩ := (show IsVertical (P.restrict {z | z 1 ∈ Icc (-1) 1}) s (-1) 1 from hv)
  have hsub : P.points ⊆ {z | z 1 ∈ Icc (-1 : ℝ) 1} := fun z hz ↦ abs_le.1 (hbox z hz).2.1
  rw [RibbonPicture.restrict_eq_self hsub] at hγ
  exact ⟨_, _, _, _, _, hγ, fun _ _ ↦ by norm_num⟩

end Canon.Skein

end
