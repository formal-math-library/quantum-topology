/-
The set of a layout is closed.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout

/-!
# The set of a layout

The set of a layout is made of finitely many points and compact pieces of curves, so it is closed.

## Main results

* `DefectTQFT.FRS.Layout.isClosed_carrier`: the set is closed.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Layout

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {c : BoundaryCollar X.carrier} (L : Layout c)

omit [RightRigidCategory C] in
/-- The set of a layout is the union of its sites, rays and segments. -/
theorem carrier_eq : L.carrier = range L.point ∪
    (⋃ i, ⋃ j, (L.disc i).rayCurve (L.angle i) j '' Icc 0 ((L.piece i).a j)) ∪
    ⋃ σ, L.curve σ '' Icc 0 1 := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · rcases L.cuts.cover x hx with ⟨i, rfl⟩ | ⟨i, j, ρ, hρ, rfl⟩ | ⟨σ, s, hs, rfl⟩
    · exact .inl (.inl ⟨i, (L.centre i).symm⟩)
    · exact .inl (.inr (mem_iUnion₂.2 ⟨i, j, mem_image_of_mem _ (Ioo_subset_Icc_self hρ)⟩))
    · exact .inr (mem_iUnion.2 ⟨σ, mem_image_of_mem _ hs⟩)
  · refine union_subset (union_subset ?_ (iUnion₂_subset fun i j => ?_))
      (iUnion_subset fun σ => ?_)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j⟩ : Nonempty (Fin (L.size i)) := ⟨⟨0, (L.star i).pos⟩⟩
      have h := ((L.star i).rayCurve_mem (j := j) (left_mem_Icc.2 (L.disc i).radius_pos.le)).1
      rwa [show (L.disc i).rayCurve (L.angle i) j 0 = L.point i by
        rw [← L.centre i]
        simp [Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]] at h
    · rintro _ ⟨ρ, hρ, rfl⟩
      exact ((L.star i).rayCurve_mem ⟨hρ.1, hρ.2.trans ((L.piece i).a_mem j).2.le⟩).1
    · rintro _ ⟨s, hs, rfl⟩
      exact (L.curve_mem σ hs).1

omit [RightRigidCategory C] in
/-- **The set of a layout is closed.** -/
theorem isClosed_carrier : IsClosed L.carrier := by
  rw [L.carrier_eq]
  refine ((finite_range _).isClosed.union (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn ?_).isClosed)).union
    (isClosed_iUnion_of_finite fun σ =>
      (isCompact_Icc.image_of_continuousOn (L.cuts.smooth σ).continuousOn).isClosed)
  exact ((L.star i).continuousOn_rayCurve j).mono
    (Icc_subset_Icc le_rfl ((L.piece i).a_mem j).2.le)

end DefectTQFT.FRS.Layout

end
