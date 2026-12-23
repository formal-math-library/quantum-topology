/-
The components of a surface without points of projective colour.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents

/-!
# Components without projective points

A finger of a projective colour in such a component lowers their number, and a second finger in
the same component does not raise it.

## Main definitions

* `FieldTheoryResults.DGGPR.lackingCount`: the number of components without points of projective colour.

## Main results

* `FieldTheoryResults.DGGPR.hasProjectivePoints_iff`, `FieldTheoryResults.DGGPR.SitePair.lackingCount_under_lt`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Set DGGPR DGGPR.Finger DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C]

/-- The components without points of projective colour. -/
def lacking (S : DecoratedSurface C) : Set (ConnectedComponents S.surface.carrier) :=
  ConnectedComponents.mk '' {x | ∀ p ∈ S.marks, p.pt ∈ connectedComponent x → ¬Projective p.colour}

/-- The number of components without points of projective colour. -/
def lackingCount (S : DecoratedSurface C) : ℕ :=
  (lacking S).ncard

/-- There are finitely many components. -/
theorem finite_lacking (S : DecoratedSurface C) : (lacking S).Finite := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  have := Canon.finite_connectedComponents S.surface.carrier
  exact Set.toFinite _

/-- A surface has projective points when no component lacks them. -/
theorem hasProjectivePoints_iff {S : DecoratedSurface C} :
    HasProjectivePoints S ↔ lackingCount S = 0 := by
  rw [lackingCount, Set.ncard_eq_zero (finite_lacking S), lacking, image_eq_empty,
    eq_empty_iff_forall_notMem]
  exact forall_congr' fun x => by simp [not_not]

/-- A point in a component that lacks projective points, when there is one. -/
theorem exists_lacking_point {S : DecoratedSurface C} (h : lackingCount S ≠ 0) :
    ∃ x : S.surface.carrier,
      ∀ p ∈ S.marks, p.pt ∈ connectedComponent x → ¬Projective p.colour := by
  obtain ⟨_, x, hx, -⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨x, hx⟩

variable {S : DecoratedSurface C}

/-- More marked points do not raise the number of components without projective ones. -/
theorem lacking_withMarks_subset {m : Set (MarkedPoint C S.surface)} (hm : m.Finite)
    (hi : InjOn MarkedPoint.pt m) (h : S.marks ⊆ m) :
    lacking (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C) ⊆ lacking S :=
  image_mono fun _ hx p hp => hx p (h hp)

/-- A finger does not raise the number of components without projective points. -/
theorem lackingCount_site_le (σ : Site S) : lackingCount σ.surface ≤ lackingCount S :=
  ncard_le_ncard (lacking_withMarks_subset (S := S) σ.surface.finite_marks σ.surface.injOn_pt
    fun _ hp => σ.mem_marks_surface.2 (Or.inr hp)) (finite_lacking S)

/-- A finger of a projective colour in a component without projective points lowers their
number. -/
theorem lackingCount_site_lt (σ : Site S) (hσ : Projective σ.spot.colour)
    (h : ∀ p ∈ S.marks, p.pt ∈ connectedComponent σ.spot.pt → ¬Projective p.colour) :
    lackingCount σ.surface < lackingCount S := by
  refine ncard_lt_ncard ((ssubset_iff_of_subset (lacking_withMarks_subset (S := S)
    σ.surface.finite_marks
    σ.surface.injOn_pt fun _ hp => σ.mem_marks_surface.2 (Or.inr hp))).2
      ⟨_, mem_image_of_mem _ h, ?_⟩) (finite_lacking S)
  rintro ⟨x, hx, hx'⟩
  refine hx (σ.mark true) (σ.mem_marks_surface.2 (Or.inl ⟨true, rfl⟩)) ?_ hσ
  have hc : connectedComponent x = connectedComponent σ.spot.pt :=
    ConnectedComponents.coe_eq_coe.1 hx'
  exact hc.symm ▸ σ.plane_mem_component (Site.legFoot true)

namespace SitePair

variable (P : SitePair S)

/-- A finger of a projective colour at a pair in a component without projective points lowers
their number. -/
theorem lackingCount_under_lt (b : Bool) {A : C} (hA : Projective A) {x : S.surface.carrier}
    (hx : ∀ p ∈ S.marks, p.pt ∈ connectedComponent x → ¬Projective p.colour)
    (hP : ∀ B, (P.site false B).spot.pt ∈ connectedComponent x) :
    lackingCount (P.site b A).surface < lackingCount S := by
  refine lackingCount_site_lt _ ((P.colour_site b A).symm ▸ hA) fun p hp hpc => hx p hp ?_
  have h : connectedComponent (P.site b A).spot.pt = connectedComponent x := by
    have h₁ := P.plane_mem_component A b A 0
    rw [(P.site b A).plane_zero] at h₁
    exact (connectedComponent_eq h₁).symm.trans (connectedComponent_eq (hP A)).symm
  exact h ▸ hpc

/-- A second finger does not raise the number of components without projective points. -/
theorem lackingCount_double_le (b : Bool) (A B : C) :
    lackingCount (P.double b A B) ≤ lackingCount (P.site b A).surface :=
  lackingCount_site_le _

end SitePair

end FieldTheoryResults.DGGPR

end
