/-
Tests for links of marked surfaces.
-/
import Canon.Export.Skein.MarkedSurfaceLink
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Export.Skein.ShiftedUTurn
import Canon.Lemmas.Export.Skein.UnmarkedUTurn
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.TangleEnds
import Canon.Published5.EndShift

/-!
# Tests for links of marked surfaces

* In the punctured surface of a marked surface the links are the tangles with all states `+`.
* A tangle with ends at the marked points, slid off them, is a link, and so is every framed link.
* In the half-plane with two marked points the U-turn slid off them with both states `+` is a link;
  with the states `-` it is none, and neither is it one when no point is marked.
-/

noncomputable section

namespace Export.MarkedSurfaceLinkSanity

open Skein Skein.MarkedHalfPlane Set ShiftedUTurn
open scoped Manifold ContDiff

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {P : Set S} {U : TopologicalSpace.Opens S}

/-- The ends of a stated tangle of an open part `U` of the surface lie over the boundary. -/
theorem val_mem_boundary {T : StatedSurfaceTangle (𝓡∂ 2) U} {ε : ℤˣ} {p : U × ℝ}
    (hp : p ∈ T.1.2 ε) : (p.1 : S) ∈ (𝓡∂ 2).boundary S :=
  (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (TangleStack.mem_boundary_prod_real_iff.1
    ((StatedTangle.iUnion_ends_eq_inter_boundary T).subset ⟨ε, hp⟩).2)

/-- **Lê's links.** In the punctured surface of a marked surface, without the marked points and the
boundary circles that carry none, the links are the tangles whose states are all `+`. -/
theorem isMarkedSurfaceLink_iff_isPlusStated (hU : Published5.IsPuncturedSurface P U)
    (T : StatedSurfaceTangle (𝓡∂ 2) U) : IsMarkedSurfaceLink T ↔ IsPlusStated T := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun p hp => ?_⟩⟩
  have hpU : (p.1 : S) ∉ (U : Set S)ᶜ := fun h => h p.1.2
  rw [hU.compl_eq] at hpU ⊢
  have hd : ¬ Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) (p.1 : S)) P := fun hd =>
    hpU (Or.inr ⟨val_mem_boundary hp, hd⟩)
  obtain ⟨x, hx, hxP⟩ := not_disjoint_iff.1 hd
  exact ⟨x, hx, Or.inl hxP⟩

/-- **A tangle of the marked surface with its ends moved off the marked points is a link.** -/
theorem isMarkedSurfaceLink_of_isShiftedLift {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {T' : StatedSurfaceTangle (𝓡∂ 2) U}
    (h : IsShiftedLift o T T') : IsMarkedSurfaceLink T' := by
  obtain ⟨hplus, n, m, c, a, hsm, hp0, -, hpu, -, h1⟩ := h
  refine ⟨hplus, fun p hp => ?_⟩
  have hpb := val_mem_boundary hp
  have hmem : ((p.1 : S), p.2) ∈ bandSystemSet (c 1) (a 1) := h1 ▸ mem_image_of_mem _
    ((StatedTangle.iUnion_ends_eq_inter_boundary T').subset ⟨1, hp⟩).1
  obtain ⟨j, t, ht, s, hs, e⟩ := (hpu 1 ⟨one_pos, le_rfl⟩).1.exists_end_of_mem_boundary hmem
    (TangleStack.mem_boundary_prod_real_iff.2 hpb)
  have hr : (t, s) ∈ bandRect := ⟨by rcases ht with rfl | rfl <;> simp, hs⟩
  -- the path of the end along the boundary
  have hpath : ContinuousOn (fun u : ℝ => (a u j (t, s)).1) (Icc 0 1) :=
    (((hsm.2 j).continuousOn.comp (f := fun u : ℝ => (u, t, s)) (by fun_prop)
      fun u _ => ⟨mem_univ _, hr⟩).fst)
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, (a u j (t, s)).1 ∈ (𝓡∂ 2).boundary S := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact TangleStack.mem_boundary_prod_real_iff.1 ((hp0.1.2.2.2.2.1 j _ hr).2 ht)
    · exact ((hpu u ⟨hu0, hu.2⟩).1.2.1 j t ht s hs).1.2
  refine ⟨(a 0 j (t, s)).1, ?_, (hp0.2.1 j t ht s hs).1⟩
  exact (isPreconnected_Icc.image _ hpath).subset_connectedComponentIn
    ⟨1, right_mem_Icc.2 zero_le_one, congrArg Prod.fst e⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hb u hu)
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩

/-- Closed links: a framed link of the punctured surface, as a tangle without ends, is a link. -/
theorem isMarkedSurfaceLink_ofLink
    (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) :
    IsMarkedSurfaceLink (RibbonCurl.ofLink ((𝓡∂ 2).boundary U) ℤˣ K) :=
  ⟨rfl, fun _ hp => absurd hp (notMem_empty _)⟩

/-- On a surface without boundary every tangle is a link. -/
theorem isMarkedSurfaceLink_of_boundary_eq_empty (hS : (𝓡∂ 2).boundary S = ∅)
    (T : StatedSurfaceTangle (𝓡∂ 2) U) : IsMarkedSurfaceLink T :=
  ⟨eq_empty_iff_forall_notMem.2 fun _ hp => notMem_empty _ (hS ▸ val_mem_boundary hp),
    fun _ hp => absurd (hS ▸ val_mem_boundary hp) (notMem_empty _)⟩

end General

/-- The slid U-turn with the states `+` is a link of the half-plane with two marked points. -/
theorem isMarkedSurfaceLink_lifted :
    IsMarkedSurfaceLink (lifted 1) := by
  refine ⟨isPlusStated_lifted, fun p hp => ?_⟩
  have hpb : p.1 ∈ (𝓡∂ 2).boundary opens := by
    obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
    · exact (shift_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
    · exact (shift_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  have h0 : (p.1 : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2
      ((HalfPlaneOpens.mem_boundary_opens_iff _).1 hpb)
  refine ⟨HalfPlaneBand.pt 0 0, ?_, ?_⟩
  · exact isPreconnected_boundary_halfPlane.subset_connectedComponentIn h0 Subset.rfl
      ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by simp [HalfPlaneBand.pt_val_zero]))
  · simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_opens_iff]
    simp [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]

/-- With the states `-` it is no link. -/
theorem not_isMarkedSurfaceLink_minus :
    ¬ IsMarkedSurfaceLink (lifted (-1)) := fun h =>
  not_isPlusStated_lifted h.1

/-- When no point is marked it is no link. -/
theorem not_isMarkedSurfaceLink_unmarked : ¬ IsMarkedSurfaceLink UnmarkedUTurn.lifted := fun h => by
  have hmem : verticalBand UnmarkedUTurn.shift (fun t => 2 * t) (1 / 2) (0, 0) ∈
      UnmarkedUTurn.lifted.1.2 1 := ⟨0, 0, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨y, -, hy⟩ := h.2 _ hmem
  exact hy trivial

/-- A tangle without ends is a link, whatever the marked points. -/
theorem isMarkedSurfaceLink_empty (U : TopologicalSpace.Opens (EuclideanHalfSpace 2)) :
    IsMarkedSurfaceLink (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary U) ℤˣ) :=
  ⟨rfl, fun p hp => absurd hp (by simp [StatedTangle.empty])⟩

end Export.MarkedSurfaceLinkSanity

end
