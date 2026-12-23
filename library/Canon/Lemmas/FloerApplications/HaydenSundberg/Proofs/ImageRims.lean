/-
The cells of the image polygons with the band moved miss the rims.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.HullCells
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleObstacle
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandMovedGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageChecks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygons

/-!
# The image cells miss the rims

Each cell of the images of the cores with the band moved is on one side of the plane of each rim
or separated by a coordinate from its sides, so the cells and the polygons lie off the rims.

## Main results

* `FarFloer.HaydenSundberg.cellSet_imageCells_subset_compl_pairRims`.
* `FarFloer.HaydenSundberg.carrier_imagePolygons_subset_compl_pairRims`.
-/

open Set Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cell is on one side of the plane at `c`, or apart from each side of the rectangle in it. -/
private def offRectB (a₀ a₁ c d₀ d₁ : ℤ) (L : List Point) : Bool :=
  L.all (fun P => ltB P.2.1 c) || L.all (fun P => ltB c P.2.1) ||
    (rectSides a₀ a₁ c d₀ d₁).all fun e =>
      hullsApartB [(0, 1, 0), (1, 0, 0), (0, 0, 1)] L [e.1, e.2]

/-- The cell is off both rims, in the fine unit. -/
private def offRimsB (L : List Point) : Bool :=
  offRectB (-192000000000) 2204000000000 14170000000000 (-6000000000) 6000000000 L &&
    offRectB 1338000000000 1884000000000 12970000000000 (-6000000000) 6000000000 L

/-- Every cell is off both rims. -/
private theorem imageCells_apart_rimSides :
    ∀ i : Fin 2, (imageCells 0 (-1) i).all offRimsB = true := by
  decide +kernel

/-- A point of the boundary of a rectangle with integer corners is on one of its sides. -/
private theorem exists_mem_side {s : ℝ} {a₀ a₁ c d₀ d₁ : ℤ} {x₀ x₁ y z₀ z₁ : ℝ}
    (e₀ : x₀ = s * a₀) (e₁ : x₁ = s * a₁) (e : y = s * c) (f₀ : z₀ = s * d₀) (f₁ : z₁ = s * d₁)
    {p : E3} (hp : p ∈ rectBoundary x₀ x₁ y z₀ z₁) :
    ∃ E ∈ rectSides a₀ a₁ c d₀ d₁, p ∈ segment ℝ (point s E.1) (point s E.2) := by
  obtain ⟨h₁, h₀, h₂, hside⟩ := hp
  simp only [rectSides, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false,
    or_false, point]
  subst e₀ e₁ e f₀ f₁
  rcases hside with h | h | h | h
  exacts [Or.inr (Or.inr (Or.inr (mem_segment_z h h₁ h₂))), Or.inr (Or.inl (mem_segment_z h h₁ h₂)),
    Or.inl (mem_segment_x h₁ h h₀), Or.inr (Or.inr (Or.inl (mem_segment_x h₁ h h₀)))]

/-- A cell that is off a rectangle misses its boundary. -/
private theorem notMem_rectBoundary {s : ℝ} {a₀ a₁ c d₀ d₁ : ℤ} {L : List Point}
    {x₀ x₁ y z₀ z₁ : ℝ} (hs : 0 < s) (e₀ : x₀ = s * a₀) (e₁ : x₁ = s * a₁) (e : y = s * c)
    (f₀ : z₀ = s * d₀) (f₁ : z₁ = s * d₁) (hL : offRectB a₀ a₁ c d₀ d₁ L = true) {p : E3}
    (hp : p ∈ cellSet s L) : p ∉ rectBoundary x₀ x₁ y z₀ z₁ := by
  intro hrim
  have hy : p 1 = s * c := hrim.1.trans e
  have hlin : IsLinearMap ℝ fun q : E3 => q 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [offRectB, Bool.or_eq_true, Bool.or_eq_true] at hL
  rcases hL with (h | h) | h
  · have := convexHull_min (𝕜 := ℝ) (t := {q : E3 | q 1 < s * c}) ?_ (convex_halfSpace_lt hlin _) hp
    · exact (ne_of_lt this) hy
    · rintro _ ⟨P, hP, rfl⟩
      simpa [point] using mul_lt_mul_of_pos_left
        (Int.cast_lt.2 (ltB_iff.1 (List.all_eq_true.1 h P hP))) hs
  · have := convexHull_min (𝕜 := ℝ) (t := {q : E3 | s * c < q 1}) ?_ (convex_halfSpace_gt hlin _) hp
    · exact (ne_of_gt this) hy
    · rintro _ ⟨P, hP, rfl⟩
      simpa [point] using mul_lt_mul_of_pos_left
        (Int.cast_lt.2 (ltB_iff.1 (List.all_eq_true.1 h P hP))) hs
  · obtain ⟨E, hE, hpE⟩ := exists_mem_side e₀ e₁ e f₀ f₁ hrim
    exact Set.disjoint_left.1 (disjoint_of_hullsApartB hs (List.all_eq_true.1 h E hE)) hp
      ((isCompact_convex_cellSet s [E.1, E.2]).2.segment_subset
        (point_mem_cellSet s List.mem_cons_self)
        (point_mem_cellSet s (List.mem_cons_of_mem _ List.mem_cons_self)) hpE)

/-- A cell that is off both rims misses them. -/
private theorem cellSet_subset_compl_pairRims {L : List Point} (hL : offRimsB L = true) :
    cellSet (1 / 4000000000) L ⊆ pairRimsᶜ := by
  rw [offRimsB, Bool.and_eq_true] at hL
  intro p hp hrim
  rcases hrim with h | h
  · exact notMem_rectBoundary (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hL.1 hp h
  · exact notMem_rectBoundary (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hL.2 hp h

/-- **The cells of the images of the cores with the band moved miss the rims.** -/
theorem cellSet_imageCells_subset_compl_pairRims (i : Fin 2) (k : ℤ) :
    cellSet (1 / 4000000000) (cyclicCell (imageCells 0 (-1) i) k) ⊆ pairRimsᶜ := by
  by_cases hn : (k % ((imageCells 0 (-1) i).length : ℤ)).toNat < (imageCells 0 (-1) i).length
  · refine cellSet_subset_compl_pairRims (List.all_eq_true.1 (imageCells_apart_rimSides i) _ ?_)
    rw [cyclicCell, List.getD_eq_getElem _ _ hn]
    exact List.getElem_mem _
  · rw [cyclicCell, List.getD_eq_default _ _ (not_lt.1 hn)]
    simp [cellSet]

/-- **The image polygons with the band moved miss the rims**: each edge is in one of the cells. -/
theorem carrier_imagePolygons_subset_compl_pairRims :
    (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))).carrier ⊆ pairRimsᶜ := by
  rintro p ⟨d, hd, hp⟩
  obtain ⟨d₀, hd₀, rfl⟩ := exists_of_mem_edges hd
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, d₀ ∈ edgesOf (imagePolygon 0 (-1) i) := by
    simpa [allEdges, imagePolygons, Fin.exists_fin_two] using hd₀
  have hold := (hullsHoldB_imageCells 0 i (h := -1) (by simp)).1
  simp only [hullsHoldB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    samePointB_iff, exists_eq_right'] at hold
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  have hk' : k < (imagePolygon 0 (-1) i).length := by simpa [edgesOf] using hk
  have hkC : k < (imageCells 0 (-1) i).length := hold.1.2 ▸ hk'
  obtain ⟨h₁, h₂⟩ := hold.2 ((imageCells 0 (-1) i)[k], (edgesOf (imagePolygon 0 (-1) i))[k])
    (List.mem_iff_getElem.2 ⟨k, by simp [hkC, hk'], by simp [edgesOf]⟩)
  exact cellSet_subset_compl_pairRims (List.all_eq_true.1 (imageCells_apart_rimSides i) _
    (List.getElem_mem _)) ((isCompact_convex_cellSet _ _).2.segment_subset
      (point_mem_cellSet _ h₁) (point_mem_cellSet _ h₂) hp)

end FarFloer.HaydenSundberg

end
