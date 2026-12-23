/-
The corners and sides of the triangles of a region cut open.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerSpokes

/-!
# Corners and sides

With a positive listing of each triangle a side in just two triangles is run through by them in
the two directions, and the segment from the middle of a triangle to that of one of its sides
avoids points in general position.

## Main results

* `Canon.ShadowRow.rotate_listing`: rotated listings.
* `Canon.ShadowRow.exists_otherSide`, `Canon.ShadowRow.otherSide_unique`: the other triangle.
* `Canon.ShadowRow.notMem_segment_sheetMark`: the segments avoid the given points.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {X : Set E}
  {K : SimplicialComplex ℝ E} {v w : E} {t₀ t y : Finset E}
  {hS : IsSpineComplex (restrict K X)} {ε : (restrict K X).RegionOrientation}

/-- A rotated positive listing is one. -/
theorem rotate_listing {p : Fin 3 → E} (hp : (restrict K X).IsOrderedFace p)
    (hpt : Finset.univ.image p = t) (hpε : ε.toFun p = 1) (j : Fin 3) :
    (restrict K X).IsOrderedFace (fun i => p (i + j)) ∧
      Finset.univ.image (fun i => p (i + j)) = t ∧ ε.toFun (fun i => p (i + j)) = 1 := by
  have him : Finset.univ.image (fun i => p (i + j)) = Finset.univ.image p := by
    rw [show (fun i => p (i + j)) = p ∘ Equiv.addRight j from rfl, ← Finset.image_image,
      Finset.image_univ_equiv]
  refine ⟨⟨hp.1.comp (Equiv.addRight j).injective, ?_⟩, him.trans hpt, ?_⟩
  · convert hp.2 using 1
  · rw [show (fun i => p (i + j)) = p ∘ Equiv.addRight j from rfl, ε.toFun_comp_perm, hpε,
      show Equiv.Perm.sign (Equiv.addRight j) = 1 by fin_cases j <;> decide]
    rfl

variable {q : Finset E → Fin 3 → E}
  (hq : ∀ t ∈ sheet hS t₀, (restrict K X).IsOrderedFace (q t) ∧
    Finset.univ.image (q t) = t ∧ ε.toFun (q t) = 1)

include hq

/-- A side of a listed triangle. -/
theorem side_spec (ht : t ∈ sheet hS t₀) (j : Fin 3) :
    q t j ∈ t ∧ q t (j + 1) ∈ t ∧ q t j ≠ q t (j + 1) ∧
      t ∈ trianglesAt hS.finite ({q t j, q t (j + 1)} : Finset E) := by
  obtain ⟨h1, h2, -⟩ := hq t ht
  have hmem : ∀ i, q t i ∈ t := fun i =>
    h2.subset (Finset.mem_image_of_mem (q t) (Finset.mem_univ i))
  exact ⟨hmem _, hmem _, h1.1.ne (by fin_cases j <;> decide), (mem_trianglesAt _).2
    ⟨(mem_sheet.1 ht).1, Finset.insert_subset (hmem _) (Finset.singleton_subset_iff.2 (hmem _))⟩⟩

/-- **The other triangle runs through the side the other way.** -/
theorem exists_otherSide (ht : t ∈ sheet hS t₀) (j : Fin 3)
    (h2 : (trianglesAt hS.finite ({q t j, q t (j + 1)} : Finset E)).card = 2) :
    ∃ y ∈ sheet hS t₀, ∃ k, y ≠ t ∧ q y k = q t (j + 1) ∧ q y (k + 1) = q t j ∧
      cornerLift hS t₀ y (q t j) = cornerLift hS t₀ t (q t j) ∧
      cornerLift hS t₀ y (q t (j + 1)) = cornerLift hS t₀ t (q t (j + 1)) := by
  obtain ⟨h1, h2', h3⟩ := hq t ht
  obtain ⟨r1, r2, r3⟩ := rotate_listing h1 h2' h3 j
  obtain ⟨hv, hw, hne, hat⟩ := side_spec hq ht j
  have htc : t ∈ cornerTriangles hS t₀ t (q t j) := mem_cornerTriangles.2 ⟨ht, hv, rfl⟩
  obtain ⟨y, hy, hyt, hother⟩ := exists_other_listing htc r1 r2 r3 (by simp)
    (z := q t (j + 1)) (.inl (by rw [add_comm])) h2
  obtain ⟨hys, hvy, -⟩ := mem_cornerTriangles.1 hy
  obtain ⟨g1, g2, g3⟩ := hq y hys
  obtain ⟨k, hk⟩ : ∃ k, q y k = q t j := by
    simpa using (g2.symm ▸ hvy : q t j ∈ Finset.univ.image (q y))
  obtain ⟨s1, s2, s3⟩ := rotate_listing g1 g2 g3 k
  have hk2 : q y (2 + k) = q t (j + 1) :=
    (hother _ s1 s2 s3 (by simp [hk])).1 (by simp [add_comm])
  have hwy : q t (j + 1) ∈ y :=
    hk2 ▸ g2.subset (Finset.mem_image_of_mem (q y) (Finset.mem_univ _))
  have hlift := (mem_cornerTriangles_of_edge (Ne.symm hne) htc
    ((mem_trianglesAt _).2 ⟨(mem_sheet.1 hys).1,
      Finset.insert_subset hvy (Finset.singleton_subset_iff.2 hwy)⟩) hat h2).2
  refine ⟨y, hys, 2 + k, hyt, hk2, ?_, (hlift _ (by simp)).symm, (hlift _ (by simp)).symm⟩
  rw [show 2 + k + 1 = k by fin_cases k <;> decide, hk]

/-- There is just one such side. -/
theorem otherSide_unique (ht : t ∈ sheet hS t₀) (hy : y ∈ sheet hS t₀) {j k : Fin 3}
    (h2 : (trianglesAt hS.finite ({q t j, q t (j + 1)} : Finset E)).card = 2) (hyt : y ≠ t)
    (hk : q y k = q t (j + 1)) (hk' : q y (k + 1) = q t j) {y' : Finset E}
    (hy' : y' ∈ sheet hS t₀) {k' : Fin 3} (hyt' : y' ≠ t) (hk'' : q y' k' = q t (j + 1))
    (hk''' : q y' (k' + 1) = q t j) : y' = y ∧ k' = k := by
  have hmem : ∀ {z : Finset E}, z ∈ sheet hS t₀ → ∀ {i : Fin 3}, q z i = q t (j + 1) →
      q z (i + 1) = q t j → z ∈ trianglesAt hS.finite ({q t j, q t (j + 1)} : Finset E) :=
    fun {z} hz {i} e e' => by
      have := (side_spec hq hz i).2.2.2
      rwa [e, e', Finset.pair_comm] at this
  obtain rfl := eq_of_card_two h2 (hmem hy' hk'' hk''') (hmem hy hk hk')
    (side_spec hq ht j).2.2.2 hyt' hyt
  exact ⟨rfl, (hq y' hy).1.1 (hk''.trans hk.symm)⟩

variable {μ : Fin (sheetCorners hS t₀).card → ℝ} (hμ : ∀ i, 0 < μ i)

include hμ

omit hq in
/-- The middle of a face is in the cell of each of its corners. -/
theorem isLargest_sheetMark {u : Finset E} (ht : t ∈ sheet hS t₀) (hu : u ⊆ t) (hv : v ∈ u)
    {i : Fin (sheetCorners hS t₀).card} (hi : cornerLift hS t₀ t v = Pi.single i 1) :
    IsLargest μ i (sheetMark hS t₀ μ t u) := by
  obtain ⟨ι, hι, -⟩ := exists_cornerIndices ht (hu hv)
  obtain rfl : ι v = i := single_injective ((hι v (hu hv)).symm.trans hi)
  rw [sheetMark, copyIndices_eq hu hι]
  intro k
  by_cases hk : k ∈ u.image ι
  · rw [cellMark_apply hk, cellMark_apply (Finset.mem_image_of_mem ι hv)]
    exact le_of_eq (by ring)
  · rw [cellMark_eq_zero hk, cellMark_apply (Finset.mem_image_of_mem ι hv), zero_mul]
    exact mul_nonneg (div_nonneg (hμ _).le (Finset.sum_nonneg fun l _ => (hμ l).le)) (hμ k).le

omit hq in
/-- **The segments to the middles of the sides avoid points in general position.** -/
theorem notMem_segment_sheetMark {Z : Finset (SheetSpace hS t₀)} (hgen : IsGenericWeight μ Z)
    (ht : t ∈ sheet hS t₀) (hv : v ∈ t) (hw : w ∈ t) (hvw : v ≠ w) {x : SheetSpace hS t₀}
    (hx : x ∈ Z) : x ∉ segment ℝ (sheetMark hS t₀ μ t t) (sheetMark hS t₀ μ t {v, w}) := by
  classical
  intro hm
  obtain ⟨ι, hι, hinj⟩ := exists_cornerIndices ht hv
  have hu : ({v, w} : Finset E) ⊆ t := Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
  rw [segment_symm, sheetMark, sheetMark, copyIndices_eq hu hι, copyIndices_eq subset_rfl hι,
    Finset.image_insert, Finset.image_singleton] at hm
  have hne : ι v ≠ ι w := fun e => hvw (hinj hv hw e)
  obtain ⟨hpos, he⟩ := eq_of_mem_segment_cellMark hμ hne (Finset.mem_image_of_mem ι hv)
    (Finset.mem_image_of_mem ι hw) hm
  exact hgen.2 x hx _ _ hne hpos he

end Canon.ShadowRow

end
