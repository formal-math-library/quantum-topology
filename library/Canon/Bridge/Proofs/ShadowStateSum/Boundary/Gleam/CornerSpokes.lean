/-
The spokes at a corner of a region.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerPlane

/-!
# The spokes at a corner

At a corner an inner spoke leaves one triangle and enters another with the same middle, so what is
read from the middles of inner spokes on the two sides cancels, and the spokes of the other kind
lie in the boundary.

## Main results

* `Canon.ShadowRow.sum_innerSpokes_eq`: inner spokes pair up.
* `Canon.ShadowRow.mem_boundary_of_singularSpoke`: the others are in the boundary.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {X : Set E}
  {K : SimplicialComplex ℝ E} {v : E} {t₀ t₁ t : Finset E}
  {hS : IsSpineComplex (restrict K X)} {ε : (restrict K X).RegionOrientation}

/-- Two elements of a two element set that differ from a third are equal. -/
theorem eq_of_card_two {α : Type*} {s : Finset α} (h : s.card = 2) {a b c : α} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  classical
  by_contra hab
  have hsub : ({a, b, c} : Finset α) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb, hc]
  have h3 : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have := Finset.card_le_card hsub
  omega

variable {q : Finset E → Fin 3 → E}
  (hq : ∀ t ∈ cornerTriangles hS t₀ t₁ v, (restrict K X).IsOrderedFace (q t) ∧
    Finset.univ.image (q t) = t ∧ ε.toFun (q t) = 1 ∧ q t 0 = v)

include hq

/-- **Inner spokes pair up.** -/
theorem sum_innerSpokes_eq {M : Type*} [AddCommMonoid M] {μ : Fin (sheetCorners hS t₀).card → ℝ}
    (G : SheetSpace hS t₀ → M) :
    (∑ t ∈ cornerTriangles hS t₀ t₁ v with (trianglesAt hS.finite ({v, q t 1} : Finset E)).card = 2,
        G (sheetMark hS t₀ μ t {v, q t 1})) =
      ∑ t ∈ cornerTriangles hS t₀ t₁ v with
          (trianglesAt hS.finite ({q t 2, v} : Finset E)).card = 2,
        G (sheetMark hS t₀ μ t {q t 2, v}) := by
  classical
  have hmem : ∀ t ∈ cornerTriangles hS t₀ t₁ v, ∀ i, q t i ∈ t := fun t ht i =>
    (hq t ht).2.1.subset (Finset.mem_image_of_mem (q t) (Finset.mem_univ i))
  have hne : ∀ t ∈ cornerTriangles hS t₀ t₁ v, ∀ i, i ≠ 0 → q t i ≠ v := fun t ht i hi e =>
    hi ((hq t ht).1.1 (e.trans (hq t ht).2.2.2.symm))
  have hat : ∀ t ∈ cornerTriangles hS t₀ t₁ v, ∀ z ∈ t,
      t ∈ trianglesAt hS.finite ({v, z} : Finset E) := fun t ht z hz => by
    obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
    exact (mem_trianglesAt _).2
      ⟨(mem_sheet.1 hts).1, Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hz)⟩
  have hex : ∀ t, t ∈ cornerTriangles hS t₀ t₁ v →
      (trianglesAt hS.finite ({v, q t 1} : Finset E)).card = 2 →
      ∃ t', t' ∈ cornerTriangles hS t₀ t₁ v ∧ t' ≠ t ∧ q t' 2 = q t 1 := fun t ht h2 => by
    obtain ⟨h1, h2', h3, h4⟩ := hq t ht
    obtain ⟨t', ht', hne', hother⟩ := exists_other_listing ht h1 h2' h3 h4 (.inl rfl) h2
    obtain ⟨g1, g2, g3, g4⟩ := hq t' ht'
    exact ⟨t', ht', hne', (hother _ g1 g2 g3 g4).1 rfl⟩
  choose o ho hone ho2 using hex
  refine Finset.sum_bij (fun t ht => o t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2)
    (fun t ht => ?_) (fun a ha b hb e => ?_) (fun t' ht' => ?_) (fun t ht => ?_)
  · obtain ⟨ht, h2⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨ho t ht h2, ?_⟩
    rwa [ho2 t ht h2, Finset.pair_comm]
  · obtain ⟨ha, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb2⟩ := Finset.mem_filter.1 hb
    have hz : q a 1 = q b 1 := by rw [← ho2 a ha ha2, ← ho2 b hb hb2, e]
    refine eq_of_card_two ha2 (hat a ha _ (hmem a ha 1)) (hz ▸ hat b hb _ (hmem b hb 1))
      (ho2 a ha ha2 ▸ hat _ (ho a ha ha2) _ (hmem _ (ho a ha ha2) 2))
      (hone a ha ha2).symm (fun e' => (hone b hb hb2) (e ▸ e'.symm))
  · obtain ⟨ht', h2⟩ := Finset.mem_filter.1 ht'
    obtain ⟨h1, h2', h3, h4⟩ := hq t' ht'
    rw [Finset.pair_comm] at h2
    obtain ⟨t, ht, hne', hother⟩ := exists_other_listing ht' h1 h2' h3 h4 (.inr rfl) h2
    obtain ⟨g1, g2, g3, g4⟩ := hq t ht
    have hz : q t 1 = q t' 2 := (hother _ g1 g2 g3 g4).2 rfl
    refine ⟨t, Finset.mem_filter.2 ⟨ht, hz ▸ h2⟩, eq_of_card_two h2 ?_
      (hat t' ht' _ (hmem t' ht' 2)) (hz ▸ hat t ht _ (hmem t ht 1)) (hone _ _ _) hne'.symm⟩
    have := hat _ (ho t ht (hz ▸ h2)) _ (hmem _ (ho t ht (hz ▸ h2)) 2)
    simpa only [ho2, hz] using this
  · obtain ⟨ht, h2⟩ := Finset.mem_filter.1 ht
    rw [ho2 t ht h2, Finset.pair_comm (q t 1) v]
    have hot := hat _ (ho t ht h2) _ (hmem _ (ho t ht h2) 2)
    simp only [ho2] at hot
    exact congrArg G (sheetMark_congr (mem_cornerTriangles_of_edge (hne t ht 1 (by decide)) ht
      hot (hat t ht _ (hmem t ht 1)) h2).2)

omit hq in
/-- **The other spokes are in the boundary.** -/
theorem mem_boundary_of_singularSpoke [FiniteDimensional ℝ E] {z : E} (hz : z ≠ v)
    (ht : t ∈ cornerTriangles hS t₀ t₁ v) (hzt : z ∈ t)
    (h2 : (trianglesAt hS.finite ({v, z} : Finset E)).card ≠ 2) {y : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ
      ((({v, z} : Finset E).image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _)) :
    y ∈ ((sheetSurface hS t₀).boundary 2).space := by
  classical
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  have hsub : ({v, z} : Finset E) ⊆ t :=
    Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hzt)
  have hne : ({v, z} : Finset E).Nonempty := Finset.insert_nonempty _ _
  have hf := (restrict K X).down_closed (mem_sheet.1 hts).1.1 hsub hne
  have h3 :=
    (IsSpineComplex.card_trianglesAt hS.finite hS hf (Finset.card_pair hz.symm)).resolve_left h2
  refine (mem_boundary_sheetSurface_iff (mem_space_iff.2
    ⟨_, mem_sheetSurface.2 ⟨t, hts, _, hsub, hne, rfl⟩, hy⟩)).2 ?_
  exact mem_biUnion ⟨hf, Finset.card_pair hz.symm, h3⟩ (eq_vertexMap_of_mem hts hsub hy).1

end Canon.ShadowRow

end
