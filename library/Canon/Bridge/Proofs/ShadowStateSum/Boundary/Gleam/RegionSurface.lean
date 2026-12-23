/-
A line field of a region carried to its sheet cut open.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Setting
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionEuler
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PullBack
import Canon.Lemmas.HandleCalculus.LineField.Proofs.TriangleCharts

/-!
# A line field on the sheet of a region

The triangles inside a region make up one sheet, which cut open is a cut-open surface of the
region.  Along a homeomorphism over the shadow a line field of the region becomes pairs on this
surface with exponents at finitely many points that add up to its gleam.

Route: `isCutSurface_sheetSurface`, `IsCutSurface.exists_map_over` and the pullbacks along it.

## Main results

* `Canon.ShadowRow.IsSetting.exists_regionSurface`: the pairs on the sheet.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}

open Classical in
/-- **The line field of a region on its sheet cut open.** -/
theorem IsSetting.exists_regionSurface (h : IsSetting oW X T K g)
    (hX : IsClosedPLSimplePolyhedron X) (hS : IsSpineComplex (restrict K X)) (Y : Regions X)
    (L : RegionLineField oW X Y.1) :
    ∃ (t₀ : Finset E) (x₀ : E) (P : SheetSpace hS t₀ → ℝ → Sym2 E)
      (S : Finset (SheetSpace hS t₀)) (c : SheetSpace hS t₀ → ℝ),
      t₀ ∈ (restrict K X).faces ∧ t₀.card = 3 ∧ Y.1 = regionAt X x₀ ∧
      (∀ t ∈ (restrict K X).faces, t.card = 3 → (openFace t ⊆ Y.1 ↔ t ∈ LineField.sheet hS t₀)) ∧
      IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀) ∧
      ↑S ⊆ (sheetSurface hS t₀).space \ ((sheetSurface hS t₀).boundary 2).space ∧
      (∀ y ∈ (sheetSurface hS t₀).space, y ∉ S → IsPushOffAt W.space X
        (sheetSurface hS t₀).space ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P y) ∧
      (∀ x ∈ S, HasExponentAt oW X (sheetSurface hS t₀) (sheetProj hS t₀) P x (c x)) ∧
      ∑ x ∈ S, c x = L.gleam := by
  obtain ⟨D, x, hx, rfl⟩ := Y
  have hfin : (restrict K X).faces.Finite := hS.finite
  have hsp : (restrict K X).space = X := space_restrict.trans h.fullSet_eq
  have hXT : IsClosedPLSimplePolyhedron (restrict K X).space := by rwa [hsp]
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsp.superset hx.1)
  obtain ⟨t₀, ht₀, hst, h3⟩ := hS.exists_triangle s hs
  have hxt : x ∈ convexHull ℝ (t₀ : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hxs
  have hxd : x ∈ discPoints (restrict K X).space := by rwa [hsp]
  have hC : IsCutSurface X (regionAt X x) (sheetSurface hS t₀) (sheetProj hS t₀) := by
    have := isCutSurface_sheetSurface hfin hXT hxd ht₀ h3 hxt
    rwa [hsp] at this
  have hreg : regionAt X x = sheetRegion hS t₀ := by
    refine (congrArg (regionAt · x) hsp.symm).trans ?_
    show connectedComponentIn (discPoints _) x = _
    rw [discPoints_eq hfin hXT]
    exact connectedComponentIn_diff_singularSet hS ht₀ h3
      ⟨hxt, ((discPoints_eq hfin hXT).subset hxd).2⟩
  obtain ⟨φ, ψ, hφ, -, hinv, hm, hm', he, hb⟩ :=
    hC.exists_map_over (isCutSurface L) (connectedComponentIn_subset _ _)
  have hbij := hinv.bijOn hm hm'
  have hmem : ∀ y ∈ L.singular.image ψ,
      y ∈ (sheetSurface hS t₀).space \ ((sheetSurface hS t₀).boundary 2).space ∧
        φ y ∈ L.singular := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hzC, hzB⟩ := L.singular_interior hz
    refine ⟨⟨hm' hzC, fun hb' => hzB ?_⟩, by rwa [hinv.2 hzC]⟩
    simpa only [hinv.2 hzC] using (hb _ (hm' hzC)).1 hb'
  have hP : ∀ y ∈ (sheetSurface hS t₀).space, y ∉ L.singular.image ψ → IsPushOffAt W.space X
      (sheetSurface hS t₀).space ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀)
      (fun y => L.pair (φ y)) y := fun y hy hys =>
    isPushOffAt_pullBack hφ hm hbij.injOn he hy hb (L.isPushOffAt _ (hm hy) fun hs' =>
      hys (Finset.mem_image.2 ⟨φ y, hs', hinv.1 hy⟩))
  refine ⟨t₀, x, fun y => L.pair (φ y), L.singular.image ψ, fun y => L.index (φ y), ht₀, h3, rfl,
    fun t ht ht3 => ?_, hC, fun y hy => (hmem y hy).1, hP, fun y hy => ?_, ?_⟩
  · rw [mem_sheet_iff_openFace_subset (hS := hS) (t₀ := t₀), ← hreg]
    exact ⟨fun hsub => ⟨ht, ht3, hsub⟩, fun hts => hts.2.2⟩
  · obtain ⟨hyC, hys⟩ := hmem y hy
    obtain ⟨g₀, N₀, r, hg₀, hpos, hr, hfree, hdisc, hev⟩ :=
      hasIndexAt_pullBack hφ hm hbij.injOn he hyC.1 hbij.surjOn hb
        (S := L.singular.image ψ) (fun z _ hz => (hmem z hz).2) (L.hasIndexAt _ hys)
    exact hasExponentAt_of_hev hC hyC.2 hg₀ hpos hr hfree hdisc hev hP
  · have he' : ∀ z ∈ L.singular, φ (ψ z) = z := fun z hz => hinv.2 (L.singular_interior hz).1
    rw [Finset.sum_image fun a ha b hb hab => by rw [← he' a ha, ← he' b hb, hab]]
    exact Finset.sum_congr rfl fun z hz => by rw [he' z hz]

end Canon.ShadowRow

end
