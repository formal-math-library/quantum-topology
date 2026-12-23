/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Pieces
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.LinearSubdivision

/-!
# Linear subdivisions are joined by starrings

A triangulation and a linear subdivision of it are the ends of a chain of complexes, each of which
is obtained from the one before by starring a simplex, or the other way round.

* `TriangulationB.IsLinearSubdivision.divides`: the simplices of a linear subdivision divide those
  of the triangulation.
* `TriangulationB.IsLinearSubdivision.exists_stellar`: the chain of starrings.
-/

open Finset
open DefectTQFT (coordinates)
open DefectTQFT.Linear

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T S : TriangulationB X}
  {p : Fin S.numVertices → Fin T.numVertices → ℝ}

open Classical in
/-- The simplices of a triangulation and the empty set. -/
def simplices (T : TriangulationB X) : Finset (Finset (Fin T.numVertices)) :=
  univ.filter fun s => s = ∅ ∨ s ∈ T.faces

theorem mem_simplices {s : Finset (Fin T.numVertices)} : s ∈ T.simplices ↔ s = ∅ ∨ s ∈ T.faces := by
  simp [simplices]

theorem isLowerSet_simplices : IsLowerSet (T.simplices : Set (Finset (Fin T.numVertices))) := by
  intro s t hts hs
  rw [mem_coe, mem_simplices] at hs ⊢
  obtain rfl | hne := t.eq_empty_or_nonempty
  · exact .inl rfl
  · obtain rfl | hs := hs
    · exact absurd (subset_empty.1 hts) hne.ne_empty
    · exact .inr (T.down_closed s hs t hts hne)

namespace IsLinearSubdivision

/-- Convex weights on the vertices of a linear subdivision belong to a point. -/
theorem exists_eq_of_mem_weights (h : T.IsLinearSubdivision S p) {u : (Fin T.numVertices → ℝ) →₀ ℝ}
    (hu : u ∈ weights (∑ F ∈ S.simplices.image fun s => s.image p, DefectTQFT.Linear.simplex F)) :
    ∃ x : X, coordinates T x = point u ∧ (∀ i, coordinates S x i = u (p i)) ∧
      ∀ q, u q ≠ 0 → ∃ i, p i = q := by
  obtain ⟨h₀, h₁, F, hF, hFu⟩ := hu
  obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_support_sum_simplex.1 hF)
  have hs₀ : ∀ i ∉ s, u (p i) = 0 := fun i hi => Finsupp.notMem_support_iff.1 fun h' => by
    obtain ⟨j, hj, hij⟩ := mem_image.1 (hFu h')
    exact hi (h.injective hij ▸ hj)
  have hm : ∑ i, u (p i) = 1 := by
    rw [← h₁, mass_eq_sum hFu, sum_image h.injective.injOn,
      sum_subset (subset_univ s) fun i _ hi => hs₀ i hi]
  have hsT : s ∈ S.faces := (mem_simplices.1 hs).resolve_left fun h' => by
    rw [sum_eq_zero fun i _ => hs₀ i (h' ▸ notMem_empty i)] at hm
    exact zero_ne_one hm
  let y : S.complex.stdRealization := ⟨fun i => u (p i), Set.mem_biUnion hsT
    ⟨⟨fun i => h₀ (p i), hm⟩, hs₀⟩⟩
  refine ⟨S.toHomeomorph y, ?_, fun i => ?_, fun q hq => ?_⟩
  · rw [h.coordinates_toHomeomorph, point_eq_sum hFu, sum_image h.injective.injOn,
      sum_subset (subset_univ s) fun i _ hi => by rw [hs₀ i hi, zero_smul]]
  · rw [coordinates, Homeomorph.symm_apply_apply]
  · obtain ⟨i, -, hi⟩ := mem_image.1 (hFu (Finsupp.mem_support_iff.2 hq))
    exact ⟨i, hi⟩

/-- The simplices of a linear subdivision divide those of the triangulation. -/
theorem divides (h : T.IsLinearSubdivision S p) :
    Divides T.simplices (S.simplices.image fun s => s.image p) where
  isLowerSet := by
    intro F G hGF hF
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hF)
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.1 hGF
    exact mem_coe.2 (mem_image_of_mem _ (isLowerSet_simplices ht hs))
  injOn := by
    intro u hu u' hu' huu'
    obtain ⟨x, hx, hxu, hup⟩ := h.exists_eq_of_mem_weights hu
    obtain ⟨x', hx', hxu', hup'⟩ := h.exists_eq_of_mem_weights hu'
    obtain rfl : x = x' :=
      T.toHomeomorph.symm.injective (Subtype.ext (hx.trans (huu'.trans hx'.symm)))
    ext q
    by_cases hq : ∃ i, p i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [← hxu, hxu']
    · rw [not_not.1 (mt (hup q) hq), not_not.1 (mt (hup' q) hq)]
  exists_mem := by
    intro c hc z hz
    have hcT : c ∈ T.faces := (mem_simplices.1 hc).resolve_left fun h' => by
      subst h'
      exact zero_ne_one ((sum_eq_zero fun v _ => hz.2.2 v (notMem_empty v)).symm.trans hz.2.1)
    let z' : T.complex.stdRealization := ⟨z, Set.mem_biUnion hcT ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩⟩
    set y := S.toHomeomorph.symm (T.toHomeomorph z')
    obtain ⟨s, hs, ⟨hy₀, hy₁⟩, hys⟩ := Set.mem_iUnion₂.1 y.2
    have hzy : ∑ i ∈ s, y.1 i • p i = z := by
      have := h.coordinates_toHomeomorph y
      rw [Homeomorph.apply_symm_apply, coordinates, Homeomorph.symm_apply_apply] at this
      exact (sum_subset (subset_univ s) fun i _ hi => by rw [hys i hi, zero_smul]).trans this.symm
    obtain ⟨c', -, hc'⟩ := h.exists_mem_faces hs
    have hy : ∑ i ∈ s with y.1 i ≠ 0, y.1 i = 1 :=
      (sum_filter_ne_zero s).trans ((sum_subset (subset_univ s) fun i _ hi => hys i hi).trans hy₁)
    refine ⟨(s.filter fun i => y.1 i ≠ 0).image p, mem_image_of_mem _ (mem_simplices.2 (.inr ?_)),
      fun q hq => ?_, ?_⟩
    · exact S.down_closed s hs _ (filter_subset _ _)
        (nonempty_of_sum_ne_zero (hy.trans_ne one_ne_zero))
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      obtain ⟨hi, hyi⟩ := mem_filter.1 hi
      refine ⟨(hc' i hi).1.1, (hc' i hi).1.2, fun v hv => ?_⟩
      have h₁ := hz.2.2 v hv
      simp only [← hzy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h₁
      exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (hy₀ j) ((hc' j hj).1.1 v)).1 h₁ i hi)).resolve_left hyi
    · rw [← hzy, ← sum_filter_of_ne (p := fun i => y.1 i ≠ 0) fun i _ hi h' => hi (by
        rw [h', zero_smul])]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hy₀ i) hy fun i hi =>
        subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem p hi))

/-- The top simplices of a linear subdivision. -/
theorem isDividedInto (h : T.IsLinearSubdivision S p) {n : ℕ}
    {B : Finset (Finset (Fin T.numVertices))} (hT : IsRelative n T.simplices B)
    (hS : ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = n + 1 ∧ s ⊆ t) :
    T.IsDividedInto S p (total n T.simplices (pieces (S.simplices.image fun s => s.image p))) where
  isLinearSubdivision := h
  mem_faces_iff s := by
    refine ⟨fun hs => ⟨S.nonempty_of_mem s hs, ?_⟩, ?_⟩
    · obtain ⟨t, ht, htn, hst⟩ := hS s hs
      obtain ⟨c₀, hc₀, htc⟩ := h.exists_mem_faces ht
      obtain ⟨c, hc, hcc, hcn⟩ := hT.pure c₀ (mem_simplices.2 (.inr hc₀))
      have hF : t.image p ∈ (pieces (S.simplices.image fun s => s.image p) c).support := by
        refine mem_support_pieces.2 ⟨mem_image_of_mem _ (mem_simplices.2 (.inr ht)), ?_, ?_⟩
        · rw [card_image_of_injective t h.injective, htn, hcn]
        · intro q hq
          obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hq)
          exact ⟨(htc i hi).1.1, (htc i hi).1.2, fun v hv => (htc i hi).2 v fun h => hv (hcc h)⟩
      have h₀ : ∅ ∈ S.simplices.image fun s => s.image p :=
        mem_image.2 ⟨∅, mem_simplices.2 (.inl rfl), rfl⟩
      obtain ⟨F, hF, htF⟩ := (h.divides.isSubdivision h₀).exists_subset hT hc hF
      exact ⟨F, hF, (image_subset_image hst).trans htF⟩
    · rintro ⟨hne, F, hF, hsF⟩
      obtain ⟨c, -, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
      obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_support_pieces.1 hF).1
      have hst := (image_subset_image_iff h.injective).1 hsF
      obtain rfl | ht := mem_simplices.1 ht
      · exact absurd (subset_empty.1 hst) hne.ne_empty
      · exact S.down_closed t ht s hst hne

end IsLinearSubdivision

theorem isLinearSubdivision_self (T : TriangulationB X) :
    T.IsLinearSubdivision T fun v => Pi.single v 1 := fun y => by
  ext v
  simp [Finset.sum_apply, Pi.single_apply]

/-- The top simplices of a triangulation as those of a complex. -/
theorem isDividedInto_self {n : ℕ} {B : Finset (Finset (Fin T.numVertices))}
    (hT : IsRelative n T.simplices B) : T.IsDividedInto T (fun v => Pi.single v 1)
      (total n T.simplices fun c => DefectTQFT.Linear.simplex (corners c)) := by
  have h := T.isLinearSubdivision_self.isDividedInto hT fun s hs => by
    obtain ⟨t, ht, hst, hn⟩ := hT.pure s (mem_simplices.2 (.inr hs))
    obtain rfl | ht := mem_simplices.1 ht
    · simp at hn
    · exact ⟨t, ht, hn, hst⟩
  have h' : total n T.simplices
      (pieces (T.simplices.image fun s => s.image fun v => Pi.single v 1)) =
        total n T.simplices fun c => DefectTQFT.Linear.simplex (corners c) :=
    sum_congr rfl fun c hc => T.isLinearSubdivision_self.divides.pieces_eq_simplex
      (mem_image_of_mem _ (mem_filter.1 hc).1)
  rwa [h'] at h

/-- The simplices of top dimension cover the realisation. -/
theorem image_weights_total {n : ℕ} {B : Finset (Finset (Fin T.numVertices))}
    (hT : IsRelative n T.simplices B) :
    point '' weights (total n T.simplices fun c => DefectTQFT.Linear.simplex (corners c)) =
      T.complex.stdRealization := by
  have hC := isSubdivision_corners T.simplices
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨u, ⟨h₀, h₁, F, hF, hFu⟩, rfl⟩
    obtain ⟨c, hc, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
    obtain ⟨hc, hcn⟩ := mem_filter.1 hc
    have hz : point u ∈ closedFace c := convexHull_min (hC.subset c hc F hF) (convex_closedFace c)
      (DefectTQFT.Linear.mem_convexHull_iff.2 ⟨u, h₀, h₁, hFu, rfl⟩)
    refine Set.mem_biUnion ((mem_simplices.1 hc).resolve_left ?_) ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
    rintro rfl
    simp at hcn
  · obtain ⟨c₀, hc₀, hz⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨c, hc, hcc, -⟩ := hT.pure c₀ (mem_simplices.2 (.inr hc₀))
    obtain ⟨F, hF, hcF⟩ := hC.exists_subset hT hc (F := corners c) (by simp)
    obtain ⟨u, h₀, h₁, hu, hz⟩ := DefectTQFT.Linear.mem_convexHull_iff.1
      (closedFace_subset_convexHull c
        ⟨hz.1.1, hz.1.2, fun v hv => hz.2 v fun h => hv (hcc h)⟩)
    exact ⟨u, ⟨h₀, h₁, F, hF, hu.trans hcF⟩, hz⟩

/-- **A triangulation and a linear subdivision of it are joined by starrings.**  The simplices with
all vertices in `V₀` are not divided, and no new vertices lie in them. -/
theorem IsLinearSubdivision.exists_stellar (h : T.IsLinearSubdivision S p) {n : ℕ}
    {B : Finset (Finset (Fin T.numVertices))} (hT : IsRelative n T.simplices B)
    (hS : ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = n + 1 ∧ s ⊆ t)
    (hB : ∀ c ∈ B, c.Nonempty → ∃ s ∈ S.faces, s.image p = corners c) :
    ∃ A A' : Chain (Fin T.numVertices → ℝ), Stellar (polyhedron B) A A' ∧
      Set.InjOn point (weights A) ∧ point '' weights A = T.complex.stdRealization ∧
      T.IsDividedInto T (fun v => Pi.single v 1) A ∧ T.IsDividedInto S p A' := by
  refine ⟨_, _, (h.divides.stellar hT fun c hc => ?_).symm, injOn_point_corners _ _,
    image_weights_total hT, isDividedInto_self hT, h.isDividedInto hT hS⟩
  obtain rfl | hne := c.eq_empty_or_nonempty
  · exact mem_image.2 ⟨∅, mem_simplices.2 (.inl rfl), rfl⟩
  · obtain ⟨s, hs, hsc⟩ := hB c hc hne
    exact mem_image.2 ⟨s, mem_simplices.2 (.inr hs), hsc⟩

end TriangulationB

end
