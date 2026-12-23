/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.RelTriangulation
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Triangulation.Realization

/-!
# Triangulations extending one of the boundary

A triangulation of class `C¹` of the boundary of a compact smooth manifold extends to a
triangulation of class `C¹` of the manifold with the same order on the vertices of the boundary.

Route: a collar of the boundary carries the prism over the triangulation of the boundary to a
neighbourhood of the boundary, with class `C¹` on each prism; this is the hypothesis of
`Canon.exists_triangulation_of_collaredBoundary`.

## Main results

* `Canon.exists_triangulation_of_embeddedBoundary`
-/

open Set Filter Manifold Function AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

namespace Canon

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {TY : TriangulationB Y}

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- Read through a collar, the prism over a simplex of a triangulation of class `C¹` is mapped
with class `C¹`. -/
theorem isC1On_prism_of_collar (hT : TY.IsOfClass (𝓡 m) 1) {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    {q : (Fin TY.numVertices → ℝ) × ℝ → W}
    (hq : ∀ (y : TY.complex.stdRealization) (t : ℝ),
      q (y, t) = c (halfLineMk t, TY.toHomeomorph y))
    {t : Finset (Fin TY.numVertices)} (ht : t ∈ TY.complex.faces) :
    IsC1On (𝓡∂ (m + 1)) q ((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ)) := by
  classical
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 t ht
  set C := convexHull ℝ (((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ) : Finset _) :
    Set ((Fin TY.numVertices → ℝ) × ℝ)) with hC
  have hCeq : C = closedFace t ×ˢ Icc (0 : ℝ) 1 := convexHull_prism t
  let p₁ := ContinuousLinearMap.fst ℝ (Fin TY.numVertices → ℝ) ℝ
  let p₂ := ContinuousLinearMap.snd ℝ (Fin TY.numVertices → ℝ) ℝ
  have hqC : EqOn q (fun z => c (halfLineMk z.2, g z.1)) C := fun z hz => by
    rw [hCeq] at hz
    have hzR := closedFace_subset_realization TY.complex ht hz.1
    exact (hq ⟨z.1, hzR⟩ z.2).trans (by rw [← hg ⟨z.1, hzR⟩ hz.1])
  have hg₁ : ContMDiffOn 𝓘(ℝ, (Fin TY.numVertices → ℝ) × ℝ) (𝓡 m) 1 (fun z => g z.1) C :=
    hgc.comp p₁.contMDiff.contMDiffOn fun z hz => (hCeq ▸ hz : z ∈ closedFace t ×ˢ Icc 0 1).1
  have hnn : ∀ z ∈ C, halfLineCoord (halfLineMk z.2) = z.2 := fun z hz =>
    halfLineCoord_mk_of_nonneg (hCeq ▸ hz : z ∈ closedFace t ×ˢ Icc 0 1).2.1
  have hg₂ : ContMDiffOn 𝓘(ℝ, (Fin TY.numVertices → ℝ) × ℝ) (𝓡∂ 1) 1
      (fun z => halfLineMk z.2) C :=
    contMDiffOn_iff_halfLineCoord_comp.2 (p₂.contMDiff.contMDiffOn.congr hnn)
  have hc1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 c := hc.contMDiff.of_le (by simp)
  refine ⟨((hc1.comp_contMDiffOn (hg₂.prodMk hg₁)).congr hqC), fun x hx L hL w hw h0 => ?_⟩
  -- the differentials of the two coordinates and of the collar
  have hA := ((hg₂ x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hG := ((hgc x.1 (hCeq ▸ hx : x ∈ closedFace t ×ˢ Icc 0 1).1).mdifferentiableWithinAt
    one_ne_zero).hasMFDerivWithinAt
  have hG₁ := hG.comp x p₁.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    (fun z hz => (hCeq ▸ hz : z ∈ closedFace t ×ˢ Icc 0 1).1)
  have hD := ((hc _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt x
    (hA.prodMk hG₁)
  have heq := HasMFDerivWithinAt.eq_of_mem_vectorSpan hx (hD.congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin hqC) (hqC hx)) hL hw
  have hbij := ((hc (halfLineMk x.2, g x.1)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hzero := hbij (a₂ := 0) ((heq.trans h0).trans (map_zero _).symm)
  -- the vector has no vertical component
  have hw2 : w.2 = 0 := by
    have hcd := ((contMDiff_halfLineCoord (n := 1)) (halfLineMk x.2)).mdifferentiableAt one_ne_zero
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, (Fin TY.numVertices → ℝ) × ℝ) 𝓘(ℝ)
        (fun z => halfLineCoord (halfLineMk z.2)) C x p₂ :=
      p₂.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin hnn) (hnn x hx)
    have h3 := HasMFDerivWithinAt.eq_of_mem_vectorSpan (I := 𝓘(ℝ)) hx h2
      (hcd.hasMFDerivAt.comp_hasMFDerivWithinAt x hA) hw
    refine h3.trans ?_
    exact (congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk x.2))
      (congrArg Prod.fst hzero)).trans (map_zero _)
  -- the horizontal component is a direction of the simplex
  have hw1 : (∀ i, i ∉ t → w.1 i = 0) ∧ ∑ i, w.1 i = 0 := by
    rcases exists_smul_sub_of_mem_vectorSpan' hw with rfl | ⟨a, p, r, hp, hr, rfl⟩
    · simp
    · rw [convexHull_prism] at hp hr
      refine ⟨fun i hi => by simp [hp.1.2 i hi, hr.1.2 i hi], ?_⟩
      simp [← Finset.mul_sum, Finset.sum_sub_distrib, hp.1.1.2, hr.1.1.2]
  exact Prod.ext (hinj x.1 (hCeq ▸ hx : x ∈ closedFace t ×ˢ Icc 0 1).1 _ hG w.1 hw1.1 hw1.2
    (congrArg Prod.snd hzero)) hw2

/-- **Triangulations extending one of the boundary.**  A triangulation of class `C¹` of a closed
manifold embedded as the boundary extends to one of the manifold, with an injection of the
vertices that keeps their order and makes the boundary a full subcomplex. -/
theorem exists_triangulation_of_embeddedBoundary [T2Space W] [CompactSpace W] [CompactSpace Y]
    (hT : TY.IsOfClass (𝓡 m) 1) {j : Y → W} (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hji : Injective j) (hjd : ∀ x, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x))
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) :
    ∃ (T : TriangulationB W) (e : Fin TY.numVertices ↪ Fin T.numVertices),
      T.IsOfClass (𝓡∂ (m + 1)) 1 ∧ (∀ a b, a < b → e a < e b) ∧
        (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
        ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
            T.toHomeomorph y' = j (TY.toHomeomorph y) := by
  classical
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding hj hji
    (fun x => (hjb ▸ mem_range_self x : j x ∈ (𝓡∂ (m + 1)).boundary W)) hjd
  rcases isEmpty_or_nonempty W with hW | hW
  · have hN : IsEmpty (Fin TY.numVertices) :=
      ⟨fun v => IsEmpty.false (j (TY.toHomeomorph (TY.complex.vertex v)))⟩
    let C : AbstractSimplicialComplex (Fin 0) :=
      { faces := ∅
        isRelLowerSet_faces := fun _ h => h.elim
        singleton_mem := fun v => v.elim0 }
    have : IsEmpty C.stdRealization := ⟨fun x => by
      obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 x.2
      exact ht⟩
    refine ⟨TriangulationB.ofHomeomorph C Homeomorph.empty,
      ⟨isEmptyElim, fun a => isEmptyElim a⟩, ⟨le_rfl, fun s hs => hs.elim⟩,
      fun a => isEmptyElim a, fun t => ⟨fun ht => ht.elim, fun ht => ?_⟩,
      fun y => isEmptyElim (j (TY.toHomeomorph y))⟩
    obtain ⟨v, -⟩ := TY.nonempty_of_mem t ht
    exact isEmptyElim v
  set R := TY.complex.stdRealization
  let q : (Fin TY.numVertices → ℝ) × ℝ → W := fun z =>
    if h : z.1 ∈ R then c (halfLineMk z.2, TY.toHomeomorph ⟨z.1, h⟩) else Classical.arbitrary W
  have hq : ∀ (y : R) (t : ℝ), q (y, t) = c (halfLineMk t, TY.toHomeomorph y) := fun y t =>
    dif_pos y.2
  have hbdry : q '' (R ×ˢ {0}) = (𝓡∂ (m + 1)).boundary W := by
    rw [← hjb]
    apply Subset.antisymm
    · rintro _ ⟨⟨y, a⟩, ⟨hy, rfl⟩, rfl⟩
      exact ⟨_, ((hq ⟨y, hy⟩ 0).trans (hc0 _)).symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := TY.toHomeomorph.surjective x
      exact ⟨(y, 0), ⟨y.2, rfl⟩, (hq y 0).trans (hc0 _)⟩
  have hopen : ∀ a ∈ Ioc (0 : ℝ) 1, IsOpen (q '' (R ×ˢ Ico 0 a)) := by
    intro a ha
    have : q '' (R ×ˢ Ico 0 a) = c '' ({p | halfLineCoord p < a} ×ˢ univ) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
        exact ⟨(halfLineMk r, TY.toHomeomorph ⟨y, hy⟩),
          ⟨(halfLineCoord_mk_of_nonneg hr.1).trans_lt hr.2, mem_univ _⟩, (hq ⟨y, hy⟩ r).symm⟩
      · rintro _ ⟨⟨p, x⟩, ⟨hp, -⟩, rfl⟩
        obtain ⟨y, rfl⟩ := TY.toHomeomorph.surjective x
        exact ⟨(y, halfLineCoord p), ⟨y.2, halfLineCoord_nonneg p, hp⟩,
          (hq y _).trans (by rw [halfLineMk_coord])⟩
    rw [this]
    exact hc.isLocalHomeomorph.isOpenMap _
      ((isOpen_lt continuous_halfLineCoord continuous_const).prod isOpen_univ)
  have hinj : InjOn q (R ×ˢ Icc 0 1) := by
    rintro ⟨y, a⟩ ⟨hy, ha⟩ ⟨y', a'⟩ ⟨hy', ha'⟩ h
    rw [hq ⟨y, hy⟩, hq ⟨y', hy'⟩] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hci h)
    have h1' := congrArg halfLineCoord h1
    rw [halfLineCoord_mk_of_nonneg ha.1, halfLineCoord_mk_of_nonneg ha'.1] at h1'
    exact Prod.ext (congrArg Subtype.val (TY.toHomeomorph.injective h2)) h1'
  obtain ⟨T, e, hTc, he, hfaces, happly⟩ := exists_triangulation_of_collaredBoundary hinj
    (fun t ht => isC1On_prism_of_collar hT hc hq ht) hbdry hopen
  exact ⟨T, e, hTc, he, hfaces, fun y y' h => (happly y y' h).trans (by rw [hq, hc0])⟩

end Canon
