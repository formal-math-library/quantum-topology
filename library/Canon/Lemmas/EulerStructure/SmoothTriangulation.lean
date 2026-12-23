/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SharedLemmasB.SmoothTriangulations

/-!
# Smooth triangulations in the sense of Munkres

A triangulation `f : |K| → M` of a smooth manifold is smooth, in the sense of Munkres, if near
every point `x` its restriction to each closed simplex extends to a smooth map on an open set, and
if the differentials at `x` of these restrictions together are injective on the star of `x`.  These
are the triangulations of class `∞` in `TriangulationB.IsOfClass`, which asks for smoothness within
the closed simplices and for injective differentials on single simplices only.

A map into a manifold with boundary is smooth if it is so in the charts.  Near the boundary the
extension has its values in the vector space of the chart: it may leave the half-space.

## Main results

* `TriangulationB.isOfClass_infty_iff_exists_extension`: the smooth triangulations are those of
  Munkres.
-/

open Set Filter Topology AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The smooth triangulations are those of Munkres**, on a manifold `M` with or without boundary.
A triangulation `T` is of class `C^∞` if and only if every point `x` has an open neighbourhood `O`
with the following properties.  For each simplex `s` through `x`, a smooth map `F s` on `O` agrees
on the closed simplex with the homeomorphism of `T`, read in the chart of `M` at the image of `x`.
The differentials of the maps `F s` at `x` together are injective on the star of `x`: if that of
`F s` at `y - x` is that of `F t` at `z - x`, for points `y` and `z` of the closed simplices `s` and
`t` through `x`, then `y = z`. -/
theorem isOfClass_infty_iff_exists_extension [IsManifold I ∞ M] (T : TriangulationB M) :
    T.IsOfClass I ∞ ↔ ∀ x : T.complex.stdRealization,
      ∃ O : Set (Fin T.numVertices → ℝ), IsOpen O ∧ x.1 ∈ O ∧
      ∃ F : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) → E,
        (∀ s ∈ T.complex.faces, x.1 ∈ closedFace s → ContDiffOn ℝ ∞ (F s) O ∧
          ∀ y : T.complex.stdRealization, y.1 ∈ O ∩ closedFace s →
            T.toHomeomorph y ∈ (extChartAt I (T.toHomeomorph x)).source ∧
              F s y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y)) ∧
        ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces, x.1 ∈ closedFace s → x.1 ∈ closedFace t →
          ∀ y ∈ closedFace s, ∀ z ∈ closedFace t,
            fderiv ℝ (F s) x (y - x) = fderiv ℝ (F t) x (z - x) → y = z := by
  classical
  constructor
  · intro hT x
    have h := SharedLemmasB.SmoothTriangulations.isOfClass_iff.1 hT
    have hex : ∀ s : Finset (Fin T.numVertices), ∃ k : (Fin T.numVertices → ℝ) → E,
        ∃ U ∈ 𝓝 x.1, s ∈ T.complex.faces → x.1 ∈ closedFace s → ContDiffOn ℝ ∞ k U ∧
          ∀ y : T.complex.stdRealization, y.1 ∈ U ∩ closedFace s →
            T.toHomeomorph y ∈ (extChartAt I (T.toHomeomorph x)).source ∧
              k y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y) := fun s => by
      by_cases hs : s ∈ T.complex.faces ∧ x.1 ∈ closedFace s
      · obtain ⟨k, U, hU, hk, hkT, -⟩ := h s hs.1 x hs.2
        exact ⟨k, U, hU, fun _ _ => ⟨hk, hkT⟩⟩
      · exact ⟨0, univ, univ_mem, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hs⟩
    choose F U hU hF using hex
    have hO : (interior (⋂ s, U s)) ∈ 𝓝 x.1 :=
      interior_mem_nhds.2 (Filter.iInter_mem.2 hU)
    have hOU : ∀ s, interior (⋂ s, U s) ⊆ U s := fun s =>
      interior_subset.trans (iInter_subset _ s)
    refine ⟨interior (⋂ s, U s), isOpen_interior, mem_of_mem_nhds hO, F, fun s hs hx =>
      ⟨(hF s hs hx).1.mono (hOU s), fun y hy => (hF s hs hx).2 y ⟨hOU s hy.1, hy.2⟩⟩, ?_⟩
    obtain ⟨S, hS⟩ := SharedLemmasB.FiniteTriangulations.exists_spaceTriangulation T
    set Φ : Fin T.numVertices → EuclideanSpace ℝ (Fin T.numVertices) :=
      fun i => EuclideanSpace.single i 1
    let P : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin T.numVertices) :=
      LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ Φ)
    have hcompact : CompactSpace M :=
      @Homeomorph.compactSpace _ _ _ _ T.complex.compactSpace_realization T.toHomeomorph
    have himm := Checks.WhiteheadTriangulation.isSmooth_iff_isImmersion.1
      ((SharedLemmasB.SmoothTriangulations.isOfClass_iff_isSmooth (I := I) hS).1 hT)
    have hface : ∀ s ∈ T.complex.faces, s.image Φ ∈ S.complex.faces := fun s hs =>
      (hS.isPlacement.2 _).2 ⟨s, hs, Finset.coe_image⟩
    have hmem : ∀ s, ∀ w ∈ closedFace s, P w ∈ convexHull ℝ (s.image Φ : Set _) := fun s w hw => by
      rw [Finset.coe_image]
      exact (SharedLemmasB.SmoothTriangulations.mem_convexHull_iff hS.isPlacement).2 ⟨w, hw, rfl⟩
    have hspace : ∀ w ∈ T.complex.stdRealization, P w ∈ S.complex.space := fun w hw => by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
      exact Geometry.SimplicialComplex.convexHull_subset_space (hface s hs) (hmem s w hws)
    have hhomeo : ∀ w : T.complex.stdRealization,
        S.homeo (⟨P w, hspace w w.2⟩ : S.complex.space) = T.toHomeomorph w := fun w =>
      hS.homeo_eq w _ rfl
    let x' : S.complex.Polyhedron := (⟨P x, hspace x x.2⟩ : S.complex.space)
    -- the velocity of the image of a segment of a closed simplex
    have hvel : ∀ s ∈ T.complex.faces, x.1 ∈ closedFace s → ∀ y ∈ closedFace s,
        HasDerivWithinAt (fun r : ℝ => Checks.WhiteheadTriangulation.reading I S x'
          (x'.1 + r • (P y - x'.1))) (fderiv ℝ (F s) x (y - x)) (Icc 0 1) 0 := by
      intro s hs hx y hy
      obtain ⟨hk, hkT⟩ := hF s hs hx
      have hD : HasFDerivAt (F s) (fderiv ℝ (F s) x) x.1 :=
        ((hk.contDiffAt (hU s)).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasDerivAt (fun r : ℝ => x.1 + r • (y - x.1)) (y - x.1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x.1)).const_add x.1
      have h2 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD h1 (by simp)).hasDerivWithinAt
        (s := Icc 0 1)
      have hev : ∀ᶠ r in 𝓝[Icc 0 1] (0 : ℝ), x.1 + r • (y - x.1) ∈ U s :=
        eventually_nhdsWithin_of_eventually_nhds
          (h1.continuousAt.eventually (by simpa using hU s))
      have hread : ∀ r ∈ Icc (0 : ℝ) 1, x.1 + r • (y - x.1) ∈ U s →
          Checks.WhiteheadTriangulation.reading I S x' (x'.1 + r • (P y - x'.1)) =
            F s (x.1 + r • (y - x.1)) := fun r hr hrU => by
        have hw := (convex_closedFace s).add_smul_sub_mem hx hy hr
        have hw' := closedFace_subset_realization T.complex hs hw
        have hPw : x'.1 + r • (P y - x'.1) = P (x.1 + r • (y - x.1)) := by
          simp only [x', map_add, map_smul, map_sub]
        rw [hPw, (hkT ⟨_, hw'⟩ ⟨hrU, hw⟩).2, ← hhomeo ⟨_, hw'⟩, ← hhomeo x]
        exact Checks.WhiteheadTriangulation.reading_val (I := I) x'
          (⟨P _, hspace _ hw'⟩ : S.complex.space)
      refine h2.congr_of_eventuallyEq ?_ (hread 0 (by simp) (by simpa using mem_of_mem_nhds (hU s)))
      filter_upwards [hev, self_mem_nhdsWithin] with r hr hr' using hread r hr' hr
    intro s hs t ht hxs hxt y hy z hz hyz
    have hP := himm.2 x' _ (hface s hs) _ (hface t ht) (hmem s x hxs) (hmem t x hxt) (P y)
      (hmem s y hy) (P z) (hmem t z hz) _ (hvel s hs hxs y hy) (hyz ▸ hvel t ht hxt z hz)
    have hy' := closedFace_subset_realization T.complex hs hy
    have hz' := closedFace_subset_realization T.complex ht hz
    have := (hhomeo ⟨y, hy'⟩).symm.trans ((congrArg S.homeo (Subtype.ext hP)).trans
      (hhomeo ⟨z, hz'⟩))
    exact congrArg Subtype.val (T.toHomeomorph.injective this)
  · refine fun h => SharedLemmasB.SmoothTriangulations.isOfClass_iff.2 fun s hs x hx => ?_
    obtain ⟨O, hO, hxO, F, hF, hinj⟩ := h x
    refine ⟨F s, O, hO.mem_nhds hxO, (hF s hs hx).1, (hF s hs hx).2, fun v h0 h1 hv => ?_⟩
    -- the barycentre can be moved in the direction `v`
    obtain ⟨m, hm, hmpos, -⟩ := exists_barycentre hs
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ s, 0 ≤ m.1 i + (c • v) i :=
      (eventually_all_finset s).2 fun i hi => eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
          |>.eventually_const_lt (by simpa using hmpos i hi)).mono fun c hc => le_of_lt hc)
    obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hmc : m.1 + c • v ∈ closedFace s :=
      add_mem_closedFace hm (fun i hi => by simp [h0 i hi]) (by simp [← Finset.mul_sum, h1]) hc
    have := hinj s hs s hs hx hx _ hmc _ hm (by
      rw [add_sub_right_comm, map_add, map_smul, hv, smul_zero, add_zero])
    exact (smul_eq_zero.1 (add_eq_left.1 this)).resolve_left (ne_of_gt hc0)

end TriangulationB
