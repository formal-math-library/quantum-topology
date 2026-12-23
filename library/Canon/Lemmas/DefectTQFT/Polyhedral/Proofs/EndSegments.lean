/-
Segments from the points of a triangulated surface.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Subcomplex
import Canon.Lemmas.DefectTQFT.Polyhedral.Refinement
import Canon.Lemmas.Jordan.ArcIsotopy

/-!
# Segments from points of a triangulated surface

From finitely many points of a triangulated surface there are short segments, straight in a simplex
of the triangulation, that are also segments in given charts changed by homeomorphisms of the plane;
and the triangulation has a refinement in which they are subcomplexes.

## Main results

* `TriangulationB.exists_refines_of_isCompactPolyhedron`: a refinement in which given polyhedra are
  subcomplexes.
* `CutOpen.exists_end_segments`: the segments.
-/

open Set Filter Topology AbstractSimplicialComplex Canon Geometry.SimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- A triangulation has a refinement in which finitely many given parts of the space, that are
polyhedra in its realisation, are subcomplexes. -/
theorem exists_refines_of_isCompactPolyhedron (T : TriangulationB X) {𝒮 : Set (Set X)}
    (h𝒮 : 𝒮.Finite)
    (h : ∀ A ∈ 𝒮, IsCompactPolyhedron ((fun x => (T.toHomeomorph.symm x).1) '' A)) :
    ∃ T' : TriangulationB X, Refines id T' T ∧ ∀ s ∈ T'.faces, ∀ A ∈ 𝒮,
      {x | (T'.toHomeomorph.symm x).1 ∈ openSimplex s} ⊆ A ∨
        Disjoint {x | (T'.toHomeomorph.symm x).1 ∈ openSimplex s} A := by
  let c (x : X) : Fin T.numVertices → ℝ := (T.toHomeomorph.symm x).1
  have hc : Function.Injective c := Subtype.val_injective.comp T.toHomeomorph.symm.injective
  have hT : IsCompactPolyhedron (⋃ s ∈ T.faces, closedFace s) := by
    rw [biUnion_eq_iUnion]
    exact GluingSpines.isCompactPolyhedron_iUnion fun s => isCompactPolyhedron_closedFace s.1
  have := h𝒮.to_subtype
  let P : T.faces ⊕ 𝒮 → Set (Fin T.numVertices → ℝ) :=
    Sum.elim (fun s => closedFace s.1) fun A => c '' A.1
  have hPT (i) : P i ⊆ ⋃ s ∈ T.faces, closedFace s := by
    rcases i with s | A
    · exact subset_biUnion_of_mem (u := closedFace) s.2
    · rintro _ ⟨x, -, rfl⟩
      exact (T.toHomeomorph.symm x).2
  obtain ⟨T', p, hp, hsub⟩ := exists_triangulation_of_polyhedra hT (B := P)
    (Sum.forall.2 ⟨fun s => isCompactPolyhedron_closedFace s.1, fun A => h A A.2⟩) hPT
    T.toHomeomorph.symm
  have hval (x : X) : c x = Fintype.linearCombination ℝ p (T'.toHomeomorph.symm x).1 := by
    rw [← hp, T'.toHomeomorph.apply_symm_apply]
  have key (i) {s} (hs : s ∈ T'.faces) {x y : X} (hx : (T'.toHomeomorph.symm x).1 ∈ openSimplex s)
      (hy : (T'.toHomeomorph.symm y).1 ∈ openSimplex s) (h : c x ∈ P i) : c y ∈ P i :=
    hval y ▸ hsub i s hs _ hx (hval x ▸ h) _ (openSimplex_subset_closedFace s hy)
  refine ⟨T', ⟨p, fun s hs => ?_⟩, fun s hs A hA => ?_⟩
  · refine or_iff_not_imp_left.2 fun h => ?_
    push Not at h
    obtain ⟨x, hx, -⟩ := h
    have hle {t t' : Finset (Fin T.numVertices)} {y : Fin T.numVertices → ℝ}
        (hy : y ∈ openSimplex t) (hy' : y ∈ closedFace t') : t ⊆ t' := fun i hi =>
      mem_of_mem_closedFace_of_ne_zero hy' (hy.2.1 i hi).ne'
    obtain ⟨t, ht, hxt⟩ := exists_mem_openSimplex (K := T.complex) (T.toHomeomorph.symm x).2
    refine ⟨t, ht, fun y hy => ⟨y, rfl, ?_, hval y⟩⟩
    obtain ⟨t', ht', hyt'⟩ := exists_mem_openSimplex (K := T.complex) (T.toHomeomorph.symm y).2
    rwa [(hle hxt (key (.inl ⟨t', ht'⟩) hs hy hx (openSimplex_subset_closedFace t' hyt'))).antisymm
      (hle hyt' (key (.inl ⟨t, ht⟩) hs hx hy (openSimplex_subset_closedFace t hxt)))]
  · refine or_iff_not_imp_right.2 fun h y hy => ?_
    obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 h
    obtain ⟨z, hz, hzy⟩ := key (.inr ⟨A, hA⟩) hs hx hy ⟨x, hxA, rfl⟩
    exact hc hzy ▸ hz

end TriangulationB

namespace CutOpen

/-- An arc of the plane from the origin is a segment up to a homeomorphism of the plane. -/
theorem exists_homeomorph_of_isArc {α : Set ℂ} {b : ℂ} (hα : Jordan.IsArc α 0 b) :
    ∃ (H : ℂ ≃ₜ ℂ) (t : ℝ), H 0 = 0 ∧ α = (fun r : ℝ => H r) '' Icc 0 t := by
  obtain ⟨R, hR, hαR⟩ := hα.isCompact.isBounded.subset_ball_lt 0 0
  let K : ℂ ≃ₜ ℂ := .smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')
  have hK0 : K 0 = 0 := smul_zero R⁻¹
  have hKα := hK0 ▸ hα.image K.continuous.continuousOn K.injective.injOn
  obtain ⟨g, s, t, -, -, -, -, hgs, -, hg⟩ := hKα.exists_homeomorph_eq_segment (by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff]
    change ‖R⁻¹ • z‖ < 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_one₀ hR]
    exact mem_ball_zero_iff.1 (hαR hz))
  refine ⟨(Homeomorph.addRight (s : ℂ)).trans (g.symm.trans K.symm), t - s, ?_, ?_⟩
  · change K.symm (g.symm (0 + s)) = 0
    rw [zero_add, ← hgs, g.symm_apply_apply, K.symm_apply_eq, hK0]
  · have h : α = K.symm '' (g.symm '' ((fun u : ℝ => (u : ℂ)) '' Icc s t)) := by
      rw [← hg]
      exact ((congrArg _ (g.toEquiv.symm_image_image _)).trans (K.toEquiv.symm_image_image α)).symm
    have hst : Icc s t = (fun r => r + s) '' Icc 0 (t - s) := by
      rw [image_add_const_Icc, zero_add, sub_add_cancel]
    rw [h, hst, image_image, image_image, image_image]
    exact image_congr fun r _ => by rw [Complex.ofReal_add]; rfl

variable {B : Type*} [TopologicalSpace B]

/-- From a point of a triangulated surface there are straight segments that are segments in a given
chart changed by a homeomorphism of the plane. -/
theorem exists_segment (T : TriangulationB B) {f : ℂ → B} (hf : IsOpenEmbedding f) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (fun r : ℝ => (T.toHomeomorph.symm (f (H r))).1) '' Icc 0 ε =
        segment ℝ (T.toHomeomorph.symm (f 0)).1 (T.toHomeomorph.symm (f (H ε))).1 := by
  let c (x : B) : Fin T.numVertices → ℝ := (T.toHomeomorph.symm x).1
  have hc : Continuous c := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  have hci : Function.Injective c := Subtype.val_injective.comp T.toHomeomorph.symm.injective
  -- another point of a simplex with the given one
  obtain ⟨y, hy, t, ht, h0t, hyt⟩ : ∃ y ≠ c (f 0), ∃ t ∈ T.faces,
      c (f 0) ∈ closedFace t ∧ y ∈ closedFace t := by
    have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ t ∈ T.faces, c (f 0) ∉ closedFace t → c (f z) ∉ closedFace t :=
      (eventually_all_finite (toFinite _)).2 fun t _ => eventually_imp_distrib_left.2 fun h =>
        nhdsWithin_le_nhds ((hc.comp hf.continuous).continuousAt.eventually
          ((isClosed_closedFace t).isOpen_compl.mem_nhds h))
    obtain ⟨z, hz, hz0⟩ := (h.and self_mem_nhdsWithin).exists
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm (f z)).2
    exact ⟨c (f z), fun h => hz0 (hf.injective (hci h)), t, ht,
      by_contra fun h => hz t ht h hzt, hzt⟩
  -- the segment to it
  let l : ℝ →ᵃ[ℝ] Fin T.numVertices → ℝ := AffineMap.lineMap (c (f 0)) y
  let k (r : ℝ) : ℝ := projIcc 0 1 zero_le_one r
  have hl (r : ℝ) : l (k r) ∈ ⋃ s ∈ T.faces, closedFace s :=
    mem_biUnion ht (convex_closedFace t |>.lineMap_mem h0t hyt (projIcc 0 1 zero_le_one r).2)
  let g (r : ℝ) : B := T.toHomeomorph ⟨l (k r), hl r⟩
  have hcg (r : ℝ) : c (g r) = l (k r) := congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  have hk : Continuous k := continuous_subtype_val.comp continuous_projIcc
  have hg : Continuous g :=
    T.toHomeomorph.continuous.comp ((AffineMap.lineMap_continuous.comp hk).subtype_mk _)
  have hg0 : g 0 = f 0 := hci (by simp [hcg, l, k])
  obtain ⟨δ, hδ, hgf⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc 0 δ, g r ∈ range f := by
    have h := hg.continuousAt.eventually (hf.isOpen_range.mem_nhds ⟨0, hg0.symm⟩)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun r hr => h r ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1]
    exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  -- read in the chart it is an arc
  let β (r : ℝ) : ℂ := f.invFun (g r)
  have hfβ {r} (hr : r ∈ Icc 0 δ) : f (β r) = g r := Function.invFun_eq (hgf r hr)
  have hkr {r} (hr : r ∈ Icc 0 δ) : k r = r :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans hδ.2⟩)
  have hβc : ContinuousOn β (Icc 0 δ) :=
    hf.isInducing.continuousOn_iff.2 (hg.continuousOn.congr fun r hr => hfβ hr)
  have hβi : InjOn β (Icc 0 δ) := fun r hr s hs h => by
    have h := congrArg c ((hfβ hr).symm.trans ((congrArg f h).trans (hfβ hs)))
    rw [hcg, hcg, hkr hr, hkr hs] at h
    exact AffineMap.lineMap_injective ℝ hy.symm h
  have h0 : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.1.le
  have hβ0 : β 0 = 0 := hf.injective ((hfβ h0).trans hg0)
  obtain ⟨H, b, hH, hHβ⟩ := exists_homeomorph_of_isArc (hβ0 ▸ Jordan.IsArc.of_Icc hδ.1 hβc hβi)
  refine ⟨H, hH, ?_⟩
  -- the straightened arc has an increasing parameter
  let u (r : ℝ) : ℝ := (H.symm (β r)).re
  have hu {r} (hr : r ∈ Icc 0 δ) : H (u r) = β r ∧ 0 ≤ u r := by
    obtain ⟨s, hs, hsr⟩ := hHβ.le (mem_image_of_mem β hr)
    have : u r = s := by
      simp only [u, ← hsr, H.symm_apply_apply, Complex.ofReal_re]
    exact ⟨this ▸ hsr, this ▸ hs.1⟩
  have hu0 : u 0 = 0 := by
    simp only [u, hβ0, H.symm_apply_eq.2 hH.symm, Complex.zero_re]
  have huc : ContinuousOn u (Icc 0 δ) :=
    Complex.continuous_re.comp_continuousOn (H.symm.continuous.comp_continuousOn hβc)
  have hum : StrictMonoOn u (Icc 0 δ) := huc.strictMonoOn_of_injOn_Icc hδ.1.le
    (hu0.trans_le (hu (right_mem_Icc.2 hδ.1.le)).2) fun r hr s hs h => hβi hr hs
      ((hu hr).1.symm.trans ((congrArg (fun r : ℝ => H r) h).trans (hu hs).1))
  have huδ : 0 < u δ := hu0 ▸ hum h0 (right_mem_Icc.2 hδ.1.le) hδ.1
  filter_upwards [Ioo_mem_nhdsGT huδ] with ε hε
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hδ.1.le huc ⟨hu0.trans_le hε.1.le, hε.2.le⟩
  have hsub : Icc 0 s ⊆ Icc 0 δ := Icc_subset_Icc_right hs.2
  have hus := (huc.mono hsub).image_Icc_of_monotoneOn hs.1 (hum.monotoneOn.mono hsub)
  have hval {r} (hr : r ∈ Icc 0 δ) : c (f (H (u r))) = l r := by
    rw [(hu hr).1, hfβ hr, hcg, hkr hr]
  rw [← hu0, ← hus, image_image]
  change _ = segment ℝ (c (f 0)) (c (f (H (u s))))
  rw [image_congr fun r hr => hval (hsub hr), ← segment_eq_Icc hs.1, image_segment, hval hs]
  simp [l]

/-- **Segments at points of a surface.** From finitely many points of a triangulated surface there
are segments, that are segments in given charts changed by homeomorphisms of the plane, with a
refinement of the triangulation in which they are subcomplexes. -/
theorem exists_end_segments (T : TriangulationB B) {K : Set B} (hK : K.Finite) {φ : B → ℂ → B}
    (hφ : ∀ p ∈ K, IsOpenEmbedding (φ p) ∧ φ p 0 = p) :
    ∃ H : B → ℂ ≃ₜ ℂ, (∀ p, H p 0 = 0) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ T' : TriangulationB B,
      TriangulationB.Refines id T' T ∧ ∀ p ∈ K, ∀ s ∈ T'.faces,
        let S := {x | (T'.toHomeomorph.symm x).1 ∈ openSimplex s}
        S ⊆ {p} ∨ S ⊆ {φ p (H p ε)} ∨ S ⊆ (fun r : ℝ => φ p (H p r)) '' Ioo 0 ε ∨
          Disjoint S ((fun r : ℝ => φ p (H p r)) '' Icc 0 ε) := by
  have h (p : B) : ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ (p ∈ K → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (fun r : ℝ => (T.toHomeomorph.symm (φ p (H r))).1) '' Icc 0 ε =
        segment ℝ (T.toHomeomorph.symm (φ p 0)).1 (T.toHomeomorph.symm (φ p (H ε))).1) := by
    by_cases hp : p ∈ K
    · obtain ⟨H, hH, h⟩ := exists_segment T (hφ p hp).1
      exact ⟨H, hH, fun _ => h⟩
    · exact ⟨.refl ℂ, rfl, fun h => absurd h hp⟩
  choose H hH0 hH using h
  refine ⟨H, hH0, ?_⟩
  filter_upwards [(eventually_all_finite hK).2 hH] with ε hε
  obtain ⟨T', hT', h⟩ := T.exists_refines_of_isCompactPolyhedron (𝒮 := (fun p => {p}) '' K ∪
    (fun p => {φ p (H p ε)}) '' K ∪ (fun p => (fun r : ℝ => φ p (H p r)) '' Icc 0 ε) '' K)
    (((hK.image _).union (hK.image _)).union (hK.image _)) (by
      rintro _ ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · rw [image_singleton, ← convexHull_singleton (𝕜 := ℝ)]
        exact GluingSpines.isCompactPolyhedron_convexHull (finite_singleton _)
      · rw [image_singleton, ← convexHull_singleton (𝕜 := ℝ)]
        exact GluingSpines.isCompactPolyhedron_convexHull (finite_singleton _)
      · rw [image_image, hε p hp, ← convexHull_pair]
        exact GluingSpines.isCompactPolyhedron_convexHull (toFinite _))
  refine ⟨T', hT', fun p hp s hs => ?_⟩
  intro S
  rcases h s hs {p} (.inl (.inl ⟨p, hp, rfl⟩)) with h0 | h0
  · exact .inl h0
  rcases h s hs {φ p (H p ε)} (.inl (.inr ⟨p, hp, rfl⟩)) with h1 | h1
  · exact .inr (.inl h1)
  refine .inr (.inr ((h s hs _ (.inr ⟨p, hp, rfl⟩)).imp_left fun h x hx => ?_))
  obtain ⟨r, hr, rfl⟩ := h hx
  refine ⟨r, ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩, rfl⟩
  · rintro rfl
    exact disjoint_left.1 h0 hx (by simp [hH0, (hφ p hp).2])
  · rintro rfl
    exact disjoint_left.1 h1 hx rfl

end CutOpen
