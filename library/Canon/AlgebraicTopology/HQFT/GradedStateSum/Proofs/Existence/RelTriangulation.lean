/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.C1Glue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.OrderedTriangulation
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Staircase
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Covering

/-!
# Triangulations of class `C¹` relative to the boundary

A triangulation of the boundary of a compact smooth manifold that extends to a collar, of class
`C¹` on each prism, extends to a triangulation of class `C¹` of the manifold with the same
simplices in the boundary, which form a full subcomplex, and the same order on their vertices.

Route: in the manner of Whitehead.  A smooth complex covers the manifold off a lower part of the
collar.  The prism over the boundary complex is made compatible with it over a middle level and
the two are glued there; the lowest layer is filled by staircase joins, so that the boundary is
not subdivided.

## Main results

* `Canon.exists_triangulation_of_collaredBoundary`
-/

open Set Filter Geometry Metric Function AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  {Δ : AbstractSimplicialComplex (Fin N)} {q : (Fin N → ℝ) × ℝ → M}

/-- A map of class `C¹` on each prism is continuous on the product with the interval. -/
theorem continuousOn_of_isC1On_prism
    (hreg : ∀ t ∈ Δ.faces, IsC1On I q ((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ))) :
    ContinuousOn q (Δ.stdRealization ×ˢ Icc 0 1) := by
  have hlf : LocallyFinite fun t : Δ.faces =>
      closedFace (t : Finset (Fin N)) ×ˢ Icc (0 : ℝ) 1 := by
    have := (Set.toFinite Δ.faces).to_subtype
    exact locallyFinite_of_finite _
  refine (hlf.continuousOn_iUnion (fun t => ?_) fun t => ?_).mono fun x hx => ?_
  · rw [← convexHull_prism]
    exact (Finset.finite_toSet _).isClosed_convexHull ℝ
  · rw [← convexHull_prism]
    exact (hreg t t.2).1.continuousOn
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx.1
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt, hx.2⟩

/-- The prism over a complex between two levels is triangulated by a finite complex each face of
which lies in the prism over a face. -/
theorem exists_prismComplex (Δ : AbstractSimplicialComplex (Fin N)) {a b : ℝ} (hab : a ≤ b) :
    ∃ K : SimplicialComplex ℝ ((Fin N → ℝ) × ℝ), K.faces.Finite ∧
      K.space = Δ.stdRealization ×ˢ Icc a b ∧
      ∀ s ∈ K.faces, ∃ t ∈ Δ.faces, convexHull ℝ (s : Set ((Fin N → ℝ) × ℝ)) ⊆
        closedFace t ×ˢ Icc a b := by
  classical
  set S : Set (Finset ((Fin N → ℝ) × ℝ)) :=
    (fun t : Finset (Fin N) => (t.map unitVertex) ×ˢ ({a, b} : Finset ℝ)) '' Δ.faces
  have hS : S.Finite := (Set.toFinite _).image _
  have hhull : ∀ t : Finset (Fin N),
      convexHull ℝ (((t.map unitVertex) ×ˢ ({a, b} : Finset ℝ) : Finset _) :
        Set ((Fin N → ℝ) × ℝ)) = closedFace t ×ˢ Icc a b := fun t => by
    rw [Finset.coe_product, convexHull_prod, convexHull_map_unitVertex, Finset.coe_pair,
      convexHull_pair, segment_eq_Icc hab]
    rfl
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hS
  have hU : IsSignClosed L (Δ.stdRealization ×ˢ Icc a b) := by
    intro y hy z hz
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy.1
    have h := hL _ ⟨t, ht, rfl⟩
    rw [hhull] at h
    obtain ⟨h1, h2⟩ := h y ⟨hyt, hy.2⟩ z hz
    exact ⟨mem_iUnion₂.2 ⟨t, ht, h1⟩, h2⟩
  have hbd : Bornology.IsBounded (Δ.stdRealization ×ˢ Icc a b) :=
    ((isCompact_stdSimplex ℝ _).isBounded.subset fun x hx => by
      obtain ⟨t, -, hxt⟩ := mem_iUnion₂.1 hx
      exact hxt.1).prod (isBounded_Icc a b)
  have hsp := hU.space_signComplex hbd
  refine ⟨_, finite_faces_signComplex L _, hsp, fun s hs => ?_⟩
  obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
  have hvU : v ∈ Δ.stdRealization ×ˢ Icc a b := (hs.2.1 v hv).1
  obtain ⟨t, ht, hvt⟩ := mem_iUnion₂.1 hvU.1
  refine ⟨t, ht, fun z hz => ?_⟩
  have h := hL _ ⟨t, ht, rfl⟩
  rw [hhull] at h
  exact h v ⟨hvt, hvU.2⟩ z (htop z hz)

/-- **Triangulations of class `C¹` relative to the boundary.**  A complex on ordered vertices and
a collar of it, a map of class `C¹` on each prism which carries the bottom onto the boundary and
is open near it, extend to a triangulation of class `C¹` with the same simplices on the boundary
and the same order of their vertices. -/
theorem exists_triangulation_of_collaredBoundary [FiniteDimensional ℝ F] [T2Space M]
    [CompactSpace M] [IsManifold I ∞ M] [IsManifold I 1 M]
    (hq : InjOn q (Δ.stdRealization ×ˢ Icc 0 1))
    (hreg : ∀ t ∈ Δ.faces, IsC1On I q ((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ)))
    (hbdry : q '' (Δ.stdRealization ×ˢ {0}) = I.boundary M)
    (hopen : ∀ a ∈ Ioc (0 : ℝ) 1, IsOpen (q '' (Δ.stdRealization ×ˢ Ico 0 a))) :
    ∃ (T : TriangulationB M) (j : Fin N ↪ Fin T.numVertices),
      T.IsOfClass I 1 ∧ (∀ a b, a < b → j a < j b) ∧ (∀ t, t.map j ∈ T.faces ↔ t ∈ Δ.faces) ∧
        ∀ (y : Δ.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (j v) = (y : Fin N → ℝ) v) →
            T.toHomeomorph y' = q (y, 0) := by
  classical
  set R := Δ.stdRealization
  have : Nonempty M := ⟨q 0⟩
  have hqc := continuousOn_of_isC1On_prism hreg
  have hRc : IsCompact R :=
    (Set.toFinite _).isCompact_biUnion fun t _ =>
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex t) fun x hx => hx.1
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → R ×ˢ Icc a b ⊆ R ×ˢ Icc (0 : ℝ) 1 := fun ha hb =>
    Set.prod_mono_right (Icc_subset_Icc ha hb)
  have hQc : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → IsCompact (q '' (R ×ˢ Icc a b)) := fun ha hb =>
    (hRc.prod isCompact_Icc).image_of_continuousOn (hqc.mono (hsub ha hb))
  -- levels of points of the collar
  have hlev : ∀ {z : (Fin N → ℝ) × ℝ}, z ∈ R ×ˢ Icc (0 : ℝ) 1 → ∀ {S : Set ℝ}, S ⊆ Icc 0 1 →
      q z ∈ q '' (R ×ˢ S) → z.2 ∈ S := by
    rintro z hz S hS ⟨w, hw, hwz⟩
    rw [← hq ⟨hw.1, hS hw.2⟩ hz hwz]
    exact hw.2
  have hIco : ∀ {a : ℝ}, a ≤ 1 → Ico 0 a ⊆ Icc (0 : ℝ) 1 := fun ha =>
    Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha)
  have hint : ∀ p ∈ (q '' (R ×ˢ Ico 0 (1 / 5)))ᶜ, I.IsInteriorPoint p := fun p hp =>
    (I.isInteriorPoint_or_isBoundaryPoint p).resolve_right fun h => hp (by
      obtain ⟨z, hz, rfl⟩ : p ∈ q '' (R ×ˢ {0}) := hbdry.symm ▸ h
      exact mem_image_of_mem q ⟨hz.1, by rw [show z.2 = 0 from hz.2]; norm_num⟩)
  set 𝔄 := range (interiorExtChart I : M → OpenPartialHomeomorph M F)
  -- the smooth complex above the bottom of the collar and the prism
  obtain ⟨d, L, g, hgL, hLcov⟩ := exists_isSmoothComplexIn_covering_of_isInteriorPoint I
    (hopen (1 / 5) ⟨by norm_num, by norm_num⟩).isClosed_compl.isCompact hint
  have hg := hgL.isC1Complex
  obtain ⟨K, hKfin, hKsp, hKface⟩ :=
    exists_prismComplex Δ (a := 1 / 5) (b := 4 / 5) (by norm_num)
  have hK01 : K.space ⊆ R ×ˢ Icc (0 : ℝ) 1 :=
    hKsp.subset.trans (hsub (by norm_num) (by norm_num))
  have hfK : IsC1Complex 𝔄 K q := by
    refine ⟨hKfin, hq.mono hK01, hqc.mono hK01, ?_⟩
    rintro _ ⟨p, rfl⟩ s hs x hx hxp
    obtain ⟨t, ht, hst⟩ := hKface s hs
    have hst' : (s : Set _) ⊆ convexHull ℝ (((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ) :
        Finset _) : Set ((Fin N → ℝ) × ℝ)) := by
      rw [convexHull_prism]
      exact ((subset_convexHull ℝ _).trans hst).trans
        (Set.prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num)))
    exact ((hreg t ht).mono hst').exists_strictWithin hx hxp
  have hfimg : q '' K.space = q '' (R ×ˢ Icc (1 / 5) (4 / 5)) := by rw [hKsp]
  have hhigh : ∀ {z : (Fin N → ℝ) × ℝ}, z ∈ R ×ˢ Icc (0 : ℝ) 1 → 1 / 5 ≤ z.2 →
      q z ∈ (q '' (R ×ˢ Ico 0 (1 / 5)))ᶜ := fun hz h hmem =>
    (hlev hz (hIco (by norm_num)) hmem).2.not_ge h
  have hfg : q '' K.space ⊆ g '' L.space := by
    rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (hLcov (hhigh (hK01 hz) (hKsp.subset hz).2.1))
  set O := q '' (R ×ˢ Ico 0 (3 / 4)) \ q '' (R ×ˢ Icc 0 (1 / 4))
  have hO : IsOpen O := (hopen _ ⟨by norm_num, by norm_num⟩).sdiff
    (hQc le_rfl (by norm_num)).isClosed
  have hOmem : ∀ p ∈ O, ∃ z ∈ R ×ˢ Icc (0 : ℝ) 1, 1 / 4 < z.2 ∧ z.2 < 3 / 4 ∧ q z = p := by
    rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    refine ⟨z, ⟨hz.1, hIco (by norm_num) hz.2⟩, lt_of_not_ge fun h => hz' ?_, hz.2.2, rfl⟩
    exact mem_image_of_mem q ⟨hz.1, hz.2.1, h⟩
  have hOf : O ⊆ q '' K.space := fun p hp => by
    obtain ⟨z, hz, h1, h2, rfl⟩ := hOmem p hp
    rw [hfimg]
    exact mem_image_of_mem q ⟨hz.1, by linarith, by linarith⟩
  have hO𝔄 : O ⊆ ⋃ φ ∈ 𝔄, φ.source := fun p hp => by
    obtain ⟨z, hz, h1, -, rfl⟩ := hOmem p hp
    exact mem_iUnion₂.2 ⟨_, mem_range_self (q z), mem_extChartAt_source _,
      hint _ (hhigh hz (by linarith))⟩
  have hCO : q '' (R ×ˢ Icc (7 / 20) (13 / 20)) ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hsub (by norm_num) (by norm_num) hz
    refine ⟨mem_image_of_mem q ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, fun h => ?_⟩
    linarith [(hlev hz' (Icc_subset_Icc le_rfl (by norm_num)) h).2, hz.2.1]
  obtain ⟨K₁, L₁, Φ, Γ, U, hf₁, hg₁, hK₁, hL₁, hΦO, hΓO, hU, hCU, hτ⟩ :=
    hfK.exists_compatible_over (isC1Atlas_interiorExtChart I) hg hfg hO hOf hO𝔄
      (hQc (by norm_num) (by norm_num)) hCO
  have hfimg₁ : (Φ ∘ q) '' K₁.space = q '' (R ×ˢ Icc (1 / 5) (4 / 5)) := by
    rw [image_comp, hK₁, image_eq_of_fixed_outside Φ hΦO hOf, hfimg]
  have hgimg₁ : (Γ ∘ g) '' L₁.space = g '' L.space := by
    rw [image_comp, hL₁, image_eq_of_fixed_outside Γ hΓO (hOf.trans hfg)]
  -- gluing over the middle level
  set S := (q '' (R ×ˢ Ico 0 (1 / 5)))ᶜ
  have hmid : q '' (R ×ˢ Ico 0 (3 / 5)) ∩ (q '' (R ×ˢ Icc 0 (2 / 5)))ᶜ ⊆
      q '' (R ×ˢ Icc (2 / 5) (3 / 5)) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    exact mem_image_of_mem q ⟨hz.1, le_of_not_ge fun h => hz' (mem_image_of_mem q
      ⟨hz.1, hz.2.1, h⟩), hz.2.2.le⟩
  have hP₁O : q '' (R ×ˢ Icc (1 / 5) (1 / 2)) ⊆ q '' (R ×ˢ Ico 0 (3 / 5)) :=
    image_mono (Set.prod_mono_right ((Icc_subset_Ico_right (by norm_num)).trans
      (Ico_subset_Ico_left (by norm_num))))
  have hP₂O : (q '' (R ×ˢ Ico 0 (1 / 2)))ᶜ ⊆ (q '' (R ×ˢ Icc 0 (2 / 5)))ᶜ :=
    compl_subset_compl.2 (image_mono (Set.prod_mono_right (Icc_subset_Ico_right (by norm_num))))
  obtain ⟨m, K₃, h₃, π, hf₃, himg₃, hπ, hcut₃⟩ := hf₁.exists_glue hg₁
    (hfimg₁.trans_subset ((hfimg.symm.trans_subset hfg).trans hgimg₁.superset)) hU hτ (S := S)
    (P₁ := q '' (R ×ˢ Icc (1 / 5) (1 / 2))) (P₂ := (q '' (R ×ˢ Ico 0 (1 / 2)))ᶜ)
    (O₁ := q '' (R ×ˢ Ico 0 (3 / 5))) (O₂ := (q '' (R ×ˢ Icc 0 (2 / 5)))ᶜ)
    (hQc (by norm_num) (by norm_num)) (hopen _ ⟨by norm_num, by norm_num⟩).isClosed_compl.isCompact
    (hopen _ ⟨by norm_num, by norm_num⟩) (hQc le_rfl (by norm_num)).isClosed.isOpen_compl
    hP₁O hP₂O
    (fun p hp => by
      by_cases hp' : p ∈ q '' (R ×ˢ Ico 0 (1 / 2))
      · obtain ⟨z, hz, rfl⟩ := hp'
        exact .inl (mem_image_of_mem q ⟨hz.1, le_of_not_gt fun h => hp (mem_image_of_mem q
          ⟨hz.1, hz.2.1, h⟩), hz.2.2.le⟩)
      · exact .inr hp')
    (fun p hp => hfimg₁.symm.subset (image_mono (Set.prod_mono_right (Icc_subset_Icc le_rfl
      (by norm_num))) hp.2))
    (fun p hp => hgimg₁.symm.subset (interior_subset (hLcov hp.1)))
    (by
      rw [hfimg₁]
      rintro _ ⟨z, hz, rfl⟩
      exact hhigh (hsub (by norm_num) (by norm_num) hz) hz.2.1)
    (fun p hp hp' => hp.2 (image_mono (Set.prod_mono_right
      (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))) hp'))
    (hfimg₁.symm ▸ hmid.trans (image_mono (Set.prod_mono_right (Icc_subset_Icc (by norm_num)
      (by norm_num)))))
    (closure_minimal (hmid.trans (image_mono (Set.prod_mono_right (Icc_subset_Icc (by norm_num)
      (by norm_num))))) (hQc (by norm_num) (by norm_num)).isClosed |>.trans hCU)
  -- the level at the top of the lowest layer is not moved
  have hfix : ∀ x ∈ R, Φ (q (x, 1 / 5)) = q (x, 1 / 5) := fun x hx => hΦO _ fun h => by
    obtain ⟨z, hz, h1, -, hzq⟩ := hOmem _ h
    rw [hq hz ⟨hx, by norm_num, by norm_num⟩ hzq] at h1
    norm_num at h1
  have hcut : IsCutAlong K₁ (Φ ∘ q) (q '' (R ×ˢ {(1 / 5 : ℝ)})) := by
    intro z hz hzA
    obtain ⟨⟨x, r⟩, ⟨hx, rfl⟩, hxz⟩ := hzA
    have hzz : z = (x, 1 / 5) := hq (hK01 (hK₁ ▸ hz)) ⟨hx, by norm_num, by norm_num⟩
      (Φ.injective (hxz.symm.trans (hfix x hx).symm))
    obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace K₁ hz
    refine ⟨u, hu, openFace_subset_convexHull u hzu, fun w hw => ?_⟩
    obtain ⟨c, hc, hc1, hcz⟩ := hzu
    have hge : ∀ v ∈ u, 1 / 5 ≤ v.2 := fun v hv => (hKsp.subset (hK₁ ▸
      K₁.convexHull_subset_space hu (subset_convexHull ℝ _ hv))).2.1
    have heq : ∀ v ∈ u, v.2 = 1 / 5 := by
      have h0 : ∑ v ∈ u, c v * (v.2 - 1 / 5) = 0 := by
        have := congrArg Prod.snd hcz
        rw [Prod.snd_sum, hzz] at this
        simp only [Prod.smul_snd, smul_eq_mul] at this
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, this]
        ring
      intro v hv
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        mul_nonneg (hc v hv).le (sub_nonneg.2 (hge v hv))).1 h0 v hv
      linarith [(mul_eq_zero.1 h).resolve_left (hc v hv).ne']
    have hwK := hKsp.subset (hK₁ ▸ K₁.convexHull_subset_space hu hw)
    have hw2 : w.2 = 1 / 5 := by
      obtain ⟨e, -, he1, rfl⟩ := Finset.mem_convexHull'.1 hw
      rw [Prod.snd_sum, Finset.sum_congr rfl fun v hv => by
        rw [Prod.smul_snd, smul_eq_mul, heq v hv], ← Finset.sum_mul, he1, one_mul]
    refine ⟨(w.1, 1 / 5), ⟨hwK.1, rfl⟩, ?_⟩
    rw [comp_apply, show w = (w.1, 1 / 5) from Prod.ext rfl hw2, hfix _ hwK.1]
  have hdisjA : Disjoint (q '' (R ×ˢ {(1 / 5 : ℝ)})) (q '' (R ×ˢ Icc 0 (2 / 5)))ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono (Set.prod_mono_right (singleton_subset_iff.2
      ⟨by norm_num, by norm_num⟩)))
  obtain ⟨K₄, h₄, hK₄, hinj₄, himg₄, hreg₄, hbot, hval⟩ := exists_staircaseComplex Δ hq hreg
    (s := 1 / 5) (by norm_num) (by norm_num) hf₃.finite hf₃.injOn
    (fun r hr => hf₃.isC1On hr fun y hy => hint _ (himg₃ ▸ mem_image_of_mem h₃
      (K₃.convexHull_subset_space hr hy)))
    himg₃ π
    (fun y hy x hx hyx => hπ y hy (x, 1 / 5)
      (hK₁.symm ▸ hKsp.symm.subset ⟨hx, le_rfl, by norm_num⟩)
      (by rw [comp_apply, hfix x hx]; exact hyx)
      (by rw [comp_apply, hfix x hx]; exact mem_image_of_mem q ⟨hx, le_rfl, by norm_num⟩))
    (hcut₃ _ hcut hdisjA)
  obtain ⟨T, ι, j, hT, hj, hιj, hfaces, hhom⟩ :=
    exists_triangulationB_of_complex hK₄ hinj₄ himg₄ hreg₄
      (N := N) ⟨fun a => (Pi.single a 1, 0, 0), fun a b h => unitVertex.injective
        (congrArg Prod.fst h)⟩ fun a => by
      simpa using (hbot {a}).2 (Δ.singleton_mem a)
  refine ⟨T, j, hT, hj, fun t => (hfaces _).trans ?_, fun y y' hyy' => ?_⟩
  · rw [Finset.map_map]
    convert hbot t using 4
    exact Function.Embedding.ext hιj
  · rw [hhom, ← hval y y.2]
    congr 1
    have hy1 : ∑ a, (y : Fin N → ℝ) a = 1 := by
      obtain ⟨t, -, hyt⟩ := mem_iUnion₂.1 y.2
      exact hyt.1.2
    obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 y'.2
    have hzero : ∀ i, i ∉ range j → (y' : Fin T.numVertices → ℝ) i = 0 := by
      intro i hi
      have hle : ∑ v, (y' : Fin T.numVertices → ℝ) (j v) +
          (y' : Fin T.numVertices → ℝ) i ≤ 1 := by
        rw [← hys.1.2, ← Finset.sum_map Finset.univ j (fun i => (y' : Fin T.numVertices → ℝ) i),
          add_comm, ← Finset.sum_insert (s := Finset.univ.map j) (by simpa using hi)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hys.1.1 k
      simp only [hyy', hy1] at hle
      linarith [hys.1.1 i]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)) fun i _ hi => by
      rw [hzero i (by simpa using hi), zero_smul], Finset.sum_map]
    simp only [hyy', hιj]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      funext i
      simp [DFunLike.coe, Finset.sum_apply, Pi.single_apply]
    · simp [DFunLike.coe, Prod.snd_sum]
    · simp [DFunLike.coe, Prod.snd_sum]

end Canon
