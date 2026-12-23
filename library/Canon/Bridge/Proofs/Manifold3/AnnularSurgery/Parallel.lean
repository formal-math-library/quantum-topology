/-
Parallels of a least surface in a thin slab.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Class
import Canon.Bridge.Proofs.Manifold3.CuspComplexity
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SlabShift
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Parallels of a least surface

A slab can be made so thin that the rim circles inside an open set keep their whole strips there.
A level of the slab is then a cut surface of the type of the given one, with the moved rim circles.
If the given surface is least for the complexity relative to a part of the boundary, and the strips
of its rim circles in the part stay in it, each level is least too and its rim circles are in the
part as those under them are.

## Main results

* `NormalSurfaces.Haken.Hierarchy.IsCutSurface.finite_rims`
* `Canon.exists_cutFrame_thin`
* `Canon.CutFrame.exists_slide`
* `Canon.CutFrame.isCutSurface_levelSurface`
* `Canon.CutFrame.rims_levelSurface`
* `Canon.CutFrame.cuspComplexity_levelSurface_le`
* `Canon.CutFrame.levelRim_subset_iff`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A cut surface in an orientable manifold has finitely many rim circles. -/
theorem _root_.NormalSurfaces.Haken.Hierarchy.IsCutSurface.finite_rims
    (hor : IsOrientableManifold 3 M) (hS : IsCutSurface S) : (rims S).Finite := by
  obtain ⟨g, b, hb, ht, -⟩ := exists_isSurfaceOfType hor hS.1 hS.2.2.1 hS.2.2.2.1
  exact finite_of_ncard_pos ((ncard_rims hS.1 ht).symm ▸ hb)

/-- **A thin slab.** The strips of the rim circles inside an open set stay in it, and the slab
misses a given closed set off the surface. -/
theorem exists_cutFrame_thin (hS : IsSmoothTwoSidedSurface S) (hfin : (rims S).Finite)
    {V : Set M} (hV : IsOpen V) {F : Set M} (hF : IsClosed F) (hFS : Disjoint S F) :
    ∃ D : CutFrame S, Disjoint (range D.slab) F ∧ ∀ R ∈ rims S, R ⊆ V →
      ∀ (s : S) (t), (s : M) ∈ R → D.slab (s, t) ∈ V := by
  obtain ⟨hScl, U, f, hU, hf, hSf, hreg⟩ := hS
  obtain ⟨ε, r, k, hε, hk, hkU, -, hr, hrk, hk0, hkb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hU hf hSf hreg
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
  set K : Set S := Subtype.val ⁻¹' ⋃₀ {R ∈ rims S | R ⊆ V}
  have hK : IsClosed K := by
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [sUnion_eq_biUnion]
    refine (hfin.subset (sep_subset _ _)).isClosed_biUnion ?_
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [connectedComponentIn_eq_image hx]
    exact (hScl.inter isClosed_manifoldBoundary).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  obtain ⟨_, J, -, hJ, hKJ, h0J, hsub⟩ := generalized_tube_lemma hK.isCompact
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1))) (hV.preimage hk.continuous)
    (by
      rintro ⟨s, t⟩ ⟨⟨R, ⟨-, hRV⟩, hsR⟩, rfl : t = _⟩
      show k (s, _) ∈ V
      rw [hk0]
      exact hRV hsR)
  obtain ⟨J', hJ', rfl⟩ := isOpen_induced_iff.1 hJ
  obtain ⟨_, J₂, -, hJ₂, hSJ, h0J₂, hsub₂⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1)))
    (hF.isOpen_compl.preimage hk.continuous) (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = _⟩
      show k (s, _) ∉ F
      rw [hk0]
      exact Set.disjoint_left.1 hFS s.2)
  obtain ⟨J₂', hJ₂', rfl⟩ := isOpen_induced_iff.1 hJ₂
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 (hJ'.inter hJ₂') 0 ⟨h0J rfl, h0J₂ rfl⟩
  set c := min δ 1
  have hc : 0 < c := lt_min hδ one_pos
  have hcm : ∀ t : Ioo (-1 : ℝ) 1, |c * t| < c := fun t => by
    rw [abs_mul, abs_of_pos hc]
    exact mul_lt_of_lt_one_right hc (abs_lt.2 t.2)
  let sc : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨c * t, abs_lt.1 ((hcm t).trans_le (min_le_right _ _))⟩
  have hsc : IsOpenEmbedding sc := .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
    ((Homeomorph.mulLeft₀ c hc.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let k' : S × Ioo (-1 : ℝ) 1 → M := fun q => k (q.1, sc q.2)
  have hk'k : range k' ⊆ range k := range_subset_iff.2 fun q => mem_range_self _
  obtain ⟨D, d, hd, hd3, hD⟩ := exists_cutFrame_of_product hScl hU hf hSf hreg (r := r)
    (ε := ε * c) (k := k') (mul_pos hε hc) (hk.comp (IsOpenEmbedding.id.prodMap hsc))
    (hk'k.trans hkU) (hr.continuousOn.mono hk'k)
    (fun s t => ⟨(hrk s (sc t)).1, (hrk s (sc t)).2.trans (mul_assoc _ _ _).symm⟩)
    (fun s => (congrArg (fun u => k (s, u)) (Subtype.ext (mul_zero c))).trans (hk0 s))
    (fun s t => hkb s _)
  have ht : ∀ t : Ioo (-3 : ℝ) 3, d * t ∈ Ioo (-1 : ℝ) 1 := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith
  have hball : ∀ u : Ioo (-1 : ℝ) 1, (sc u : ℝ) ∈ J' ∩ J₂' := fun u => hδJ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hcm _).trans_le (min_le_left _ _)
  refine ⟨D, Set.disjoint_left.2 ?_, fun R hR hRV s t hsR => ?_⟩
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    rw [hD s t (ht t)]
    exact hsub₂ ⟨hSJ (mem_univ _), (hball _).2⟩
  rw [hD s t (ht t)]
  exact hsub ⟨hKJ ⟨R, ⟨hR, hRV⟩, hsR⟩, (hball _).1⟩

/-- An embedding carries the components of a set onto those of the image. -/
private theorem image_connectedComponentIn_of_isEmbedding {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {j : Y → Z} (hj : IsEmbedding j) {A : Set Y} {x : Y} (hx : x ∈ A) :
    j '' connectedComponentIn A x = connectedComponentIn (j '' A) (j x) := by
  refine Subset.antisymm (hj.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
  set C := connectedComponentIn (j '' A) (j x)
  have hC : j '' (j ⁻¹' C) = C := image_preimage_eq_of_subset
    ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
  rw [← hC]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn (mem_image_of_mem j hx)) ?_)
  · exact hj.isInducing.isPreconnected_image.1 (hC.symm ▸ isPreconnected_connectedComponentIn)
  · exact ((preimage_mono (connectedComponentIn_subset _ _)).trans
      (preimage_image_eq _ hj.injective).le)

namespace CutFrame

variable (D : CutFrame S) {r : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A level near the middle of the slab is the image of the surface under a homeomorphism of the
manifold that keeps the boundary. -/
theorem exists_slide (hS : IsClosed S) (hr : |r| ≤ 3 / 2) :
    ∃ G : M ≃ₜ M, (∀ y, G y ∈ manifoldBoundary 3 M ↔ y ∈ manifoldBoundary 3 M) ∧
      ∀ y, G y ∈ S ↔ y ∈ D.levelSurface r := by
  obtain ⟨G, F, hfix, hslab, hlev, hbd⟩ := D.exists_shift hS.isCompact hr
  refine ⟨G, hbd, fun y => ?_⟩
  have hzero : ∀ z, z ∈ S ↔ z ∈ range D.slab ∧ D.level z = 0 := fun z => by
    refine ⟨fun hz => ⟨⟨_, D.slab_zero ⟨z, hz⟩⟩,
      (congrArg D.level (D.slab_zero ⟨z, hz⟩)).symm.trans (D.level_slab _)⟩, ?_⟩

    · rintro ⟨⟨⟨s, t⟩, rfl⟩, ht⟩
      rw [D.level_slab] at ht
      obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext ht
      rw [D.slab_zero]
      exact s.2
  rw [hzero, D.mem_levelSurface_iff]
  have hmem : G y ∈ range D.slab ↔ y ∈ range D.slab := by
    refine ⟨fun h => by_contra fun hy => hy ?_, fun hy => ?_⟩
    · have : G y = y := (F.apply_one y).symm.trans
        (hfix y (fun h => hy (image_subset_range _ _ h)) 1)
      rwa [this] at h
    · exact F.apply_one y ▸ hslab y hy 1
  exact ⟨fun h => ⟨hmem.1 h.1, (hlev y (hmem.1 h.1)).2.2.1 h.2⟩,
    fun h => ⟨hmem.2 h.1, (hlev y h.1).2.2.2 h.2⟩⟩

/-- **The levels of the slab of a cut surface are cut surfaces.** -/
theorem isCutSurface_levelSurface (hS : IsCutSurface S) (hr : |r| ≤ 3 / 2) :
    IsCutSurface (D.levelSurface r) := by
  obtain ⟨G, hbd, hG⟩ := D.exists_slide hS.1.1 hr
  obtain ⟨hsm, hinj, hc, ⟨x, hxS, hxb⟩, f, ⟨θ, hθ, hθf⟩, hno⟩ := hS
  have hL : G.symm '' S = D.levelSurface r := by
    rw [G.image_symm]
    exact Set.ext hG
  refine ⟨D.isSmoothTwoSidedSurface_levelSurface hsm.1 (lt_of_le_of_lt hr (by norm_num)),
    hL ▸ hinj.image G.symm, hL ▸ hc.image _ G.symm.continuous.continuousOn,
    ⟨G.symm x, hL ▸ mem_image_of_mem _ hxS, (hbd _).1 (by rwa [G.apply_symm_apply])⟩,
    f.comp ⟨G, G.continuous⟩,
    ⟨θ ∘ G, hθ.comp G.continuous.continuousOn fun y hy h => hy ((hG y).1 h),
      fun y hy => hθf _ fun h => hy ((hG y).1 h)⟩,
    fun ⟨L, hL', hLf⟩ => hno ⟨L ∘ G.symm, hL'.comp G.symm.continuous.continuousOn fun z hz =>
      (hbd _).1 (by rwa [G.apply_symm_apply]), fun z hz => ?_⟩⟩
  exact (hLf _ ((hbd _).1 (by rwa [G.apply_symm_apply]))).trans
    (congrArg f (G.apply_symm_apply z))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **The rim circles of a level** are those over the rim circles of the surface. -/
theorem rims_levelSurface (hr : |r| < 3) :
    rims (D.levelSurface r) =
      (fun R => (fun s : S => (D.levelHomeomorph hr s : M)) '' (Subtype.val ⁻¹' R)) '' rims S := by
  let j : S → M := fun s => D.levelHomeomorph hr s
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp (D.levelHomeomorph hr).isEmbedding
  set A : Set S := Subtype.val ⁻¹' manifoldBoundary 3 M
  have hjA : j '' A = D.levelSurface r ∩ manifoldBoundary 3 M := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(D.levelHomeomorph hr s).2, (D.slab_mem_boundary _).2 hs⟩
    · rintro ⟨hz, hzb⟩
      refine ⟨(D.levelHomeomorph hr).symm ⟨z, hz⟩, ?_, congrArg Subtype.val
        ((D.levelHomeomorph hr).apply_symm_apply _)⟩
      refine (D.slab_mem_boundary ((D.levelHomeomorph hr).symm ⟨z, hz⟩, ⟨r, abs_lt.1 hr⟩)).1 ?_
      rwa [← D.levelHomeomorph_apply hr, Homeomorph.apply_symm_apply]
  have hval : Subtype.val '' A = S ∩ manifoldBoundary 3 M := Subtype.image_preimage_coe _ _
  have hC : ∀ x ∈ A, j '' connectedComponentIn A x =
      j '' (Subtype.val ⁻¹' connectedComponentIn (S ∩ manifoldBoundary 3 M) x) := fun x hx => by
    rw [← hval, ← image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hx,
      preimage_image_eq _ Subtype.val_injective]
  ext R
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← hjA] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨_, ⟨(x : M), ⟨x.2, hx⟩, rfl⟩,
      (hC x hx).symm.trans (image_connectedComponentIn_of_isEmbedding hj hx)⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨j ⟨x, hx.1⟩, hjA ▸ mem_image_of_mem j hx.2, ?_⟩
    rw [← hjA, ← image_connectedComponentIn_of_isEmbedding hj hx.2, hC ⟨x, hx.1⟩ hx.2]

section

variable (hor : IsOrientableManifold 3 M) (hS : IsCutSurface S) (hr : |r| ≤ 3 / 2) {P : Set M}
  (hthin : ∀ R ∈ rims S, R ⊆ P → ∀ (s : S) (t), (s : M) ∈ R → D.slab (s, t) ∈ P)

include hor hS hr

/-- A level has the complexity of the surface. -/
private theorem surfaceComplexity_levelSurface :
    NormalSurfaces.Haken.Hierarchy.surfaceComplexity (D.levelSurface r) =
      NormalSurfaces.Haken.Hierarchy.surfaceComplexity S := by
  obtain ⟨g, b, -, ht, -⟩ := exists_isSurfaceOfType hor hS.1 hS.2.2.1 hS.2.2.2.1
  rw [NormalSurfaces.Haken.Hierarchy.surfaceComplexity_eq ht,
    NormalSurfaces.Haken.Hierarchy.surfaceComplexity_eq
    (ht.of_homeomorph (D.levelHomeomorph (lt_of_le_of_lt hr (by norm_num))))]

include hthin

omit hor hS [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The rim circles of a level outside the part lie over those of the surface outside it. -/
private theorem rims_outside_subset :
    {R ∈ rims (D.levelSurface r) | ¬ R ⊆ P} ⊆
      (fun R => (fun s : S => (D.levelHomeomorph (lt_of_le_of_lt hr (by norm_num)) s : M)) ''
        (Subtype.val ⁻¹' R)) '' {R ∈ rims S | ¬ R ⊆ P} := by
  rintro _ ⟨hR', hout⟩
  rw [D.rims_levelSurface (lt_of_le_of_lt hr (by norm_num))] at hR'
  obtain ⟨R, hR, rfl⟩ := hR'
  refine mem_image_of_mem _ ⟨hR, fun hRP => hout ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hthin R hR hRP s _ hs

/-- **The levels are no worse.** If the strips of the rim circles in the part stay in it, a level
has no more complexity relative to the part than the surface. -/
theorem cuspComplexity_levelSurface_le :
    cuspComplexity P (D.levelSurface r) ≤ cuspComplexity P S := by
  refine Prod.Lex.toLex_le_toLex.2 (.inr ⟨D.surfaceComplexity_levelSurface hor hS hr, ?_⟩)
  have hfin := (hS.finite_rims hor).subset (sep_subset _ (¬ · ⊆ P))
  exact (ncard_le_ncard (D.rims_outside_subset hr hthin) (hfin.image _)).trans
    (ncard_image_le hfin)

/-- **The rim circles of a level no better than its surface** are inside the part as those under
them are. -/
theorem levelRim_subset_iff
    (hmin : cuspComplexity P S ≤ cuspComplexity P (D.levelSurface r))
    {R : Set M} (hR : R ∈ rims S) (hr3 : |r| < 3) :
    (fun s : S => (D.levelHomeomorph hr3 s : M)) '' (Subtype.val ⁻¹' R) ⊆ P ↔ R ⊆ P := by
  refine ⟨fun h => by_contra fun hRP => ?_, fun h => ?_⟩
  · have hfin := (hS.finite_rims hor).subset (sep_subset _ (¬ · ⊆ P))
    have hle : rimsOutside P S ≤ rimsOutside P (D.levelSurface r) := by
      rcases Prod.Lex.toLex_le_toLex.1 hmin with h' | h'
      · exact absurd h' (D.surfaceComplexity_levelSurface hor hS hr).le.not_gt
      · exact h'.2
    have heq := eq_of_subset_of_ncard_le (D.rims_outside_subset hr hthin)
      ((ncard_image_le hfin).trans hle) (hfin.image _)
    exact (heq.ge (mem_image_of_mem _ ⟨hR, hRP⟩)).2 h
  · rintro _ ⟨s, hs, rfl⟩
    exact hthin R hR h s _ hs

end

end CutFrame

end Canon

end
