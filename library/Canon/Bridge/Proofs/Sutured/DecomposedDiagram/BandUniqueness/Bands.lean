/-
The rings that a decomposition lays about the core in the boundary of the cut.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness.BoundaryMotion
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness.Pieces

/-!
# The rings of a decomposition

In a decomposition along a decomposing surface the band fibres run from the curves to the rim of
the annuli on either side.  So no part of a new annulus off the core is closed off, there are no
tori, and in each new annulus the core is a continuum between the part with the sign `1` and the
part with the sign `-1`.

## Main definitions

* `Sutured.BandUniqueness.Picture`: the boundary picture of a decomposition.

## Main results

* `Sutured.BandUniqueness.Picture.exists_rings`: the rings of the new annuli.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BandUniqueness

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}

open SuturedManifold

/-- The boundary picture of a decomposition along `S`, without the smooth structure. -/
structure Picture (S : DecomposingSurface γ) (γ' : SuturedManifold o') where
  /-- The map onto the cut. -/
  toFun : M' → M
  isEmbedding : IsEmbedding toFun
  range_eq : range toFun = S.cut
  /-- The band about the curves. -/
  band : ↥S.bandCurves × Icc (-1 : ℝ) 1 → M
  isEmbedding_band : IsEmbedding band
  band_zero : ∀ z, band (z, ⟨0, by norm_num⟩) = z
  mem_annuli_of_band : ∀ a, band a ∈ γ.annuli → (a.1 : M) ∈ γ.annuli
  range_band_subset : range band ⊆ toFun '' (𝓡∂ 3).boundary M'
  image_annuli_union_tori :
    toFun '' (γ'.annuli ∪ γ'.tori) = (γ.annuli ∪ γ.tori) ∩ S.cut ∪ range band
  image_sideR_eq : ∀ σ, toFun '' γ'.sideR σ =
    closure (S.part σ \ ((γ.annuli ∪ γ.tori) ∩ S.cut ∪ range band))

/-- A decomposition has a boundary picture. -/
theorem exists_picture {S : DecomposingSurface γ} {γ' : SuturedManifold o'}
    (h : S.IsDecomposition γ') :
    ∃ p : Picture S γ', ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ p.toFun ((𝓡∂ 3).interior M') ∧
      ∀ q ∈ (𝓡∂ 3).interior M', ∀ v, IsPositiveFrame o' q v →
        IsPositiveFrame o (p.toFun q) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) p.toFun q (v k) := by
  obtain ⟨f, hf, hr, hs, hpos, d, hd, hd0, hdA, hdb, hA, hp, hm⟩ := h
  refine ⟨⟨f, hf, hr, d, hd, hd0, hdA, hdb, hA, fun σ => ?_⟩, hs, hpos⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [DecomposingSurface.part, sideR_one, sideR_neg_one]
  exacts [hp, hm]

namespace Picture

variable {S : DecomposingSurface γ} {γ' : SuturedManifold o'} (p : Picture S γ')

/-- Without tori, what is left of the annuli and tori is the core, up to the band. -/
theorem remainder_union_band (hT : γ.tori = ∅) :
    (γ.annuli ∪ γ.tori) ∩ S.cut ∪ range p.band = S.bandCore ∪ range p.band := by
  rw [hT, union_empty, DecomposingSurface.bandCore, union_assoc]
  congr 1
  exact .symm <| union_eq_right.2 fun z hz =>
    ⟨(⟨z, hz⟩, ⟨0, by norm_num⟩), p.band_zero ⟨z, hz⟩⟩

theorem image_annuli (hT : γ.tori = ∅) :
    p.toFun '' (γ'.annuli ∪ γ'.tori) = S.bandCore ∪ range p.band :=
  p.image_annuli_union_tori.trans (p.remainder_union_band hT)

theorem image_sideR (hT : γ.tori = ∅) (σ : ℤˣ) :
    p.toFun '' γ'.sideR σ = closure (S.part σ \ (S.bandCore ∪ range p.band)) := by
  rw [p.image_sideR_eq, p.remainder_union_band hT]

/-- The boundary of the source as the boundary of the cut. -/
def boundaryHomeomorph : (𝓡∂ 3).boundary M' ≃ₜ S.cutBoundary :=
  (p.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (DecomposingSurface.image_boundary_eq p.isEmbedding p.range_eq))

theorem coe_boundaryHomeomorph (b : (𝓡∂ 3).boundary M') :
    (p.boundaryHomeomorph b : M) = p.toFun b :=
  rfl

theorem range_band_subset_cutBoundary : range p.band ⊆ S.cutBoundary :=
  p.range_band_subset.trans
    (DecomposingSurface.image_boundary_eq p.isEmbedding p.range_eq).subset

theorem isClosed_core_union_band : IsClosed (S.bandCore ∪ range p.band) := by
  have : CompactSpace ↥S.bandCurves := isCompact_iff_compactSpace.1
    (S.isCompact_bandCore.of_isClosed_subset
      (((S.isCompact_side 1).isClosed.inter γ.isClosed_rMinus).union
        ((S.isCompact_side (-1)).isClosed.inter γ.isClosed_rPlus)) subset_union_right)
  exact S.isCompact_bandCore.isClosed.union (isCompact_range p.isEmbedding_band.continuous).isClosed

/-- Near a point of the band curves, one real coordinate along them. -/
theorem exists_curveCoordinate (z : ↥S.bandCurves) :
    ∃ (N : Set ↥S.bandCurves) (c : ↥S.bandCurves → ℝ), IsOpen N ∧ z ∈ N ∧ ContinuousOn c N ∧
      InjOn c N := by
  obtain ⟨σ, hs, hR⟩ := S.mem_bandCurves_iff.1 z.2
  obtain ⟨x, hx⟩ := S.mem_side_iff.1 hs
  have hxb : x ∈ (𝓡∂ 2).boundary S.Surface :=
    (S.tube_mem_boundary_iff (x, -((σ : ℤ) : ℝ))).1 (hx ▸ γ.sideR_subset_boundary _ hR)
  obtain ⟨δ, ι, κ, U, -, -, -, -, -, -, -, hU, hxU, -, hκs, hκ⟩ :=
    DecomposingSurface.exists_foldedChart hxb
  have : Nonempty (S.Surface × ℝ) := ⟨(x, 0)⟩
  set q : ↥S.bandCurves → S.Surface := fun y => (invFun S.tube (y : M)).1
  have hqeq : ∀ y : ↥S.bandCurves, (y : M) ∈ S.side σ →
      S.tube (q y, -((σ : ℤ) : ℝ)) = y ∧ q y ∈ (𝓡∂ 2).boundary S.Surface := by
    intro y hy
    obtain ⟨b, hb⟩ := S.mem_side_iff.1 hy
    have hq : q y = b := by
      simp only [q, ← hb, leftInverse_invFun S.injective_tube _]
    refine ⟨by rw [hq, hb], hq ▸ (S.tube_mem_boundary_iff (b, -((σ : ℤ) : ℝ))).1 ?_⟩
    rw [hb]
    obtain ⟨τ, -, hτ⟩ := S.mem_bandCurves_iff.1 y.2
    exact γ.sideR_subset_boundary _ hτ
  have hnot : (z : M) ∉ S.side (-σ) := fun h =>
    eq_empty_iff_forall_notMem.1 (S.side_inter_side_eq_empty σ) _ ⟨hs, h⟩
  set V : Set M := (S.side (-σ))ᶜ ∩ S.tube '' U ×ˢ univ
  have hV : IsOpen V := (S.isCompact_side (-σ)).isClosed.isOpen_compl.inter
    (S.isOpenEmbedding_tube.isOpenMap _ (hU.prod isOpen_univ))
  have hmem : ∀ y : ↥S.bandCurves, (y : M) ∈ V → (y : M) ∈ S.side σ ∧ q y ∈ U := by
    intro y ⟨hy, w, hw, hwy⟩
    obtain ⟨τ, hτ, -⟩ := S.mem_bandCurves_iff.1 y.2
    have hτσ : τ = σ := by_contra fun h => hy (Int.units_ne_iff_eq_neg.1 h ▸ hτ)
    refine ⟨hτσ ▸ hτ, ?_⟩
    simp only [q, ← hwy, leftInverse_invFun S.injective_tube _]
    exact hw.1
  refine ⟨Subtype.val ⁻¹' V, κ ∘ q, hV.preimage continuous_subtype_val,
    ⟨hnot, (x, -((σ : ℤ) : ℝ)), ⟨hxU, mem_univ _⟩, hx⟩, ?_, ?_⟩
  · have hinv := (Manifold.contMDiffOn_invFun_of_isOpenEmbedding S.isOpenEmbedding_tube
      S.isDecomposingTube.1 S.isDecomposingTube.2.2.1).continuousOn
    refine hκs.continuousOn.comp (continuous_fst.comp_continuousOn
      (hinv.comp continuous_subtype_val.continuousOn fun y hy => ?_)) fun y hy => (hmem y hy).2
    obtain ⟨w, -, hwy⟩ := hy.2
    exact ⟨w, hwy⟩
  · intro y hy y' hy' he
    have he' : κ (q y) = κ (q y') := he
    have h1 := hκ _ (hmem y hy).2 (hqeq y (hmem y hy).1).2
    have h2 := hκ _ (hmem y' hy').2 (hqeq y' (hmem y' hy').1).2
    refine Subtype.ext ?_
    rw [← (hqeq y (hmem y hy).1).1, ← (hqeq y' (hmem y' hy').1).1, ← h1, ← h2, he']

/-- Off the annuli the band fibres end on the rim of core and band. -/
theorem band_end_mem_closure {z : ↥S.bandCurves} (hz : (z : M) ∉ γ.annuli) {e : Icc (-1 : ℝ) 1}
    (he : (e : ℝ) = 1 ∨ (e : ℝ) = -1) :
    p.band (z, e) ∈ closure (S.cutBoundary \ (S.bandCore ∪ range p.band)) := by
  set y := p.band (z, e) with hy
  by_contra hcl
  have hyB : y ∈ S.cutBoundary := p.range_band_subset_cutBoundary (mem_range_self _)
  have hyA : y ∉ S.bandCore := by
    rintro (h | h)
    · exact hz (p.mem_annuli_of_band _ h.1)
    · have h' := p.isEmbedding_band.injective (p.band_zero ⟨y, h⟩ : p.band _ = p.band (z, e))
      have h0 : (e : ℝ) = 0 := (congrArg (fun a => (a.2 : ℝ)) h').symm
      rcases he with he | he <;> rw [he] at h0 <;> norm_num at h0
  set O : Set M := (closure (S.cutBoundary \ (S.bandCore ∪ range p.band)))ᶜ ∩ S.bandCoreᶜ
  have hO : IsOpen O :=
    isClosed_closure.isOpen_compl.inter S.isCompact_bandCore.isClosed.isOpen_compl
  have hOband : O ∩ S.cutBoundary ⊆ range p.band := fun w hw => by
    by_contra h
    exact hw.1.1 (subset_closure ⟨hw.2, fun h' => h'.elim hw.1.2 h⟩)
  obtain ⟨N, c, hN, hzN, hc, hci⟩ := exists_curveCoordinate z
  set D := p.isEmbedding_band.toHomeomorph
  let b := (p.boundaryHomeomorph.symm ⟨y, hyB⟩)
  let ch := chartAt (EuclideanSpace ℝ (Fin 2)) b
  let g : EuclideanSpace ℝ (Fin 2) → M := fun v => p.toFun (ch.symm v)
  have hgy : g (ch b) = y := by
    show p.toFun (ch.symm (ch b)) = y
    rw [ch.left_inv (mem_chart_source _ b), ← p.coe_boundaryHomeomorph,
      p.boundaryHomeomorph.apply_symm_apply]
  have hgc : ContinuousOn g ch.target :=
    p.isEmbedding.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ch.continuousOn_symm)
  have hgB : ∀ v, g v ∈ S.cutBoundary := fun v => (p.boundaryHomeomorph (ch.symm v)).2
  set V₀ := ch.target ∩ g ⁻¹' O
  have hV₀ : IsOpen V₀ := hgc.isOpen_inter_preimage ch.open_target hO
  classical
  let r : EuclideanSpace ℝ (Fin 2) → ↥S.bandCurves × Icc (-1 : ℝ) 1 := fun v =>
    if h : g v ∈ range p.band then D.symm ⟨g v, h⟩ else (z, e)
  have hr : ∀ v ∈ V₀, p.band (r v) = g v := fun v hv => by
    have h := hOband ⟨hv.2, hgB v⟩
    simp only [r, dif_pos h]
    exact congrArg Subtype.val (D.apply_symm_apply ⟨g v, h⟩)
  have hrc : ContinuousOn r V₀ := p.isEmbedding_band.isInducing.continuousOn_iff.2
    ((hgc.mono inter_subset_left).congr hr)
  set V := V₀ ∩ r ⁻¹' (N ×ˢ univ)
  have hV : IsOpen V := hrc.isOpen_inter_preimage hV₀ (hN.prod isOpen_univ)
  have hbV₀ : ch b ∈ V₀ := ⟨ch.map_source (mem_chart_source _ b), show g (ch b) ∈ O by
    rw [hgy]
    exact ⟨hcl, hyA⟩⟩
  have hrb : r (ch b) = (z, e) := p.isEmbedding_band.injective (by rw [hr _ hbV₀, hgy])
  have hbV : ch b ∈ V := ⟨hbV₀, by rw [mem_preimage, hrb]; exact ⟨hzN, mem_univ _⟩⟩
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; simp)
  let f : ℝ × ℝ → ℝ × ℝ := fun v => (c (r (E.symm v)).1, (r (E.symm v)).2)
  have hW : IsOpen (E.symm ⁻¹' V) := hV.preimage E.symm.continuous
  have hfc : ContinuousOn f (E.symm ⁻¹' V) := by
    have h1 : ContinuousOn (fun v => r (E.symm v)) (E.symm ⁻¹' V) :=
      (hrc.mono inter_subset_left).comp E.symm.continuous.continuousOn fun v hv => hv
    exact (hc.comp (continuous_fst.comp_continuousOn h1) fun v hv => hv.2.1).prodMk
      (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn h1))
  have hfi : InjOn f (E.symm ⁻¹' V) := by
    intro v hv w hw hvw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    have he' : r (E.symm v) = r (E.symm w) := Prod.ext (hci hv.2.1 hw.2.1 h1) (Subtype.ext h2)
    have hg := congrArg p.band he'
    rw [hr _ hv.1, hr _ hw.1] at hg
    have hch : ch.symm (E.symm v) = ch.symm (E.symm w) :=
      Subtype.ext (p.isEmbedding.injective hg)
    exact E.symm.injective (ch.symm.injOn hv.1.1 hw.1.1 hch)
  have himg := Port.isOpen_image_of_continuousOn_injOn hW hfc hfi
  have hmem : f (E (ch b)) ∈ f '' (E.symm ⁻¹' V) :=
    mem_image_of_mem f (by rw [mem_preimage, E.symm_apply_apply]; exact hbV)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 himg _ hmem
  have hfb : f (E (ch b)) = (c z, (e : ℝ)) := by simp [f, hrb]
  rw [hfb] at hball
  obtain ⟨v, -, hv⟩ := hball (show ((c z, (e : ℝ) + e * (δ / 2)) : ℝ × ℝ) ∈ _ by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul]
    have : |(e : ℝ)| = 1 := by rcases he with he | he <;> rw [he] <;> norm_num
    rw [this, one_mul, abs_of_pos (half_pos hδ)]
    exact max_lt hδ (half_lt_self hδ))
  have hlim := (r (E.symm v)).2.2
  rw [show ((r (E.symm v)).2 : ℝ) = (e : ℝ) + e * (δ / 2) from congrArg Prod.snd hv] at hlim
  rcases he with he | he <;> rw [he] at hlim <;> linarith [hlim.1, hlim.2]

/-- A nonempty set of the boundary of the cut that is open there and closed off the core leaves
core and band. -/
theorem inter_compl_nonempty (hT : γ.tori = ∅) {W : Set M} (hW : W ⊆ S.cutBoundary \ S.bandCore)
    (hne : W.Nonempty) (hWo : ∀ y ∈ W, W ∈ 𝓝[S.cutBoundary] y)
    (hWc : closure W ⊆ W ∪ S.bandCore) :
    (W ∩ (S.cutBoundary \ (S.bandCore ∪ range p.band))).Nonempty := by
  by_contra hcon
  have hWC : W ⊆ range p.band := fun y hy => by
    by_contra h
    exact hcon ⟨y, hy, (hW hy).1, fun h' => h'.elim (hW hy).2 h⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨⟨z, s⟩, rfl⟩ := hWC hy
  obtain ⟨O, hO, hOW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hWo _ hy)
  have hpre : (fun z' => p.band (z', s)) ⁻¹' O ∈ 𝓝 z :=
    (p.isEmbedding_band.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds hO
  rw [nhds_subtype_eq_comap, mem_comap] at hpre
  obtain ⟨T, hT', hTsub⟩ := hpre
  obtain ⟨z', hz'T, hz', hz'A⟩ := mem_closure_iff_nhds.1 (S.bandCurves_subset_closure hT z.2) T hT'
  set w : ↥S.bandCurves := ⟨z', hz'⟩
  have hwW : p.band (w, s) ∈ W :=
    hOW ⟨hTsub hz'T, p.range_band_subset_cutBoundary (mem_range_self _)⟩
  have hoff : ∀ u : Icc (-1 : ℝ) 1, (u : ℝ) ≠ 0 → p.band (w, u) ∉ S.bandCore := by
    rintro u hu (h | h)
    · exact hz'A (p.mem_annuli_of_band _ h.1)
    · exact hu (congrArg (fun a => (a.2 : ℝ))
        (p.isEmbedding_band.injective (p.band_zero ⟨_, h⟩ : p.band _ = p.band (w, u)))).symm
  have hs0 : (s : ℝ) ≠ 0 := fun h => (hW hwW).2 (by
    rw [show s = ⟨0, by norm_num⟩ from Subtype.ext h, p.band_zero]
    exact Or.inr hz')
  obtain ⟨e, he, hpos⟩ : ∃ e : Icc (-1 : ℝ) 1, ((e : ℝ) = 1 ∨ (e : ℝ) = -1) ∧
      0 < (e : ℝ) * s := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact ⟨⟨-1, by norm_num⟩, Or.inr rfl, by
        show (0 : ℝ) < -1 * s
        linarith⟩
    · exact ⟨⟨1, by norm_num⟩, Or.inl rfl, by
        show (0 : ℝ) < 1 * s
        linarith⟩
  set F := (fun u => p.band (w, u)) '' {u : Icc (-1 : ℝ) 1 | 0 < (e : ℝ) * u}
  have hFp : IsPreconnected F := by
    refine IsPreconnected.image ?_ _ (p.isEmbedding_band.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : Subtype.val '' {u : Icc (-1 : ℝ) 1 | 0 < (e : ℝ) * u} =
        Icc (-1 : ℝ) 1 ∩ {u | 0 < (e : ℝ) * u} := by
      ext u
      simp [and_comm]
    rw [this]
    exact ((convex_Icc _ _).inter (convex_halfSpace_gt (IsLinearMap.mk
      (fun a b => mul_add (e : ℝ) a b) fun k a => by simp [mul_left_comm]) 0)).isPreconnected
  have hFoff : ∀ v ∈ F, v ∈ S.cutBoundary ∧ v ∉ S.bandCore := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨p.range_band_subset_cutBoundary (mem_range_self _),
      hoff u (right_ne_zero_of_mul (ne_of_gt hu))⟩
  have hend : p.band (w, e) ∈ W := by
    by_contra hne'
    have hFe : p.band (w, e) ∈ F := ⟨e, by
      show 0 < (e : ℝ) * e
      rcases he with he | he <;> rw [he] <;> norm_num, rfl⟩
    have hsF : p.band (w, s) ∈ F := ⟨s, hpos, rfl⟩
    obtain ⟨v, hvF, hv, hv'⟩ := isPreconnected_closed_iff.1 hFp (closure W)
      (closure (S.cutBoundary \ W)) isClosed_closure isClosed_closure
      (fun v hv => (em (v ∈ W)).imp (fun h => subset_closure h)
        fun h => subset_closure ⟨(hFoff v hv).1, h⟩)
      ⟨_, hsF, subset_closure hwW⟩ ⟨_, hFe, subset_closure ⟨(hFoff _ hFe).1, hne'⟩⟩
    have hvW : v ∈ W := (hWc hv).resolve_right (hFoff v hvF).2
    obtain ⟨O', hO', hO'W⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hWo v hvW)
    obtain ⟨u, hu, huB, huW⟩ := mem_closure_iff_nhds.1 hv' O' hO'
    exact huW (hO'W ⟨hu, huB⟩)
  obtain ⟨O', hO', hO'W⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hWo _ hend)
  obtain ⟨u, hu, huB, huC⟩ :=
    mem_closure_iff_nhds.1 (p.band_end_mem_closure (z := w) hz'A he) O' hO'
  exact hcon ⟨u, hO'W ⟨hu, huB⟩, huB, huC⟩

include p in
/-- A decomposition has no tori. -/
theorem tori_eq_empty (hT : γ.tori = ∅) : γ'.tori = ∅ := by
  by_contra hne
  set Z := p.toFun '' γ'.tori
  set R := p.toFun '' (γ'.sideR 1 ∪ γ'.sideR (-1) ∪ γ'.annuli)
  have hB := DecomposingSurface.image_boundary_eq p.isEmbedding p.range_eq
  have htb : γ'.tori ⊆ (𝓡∂ 3).boundary M' := by
    rw [γ'.boundary_eq]
    exact fun x hx => .inl (.inr hx)
  have hZ : IsClosed Z := (γ'.isClosed_tori.isCompact.image p.isEmbedding.continuous).isClosed
  have hR : IsClosed R := ((((γ'.isClosed_sideR 1).union (γ'.isClosed_sideR (-1))).union
    isClosed_annuli').isCompact.image p.isEmbedding.continuous).isClosed
  have hd : Disjoint Z R := disjoint_left.2 fun y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ => by
    obtain rfl := p.isEmbedding.injective (hay.trans hby.symm)
    rcases hb with (hb | hb) | hb
    · exact disjoint_left.1 γ'.disjoint_tori ha (Or.inl (by rwa [sideR_one] at hb))
    · exact disjoint_left.1 γ'.disjoint_tori ha (Or.inr (by rwa [sideR_neg_one] at hb))
    · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hb
      exact disjoint_left.1 (γ'.disjoint_tori_collar i) ha ⟨q, hq⟩
  have hcov : S.cutBoundary ⊆ Z ∪ R := by
    rw [← hB, γ'.boundary_eq]
    rintro _ ⟨a, ((ha | ha) | ha) | ha, rfl⟩
    · exact Or.inr ⟨a, Or.inl (Or.inl (by rwa [sideR_one])), rfl⟩
    · exact Or.inr ⟨a, Or.inl (Or.inr (by rwa [sideR_neg_one])), rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 ha
      exact Or.inr ⟨_, Or.inr (mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, rfl⟩), rfl⟩
  have hZC : Z ⊆ S.bandCore ∪ range p.band :=
    (image_mono subset_union_right).trans (p.image_annuli hT).subset
  have hZo : ∀ y ∈ Z, Z ∈ 𝓝[S.cutBoundary] y := fun y hy =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Rᶜ, hR.isOpen_compl.mem_nhds
      (disjoint_left.1 hd hy), fun w hw => (hcov hw.2).resolve_right hw.1⟩
  have hZB : Z ⊆ S.cutBoundary := hB ▸ image_mono htb
  have hnotC : (Z \ S.bandCore).Nonempty := by
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hne
    by_cases hay : p.toFun a ∈ S.bandCore
    swap
    · exact ⟨_, mem_image_of_mem _ ha, hay⟩
    have hdiff : S.bandCore \ (Z ∩ S.bandCore) = S.bandCore ∩ R := by
      ext w
      constructor
      · rintro ⟨hw, hw'⟩
        exact ⟨hw, (hcov (S.bandCore_subset_cutBoundary hw)).resolve_left fun h => hw' ⟨h, hw⟩⟩
      · rintro ⟨hw, hw'⟩
        exact ⟨hw, fun h => disjoint_left.1 hd h.1 hw'⟩
    obtain ⟨x, ⟨hxZ, -⟩, hx⟩ := S.inter_closure_part_nonempty hT inter_subset_right
      (hZ.inter S.isCompact_bandCore.isClosed)
      (hdiff ▸ S.isCompact_bandCore.isClosed.inter hR) ⟨_, mem_image_of_mem _ ha, hay⟩ 1
    obtain ⟨O, hO, hOZ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hZo x hxZ)
    obtain ⟨w, hwO, hw⟩ := mem_closure_iff_nhds.1 hx O hO
    exact ⟨w, hOZ ⟨hwO, S.part_subset_cutBoundary 1 hw.1⟩, hw.2⟩
  obtain ⟨w, hw, -, hw'⟩ := p.inter_compl_nonempty hT
    (W := Z \ S.bandCore) (fun y hy => ⟨hZB hy.1, hy.2⟩) hnotC
    (fun y hy => inter_mem (hZo y hy.1) (mem_nhdsWithin_of_mem_nhds
      (S.isCompact_bandCore.isClosed.isOpen_compl.mem_nhds hy.2)))
    fun y hy => (em (y ∈ S.bandCore)).elim Or.inr fun h =>
      Or.inl ⟨closure_minimal sdiff_subset hZ hy, h⟩
  exact hw' (hZC hw.1)

/-- The polar coordinates of the punctured plane. -/
def polar : OpenPartialHomeomorph ℂ (Circle × ℝ) where
  toFun z := (Jordan.dir z, Real.log ‖z‖)
  invFun q := (Real.exp q.2 : ℂ) * q.1
  source := {0}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') q.1.coe_ne_zero
  left_inv' z hz := by
    rw [Real.exp_log (norm_pos_iff.2 hz), Jordan.norm_mul_dir hz]
  right_inv' q _ := by
    rw [Jordan.dir_ofReal_mul (Real.exp_pos _), Jordan.norm_ofReal_mul_circle (Real.exp_pos _).le,
      Real.log_exp]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := Jordan.continuousOn_dir.prodMk
    (Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz =>
      norm_ne_zero_iff.2 hz)
  continuousOn_invFun := by fun_prop

/-- The punctured plane about the new annulus `i`, read in the boundary of the cut. -/
def plane (i : Fin γ'.numAnnuli) : OpenPartialHomeomorph ℂ S.cutBoundary :=
  polar.trans ((p.boundaryHomeomorph.isOpenEmbedding.comp
    (γ'.isOpenEmbedding_collarToBoundary i)).toOpenPartialHomeomorph _)

theorem plane_apply (i : Fin γ'.numAnnuli) (z : ℂ) :
    (p.plane i z : M) = p.toFun (γ'.collar i (Jordan.dir z, Real.log ‖z‖)) :=
  rfl

theorem plane_source (i : Fin γ'.numAnnuli) : (p.plane i).source = {0}ᶜ := by
  simp [plane, polar]

theorem plane_target (i : Fin γ'.numAnnuli) {y : S.cutBoundary} (hy : y ∈ (p.plane i).target) :
    ∃ q, (y : M) = p.toFun (γ'.collar i q) := by
  refine ⟨_, ((congrArg Subtype.val ((p.plane i).right_inv hy)).symm).trans (p.plane_apply i _)⟩

theorem mem_annuli_collar_iff (i : Fin γ'.numAnnuli) (q : Circle × ℝ) :
    γ'.collar i q ∈ γ'.annuli ↔ q.2 ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, q, h, rfl⟩⟩
  obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (γ'.collar_disjoint hne) ⟨q', rfl⟩ ⟨q, he.symm⟩
  exact (γ'.collar_isEmbedding j).injective he ▸ hq'

theorem log_mem_iff {z : ℂ} (hz : z ≠ 0) : Real.log ‖z‖ ∈ Icc (-1 : ℝ) 1 ↔ z ∈ ring := by
  have h := norm_pos_iff.2 hz
  rw [ring, mem_Icc, Real.le_log_iff_exp_le h, Real.log_le_iff_le_exp h, Set.mem_sdiff,
    mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]

theorem rings_image_eq (hT : γ.tori = ∅) :
    (⋃ i, Subtype.val '' (p.plane i '' ring)) = S.bandCore ∪ range p.band := by
  rw [← p.image_annuli hT, p.tori_eq_empty hT, union_empty, SuturedManifold.annuli, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image, image_image]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (log_mem_iff (ring_subset hz)).2 hz, (p.plane_apply i z).symm⟩
  · rintro _ ⟨⟨u, t⟩, ht, rfl⟩
    have hz : (Real.exp t : ℂ) * u ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') u.coe_ne_zero
    have he : Jordan.dir ((Real.exp t : ℂ) * u) = u ∧ Real.log ‖(Real.exp t : ℂ) * u‖ = t :=
      ⟨Jordan.dir_ofReal_mul (Real.exp_pos _) u, by
        rw [Jordan.norm_ofReal_mul_circle (Real.exp_pos _).le, Real.log_exp]⟩
    refine ⟨(Real.exp t : ℂ) * u, (log_mem_iff hz).1 (by rwa [he.2]), ?_⟩
    exact (p.plane_apply i _).trans (by rw [he.1, he.2])

/-- The signs of the two parts off the core, on the boundary of the cut. -/
def _root_.Sutured.DecomposingSurface.signPart (S : DecomposingSurface γ) (σ : ℤˣ) :
    Set S.cutBoundary :=
  Subtype.val ⁻¹' (S.part σ \ S.bandCore)

theorem disjoint_signPart : Disjoint (S.signPart 1) (S.signPart (-1)) :=
  disjoint_left.2 fun _ h h' => h.2 <| Or.inr <| (S.part_inter_part 1).subset ⟨h.1, h'.1⟩

theorem isOpen_signPart (hT : γ.tori = ∅) (σ : ℤˣ) : IsOpen (S.signPart σ) := by
  have he : S.signPart σ = Subtype.val ⁻¹' (S.bandCore ∪ S.part (-σ))ᶜ := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨h, hn⟩ (h' | h')
      · exact hn h'
      · exact hn (Or.inr ((S.part_inter_part σ).subset ⟨h, h'⟩))
    · intro h
      obtain ⟨hn, hm⟩ := not_or.1 (show ¬ (y ∈ S.bandCore ∨ y ∈ S.part (-σ)) from h)
      rcases S.cutBoundary_cover hT hy with h' | ⟨τ, h'⟩
      · exact absurd h' hn
      · exact ⟨(by_contra fun h'' => hm (Int.units_ne_iff_eq_neg.1
          (fun e : τ = σ => h'' (e ▸ h')) ▸ h') : y ∈ S.part σ), hn⟩
  rw [he]
  exact ((S.isCompact_bandCore.isClosed.union (S.isClosed_part (-σ))).isOpen_compl).preimage
    continuous_subtype_val

/-- **The rings of a decomposition.** -/
theorem exists_rings (hT : γ.tori = ∅) :
    ∃ R : Rings (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) S.signPart,
      Subtype.val '' R.rings = S.bandCore ∪ range p.band := by
  set Z : Set S.cutBoundary := Subtype.val ⁻¹' S.bandCore
  have hnT := p.tori_eq_empty hT
  have hsrc : ∀ {i} {z : ℂ}, z ≠ 0 → z ∈ (p.plane i).source := fun {i z} hz => by
    rw [p.plane_source]
    exact hz
  have hdisj : Pairwise fun i j => Disjoint (p.plane i).target (p.plane j).target :=
    fun i j hij => disjoint_left.2 fun y hi hj => by
      obtain ⟨q, hq⟩ := p.plane_target i hi
      obtain ⟨q', hq'⟩ := p.plane_target j hj
      exact disjoint_left.1 (γ'.collar_disjoint hij) ⟨q, rfl⟩
        ⟨q', p.isEmbedding.injective (hq'.symm.trans hq)⟩
  have hcover : Z ⊆ ⋃ i, p.plane i '' ring := fun y hy => by
    obtain ⟨i, y', hy', he⟩ := mem_iUnion.1 ((p.rings_image_eq hT).superset (Or.inl hy))
    exact mem_iUnion.2 ⟨i, Subtype.ext he ▸ hy'⟩
  have hKring : ∀ i, {0}ᶜ ∩ p.plane i ⁻¹' Z ⊆ ring := fun i z ⟨hz, hzZ⟩ => by
    obtain ⟨a, ha, he⟩ := (p.image_annuli hT).superset (Or.inl hzZ)
    rw [hnT, union_empty] at ha
    rw [p.plane_apply] at he
    exact (log_mem_iff hz).1 ((mem_annuli_collar_iff i _).1 (p.isEmbedding.injective he ▸ ha))
  have hKc : ∀ i, IsCompact ({0}ᶜ ∩ p.plane i ⁻¹' Z) := fun i => by
    have he : {0}ᶜ ∩ p.plane i ⁻¹' Z = ring ∩ p.plane i ⁻¹' Z :=
      subset_antisymm (fun z hz => ⟨hKring i hz, hz.2⟩) fun z hz => ⟨ring_subset hz.1, hz.2⟩
    rw [he]
    exact isCompact_ring.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      ((p.plane i).continuousOn.mono fun z hz => hsrc (ring_subset hz)) isCompact_ring.isClosed
      (S.isCompact_bandCore.isClosed.preimage continuous_subtype_val)) inter_subset_left
  have key : ∀ i, (0 : ℂ) ∈ Jordan.inside ({0}ᶜ ∩ p.plane i ⁻¹' Z) ∧
      IsPreconnected (Jordan.inside ({0}ᶜ ∩ p.plane i ⁻¹' Z)) ∧
      (∀ z ∈ Jordan.inside ({0}ᶜ ∩ p.plane i ⁻¹' Z), z ≠ 0 → p.plane i z ∈ S.signPart (-1)) ∧
      ∀ z ∈ Jordan.outside ({0}ᶜ ∩ p.plane i ⁻¹' Z), p.plane i z ∈ S.signPart 1 := by
    intro i
    set K := {0}ᶜ ∩ p.plane i ⁻¹' Z
    have hK : IsCompact K := hKc i
    have hr : 0 < Real.exp (-1) := Real.exp_pos _
    have hball : Metric.ball (0 : ℂ) (Real.exp (-1)) ⊆ Kᶜ := fun w hw h => (hKring i h).2 hw
    have hext : (Metric.closedBall (0 : ℂ) (Real.exp 1))ᶜ ⊆ Jordan.outside K :=
      Jordan.compl_closedBall_subset_outside ((hKring i).trans sdiff_subset)
    have hoff : ∀ z ∈ Kᶜ, z ≠ 0 → p.plane i z ∉ Z := fun z hz hz0 h => hz ⟨hz0, h⟩
    -- beyond the ring the sign is that of the end
    have hbeyond : ∀ (σ : ℤˣ) (z : ℂ), z ≠ 0 → 1 < ((σ : ℤ) : ℝ) * Real.log ‖z‖ →
        p.plane i z ∈ S.signPart σ := by
      intro σ z hz0 ht
      have hna : γ'.collar i (Jordan.dir z, Real.log ‖z‖) ∉ γ'.annuli := fun h => by
        have h' := (mem_annuli_collar_iff i _).1 h
        rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at ht <;>
          linarith [h'.1, h'.2]
      refine ⟨?_, fun h => ?_⟩
      · refine closure_minimal sdiff_subset (S.isClosed_part σ) ((p.image_sideR hT σ).subset ?_)
        rw [p.plane_apply]
        exact mem_image_of_mem _ ((γ'.collar_mem_sideR_iff σ i _).2 ht.le)
      · obtain ⟨a, ha, he⟩ := (p.image_annuli hT).superset (Or.inl h)
        rw [hnT, union_empty] at ha
        rw [p.plane_apply] at he
        exact hna (p.isEmbedding.injective he ▸ ha)
    have hpos : ∀ z, z ∉ Metric.closedBall (0 : ℂ) (Real.exp 1) →
        z ≠ 0 ∧ p.plane i z ∈ S.signPart 1 := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
      refine ⟨hz0, hbeyond 1 z hz0 ?_⟩
      push_cast
      rw [one_mul, Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz0)]
      exact hz
    have hneg : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)), z ≠ 0 →
        p.plane i z ∈ S.signPart (-1) := fun z hz hz0 => by
      refine hbeyond (-1) z hz0 ?_
      push_cast
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
      linarith
    -- a connected set off the core has one sign
    have hmono : ∀ T : Set ℂ, IsPreconnected T → T ⊆ Kᶜ → (∀ z ∈ T, z ≠ 0) → ∀ σ,
        (∃ z ∈ T, p.plane i z ∈ S.signPart σ) → ∀ z ∈ T, p.plane i z ∈ S.signPart σ := by
      intro T hT' hTK hT0 σ ⟨a, ha, haσ⟩ z hz
      have him : IsPreconnected (p.plane i '' T) :=
        hT'.image _ ((p.plane i).continuousOn.mono fun w hw => hsrc (hT0 w hw))
      refine him.subset_left_of_subset_union (isOpen_signPart hT σ) (isOpen_signPart hT (-σ))
        ?_ ?_ ⟨_, mem_image_of_mem _ ha, haσ⟩ (mem_image_of_mem _ hz)
      · rcases Int.units_eq_one_or σ with rfl | rfl
        · exact disjoint_signPart
        · rw [neg_neg]
          exact disjoint_signPart.symm
      · rintro _ ⟨w, hw, rfl⟩
        have hn := hoff w (hTK hw) (hT0 w hw)
        obtain ⟨τ, hτ⟩ := (S.cutBoundary_cover hT (p.plane i w).2).resolve_left hn
        by_cases h : τ = σ
        · exact Or.inl ⟨h ▸ hτ, hn⟩
        · exact Or.inr ⟨Int.units_ne_iff_eq_neg.1 h ▸ hτ, hn⟩
    obtain ⟨u, hu⟩ := Jordan.nonempty_compl_closedBall (0 : ℂ) (Real.exp 1)
    have hw : ((Real.exp (-1) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hw0 : ((Real.exp (-1) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h0K : (0 : ℂ) ∉ K := fun h => h.1 rfl
    -- the origin is inside
    have h0 : (0 : ℂ) ∈ Jordan.inside K := by
      refine (Jordan.mem_inside_or_mem_outside h0K).resolve_right fun h => ?_
      have hsub : Metric.ball (0 : ℂ) (Real.exp (-1)) ⊆ Jordan.outside K :=
        ((convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hr) hball).trans (Jordan.connectedComponentIn_subset_outside h)
      exact disjoint_left.1 disjoint_signPart
        (hmono _ (SurfaceHomogeneous.isPreconnected_diff_singleton
          (Jordan.isOpen_outside hK.isClosed) (Jordan.isPreconnected_outside hK) 0)
          (sdiff_subset.trans Jordan.outside_subset_compl) (fun z hz => hz.2) 1
          ⟨u, ⟨hext hu, (hpos u hu).1⟩, (hpos u hu).2⟩ _ ⟨hsub hw, hw0⟩)
        (hneg _ hw hw0)
    -- no component is closed off in the ring
    have hIeq : Jordan.inside K = connectedComponentIn Kᶜ 0 := by
      refine subset_antisymm (fun a ha => ?_) (Jordan.connectedComponentIn_subset_inside h0)
      by_contra hne
      set Q := connectedComponentIn Kᶜ a
      have ha' : a ∈ Q := mem_connectedComponentIn ha.1
      have hQo : IsOpen Q := hK.isClosed.isOpen_compl.connectedComponentIn
      have hQball : ∀ z ∈ Q, z ∉ Metric.ball (0 : ℂ) (Real.exp (-1)) := fun z hz hzb => hne (by
        rw [connectedComponentIn_eq
          ((convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hr) hball hzb), ← connectedComponentIn_eq hz]
        exact ha')
      have hQring : Q ⊆ ring := fun z hz => by
        refine ⟨by_contra fun h => ?_, hQball z hz⟩
        exact disjoint_left.1 (Jordan.disjoint_inside_outside K)
          (Jordan.connectedComponentIn_subset_inside ha hz) (hext h)
      have hQK : ∀ z ∈ Q, z ∉ K := fun z hz => connectedComponentIn_subset _ _ hz
      set W : Set M := (fun z => (p.plane i z : M)) '' Q
      have hcont : ContinuousOn (fun z => (p.plane i z : M)) ring :=
        continuous_subtype_val.comp_continuousOn
          ((p.plane i).continuousOn.mono fun z hz => hsrc (ring_subset hz))
      refine (p.inter_compl_nonempty hT (W := W)
        (fun v ⟨z, hz, hzv⟩ => hzv ▸ ⟨(p.plane i z).2,
          hoff z (hQK z hz) (ring_subset (hQring hz))⟩) ⟨_, mem_image_of_mem _ ha'⟩ ?_ ?_).elim
        fun v hv => ?_
      · rintro _ ⟨z, hz, rfl⟩
        have ho : IsOpen (p.plane i '' Q) := (p.plane i).isOpen_image_of_subset_source hQo
          fun w hw => hsrc (ring_subset (hQring hw))
        obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 ho
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨O, hO.mem_nhds ?_, fun v hv => ?_⟩
        · exact hOe.ge (mem_image_of_mem _ hz)
        · obtain ⟨w, hw, he⟩ := hOe.le (show (⟨v, hv.2⟩ : S.cutBoundary) ∈ _ from hv.1)
          exact ⟨w, hw, congrArg Subtype.val he⟩
      · have hcl : closure Q ⊆ ring := closure_minimal hQring isCompact_ring.isClosed
        intro v hv
        obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure)
          ((isCompact_ring.of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
            (hcont.mono hcl)).isClosed hv
        exact ((Jordan.closure_connectedComponentIn_compl_subset hK.isClosed a hz).imp
          (mem_image_of_mem _) fun h => h.2)
      · obtain ⟨⟨z, hz, rfl⟩, -, hv⟩ := hv
        exact hv ((p.rings_image_eq hT).subset
          (mem_iUnion.2 ⟨i, _, mem_image_of_mem _ (hQring hz), rfl⟩))
    have hIc : IsPreconnected (Jordan.inside K) := hIeq ▸ isPreconnected_connectedComponentIn
    refine ⟨h0, hIc, fun z hz hz0 => ?_, ?_⟩
    · refine hmono (Jordan.inside K \ {0}) (SurfaceHomogeneous.isPreconnected_diff_singleton
        (Jordan.isOpen_inside hK.isClosed) hIc 0) (sdiff_subset.trans Jordan.inside_subset_compl)
        (fun w hw => hw.2) (-1) ⟨_, ⟨?_, hw0⟩, hneg _ hw hw0⟩ z ⟨hz, hz0⟩
      rw [hIeq]
      exact (convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hr) hball hw
    · refine hmono _ (Jordan.isPreconnected_outside hK) Jordan.outside_subset_compl
        (fun w hw h => ?_) 1 ⟨u, hext hu, (hpos u hu).2⟩
      exact disjoint_left.1 (Jordan.disjoint_inside_outside K) h0 (h ▸ hw)
  have hpre : ∀ i, IsPreconnected ({0}ᶜ ∩ p.plane i ⁻¹' Z) := by
    intro i
    set K := {0}ᶜ ∩ p.plane i ⁻¹' Z
    obtain ⟨h0, hIc, hinner, houter⟩ := key i
    refine Jordan.isPreconnected_of_two_sided (hKc i) h0 hIc fun Q hQK hQc hQo hne => ?_
    have hcont : ∀ j, ContinuousOn (fun z => (p.plane j z : M)) {0}ᶜ := fun j =>
      continuous_subtype_val.comp_continuousOn ((p.plane j).continuousOn.mono fun z hz => hsrc hz)
    set Q' : Set M := (fun z => (p.plane i z : M)) '' Q
    have hQ'sub : Q' ⊆ S.bandCore := image_subset_iff.2 fun z hz => (hQK hz).2
    have hQ'c : IsClosed Q' :=
      (((hKc i).of_isClosed_subset hQc hQK).image_of_continuousOn
        ((hcont i).mono fun z hz => (hQK hz).1)).isClosed
    have hdiff : S.bandCore \ Q' = (fun z => (p.plane i z : M)) '' (K \ Q) ∪
        ⋃ j : {j // j ≠ i}, (fun z => (p.plane j.1 z : M)) '' ({0}ᶜ ∩ p.plane j.1 ⁻¹' Z) := by
      ext v
      constructor
      · rintro ⟨hv, hvQ⟩
        obtain ⟨j, z, hz, he⟩ := mem_iUnion.1
          (hcover (show (⟨v, S.bandCore_subset_cutBoundary hv⟩ : S.cutBoundary) ∈ Z from hv))
        obtain rfl : (p.plane j z : M) = v := congrArg Subtype.val he
        by_cases hji : j = i
        · subst hji
          exact Or.inl ⟨z, ⟨⟨ring_subset hz, hv⟩, fun h => hvQ ⟨z, h, rfl⟩⟩, rfl⟩
        · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, z, ⟨ring_subset hz, hv⟩, rfl⟩)
      · rintro (⟨z, hz, rfl⟩ | hv)
        · refine ⟨hz.1.2, fun ⟨w, hw, he⟩ => hz.2 ?_⟩
          rwa [(p.plane i).injOn (hsrc (hQK hw).1) (hsrc hz.1.1) (Subtype.ext he)] at hw
        · obtain ⟨⟨j, hji⟩, z, hz, rfl⟩ := mem_iUnion.1 hv
          refine ⟨hz.2, fun ⟨w, hw, he⟩ => ?_⟩
          exact disjoint_left.1 (hdisj hji) ((p.plane j).map_source (hsrc hz.1))
            (Subtype.ext he ▸ (p.plane i).map_source (hsrc (hQK hw).1))
    have hQ'o : IsClosed (S.bandCore \ Q') := by
      rw [hdiff]
      exact ((((hKc i).of_isClosed_subset hQo sdiff_subset).image_of_continuousOn
        ((hcont i).mono fun z hz => hz.1.1)).isClosed).union
        (isClosed_iUnion_of_finite fun j => ((hKc j.1).image_of_continuousOn
          ((hcont j.1).mono inter_subset_left)).isClosed)
    have side : ∀ σ, ∃ x ∈ Q, ∀ o, IsOpen o → x ∈ o →
        ∃ w ∈ o, w ≠ 0 ∧ p.plane i w ∈ S.signPart σ := by
      intro σ
      obtain ⟨_, ⟨x, hx, rfl⟩, hcl⟩ :=
        S.inter_closure_part_nonempty hT hQ'sub hQ'c hQ'o (hne.image _) σ
      refine ⟨x, hx, fun o ho hxo => ?_⟩
      have ho' : IsOpen (p.plane i '' (o ∩ {0}ᶜ)) := (p.plane i).isOpen_image_of_subset_source
        (ho.inter isOpen_compl_singleton) fun w hw => hsrc hw.2
      obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 ho'
      obtain ⟨v, hvO, hv⟩ := _root_.mem_closure_iff.1 hcl O hO
        (hOe.ge (mem_image_of_mem _ ⟨hxo, (hQK hx).1⟩))
      obtain ⟨w, hw, he⟩ :=
        hOe.le (show (⟨v, S.part_subset_cutBoundary σ hv.1⟩ : S.cutBoundary) ∈ _ from hvO)
      exact ⟨w, hw.1, hw.2, he ▸ hv⟩
    have hoff : ∀ {w : ℂ} {σ}, p.plane i w ∈ S.signPart σ → w ∉ K := fun h hK => h.2 hK.2
    constructor
    · obtain ⟨x, hx, h⟩ := side (-1)
      refine ⟨x, hx, _root_.mem_closure_iff.2 fun o ho hxo => ?_⟩
      obtain ⟨w, hw, -, hws⟩ := h o ho hxo
      exact ⟨w, hw, (Jordan.mem_inside_or_mem_outside (hoff hws)).resolve_right fun h' =>
        disjoint_left.1 disjoint_signPart (houter w h') hws⟩
    · obtain ⟨x, hx, h⟩ := side 1
      refine ⟨x, hx, _root_.mem_closure_iff.2 fun o ho hxo => ?_⟩
      obtain ⟨w, hw, hw0, hws⟩ := h o ho hxo
      exact ⟨w, hw, (Jordan.mem_inside_or_mem_outside (hoff hws)).resolve_left fun h' =>
        disjoint_left.1 disjoint_signPart hws (hinner w h' hw0)⟩
  refine ⟨{
    n := γ'.numAnnuli
    chart := p.plane
    source_eq := p.plane_source
    disjoint := hdisj
    cover := hcover
    isPreconnected := hpre
    isPreconnected_inside := fun i => (key i).2.1
    zero_mem_inside := fun i => (key i).1
    inner_sign := fun i => (key i).2.2.1
    outer_sign := fun i => (key i).2.2.2 }, ?_⟩
  rw [Rings.rings, image_iUnion]
  exact p.rings_image_eq hT

end Picture

end Sutured.BandUniqueness
