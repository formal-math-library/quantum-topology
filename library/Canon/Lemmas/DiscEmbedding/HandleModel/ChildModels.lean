/-
A stage of models with trees of models on its children.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# Trees on the children of one stage

If the circles `C` have thin models of a stage with children read on further circles, and these
have thin trees for a compact set `Z` leaving them along the rays, then `C` has thin trees one
longer for the union of what the stage covers and `Z`.  This puts caps with filled corners under
the storeys on their corner circles.

## Main results

* `DiscEmbedding.HasChildModels.hasThinModels_cons`: the longer trees.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [TopologicalSpace M] in
/-- Leaf conditions joining over separated circles hold on equal edges, in larger rooms and for
less to be covered. -/
theorem IsSigmaClosed.mono {End : LeafCondition M} (hEnd : IsSigmaClosed End) {ι : Type}
    [Finite ι] {α β : ι → ℂ × ℂ → M} {U U' Q Q' : Set M} (h : End ι α U Q)
    (he : ∀ i, EqOn (α i) (β i) handleEdge) (hd : ∀ i, Disjoint (α i '' handleEdge) U)
    (hU : U ⊆ U') (hQ : Q' ⊆ Q) : End ι β U' Q' :=
  hEnd Unit (fun _ => ι) ι (Equiv.uniqueSigma fun _ : Unit => ι) (fun _ => α) β U' Q'
    (fun _ => U) (fun _ => Q) inferInstance (fun _ => inferInstance) (fun _ i => he i)
    (fun p q hpq => absurd (Subsingleton.elim p q) hpq) (fun _ => hU) (fun _ _ i => hd i)
    (hQ.trans (subset_iUnion (fun _ : Unit => Q) ())) fun _ => h

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A stage under trees**: thin models of a stage and thin trees on its children give thin trees
one longer. -/
theorem HasChildModels.hasThinModels_cons {End : LeafCondition M} (hEnd : IsSigmaClosed End)
    {K : StageKind} {L : List StageKind} {ι κ' : Type} [Finite ι] [Finite κ']
    {shape : (κ' → ι) → (κ' → ℂ × ℂ → ℂ × ℂ) → Prop} {C : ι → ℂ × ℂ → M}
    {sock : κ' → ℂ × ℂ → M} {A Z : Set M} (hS : HasChildModels K shape C sock A)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hsock : ∀ c, IsTube J circlePeriods (sock c))
    (hA : IsCompact A) (hZc : IsCompact Z) (hCZ : ∀ k (t : ℝ), C k ((t : ℂ), 0) ∉ Z)
    (hZA : Z ∩ A ⊆ ⋃ c, range fun t : ℝ => sock c ((t : ℂ), 0))
    (hZcol : ∀ c, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      sock c (z, w) ∈ Z → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
    (hZm : HasThinModels End L sock Z) : HasThinModels End (K :: L) C (A ∪ Z) := by
  obtain ⟨κS, hκS, hmodS⟩ := hS
  obtain ⟨κZ, hκZ, hmodZ⟩ := hZm
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioc 0 κS ∧ κ ∈ Ioc 0 κZ ∧
      (∀ k, Disjoint (tubeBox (C k) κ) Z) ∧
      ∀ c, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → sock c p ∈ Z →
        p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.2.re := by
    refine Filter.Eventually.and (Ioc_mem_nhdsGT hκS) (Filter.Eventually.and (Ioc_mem_nhdsGT hκZ)
      (Filter.Eventually.and ?_ ?_))
    · refine Filter.eventually_all.2 fun k => ?_
      obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox_of_isClosed (hC k) hZc.isClosed (hCZ k)
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ using hd.mono_left (tubeBox_mono _ hκ.2)
    · refine Filter.eventually_all.2 fun c => ?_
      obtain ⟨δ, hδ, hd⟩ := hZcol c
      filter_upwards [Ioo_mem_nhdsGT hδ] with κ hκ p h1 h2 hp
      exact hd p.1 p.2 (h1.trans_lt hκ.2) (h2.trans_lt hκ.2) hp
  obtain ⟨κ₀, hκ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨κ₀, hκ₀, fun κ hκ W hW hAW => ?_⟩
  obtain ⟨hκS', hκZ', hroot, hcollar⟩ := hsmall hκ
  -- neighbourhoods meeting only at the circles of the children
  set O : Set M := ⋃ c, sock c '' {p | |p.1.im| < κ ∧ ‖p.2‖ < κ}
  have hO : IsOpen O := isOpen_iUnion fun c => (hsock c).isOpen_image
    ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  obtain ⟨U₁, V₁, hU₁, hV₁, hAU₁, hZV₁, hI⟩ := exists_nhds_inter_subset hA hZc hO fun y hy => by
    obtain ⟨c, t, rfl⟩ := mem_iUnion.1 (hZA ⟨hy.2, hy.1⟩)
    exact mem_iUnion.2 ⟨c, _, ⟨by simpa using hκ.1, by simpa using hκ.1⟩, rfl⟩
  set F := ⋃ k, tubeBox (C k) κ
  have hF : IsClosed F :=
    isClosed_iUnion_of_finite fun k => ((hC k).isCompact_image_box κ).isClosed
  obtain ⟨ηS, hηS, hS'⟩ := hmodS κ hκS' (W ∩ U₁) (hW.inter hU₁) fun y hy =>
    ⟨hAW (Or.inl hy), hAU₁ hy⟩
  obtain ⟨ηZ, hηZ, hZ'⟩ := hmodZ κ hκZ' (W ∩ V₁ ∩ Fᶜ) ((hW.inter hV₁).inter hF.isOpen_compl)
    fun y hy => ⟨⟨hAW (Or.inr hy), hZV₁ hy⟩, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hroot k) hk hy⟩
  refine ⟨min (min ηS ηZ) (κ / 3), lt_min (lt_min hηS hηZ) (by linarith [hκ.1]),
    fun η hη σ hσ ν hν => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hη
  obtain ⟨hη0, ⟨hηS', hηZ'⟩, hηκ⟩ := hη
  obtain ⟨S, ν', hν', -, hallow, hatt, hlow, hcover, hray⟩ := hS' η ⟨hη0, hηS'⟩ σ hσ ν hν
  set S' := S.widen (U' := W \ ⋃ k, lowBox (C k) κ σ)
    (sdiff_subset_sdiff inter_subset_left subset_rfl)
  set R : Set M := (W ∩ V₁ ∩ Fᶜ) \ ⋃ c, lowBox (sock c) κ η
  have hR : R ⊆ S'.rest := by
    rintro y ⟨⟨⟨hyW, hyV⟩, hyF⟩, hylow⟩
    refine ⟨⟨hyW, fun hm => ?_⟩, fun hm => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact hyF (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _ hk⟩)
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hm
      change S.map k z ∉ F at hyF
      rcases handleModel_cases hz with hze | hzn
      · rw [S.eqOn_edge k hze] at hyF
        exact hyF (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _
          (socketReading_mem_lowBox _ hσ (by linarith) (hν k) hze)⟩)
      · obtain ⟨c, p, hp, hpy⟩ := mem_iUnion.1 (hI ⟨(S.mapsTo k hzn).1.2, hyV⟩)
        exact hylow (mem_iUnion.2
          ⟨c, hlow k c ⟨mem_image_of_mem _ hzn, ⟨p, ⟨hp.1.le, hp.2.le⟩, hpy⟩⟩⟩)
  refine ⟨κ', inferInstance, S', hallow,
    (isSigmaClosed_hasStageModels hEnd L).mono (hZ' η ⟨hη0, hηZ'⟩ η ⟨hη0.le, by linarith⟩ ν' hν')
      (fun c => (hatt c).symm) (fun c => ?_) hR ?_⟩
  · rw [← (hatt c).image_eq]
    exact (S'.disjoint_attach c).mono_right hR
  · rintro y ⟨⟨hy, hyr⟩, hyl⟩
    have hyZ : y ∈ Z := hy.resolve_left fun h => hyl (hcover ⟨h, hyr⟩)
    refine ⟨hyZ, fun h => hyl ?_⟩
    obtain ⟨c, ⟨z, w⟩, ⟨h1, h2, h3⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨hz, hw, hw0⟩ := hcollar c (z, w) h1 h2 hyZ
    have h' := hray c z.re w.re ⟨hw0, h3⟩
    rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl hz.symm,
      show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl hw.symm] at h'

end DiscEmbedding
