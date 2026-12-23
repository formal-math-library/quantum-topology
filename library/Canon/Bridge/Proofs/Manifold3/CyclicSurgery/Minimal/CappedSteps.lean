/-
Steps of capped surfaces of a filling that come from steps inside the manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.CompressionData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Exterior

/-!
# Capped surfaces under compressions and deletions

A capped surface of a filling is a smooth two-sided surface that meets a neighbourhood of the
closed tube in finitely many meridian discs. A compression or deletion of its part in the manifold
gives a capped surface of no greater weight.

## Main definitions

* `Manifold3.CyclicSurgery.IsCappedSurface`

## Main results

* `Manifold3.CyclicSurgery.IsCappedSurface.exists_compressed`
* `Manifold3.CyclicSurgery.IsCappedSurface.exists_diff`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W]

/-- A smooth two-sided surface of the filling that meets a neighbourhood of the closed tube in
the discs over finitely many points of the core. -/
structure IsCappedSurface (ν : Circle × ℂ → W) (A : Set W) (Z : Set Circle) : Prop where
  smooth : letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
    IsSmoothTwoSidedSurface A
  finite : Z.Finite
  exists_capped : ∃ ρ, 1 < ρ ∧ IsCapped ν A Z ρ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {j : C(M, W)} {ν : Circle × ℂ → W}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] in
/-- A change of a set away from the closed tube keeps it capped. -/
theorem exists_isCapped_congr [T2Space W] (hν : IsOpenEmbedding ν) {A A' : Set W}
    {Z : Set Circle} {ρ : ℝ} (hρ : 1 < ρ) (hA : IsCapped ν A Z ρ) {K : Set W} (hK : IsCompact K)
    (hKt : Disjoint K (ν '' (univ ×ˢ closedBall 0 1)))
    (hagree : ∀ x ∉ K, x ∈ A' ↔ x ∈ A) : ∃ ρ', 1 < ρ' ∧ IsCapped ν A' Z ρ' := by
  set N : Set (Circle × ℂ) := (univ ×ˢ closedBall 0 ρ) ∩ ν ⁻¹' K
  have hN : IsCompact N :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).inter_right
      (hK.isClosed.preimage hν.continuous)
  have h1 : ∀ q ∈ N, 1 < ‖q.2‖ := fun q hq => not_le.1 fun h =>
    disjoint_left.1 hKt hq.2 ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩
  obtain ⟨ρ', hρ', hρρ, hfree⟩ : ∃ ρ', 1 < ρ' ∧ ρ' ≤ ρ ∧ ∀ q ∈ N, ρ' ≤ ‖q.2‖ := by
    rcases N.eq_empty_or_nonempty with he | hne
    · exact ⟨ρ, hρ, le_rfl, fun q hq => absurd hq (he ▸ notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hN.exists_isMinOn hne continuous_snd.norm.continuousOn
      exact ⟨‖q₀.2‖, h1 q₀ hq₀, mem_closedBall_zero_iff.1 hq₀.1.2, fun q hq => hmin hq⟩
  refine ⟨ρ', hρ', fun z w hw => ?_⟩
  rw [hagree _ fun hK' => (hfree (z, w) ⟨⟨mem_univ _, mem_closedBall_zero_iff.2
    (hw.le.trans hρρ)⟩, hK'⟩).not_gt hw]
  exact hA z w (hw.trans_le hρρ)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [CompactSpace W] [T2Space W]

namespace IsCappedSurface

variable {A : Set W} {Z : Set Circle} (hA : IsCappedSurface ν A Z) (h : IsTubeExterior j ν)
include hA h

omit [CompactSpace M] [T2Space M] [CompactSpace W] in
/-- The part in the manifold is a smooth two-sided surface. -/
theorem preimage_isSmoothTwoSidedSurface : IsSmoothTwoSidedSurface (j ⁻¹' A) := by
  obtain ⟨ρ, hρ, hc⟩ := hA.exists_capped
  exact h.isSmoothTwoSidedSurface_preimage hA.smooth hc hρ

omit [CompactSpace M] [T2Space M] in
/-- A compression of the part in the manifold is a compression of the capped surface. -/
theorem exists_compressed {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}
    (he : IsCompressionChart (j ⁻¹' A) e) {F : M → ℝ} (hF : IsCompressionFunction e F) :
    ∃ A' : Set W, IsCappedSurface ν A' Z ∧ j ⁻¹' A' = compressed (j ⁻¹' A) e ∧
      surfaceWeight A' ≤ surfaceWeight A := by
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  have hbd : (𝓡∂ 3).boundary W = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior W = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  have : Nonempty M := ⟨e (0, 0)⟩
  set r := invFun j
  have hr : ∀ y, r (j y) = y := leftInverse_invFun h.isEmbedding.injective
  let ψ : OpenPartialHomeomorph M W :=
    { toFun := j
      invFun := r
      source := (𝓡∂ 3).interior M
      target := j '' (𝓡∂ 3).interior M
      map_source' := fun y hy => mem_image_of_mem j hy
      map_target' := by rintro _ ⟨y, hy, rfl⟩; rwa [hr]
      left_inv' := fun y _ => hr y
      right_inv' := by rintro _ ⟨y, -, rfl⟩; rw [hr]
      open_source := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
      open_target := h.isOpen_image ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) subset_rfl
      continuousOn_toFun := j.continuous.continuousOn
      continuousOn_invFun :=
        (h.contMDiffOn_inverse r hr).continuousOn.mono (image_subset_range _ _) }
  set eW := e.trans ψ
  have hψ : ∀ y, ψ y = j y := fun _ => rfl
  have hsrc : eW.source = e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun p hp => he.target_subset (e.map_source hp)
  have heW : ∀ p, eW p = j (e p) := fun p => rfl
  have htgt : eW.target = j '' e.target := by
    rw [← eW.image_source_eq_target, hsrc, ← e.image_source_eq_target, image_image]
    rfl
  have hcW : IsCompressionChart A eW :=
    ⟨hsrc.trans he.source_eq, hint ▸ subset_univ _, fun p hp => he.mem_iff p (hsrc ▸ hp)⟩
  obtain ⟨G, hGF, hG, hGreg⟩ := h.exists_push e.open_target he.target_subset hF.smooth
  have hFW : IsCompressionFunction eW G :=
    { smooth := htgt ▸ contMDiffOn_spaceHalfCharts hG
      eq_zero_iff := fun p hp => by rw [heW, hGF]; exact hF.eq_zero_iff p (hsrc ▸ hp)
      pos_iff := fun p hp => by rw [heW, hGF]; exact hF.pos_iff p (hsrc ▸ hp)
      regular := fun x hx h0 => by
        obtain ⟨y, hy, rfl⟩ := htgt ▸ hx
        rw [hGF] at h0
        obtain ⟨v, hv⟩ := hF.regular y hy h0
        obtain ⟨u, hu⟩ := hGreg y hy v hv
        exact ⟨_, fun h' => hu ((mfderiv_spaceHalfCharts_apply (htgt ▸ eW.open_target) hG
          (mem_image_of_mem j hy) u).trans h')⟩ }
  have hS' := hcW.isSmoothTwoSidedSurface hA.smooth hFW
  obtain ⟨ρ, hρ, hc⟩ := hA.exists_capped
  set K : Set W := eW '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))
  have hKs : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) ⊆
      eW.source := fun p hp => hcW.mem_source
    (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) one_lt_two)
    ((abs_le.2 hp.2).trans_lt (by norm_num))
  refine ⟨compressed A eW, ⟨hS', hA.finite, exists_isCapped_congr h.isOpenEmbedding hρ hc
    (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      (eW.continuousOn.mono hKs)) ?_ fun x hx => hcW.mem_compressed_iff_of_notMem_core hx⟩, ?_,
    surfaceWeight_compressed_le_of_boundary_eq_empty hbd hcW hA.smooth hS'⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hmem
    have h1 : j (e p) ∈ j '' (𝓡∂ 3).interior M :=
      mem_image_of_mem j (he.target_subset (e.map_source (hsrc ▸ hKs hp)))
    rw [h.image_interior] at h1
    exact h1 hmem
  · ext y
    rw [mem_preimage]
    by_cases hy : y ∈ e.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = y :=
        ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
      rw [← heW, IsCompressionChart.mem_compressed_iff (hsrc.symm ▸ hp),
        IsCompressionChart.mem_compressed_iff hp]
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem hy,
        IsCompressionChart.mem_compressed_iff_of_notMem fun hy' => hy ?_]
      · rfl
      · obtain ⟨y', hy', he'⟩ := htgt ▸ hy'
        exact h.isEmbedding.injective he' ▸ hy'

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- Deleting a part of the surface in the manifold, with the caps over its circles, leaves a
capped surface of no greater weight. -/
theorem exists_diff {K : Set M} (hK : IsClosed K) (hrest : IsClosed (j ⁻¹' A \ K)) :
    ∃ (A' : Set W) (Z' : Set Circle), IsCappedSurface ν A' Z' ∧ j ⁻¹' A' = j ⁻¹' A \ K ∧
      surfaceWeight A' ≤ surfaceWeight A := by
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W
  obtain ⟨ρ, hρ, hc⟩ := hA.exists_capped
  set S := j ⁻¹' A
  set T₁ := j '' (S \ K)
  set T₂ := j '' (S ∩ K)
  have hS : IsClosed S := hA.smooth.1.preimage j.continuous
  have hcl : ∀ {B : Set M}, IsClosed B → IsClosed (j '' B) := fun hB =>
    (hB.isCompact.image j.continuous).isClosed
  -- the part of a disc outside the open tube is on one side
  have hside : ∀ z ∈ Z, (∀ w, 1 ≤ ‖w‖ → ‖w‖ < ρ → ν (z, w) ∈ T₁) ∨
      ∀ w, 1 ≤ ‖w‖ → ‖w‖ < ρ → ν (z, w) ∈ T₂ := fun z hz => by
    set P := (fun q : Circle × ℝ => ν (z, q.2 • (q.1 : ℂ))) '' (univ ×ˢ Ico 1 ρ)
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    have hP : IsPreconnected P := (isPreconnected_univ.prod isPreconnected_Ico).image _
      (h.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
    have hmem : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ < ρ → ν (z, w) ∈ P := fun w h1 h2 => by
      refine ⟨(⟨(‖w‖ : ℂ)⁻¹ * w, mem_sphere_zero_iff_norm.2 ?_⟩, ‖w‖),
        ⟨mem_univ _, h1, h2⟩, ?_⟩
      · simp [(one_pos.trans_le h1).ne']
      · have : (‖w‖ : ℂ) ≠ 0 := by simpa using (one_pos.trans_le h1).ne'
        simp [Complex.real_smul, this]
    have hP12 : P ⊆ T₁ ∪ T₂ := by
      rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have hn : ‖t • (u : ℂ)‖ = t := by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_pos (one_pos.trans_le ht.1)]
      obtain ⟨y, hy⟩ := (h.tube_mem_range_iff z (t • (u : ℂ))).2 (hn.ge.trans' ht.1)
      have hyS : y ∈ S := by
        rw [mem_preimage, hy]
        exact (hc z _ (hn.trans_lt ht.2)).2 hz
      by_cases hyK : y ∈ K
      · exact Or.inr ⟨y, ⟨hyS, hyK⟩, hy⟩
      · exact Or.inl ⟨y, ⟨hyS, hyK⟩, hy⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hP T₁ T₂ (hcl hrest)
      (hcl (hS.inter hK)) hP12 (eq_empty_of_forall_notMem fun y hy => by
        obtain ⟨-, ⟨a, ha, rfl⟩, b, hb, hab⟩ := hy
        exact ha.2 (h.isEmbedding.injective hab ▸ hb.2)) with hP' | hP'
    · exact Or.inl fun w h1 h2 => hP' (hmem w h1 h2)
    · exact Or.inr fun w h1 h2 => hP' (hmem w h1 h2)
  have h12 : Disjoint T₁ T₂ := disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ =>
    ha.2 (h.isEmbedding.injective (hby.trans hay.symm) ▸ hb.2)
  set Z' : Set Circle := {z ∈ Z | ν (z, 1) ∈ T₁}
  have hZ' : ∀ z ∈ Z, ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ < ρ → (ν (z, w) ∈ T₁ ↔ z ∈ Z') := by
    intro z hz w h1 h2
    rcases hside z hz with hs | hs
    · exact iff_of_true (hs w h1 h2) ⟨hz, hs 1 (by simp) (by simpa using hρ)⟩
    · exact iff_of_false (disjoint_right.1 h12 (hs w h1 h2)) fun hz' =>
        disjoint_right.1 h12 (hs 1 (by simp) (by simpa using hρ)) hz'.2
  have hnot : ∀ {B : Set M} {z : Circle} {w : ℂ}, ‖w‖ < 1 → ν (z, w) ∉ j '' B := fun hw hmem =>
    hw.not_ge ((h.tube_mem_range_iff _ _).1 (image_subset_range _ _ hmem))
  set A₁ := T₁ ∪ ν '' (Z' ×ˢ closedBall 0 1)
  set A₂ := T₂ ∪ ν '' ((Z \ Z') ×ˢ closedBall 0 1)
  have hclosed : ∀ {Y : Set Circle}, Y ⊆ Z → IsClosed (ν '' (Y ×ˢ closedBall (0 : ℂ) 1)) :=
    fun hY => (((hA.finite.subset hY).isCompact.prod (isCompact_closedBall _ _)).image
      h.isOpenEmbedding.continuous).isClosed
  have hA₁ : IsClosed A₁ := (hcl hrest).union (hclosed fun _ hz => hz.1)
  have hA₂ : IsClosed A₂ := (hcl (hS.inter hK)).union (hclosed sdiff_subset)
  have hcapA : ∀ {z : Circle} {w : ℂ}, z ∈ Z → w ∈ closedBall (0 : ℂ) 1 → ν (z, w) ∈ A :=
    fun hz hw => (hc _ _ ((mem_closedBall_zero_iff.1 hw).trans_lt hρ)).2 hz
  have hunion : A = A₁ ∪ A₂ := by
    ext y
    constructor
    · intro hy
      by_cases hyr : y ∈ range j
      · obtain ⟨a, rfl⟩ := hyr
        by_cases ha : a ∈ K
        · exact Or.inr (Or.inl ⟨a, ⟨hy, ha⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨a, ⟨hy, ha⟩, rfl⟩)
      · rw [h.range_eq, mem_compl_iff, not_not] at hyr
        obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hyr
        have hz : z ∈ Z := (hc z w ((mem_ball_zero_iff.1 hw).trans hρ)).1 hy
        by_cases hz' : z ∈ Z'
        · exact Or.inl (Or.inr ⟨(z, w), ⟨hz', ball_subset_closedBall hw⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨(z, w), ⟨⟨hz, hz'⟩, ball_subset_closedBall hw⟩, rfl⟩)
    · rintro ((⟨a, ha, rfl⟩ | ⟨⟨z, w⟩, hq, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨⟨z, w⟩, hq, rfl⟩))
      exacts [ha.1, hcapA hq.1.1 hq.2, ha.1, hcapA hq.1.1 hq.2]
  have hcap : IsCapped ν A₁ Z' ρ := fun z w hw => by
    by_cases hz : z ∈ Z
    · rcases lt_or_ge ‖w‖ 1 with h1 | h1
      · refine ⟨fun hy => ?_, fun hz' => Or.inr ⟨(z, w), ⟨hz', mem_closedBall_zero_iff.2 h1.le⟩,
          rfl⟩⟩
        obtain ⟨q, hq, hqe⟩ := hy.resolve_left (hnot h1)
        obtain rfl := h.isOpenEmbedding.injective hqe
        exact hq.1
      · refine ⟨fun hy => ?_, fun hz' => Or.inl ((hZ' z hz w h1 hw).2 hz')⟩
        rcases hy with hy | ⟨q, hq, hqe⟩
        · exact (hZ' z hz w h1 hw).1 hy
        · obtain rfl := h.isOpenEmbedding.injective hqe
          exact hq.1
    · refine iff_of_false (fun hy => hz ((hc z w hw).1 (hunion ▸ Or.inl hy))) fun hz' => hz hz'.1
  have hpre : j ⁻¹' A₁ = S \ K := by
    refine Subset.antisymm (fun a ha => ?_) fun a ha => Or.inl ⟨a, ha, rfl⟩
    rcases ha with ⟨b, hb, hba⟩ | ⟨⟨z, w⟩, ⟨hz, hw⟩, hqa⟩
    · exact h.isEmbedding.injective hba ▸ hb
    · obtain ⟨b, hb, hba⟩ := (hZ' z hz.1 w ((h.tube_mem_range_iff z w).1
        (hqa ▸ mem_range_self a)) ((mem_closedBall_zero_iff.1 hw).trans_lt hρ)).2 hz
      exact h.isEmbedding.injective (hba.trans hqa) ▸ hb
  have hdiff : A \ A₁ = A₂ := by
    rw [hunion, union_sdiff_left]
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro y hy2 hy1
    rcases hy2 with ⟨a, ha, rfl⟩ | ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    · exact (hpre.le hy1).2 ha.2
    · exact hz.2 ((hcap z w ((mem_closedBall_zero_iff.1 hw).trans_lt hρ)).1 hy1)
  have hsub : A₁ ⊆ A := hunion ▸ subset_union_left
  refine ⟨A₁, Z', ⟨hA.smooth.of_isClosed hsub hA₁ (hdiff.symm ▸ hA₂),
    hA.finite.subset fun _ hz => hz.1, ρ, hρ, hcap⟩, hpre, ?_⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.smooth.1.isCompact
  have hclop : IsClopen (Subtype.val ⁻¹' A₁ : Set A) := by
    refine ⟨hA₁.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val ⁻¹' A₁ : Set A) = (Subtype.val ⁻¹' A₂)ᶜ := by
      ext y
      rw [← hdiff]
      simp
    rw [heq]
    exact (hA₂.preimage continuous_subtype_val).isOpen_compl
  let φ : (Subtype.val ⁻¹' A₁ : Set A) ≃ₜ A₁ :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub]))
  rw [surfaceWeight_eq_add_of_isClopen hA.smooth.isTopologicalManifoldWithBoundary hclop,
    surfaceWeight_congr φ]
  exact Nat.le_add_right _ _

end IsCappedSurface

end Manifold3.CyclicSurgery

end
