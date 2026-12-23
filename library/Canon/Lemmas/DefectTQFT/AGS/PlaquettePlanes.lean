import Canon.Lemmas.DefectTQFT.AGS.Ends
import Canon.Lemmas.DefectTQFT.AGS.PlaquetteDiscs
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TypeCompact

/-!
# Planes around the plaquettes of a fat graph

The plaquettes of a fat graph on a surface with punctures are finitely many closed discs of the
closed surface, each in a plane that meets no other, and each with at most its centre as a puncture.

## Main results

* `DefectTQFT.AGS.exists_plaquette_planes`: the planes.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

/-- A point of a surface is the centre of a smooth plane in a given neighbourhood. -/
theorem exists_plane_centre {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] (p : X) {V : Set X}
    (hV : V ∈ 𝓝 p) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → X, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ IsOpenEmbedding d ∧
      d 0 = p ∧ range d ⊆ V := by
  obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
    (hi.contMDiff.continuous.continuousAt.preimage_mem_nhds hV)
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hb : ∀ v, i (b v) ∈ V := fun v => hrV <| by
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hr]
    exact b.map_source (by simp [b])
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (i ∘ b) := fun v =>
    ((Manifold.partialDiffeomorphUnivBall _ hr).isLocalDiffeomorphAt _ _ _
      (by simp [Manifold.partialDiffeomorphUnivBall])).comp _ _ (hi _)
  exact ⟨i ∘ b, hd, hd.isLocalHomeomorph.isOpenEmbedding_of_injective
    (hinj.comp fun v w => b.injOn (by simp [b]) (by simp [b])), by simp [b], range_subset_iff.2 hb⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}

/-- A surface of genus `g` with `m` punctures is the closed surface without `m` points. -/
theorem exists_isOpenEmbedding_standard {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S g 0 m) :
    ∃ j : C(S, Surface.standard g), IsOpenEmbedding j ∧ (range j)ᶜ.Finite ∧
      (range j)ᶜ.ncard = m := by
  obtain ⟨_, P, -, -, -, hP, ⟨h⟩⟩ := hS
  have hr : range (fun s => (h s : Surface.standard g)) = (P : Set (Surface.standard g))ᶜ := by
    rw [range_comp' Subtype.val h, h.range_coe, image_univ, Subtype.range_coe]
    simp
  have hj : IsOpenEmbedding fun s => (h s : Surface.standard g) :=
    (IsOpen.isOpenEmbedding_subtypeVal
      (by simp)).comp h.isOpenEmbedding
  refine ⟨⟨_, hj.continuous⟩, hj, ?_, ?_⟩
  · show (range fun s => (h s : Surface.standard g))ᶜ.Finite
    rw [hr, compl_compl]
    exact P.finite_toSet
  · show (range fun s => (h s : Surface.standard g))ᶜ.ncard = m
    rw [hr, compl_compl, ncard_coe_finset, hP]

/-- **The plaquettes are finitely many discs in disjoint planes** of the closed surface. -/
theorem exists_plaquette_planes (hS : Surface.IsOfType S g 0 m) {n : ℕ}
    {P : Surface.GluingPattern n} (e : FatGraph P o) :
    ∃ (N : ℕ) (j : C(S, Surface.standard g))
      (d : Fin N → EuclideanSpace ℝ (Fin 2) → Surface.standard g),
      IsOpenEmbedding j ∧ (range j)ᶜ.Finite ∧ (range j)ᶜ.ncard = m ∧
      (∀ i, IsOpenEmbedding (d i)) ∧ Pairwise (Disjoint on fun i => range (d i)) ∧
      (range (j ∘ e.toMap))ᶜ = ⋃ i, d i '' closedBall 0 1 ∧
      (∀ i, (d i '' closedBall 0 1) \ range j ⊆ {d i 0}) ∧
      ∀ x ∉ range e.toMap, ∃ i, j '' connectedComponentIn (range e.toMap)ᶜ x =
        (d i '' closedBall 0 1) ∩ range j := by
  obtain ⟨j, hj, hfin, hcard⟩ := exists_isOpenEmbedding_standard hS
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have := hS.connectedSpace
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨he, -, -, hc, hpl⟩ := e.isFatGraphEmbedding
  have : LocallyCompactSpace (GluingPattern.Carrier.{0} P) := he.locallyCompactSpace
  have : Nonempty (GluingPattern.Carrier.{0} P) := ⟨basePoint P⟩
  set R := connectedComponentIn (range e.toMap)ᶜ '' (range e.toMap)ᶜ with hR
  obtain ⟨N, B, hB, hB', hQ, hcov⟩ := exists_ends P
  have hRfin : R.Finite := finite_components_compl he hc hB
    (fun p k => (hB' p k).isPreconnected) hQ hcov
  have hfin' : Finite R := hRfin
  have hRne : ∀ K ∈ R, ∀ K' ∈ R, (K ∩ K').Nonempty → K = K' := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ ⟨z, hz, hz'⟩
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  have hdisc : ∀ K : R, ∃ f : EuclideanSpace ℝ (Fin 2) → Surface.standard g,
      ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      (f '' closedBall 0 1) ∩ range j = j '' K ∧ (f '' closedBall 0 1) \ range j ⊆ {f 0} := by
    rintro ⟨_, x, hx, rfl⟩
    exact (hpl x hx).exists_disc hj hfin
      (Published3.isClosed_connectedComponentIn he.isOpen_range.isClosed_compl x)
  choose f hf hfi hfj hf0 using hdisc
  -- every missing point lies in exactly one disc
  have key : ∀ p ∉ range j, ∃ K : R, p ∈ f K '' closedBall 0 1 ∧
      ∀ K', p ∈ f K' '' closedBall 0 1 → K' = K := by
    intro p hp
    have hV : (j '' closure (range e.toMap))ᶜ ∩ ((range j)ᶜ \ {p})ᶜ ∈ 𝓝 p :=
      Filter.inter_mem ((hc.image j.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => hp (image_subset_range _ _ h))
        ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨d, -, hd, hd0, hdV⟩ := exists_plane_centre p hV
    have hdj : ∀ v ≠ 0, d v ∈ range j := fun v hv => by_contra fun h =>
      (hdV ⟨v, rfl⟩).2 ⟨h, fun h' => hv (hd.injective (h'.trans hd0.symm))⟩
    have hW : IsPreconnected (j ⁻¹' (d '' {0}ᶜ)) := by
      rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
      · exact (isConnected_compl_singleton_of_one_lt_rank (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
            0).isPreconnected.image d hd.continuous.continuousOn
      · rintro _ ⟨v, hv, rfl⟩
        exact hdj v hv
    have hWe : j ⁻¹' (d '' {0}ᶜ) ⊆ (range e.toMap)ᶜ := by
      rintro s ⟨v, -, hv⟩ hs
      exact (hdV ⟨v, rfl⟩).1 ⟨s, subset_closure hs, hv.symm⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    obtain ⟨s, hs⟩ := hdj v₀ hv₀
    have hsW : s ∈ j ⁻¹' (d '' {0}ᶜ) := ⟨v₀, hv₀, hs.symm⟩
    let K : R := ⟨_, s, hWe hsW, rfl⟩
    have hWK : j ⁻¹' (d '' {0}ᶜ) ⊆ K := hW.subset_connectedComponentIn hsW hWe
    have hdK : ∀ v ≠ 0, d v ∈ j '' K := fun v hv => by
      obtain ⟨t, ht⟩ := hdj v hv
      exact ⟨t, hWK ⟨v, hv, ht.symm⟩, ht⟩
    refine ⟨K, ?_, fun K' hK' => ?_⟩
    · have hcl : IsClosed (d ⁻¹' (f K '' closedBall 0 1)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (hf K)).isClosed.preimage hd.continuous
      have h1 : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ d ⁻¹' (f K '' closedBall 0 1) :=
        fun v hv => ((hfj K).symm.subset (hdK v hv)).1
      have h2 := hcl.closure_subset_iff.2 h1 ((dense_compl_singleton 0) 0)
      rwa [mem_preimage, hd0] at h2
    · have h1 : p = f K' 0 := hf0 K' ⟨hK', hp⟩
      have h2 : f K' ⁻¹' range d ∈ 𝓝[closedBall 0 1] 0 :=
        (hf K' 0 (mem_closedBall_self zero_le_one)).preimage_mem_nhdsWithin
          (hd.isOpen_range.mem_nhds ⟨0, hd0.trans h1⟩)
      rw [nhdsWithin_eq_nhds.2 (closedBall_mem_nhds 0 one_pos)] at h2
      obtain ⟨v, ⟨hv, hv1⟩, hv0⟩ := (Filter.nonempty_of_mem (f := 𝓝[≠] 0)
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
          (Filter.inter_mem h2 (closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos)))
          self_mem_nhdsWithin))
      obtain ⟨w, hw⟩ := hv
      have hw0 : w ≠ 0 := fun h => hv0 (hfi K' hv1 (mem_closedBall_self zero_le_one)
        (by rw [← hw, h, hd0, h1]))
      have h4 : f K' v ∈ j '' K := hw ▸ hdK w hw0
      have h5 : f K' v ∈ j '' K' := (hfj K').subset
        ⟨mem_image_of_mem _ hv1, image_subset_range _ _ h4⟩
      obtain ⟨a, ha, hav⟩ := h4
      obtain ⟨b, hb, hbv⟩ := h5
      exact Subtype.ext (hRne _ K'.2 _ K.2 ⟨b, hb, hj.injective (hbv.trans hav.symm) ▸ ha⟩)
  have hdisj : Pairwise (Disjoint on fun K => f K '' closedBall 0 1) := by
    intro K K' hne
    refine disjoint_left.2 fun y hy hy' => hne ?_
    by_cases hyj : y ∈ range j
    · obtain ⟨a, ha, hay⟩ := (hfj K).subset ⟨hy, hyj⟩
      obtain ⟨b, hb, hby⟩ := (hfj K').subset ⟨hy', hyj⟩
      exact Subtype.ext (hRne _ K.2 _ K'.2 ⟨a, ha, hj.injective (hay.trans hby.symm) ▸ hb⟩)
    · obtain ⟨K₀, -, h⟩ := key y hyj
      exact (h K hy).trans (h K' hy').symm
  obtain ⟨d, hd, hde, hdd⟩ := exists_disjoint_planes hf hfi hdisj
  have hdi : ∀ K, d K '' closedBall 0 1 = f K '' closedBall 0 1 := fun K => image_congr (hde K)
  have hcover : (range (j ∘ e.toMap))ᶜ = ⋃ K, d K '' closedBall 0 1 := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      by_cases hyj : y ∈ range j
      · obtain ⟨s, rfl⟩ := hyj
        have hs : s ∉ range e.toMap := fun ⟨c, hc⟩ => hy ⟨c, congrArg j hc⟩
        let K : R := ⟨_, s, hs, rfl⟩
        exact ⟨K, hdi K ▸ ((hfj K).symm.subset ⟨s, mem_connectedComponentIn hs, rfl⟩).1⟩
      · obtain ⟨K, hK, -⟩ := key y hyj
        exact ⟨K, hdi K ▸ hK⟩
    · rintro ⟨K, hi⟩ ⟨c, rfl⟩
      obtain ⟨s, hs, hsc⟩ := (hfj K).subset ⟨hdi K ▸ hi, ⟨_, rfl⟩⟩
      obtain ⟨x, -, hx⟩ := K.2
      rw [← hx, hj.injective hsc] at hs
      exact connectedComponentIn_subset _ _ hs ⟨c, rfl⟩
  have hcentre : ∀ K, (d K '' closedBall 0 1) \ range j ⊆ {d K 0} := fun K => by
    rw [hdi, hde K (mem_closedBall_self zero_le_one)]
    exact hf0 K
  obtain ⟨M, ⟨σ⟩⟩ := Finite.exists_equiv_fin R
  refine ⟨M, j, fun i => d (σ.symm i), hj, hfin, hcard, fun i => hd _,
    fun i i' h => hdd (σ.symm.injective.ne h),
    hcover.trans (σ.symm.surjective.iUnion_comp fun K => d K '' closedBall 0 1).symm,
    fun i => hcentre _, fun x hx => ?_⟩
  let K : R := ⟨_, x, hx, rfl⟩
  obtain ⟨i, hi⟩ := σ.symm.surjective K
  refine ⟨i, ?_⟩
  show _ = d (σ.symm i) '' closedBall 0 1 ∩ range j
  rw [hi, hdi, hfj]

end DefectTQFT.AGS
