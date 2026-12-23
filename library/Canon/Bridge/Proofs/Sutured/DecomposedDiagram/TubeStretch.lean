/-
The complement of a decomposing surface stretched onto the cut manifold.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Decomposition
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.CornerCorrection
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Crossing

/-!
# The stretched complement

Stretching the fibres of the product neighbourhood carries the complement of a decomposing surface
onto the cut manifold without its two copies of the surface, smoothly and preserving orientation.
Corrected at the corners it also keeps the parts of the boundary, and a point of the surface has
one limit from either side, the point of that copy above it.

## Main results

* `Sutured.DecomposingSurface.exists_tubeStretch`: the two maps.
-/

noncomputable section

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The closed slab of the product neighbourhood of a given width is closed. -/
theorem isClosed_tube_slab (w : ℝ) : IsClosed (S.tube '' (univ ×ˢ Icc (-w) w)) :=
  ((isCompact_univ.prod isCompact_Icc).image S.isDecomposingTube.1.continuous).isClosed

/-- A conjugate that is the identity far out on the fibres is the identity beside the points off
the slab. -/
theorem collarConj_eventuallyEq_id {Φ : S.Surface × ℝ → S.Surface × ℝ} {w : ℝ}
    (hΦ : ∀ p : S.Surface × ℝ, w ≤ |p.2| → Φ p = p) {q : M}
    (hq : q ∉ S.tube '' (univ ×ˢ Icc (-w) w)) : collarConj S.tube Φ =ᶠ[𝓝 q] id := by
  filter_upwards [(S.isClosed_tube_slab w).isOpen_compl.mem_nhds hq] with r hr
  by_cases hr' : r ∈ range S.tube
  · obtain ⟨⟨x, t⟩, rfl⟩ := hr'
    refine collarConj_apply_of_eq S.injective_tube (hΦ _ (le_of_not_gt fun ht => hr ?_))
    exact ⟨(x, t), ⟨mem_univ _, abs_le.1 ht.le⟩, rfl⟩
  · exact collarConj_of_notMem_range hr' _

/-- Off the surface, the stretch of the fibres is smooth and preserves orientation. -/
theorem collarConj_oddStretch {η : ℝ} (hη : 0 < η) {q : M} (hq : q ∉ S.carrier) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞
        (collarConj S.tube fun p => (p.1, Profile.oddStretch η p.2)) q ∧
      o.PreservesAt o (collarConj S.tube fun p => (p.1, Profile.oddStretch η p.2)) q := by
  obtain ⟨hs, he, hd, -, -, -, -⟩ := S.isDecomposingTube
  have : T2Space S.Surface := S.hausdorff_surface
  set Φ : S.Surface × ℝ → S.Surface × ℝ := fun p => (p.1, Profile.oddStretch η p.2) with hΦ
  set ι := collarConj S.tube Φ with hι
  let J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  have hfix : ∀ p : S.Surface × ℝ, 1 + η ≤ |p.2| → Φ p = p := fun p hp => by
    simp [Φ, Profile.oddStretch_of_le_abs hη hp]
  have hid : ∀ {r : M}, r ∉ S.tube '' (univ ×ˢ Icc (-(1 + η)) (1 + η)) →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι r ∧ o.PreservesAt o ι r := fun {r} hr =>
    ⟨contMDiffAt_id.congr_of_eventuallyEq (S.collarConj_eventuallyEq_id hfix hr),
      (o.preservesAt_id r).congr_of_eventuallyEq (S.collarConj_eventuallyEq_id hfix hr).symm⟩
  by_cases hqr : q ∉ range S.tube
  · exact hid fun h => hqr (image_subset_range _ _ h)
  push Not at hqr
  obtain ⟨⟨x, t⟩, rfl⟩ := hqr
  have ht : t ≠ 0 := fun h => hq ⟨(x, t), h, rfl⟩
  have hl := isLocalDiffeomorph_of_isOpenEmbedding hs he hd
  have hsmooth : ∀ s : ℝ, s ≠ 0 → ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι (S.tube (x, s)) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι (S.tube (x, s))) := fun s hs0 => by
    have hodd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Profile.oddStretch η) s :=
      (Profile.contDiffAt_oddStretch hs0).contMDiffAt
    have hΦs : ContMDiffAt J J ∞ Φ (x, s) :=
      contMDiffAt_fst.prodMk (hodd.comp (x, s) contMDiffAt_snd)
    have hp := hl (x, s)
    have hsm : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι (S.tube (x, s)) := by
      refine (hs.contMDiffAt.comp (S.tube (x, s))
        (ContMDiffAt.comp_of_eq hΦs hp.localInverse_contMDiffAt
          (hp.localInverse_left_inv hp.localInverse_mem_target))).congr_of_eventuallyEq ?_
      filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with r hr
      conv_lhs => rw [← hp.localInverse_right_inv hr]
      rw [hι, collarConj_apply he.injective]
      rfl
    refine ⟨hsm, ?_⟩
    have hΦd : Bijective (mfderiv J J Φ (x, s)) := by
      have hder := (Profile.contDiffAt_oddStretch (η := η) hs0).differentiableAt (by simp)
      rw [show Φ = Prod.map id (Profile.oddStretch η) from rfl,
        mfderiv_prodMap mdifferentiableAt_id hder.mdifferentiableAt, mfderiv_id, mfderiv_eq_fderiv]
      have hd0 := (Profile.deriv_oddStretch_pos hη hs0).ne'
      refine bijective_id.prodMap (f := id) ?_
      show Bijective fun a : ℝ => fderiv ℝ (Profile.oddStretch η) s a
      simp only [fderiv_eq_deriv_mul]
      exact ⟨mul_right_injective₀ hd0, mul_left_surjective₀ hd0⟩
    have h1 : mfderiv J (𝓡∂ 3) (ι ∘ S.tube) (x, s) = mfderiv J (𝓡∂ 3) (S.tube ∘ Φ) (x, s) := by
      rw [show ι ∘ S.tube = S.tube ∘ Φ from funext fun p => collarConj_apply he.injective Φ p]
    rw [mfderiv_comp (x, s) (hsm.mdifferentiableAt (by simp)) ((hs _).mdifferentiableAt (by simp)),
      mfderiv_comp (x, s) ((hs _).mdifferentiableAt (by simp))
        (hΦs.mdifferentiableAt (by simp))] at h1
    have h2 := (hd (Φ (x, s))).comp hΦd
    rw [← ContinuousLinearMap.coe_comp, ← h1] at h2
    exact (Bijective.of_comp_iff _ (hd (x, s))).1 h2
  refine ⟨(hsmooth t ht).1, ?_⟩
  -- propagate along the half fibre from beyond the width
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * t := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set R := σ * (2 + η)
  have hne : ∀ u : ℝ, 0 < u → σ * u ≠ 0 := fun u hu =>
    mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hu.ne'
  refine Orientation.PreservesAt.of_isPreconnected
    (U := (fun u : ℝ => S.tube (x, σ * u)) '' Ioi 0)
    (isPreconnected_Ioi.image _ (hs.continuous.comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).continuousOn)
    (forall_mem_image.2 fun u hu => (hsmooth _ (hne u hu)).1.of_le (by simp))
    (forall_mem_image.2 fun u hu => (hsmooth _ (hne u hu)).2)
    (x₀ := S.tube (x, R)) ⟨2 + η, show (0 : ℝ) < 2 + η by linarith, rfl⟩
    (hid fun ⟨p, hp, hpe⟩ => ?_).2
    ⟨σ * t, hσt, by simp only [← mul_assoc, hσ2, one_mul]⟩
  obtain rfl := he.injective hpe
  rcases hσ with rfl | rfl <;> simp only [R, mem_prod, mem_Icc] at hp <;> linarith [hp.2.1, hp.2.2]

/-- **The complement of the surface stretched onto the cut manifold.**  A smooth stretch `ι`, and a
homeomorphism `G` onto the cut manifold without the sides that keeps the parts of the boundary,
agrees with `ι` on a given compact set in the interior and tends on either side to that copy of
the surface. -/
theorem exists_tubeStretch (hT : γ.tori = ∅) {Y : Set M} (hY : IsCompact Y)
    (hYU : Y ⊆ (𝓡∂ 3).interior M \ S.carrier) :
    ∃ G ι : M → M,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ι ((𝓡∂ 3).interior M \ S.carrier) ∧
      (∀ q ∈ (𝓡∂ 3).interior M \ S.carrier, ∀ v, IsPositiveFrame o q v →
        IsPositiveFrame o (ι q) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) ι q (v k)) ∧
      ContinuousOn G S.carrierᶜ ∧ InjOn G S.carrierᶜ ∧
      G '' S.carrierᶜ = S.cut \ (S.side 1 ∪ S.side (-1)) ∧
      closure (G '' ((𝓡∂ 3).interior M \ S.carrier)) = S.cut ∧
      (∀ q ∉ S.carrier, G q ∈ (𝓡∂ 3).boundary M ↔ q ∈ (𝓡∂ 3).boundary M) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M \ S.carrier, (G q ∈ γ.rPlus ↔ q ∈ γ.rPlus) ∧
        (G q ∈ γ.rMinus ↔ q ∈ γ.rMinus) ∧ (G q ∈ γ.annuli ↔ q ∈ γ.annuli)) ∧
      (∀ x, Tendsto G (𝓝[S.tube '' {p | 0 < p.2}] S.tube (x, 0)) (𝓝 (S.tube (x, 1)))) ∧
      (∀ x, Tendsto G (𝓝[S.tube '' {p | p.2 < 0}] S.tube (x, 0)) (𝓝 (S.tube (x, -1)))) ∧
      EqOn G ι Y := by
  obtain ⟨hs, he, hd, hb, -, -, -⟩ := S.isDecomposingTube
  have : T2Space S.Surface := S.hausdorff_surface
  set B := (𝓡∂ 2).boundary S.Surface
  -- the surface points below the given set
  set P := Prod.fst '' (S.tube ⁻¹' Y ∩ univ ×ˢ Icc (-2 : ℝ) 2)
  have hP : IsCompact P := ((isCompact_univ.prod isCompact_Icc).inter_left
    (hY.isClosed.preimage hs.continuous)).image continuous_fst
  have hBP : B ⊆ Pᶜ := by
    rintro x hx ⟨⟨x', t⟩, ⟨hy, -⟩, rfl⟩
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 ((hb (x', t)).2 hx) (hYU hy).1
  obtain ⟨η, Ψ, hη, hη1, hΨc, hΨb, hΨB, hΨO, hΨfar, hΨ0, hparts⟩ :=
    S.exists_cornerCorrection hT hP.isClosed.isOpen_compl hBP
  set ι := collarConj S.tube fun p => (p.1, Profile.oddStretch η p.2)
  set Φ : S.Surface × ℝ → S.Surface × ℝ := fun p => (Ψ p.2 p.1, Profile.oddStretch η p.2)
    with hΦdef
  set G := collarConj S.tube Φ with hGdef
  have hG : ∀ p, G (S.tube p) = S.tube (Φ p) := fun p => collarConj_apply he.injective Φ p
  have hG' : ∀ q ∉ range S.tube, G q = q := fun q hq => collarConj_of_notMem_range hq Φ
  have hcar : ∀ {p : S.Surface × ℝ}, S.tube p ∉ S.carrier ↔ p.2 ≠ 0 := fun {p} =>
    not_congr (he.injective.mem_set_image)
  have hfix : ∀ p : S.Surface × ℝ, 1 + η ≤ |p.2| → Φ p = p := fun p hp => by
    simp only [Φ, hΨfar _ _ hp, Profile.oddStretch_of_le_abs hη hp]
  have hΦc : ∀ p : S.Surface × ℝ, p.2 ≠ 0 → ContinuousAt Φ p := fun p hp => by
    refine ContinuousAt.prodMk ?_
      ((Profile.contDiffAt_oddStretch hp).continuousAt.comp continuousAt_snd)
    exact ContinuousAt.comp (g := uncurry Ψ) (f := fun a : S.Surface × ℝ => (a.2, a.1)) (x := p)
      (hΨc.continuousAt ((isOpen_compl_singleton.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
      (continuousAt_snd.prodMk continuousAt_fst)
  have hGc : ContinuousOn G S.carrierᶜ := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hqr : q ∈ range S.tube
    · obtain ⟨p, rfl⟩ := hqr
      rw [← he.continuousAt_iff, show G ∘ S.tube = S.tube ∘ Φ from funext hG]
      exact hs.continuous.continuousAt.comp (hΦc p (hcar.1 hq))
    · exact continuousAt_id.congr (S.collarConj_eventuallyEq_id hfix
        fun h => hqr (image_subset_range _ _ h)).symm
  have hinj : InjOn G S.carrierᶜ := by
    intro q hq r hr h
    by_cases hqr : q ∈ range S.tube <;> by_cases hrr : r ∈ range S.tube
    · obtain ⟨⟨a, t⟩, rfl⟩ := hqr
      obtain ⟨⟨b, u⟩, rfl⟩ := hrr
      rw [hG, hG] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injective h)
      obtain rfl : t = u := Profile.injOn_oddStretch hη (hcar.1 hq) (hcar.1 hr) h2
      rw [show a = b from (hΨb t (hcar.1 hq)).1 h1]
    · obtain ⟨p, rfl⟩ := hqr
      rw [hG, hG' r hrr] at h
      exact absurd ⟨Φ p, h⟩ hrr
    · obtain ⟨p, rfl⟩ := hrr
      rw [hG, hG' q hqr] at h
      exact absurd ⟨Φ p, h.symm⟩ hqr
    · rwa [hG' q hqr, hG' r hrr] at h
  have hone : ∀ p : S.Surface × ℝ, S.tube p ∈ S.cut \ (S.side 1 ∪ S.side (-1)) ↔ 1 < |p.2| := by
    intro p
    rw [Set.mem_sdiff, Set.mem_union, S.tube_mem_cut_iff, S.tube_mem_side_iff,
      S.tube_mem_side_iff, mem_Ioo]
    norm_num
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_contra h
      obtain ⟨h4, h5⟩ := abs_le.1 (not_lt.1 h)
      exact (h1 (lt_of_le_of_ne h4 (Ne.symm h2))).not_gt (lt_of_le_of_ne h5 h3)
    · intro h
      refine ⟨fun h1 => ?_, fun e => ?_, fun e => ?_⟩ <;> rcases lt_abs.1 h with h' | h' <;>
        linarith
  have himage : G '' S.carrierᶜ = S.cut \ (S.side 1 ∪ S.side (-1)) := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      by_cases hqr : q ∈ range S.tube
      · obtain ⟨p, rfl⟩ := hqr
        rw [hG, hone]
        exact (Profile.one_lt_abs_oddStretch hη (hcar.1 hq)).1
      · rw [hG' q hqr]
        exact ⟨fun h => hqr (image_subset_range _ _ h), by
          rintro (h | h) <;> exact hqr (image_subset_range _ _ h)⟩
    · by_cases hqr : q ∈ range S.tube
      · obtain ⟨⟨y, s⟩, rfl⟩ := hqr
        obtain ⟨t, ht, hts⟩ := Profile.surjOn_oddStretch hη ((hone (y, s)).1 hq)
        obtain ⟨a, rfl⟩ := (hΨb t ht).2 y
        refine ⟨S.tube (a, t), hcar.2 ht, ?_⟩
        rw [hG]
        exact congrArg (fun u => S.tube (Ψ t a, u)) hts
      · exact ⟨q, fun h => hqr (image_subset_range _ _ h), hG' q hqr⟩
  have hlim : ∀ (σ : ℝ) (I : Set ℝ), (0 : ℝ) ∉ I →
      Tendsto (Profile.oddStretch η) (𝓝[I] 0) (𝓝 σ) → ∀ x,
      Tendsto G (𝓝[S.tube '' {p | p.2 ∈ I}] S.tube (x, 0)) (𝓝 (S.tube (x, σ))) := by
    intro σ I hI0 hI x
    rw [← he.isEmbedding.map_nhdsWithin_eq, tendsto_map'_iff,
      show G ∘ S.tube = S.tube ∘ Φ from funext hG]
    refine (hs.continuous.tendsto _).comp (Tendsto.prodMk_nhds ?_ (hI.comp ?_))
    · refine (hΨ0 x).comp (f := fun p : S.Surface × ℝ => (p.2, p.1))
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_snd.prodMk continuous_fst).tendsto' (x, (0 : ℝ)) (0, x) rfl).mono_left
          nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun p hp =>
          ⟨ne_of_mem_of_not_mem hp hI0, mem_univ _⟩
    · exact tendsto_nhdsWithin_iff.2
        ⟨(continuous_snd.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun p hp => hp⟩
  have hst := (Profile.contDiff_stretch η).continuous
  have hpos : ∀ x, Tendsto G (𝓝[S.tube '' {p | 0 < p.2}] S.tube (x, 0))
      (𝓝 (S.tube (x, 1))) := by
    refine hlim 1 (Ioi 0) self_notMem_Ioi ?_
    refine ((hst.tendsto' 0 1 (Profile.stretch_zero hη)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (Profile.oddStretch_of_pos ht).symm
  have hneg : ∀ x, Tendsto G (𝓝[S.tube '' {p | p.2 < 0}] S.tube (x, 0))
      (𝓝 (S.tube (x, -1))) := by
    refine hlim (-1) (Iio 0) self_notMem_Iio ?_
    refine (((hst.comp continuous_neg).neg.tendsto' 0 (-1)
      (by simp [Profile.stretch_zero hη])).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (Profile.oddStretch_of_neg ht).symm
  have hdense : closure (G '' ((𝓡∂ 3).interior M \ S.carrier)) = S.cut := by
    have hsub : G '' ((𝓡∂ 3).interior M \ S.carrier) ⊆ S.cut := by
      rintro _ ⟨q, hq, rfl⟩
      exact (himage.subset (mem_image_of_mem G hq.2)).1
    refine Subset.antisymm (closure_minimal hsub S.isClosed_cut) fun q hq => ?_
    have hoff : G '' S.carrierᶜ ⊆ closure (G '' ((𝓡∂ 3).interior M \ S.carrier)) := by
      rintro _ ⟨r, hr, rfl⟩
      refine ((hGc r hr).mono fun y hy => hy.2).mem_closure_image ?_
      have hsub' : S.carrierᶜ ∩ (𝓡∂ 3).interior M ⊆ (𝓡∂ 3).interior M \ S.carrier :=
        fun y hy => ⟨hy.2, hy.1⟩
      exact closure_mono hsub' (S.isClosed_carrier.isOpen_compl.inter_closure
        ⟨hr, ((𝓡∂ 3).dense_interior (M := M)) r⟩)
    by_cases hside : q ∈ S.side 1 ∪ S.side (-1)
    · have hcl : closure (G '' S.carrierᶜ) ⊆ closure (G '' ((𝓡∂ 3).interior M \ S.carrier)) :=
        closure_minimal hoff isClosed_closure
      refine hcl ?_
      have hnb : ∀ (x : S.Surface) (I : Set ℝ), (0 : ℝ) ∈ closure I →
          (𝓝[S.tube '' {p : S.Surface × ℝ | p.2 ∈ I}] S.tube (x, 0)).NeBot := fun x I hI => by
        rw [← he.isEmbedding.map_nhdsWithin_eq]
        have := mem_closure_iff_nhdsWithin_neBot.1
          (map_mem_closure (f := fun u : ℝ => (x, u)) (t := {p : S.Surface × ℝ | p.2 ∈ I})
            (continuous_const.prodMk continuous_id) hI fun u hu => hu)
        exact Filter.map_neBot
      rcases hside with h | h <;> obtain ⟨x, rfl⟩ := S.mem_side_iff.1 h <;> norm_num
      · have : (𝓝[S.tube '' {p : S.Surface × ℝ | p.2 < 0}] S.tube (x, 0)).NeBot :=
          hnb x (Iio 0) (by rw [closure_Iio]; exact self_mem_Iic)
        refine mem_closure_of_tendsto (hneg x) (eventually_nhdsWithin_of_forall ?_)
        rintro _ ⟨p, hp, rfl⟩
        exact mem_image_of_mem G (hcar.2 (ne_of_lt hp))
      · have : (𝓝[S.tube '' {p : S.Surface × ℝ | 0 < p.2}] S.tube (x, 0)).NeBot :=
          hnb x (Ioi 0) (by rw [closure_Ioi]; exact self_mem_Ici)
        refine mem_closure_of_tendsto (hpos x) (eventually_nhdsWithin_of_forall ?_)
        rintro _ ⟨p, hp, rfl⟩
        exact mem_image_of_mem G (hcar.2 (ne_of_gt hp))
    · exact hoff (himage.superset ⟨hq, hside⟩)
  refine ⟨G, ι, fun q hq => (S.collarConj_oddStretch hη hq.2).1.contMDiffWithinAt,
    fun q hq v hv => hv.map_preservesAt (S.collarConj_oddStretch hη hq.2).2, hGc, hinj, himage,
    hdense, fun q hq => ?_, fun q hq => ?_, hpos, hneg, fun q hq => ?_⟩
  · by_cases hqr : q ∈ range S.tube
    · obtain ⟨⟨x, t⟩, rfl⟩ := hqr
      rw [hG]
      exact (hb (Φ (x, t))).trans ((hΨB t (hcar.1 hq) x).trans (hb (x, t)).symm)
    · rw [hG' q hqr]
  · by_cases hqr : q ∈ range S.tube
    · obtain ⟨⟨x, t⟩, rfl⟩ := hqr
      rw [hG]
      exact hparts x ((hb (x, t)).1 hq.1) t (hcar.1 hq.2)
    · rw [hG' q hqr]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · by_cases hqr : q ∈ range S.tube
    · obtain ⟨⟨x, t⟩, rfl⟩ := hqr
      rw [hG, show ι (S.tube (x, t)) = _ from collarConj_apply he.injective _ _]
      have hx : Ψ t x = x := by
        by_cases ht : 1 + η ≤ |t|
        · exact hΨfar t x ht
        · exact hΨO t x (not_not.2 ⟨(x, t),
            ⟨hq, mem_univ _, abs_le.1 (by linarith [not_le.1 ht])⟩, rfl⟩)
      simp [Φ, hx]
    · rw [hG' q hqr, show ι q = q from collarConj_of_notMem_range hqr _]

end DecomposingSurface

end Sutured
