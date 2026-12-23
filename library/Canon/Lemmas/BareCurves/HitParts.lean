/-
The number of hits of a surface and a four-chain on parts of the surface.
-/
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.SignedZeros.Parts

/-!
# Hits by parts

## Main results

* `BareCurves.hasHits_image_iff`: the number of hits under oriented embeddings of the surface.
* `BareCurves.HasHits.add`, `BareCurves.HasHits.mono`: it is additive, and parts without hits do not
  matter.
-/

open Filter Function Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {K K' : Set S} {f : S → Room} {g : W → Room} {n n' : ℤ}

/-- Parts of the surface without hits do not matter. -/
theorem HasHits.mono (h : HasHits o K f g n) (hKK' : K ⊆ K')
    (h0 : hitSet K' f g ⊆ K ×ˢ univ) : HasHits o K' f g n := by
  obtain ⟨κ, κ', hκ, hκ', h⟩ := h
  exact ⟨κ, κ', hκ, hκ', HasZeroNumber.mono h (fun r hr => hKK' hr) fun r hr hr0 =>
    (h0 (a := (r.1, r.2)) ⟨⟨hr, r.1.2⟩, r.2.2, sub_eq_zero.1 hr0⟩).1⟩

/-- The hits on disjoint parts of the surface add up. -/
theorem HasHits.add [T2Space W] (hd : Disjoint K K') (h : HasHits o K f g n)
    (h' : HasHits o K' f g n') : HasHits o (K ∪ K') f g (n + n') := by
  obtain ⟨κ, κ', hκ, hκ', h⟩ := h
  refine ⟨κ, κ', hκ, hκ', ?_⟩
  have h1 := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_iUnion
    (V := fun b : Bool => {r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W | (r.1 : S) ∈ cond b K K'})
    (n := fun b => cond b n n') (f := fun r => f (r.1 : S) - g (r.2 : W)) ?_
    (by rintro (_ | _); exacts [h'.hasZeroNumber hκ hκ', h])
  · have h2 : (⋃ b : Bool, {r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W | (r.1 : S) ∈ cond b K K'}) =
        {r | (r.1 : S) ∈ K ∪ K'} := by
      ext r
      simp [or_comm]
    rw [h2, Fintype.sum_bool] at h1
    exact h1
  · intro b c hbc
    refine disjoint_left.2 fun r hr hr' => ?_
    rcases b <;> rcases c
    · exact hbc rfl
    · exact disjoint_left.1 hd hr' hr
    · exact disjoint_left.1 hd hr hr'
    · exact hbc rfl

/-- The empty part has no hits. -/
theorem hasHits_empty_iff : HasHits o (∅ : Set S) f g n ↔ n = 0 := by
  constructor
  · rintro ⟨κ, κ', -, -, C, _, -, hC, -, -, h⟩
    have hC0 : C = ∅ := subset_empty_iff.1 hC
    subst hC0
    rw [← h 0 (by simp) (by simp) (by simp), count, empty_inter, finsum_mem_empty]
  · rintro rfl
    obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
    obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas o
    exact ⟨κ, κ', hκ, hκ', ∅, 1, isCompact_empty, empty_subset _, by simp, one_pos, by simp [count]⟩

/-- Hits on the image of a part of the interior. -/
private theorem HasHits.image {e : S → S'} (hK : IsOpen K) (hKi : K ⊆ (𝓡∂ 2).interior S)
    (he : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e K) (hinj : InjOn e K)
    (ho : ∀ p ∈ K, (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') e p) (hei : MapsTo e K ((𝓡∂ 2).interior S'))
    {f' : S' → Room} (hf : EqOn f (f' ∘ e) K) (h : HasHits o K f g n) :
    HasHits o (e '' K) f' g n := by
  obtain ⟨κ, κ', hκ, hκ', h⟩ := h
  obtain ⟨μ, hμ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S')
  refine ⟨μ, κ', hμ, hκ', ?_⟩
  have h1 (p : (𝓡∂ 2).interior S) : ∃ q : (𝓡∂ 2).interior S', (p : S) ∈ K → (q : S') = e p := by
    by_cases hp : (p : S) ∈ K
    · exact ⟨⟨e p, hei hp⟩, fun _ => rfl⟩
    · have : Nonempty S' := ⟨e p⟩
      obtain ⟨q, hq⟩ := ((𝓡∂ 2).dense_interior (M := S')).nonempty
      exact ⟨⟨q, hq⟩, fun h => absurd h hp⟩
  choose φ hφ using h1
  have hφe : ∀ p : (𝓡∂ 2).interior S, (p : S) ∈ K →
      (fun q : (𝓡∂ 2).interior S => (φ q : S')) =ᶠ[𝓝 p] fun q => e q := fun p hp => by
    filter_upwards [continuousAt_subtype_val.eventually (hK.mem_nhds hp)] with q hq using hφ q hq
  have hint : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hint' : IsOpen ((𝓡∂ 2).interior S') := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hmap : ∀ p : (𝓡∂ 2).interior S, (p : S) ∈ K → map φ (𝓝 p) = 𝓝 (φ p) := fun p hp => by
    have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e p :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hKi hp)
        (by filter_upwards [hK.mem_nhds hp] with q hq using he.contMDiffAt (hK.mem_nhds hq))
        (ho p hp).bijective_mfderiv
    refine map_injective Subtype.val_injective ?_
    rw [hint'.isOpenEmbedding_subtypeVal.map_nhds_eq, hφ p hp, ← hloc.map_nhds_eq',
      ← hint.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map, map_map]
    exact map_congr (hφe p hp)
  refine HasZeroNumber.of_comp (Φ := fun r => (φ r.1, r.2)) (h.congr fun r hr => ?_)
    (hμ.isOrientedAtlas.prod hκ'.isOrientedAtlas) (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas)
    ⟨fun r hr => ⟨r.1, hr, (hφ r.1 hr).symm⟩, fun r hr r' hr' h => ?_, ?_⟩ (fun r hr => ?_)
      fun r hr => ?_
  · simp only [Function.comp_apply, hφ r.1 hr, hf hr]
  · have h2 : (φ r.1 : S') = φ r'.1 := congrArg (fun q => (q.1 : S')) h
    rw [hφ r.1 hr, hφ r'.1 hr'] at h2
    exact Prod.ext (Subtype.ext (hinj hr hr' h2)) (Prod.ext_iff.1 h).2
  · rintro r ⟨p, hp, hpr⟩
    exact ⟨(⟨p, hKi hp⟩, r.2), hp, Prod.ext (Subtype.ext ((hφ ⟨p, hKi hp⟩ hp).trans hpr)) rfl⟩
  · rw [nhds_prod_eq, nhds_prod_eq, ← hmap r.1 hr]
    exact (prod_map_map_eq' φ id _ _).symm
  · have hs := hκ.isOrientedAtlas.mem_source r.1
    have hs' := hκ'.isOrientedAtlas.mem_source r.2
    have h2 : (κ r.1).symm (κ r.1 r.1) = r.1 := (κ r.1).left_inv hs
    have h3 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (fun x => ((κ r.1).symm x : S)) (κ r.1 r.1) :=
      (hκ.contMDiffOn r.1).contMDiffAt ((κ r.1).open_target.mem_nhds ((κ r.1).map_source hs))
    have h4 : (fun x => (φ ((κ r.1).symm x) : S')) =ᶠ[𝓝 (κ r.1 r.1)]
        e ∘ fun x => ((κ r.1).symm x : S) :=
      ((κ r.1).tendsto_symm hs).eventually (hφe r.1 hr)
    have h5 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ e ((κ r.1).symm (κ r.1 r.1)) := by
      rw [h2]
      exact he.contMDiffAt (hK.mem_nhds hr)
    obtain ⟨h6, h7⟩ := contDiffAt_and_det_pos_of_preservesAt (hμ.contMDiffOn (φ r.1))
      (hμ.preservesAt _) (T := φ ∘ (κ r.1).symm) (x := κ r.1 r.1)
      ((h5.comp (κ r.1 r.1) h3).congr_of_eventuallyEq h4)
      ((Manifold.Orientation.PreservesAt.comp (by rw [h2]; exact ho r.1 hr)
        (hκ.preservesAt r.1 _ ((κ r.1).map_source hs)) (h5.mdifferentiableAt (by simp))
          (h3.mdifferentiableAt (by simp))).congr_of_eventuallyEq h4.symm) (by
        rw [Function.comp_apply, h2]
        exact hμ.isOrientedAtlas.mem_source _)
    obtain ⟨h6', h7'⟩ := contDiffAt_and_det_pos_of_preservesAt (hκ'.contMDiffOn r.2)
      (hκ'.preservesAt r.2) (T := (κ' r.2).symm) (x := κ' r.2 r.2)
      ((hκ'.contMDiffOn r.2).contMDiffAt ((κ' r.2).open_target.mem_nhds ((κ' r.2).map_source hs')))
      (hκ'.preservesAt r.2 _ ((κ' r.2).map_source hs')) (by rwa [(κ' r.2).left_inv hs'])
    refine ⟨h6.prodMap h6', (mul_pos h7 h7').trans_eq ?_⟩
    refine Eq.trans ?_ (congrArg ContinuousLinearMap.det (HasFDerivAt.prodMap
      (p := (κ r.1 r.1, κ' r.2 r.2)) (h6.differentiableAt (by simp)).hasFDerivAt
        (h6'.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
    exact (LinearMap.det_prodMap _ _).symm

/-- **The number of hits under an oriented embedding** of a part of the surface. -/
theorem hasHits_image_iff {e : S → S'} (hK : IsOpen K) (he : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e K)
    (hinj : InjOn e K) (ho : ∀ p ∈ K, (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') e p)
    (hb : ∀ p ∈ K, e p ∈ (𝓡∂ 2).boundary S' ↔ p ∈ (𝓡∂ 2).boundary S) {f : S' → Room} :
    HasHits o (e '' K) f g n ↔ HasHits o K (f ∘ e) g n := by
  -- only interior points count
  have hint : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have h0 : MapsTo e (K ∩ (𝓡∂ 2).interior S) ((𝓡∂ 2).interior S') := fun p hp => by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, hb p hp.1]
    exact fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hp.2, h⟩
  set L := K ∩ (𝓡∂ 2).interior S with hL
  have h1 : HasHits o K (f ∘ e) g n ↔ HasHits o L (f ∘ e) g n := by simp [HasHits, hL]
  have h2 : HasHits o (e '' K) f g n ↔ HasHits o (e '' L) f g n := by
    have h3 : e '' L = e '' K ∩ (𝓡∂ 2).interior S' := by
      refine Subset.antisymm (subset_inter (image_mono inter_subset_left) h0.image_subset) ?_
      rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, ← hb p hp]
      exact fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hp', h⟩
    rw [h3]
    simp [HasHits]
  rw [h1, h2]
  have hLo : IsOpen L := hK.inter hint
  have hLe : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e L := he.mono inter_subset_left
  have hLi : InjOn e L := hinj.mono inter_subset_left
  refine ⟨fun h => ?_, fun h =>
    h.image hLo inter_subset_right hLe hLi (fun p hp => ho p hp.1) h0 fun _ _ => rfl⟩
  -- the inverse of the embedding
  rcases L.eq_empty_or_nonempty with h3 | ⟨p₀, -⟩
  · rw [h3, image_empty] at h
    rw [h3]
    exact hasHits_empty_iff.2 (hasHits_empty_iff.1 h)
  have : Nonempty S := ⟨p₀⟩
  have hloc : ∀ p ∈ L, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hp.2
      (by filter_upwards [hLo.mem_nhds hp] with q hq using hLe.contMDiffAt (hLo.mem_nhds hq))
      (ho p hp.1).bijective_mfderiv
  have hinv : ∀ p ∈ L, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFunOn e L) (e p) := fun p hp =>
    isLocalDiffeomorphAt_invFunOn hLo hLi hp (hloc p hp)
  have h5 := h.image (e := invFunOn e L) (f' := f ∘ e) (isOpen_iff_mem_nhds.2 ?_) h0.image_subset
    (by rintro _ ⟨p, hp, rfl⟩; exact (hinv p hp).contMDiffAt.contMDiffWithinAt) ?_ ?_ ?_ ?_
  · rwa [image_image, image_congr fun p hp => hLi.leftInvOn_invFunOn hp, image_id'] at h5
  · rintro _ ⟨p, hp, rfl⟩
    rw [← (hloc p hp).map_nhds_eq']
    exact image_mem_map (hLo.mem_nhds hp)
  · exact invFunOn_injOn_image e L
  · rintro _ ⟨p, hp, rfl⟩
    refine (ho p hp.1).of_comp_right ?_ ((hinv p hp).mdifferentiableAt (by simp))
      ((hloc p hp).mdifferentiableAt (by simp))
    refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
    filter_upwards [hLo.mem_nhds hp] with q hq using (hLi.leftInvOn_invFunOn hq).symm
  · rintro _ ⟨p, hp, rfl⟩
    rw [hLi.leftInvOn_invFunOn hp]
    exact hp.2
  · rintro _ ⟨p, hp, rfl⟩
    simp [hLi.leftInvOn_invFunOn hp]

end BareCurves
