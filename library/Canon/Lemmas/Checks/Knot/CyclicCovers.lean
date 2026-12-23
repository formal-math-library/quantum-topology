/-
A knot determines its cyclic branched covers.
-/
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.Covering.TwoSheets

/-!
# A knot determines its cyclic branched covers

The `n`-fold cyclic branched cover of a knot is made in two steps.  First one takes the covering of
the complement in which exactly the loops of class divisible by `n` lift to loops; then the ends
over the knot are closed.  Neither step leaves a choice: maps between two branched coverings that
are given off the branch sets extend to the branch points, and a homeomorphism of the 3-sphere that
carries one knot to another lifts to the `n`-fold cyclic branched covers.

## Main statements

* `Checks.CyclicCovers.exists_continuousMap_extension`
* `Checks.CyclicCovers.exists_homeomorph`
* `Checks.CyclicCovers.exists_homeomorph_of_isSmoothCyclicBranchedCover`
-/

open scoped Manifold ContDiff
open Set Topology Metric Filter

namespace Checks.CyclicCovers

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Extension

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {L L' : Set S3}
  {p : M → S3} {p' : M' → S3}

/-- **A branched covering is determined by its part off the branch set.**  A map between the parts
of two branched coverings off their branch sets that lies over a homeomorphism of the 3-sphere
extends to the branch points. -/
theorem exists_continuousMap_extension (g : S3 ≃ₜ S3) (h : IsBranchedCoveringOverLink L p)
    (h' : IsBranchedCoveringOverLink L' p') {φ : p ⁻¹' Lᶜ → M'} (hc : Continuous φ)
    (hφ : ∀ z, p' (φ z) = g (p z)) : ∃ Φ : C(M, M'), ∀ z : p ⁻¹' Lᶜ, Φ z = φ z := by
  have := h'.compactSpace
  have hd : IsDenseInducing (Subtype.val : p ⁻¹' Lᶜ → M) :=
    h.dense_preimage_compl.isDenseInducing_val
  have := h'.t2Space
  have hlim : ∀ x, ∃ c, Tendsto φ (comap Subtype.val (𝓝 x)) (𝓝 c) := by
    intro x
    by_cases hx : p x ∈ L
    · have := hd.comap_nhds_neBot x
      obtain ⟨c, hcl⟩ := exists_clusterPt_of_compactSpace (map φ (comap Subtype.val (𝓝 x)))
      have hpc : p' c = g (p x) := by
        have h1 : Tendsto (fun z : p ⁻¹' Lᶜ => g (p z)) (comap Subtype.val (𝓝 x))
            (𝓝 (g (p x))) :=
          ((g.continuous.comp h.continuous).tendsto x).comp tendsto_comap
        have h2 := hcl.map h'.continuous.continuousAt
          (tendsto_map'_iff.2 (h1.congr fun z => (hφ z).symm))
        exact eq_of_nhds_neBot h2
      refine ⟨c, (h'.spread c).tendsto_right_iff.2 fun U ⟨hU, hcU⟩ => ?_⟩
      obtain ⟨V, ⟨hV, hxV, hVc⟩, hVU⟩ := (h.hasBasis_nhds x hx).mem_iff.1
        ((hU.preimage (g.continuous.comp h.continuous)).mem_nhds
          (show g (p x) ∈ U from hpc ▸ hcU))
      have hVx : Subtype.val ⁻¹' V ∈ comap (Subtype.val : p ⁻¹' Lᶜ → M) (𝓝 x) :=
        preimage_mem_comap (hV.mem_nhds hxV)
      obtain ⟨z, hzC, hzV⟩ := ((frequently_map.1 (clusterPt_iff_frequently.1 hcl _
        ((h'.spread c).mem_of_mem ⟨hU, hcU⟩))).and_eventually hVx).exists
      have hT : IsPreconnected (φ '' (Subtype.val ⁻¹' V)) := by
        refine IsPreconnected.image ?_ φ hc.continuousOn
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
        exact hVc.isPreconnected
      filter_upwards [hVx] with w hw
      rw [connectedComponentIn_eq hzC]
      refine hT.subset_connectedComponentIn ⟨z, hzV, rfl⟩ ?_ ⟨w, hw, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_preimage, hφ]
      exact hVU hv
    · refine ⟨φ ⟨x, hx⟩, ?_⟩
      have := hc.continuousAt (x := ⟨x, hx⟩)
      rwa [ContinuousAt, nhds_subtype] at this
  exact ⟨⟨hd.extend φ, hd.continuous_extend hlim⟩, fun z => hd.extend_eq hc z⟩

/-- A homeomorphism between the parts of two branched coverings off their branch sets that lies over
a homeomorphism of the 3-sphere extends to a homeomorphism of the branched coverings. -/
theorem exists_homeomorph_extension (g : S3 ≃ₜ S3) (h : IsBranchedCoveringOverLink L p)
    (h' : IsBranchedCoveringOverLink L' p') (φ : (p ⁻¹' Lᶜ) ≃ₜ (p' ⁻¹' L'ᶜ))
    (hφ : ∀ z, p' (φ z) = g (p z)) : ∃ Φ : M ≃ₜ M', ∀ x, p' (Φ x) = g (p x) := by
  have := h.t2Space
  have := h'.t2Space
  obtain ⟨F, hF⟩ := exists_continuousMap_extension g h h'
    (continuous_subtype_val.comp φ.continuous) hφ
  obtain ⟨G, hG⟩ := exists_continuousMap_extension g.symm h' h
    (continuous_subtype_val.comp φ.symm.continuous) fun z => by
      rw [Homeomorph.eq_symm_apply, Function.comp_apply, ← hφ, φ.apply_symm_apply]
  have hGF : G ∘ F = id := (G.continuous.comp F.continuous).ext_on h.dense_preimage_compl
    continuous_id fun z hz => by
      rw [Function.comp_apply, hF ⟨z, hz⟩, Function.comp_apply, hG, Function.comp_apply,
        φ.symm_apply_apply, id]
  have hFG : F ∘ G = id := (F.continuous.comp G.continuous).ext_on h'.dense_preimage_compl
    continuous_id fun z hz => by
      rw [Function.comp_apply, hG ⟨z, hz⟩, Function.comp_apply, hF, Function.comp_apply,
        φ.apply_symm_apply, id]
  refine ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, F.continuous, G.continuous⟩, congrFun ?_⟩
  exact (h'.continuous.comp F.continuous).ext_on h.dense_preimage_compl
    (g.continuous.comp h.continuous) fun z hz => by
      rw [Function.comp_apply, hF ⟨z, hz⟩]
      exact hφ ⟨z, hz⟩

end Extension

section Uniqueness

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {K K' : Set S3}
  {p : M → S3} {p' : M' → S3} {n : ℕ}

/-- The solid torus without its core is connected. -/
theorem isConnected_solidTorus_diff_core :
    IsConnected {q : Circle × closedBall (0 : ℂ) 1 | (q.2 : ℂ) ≠ 0} := by
  have h1 : Subtype.val '' {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioc 0 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(‖(w : ℂ)‖, (w : ℂ).arg), ⟨⟨norm_pos_iff.2 hw, mem_closedBall_zero_iff.1 w.2⟩,
        mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I _⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      refine ⟨⟨_, ?_⟩, ?_, rfl⟩
      · simp [Complex.norm_exp, abs_of_pos hr.1, hr.2]
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
  have h2 : IsConnected {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0} := by
    have h3 := ((isConnected_Ioc (zero_lt_one (α := ℝ))).prod isConnected_univ).image
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) (by fun_prop)
    rw [← h1] at h3
    exact ⟨h3.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h3.isPreconnected⟩
  convert! (isConnected_univ (α := Circle)).prod h2 using 1
  ext q
  simp

/-- A tame knot is closed. -/
theorem isClosed_of_isTame (hK : Knot.IsTame K) : IsClosed K := by
  obtain ⟨ν, hν, rfl, -⟩ := hK
  exact ((isClosed_eq (continuous_subtype_val.comp continuous_snd)
    continuous_const).isCompact.image hν.continuous).isClosed

/-- The complement of a tame knot is connected. -/
theorem isConnected_compl_of_isTame (hK : Knot.IsTame K) : IsConnected Kᶜ := by
  have hKc := isClosed_of_isTame hK
  obtain ⟨ν, hν, hνK, hn⟩ := hK
  have : PreconnectedSpace S3 := ⟨Sphere3.isConnected_univ_sphere.isPreconnected⟩
  set T : Set S3 := ν '' {q | (q.2 : ℂ) ≠ 0} with hT
  have hTc : IsConnected T := isConnected_solidTorus_diff_core.image _ hν.continuous.continuousOn
  have hTK : T ⊆ Kᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h
    rw [← hνK] at h
    obtain ⟨q', hq', he⟩ := h
    exact hq (hν.injective he ▸ hq')
  have hKT : range ν ⊆ K ∪ T := by
    rintro _ ⟨q, rfl⟩
    by_cases hq : (q.2 : ℂ) = 0
    · exact Or.inl (hνK ▸ ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨q, hq, rfl⟩
  obtain ⟨O, hO, hKO, hON⟩ := mem_nhdsSet_iff_exists.1 hn
  -- a piece of the complement that contains the punctured tube is all of it
  have key : ∀ u v : Set S3, IsOpen u → IsOpen v → Kᶜ ⊆ u ∪ v → Kᶜ ∩ (u ∩ v) = ∅ → T ⊆ u →
      Kᶜ ⊆ u := by
    intro u v hu hv huv hd hTu
    have hW : IsClopen (Kᶜ ∩ v) := by
      refine ⟨?_, hKc.isOpen_compl.inter hv⟩
      have h1 : (Kᶜ ∩ v)ᶜ = (Kᶜ ∩ u) ∪ O := by
        ext x
        constructor
        · intro hx
          by_cases hxK : x ∈ K
          · exact Or.inr (hKO hxK)
          · exact Or.inl ⟨hxK, (huv hxK).resolve_right fun hxv => hx ⟨hxK, hxv⟩⟩
        · rintro hx ⟨hxK, hxv⟩
          have hxu : x ∈ u := hx.elim And.right fun hxO =>
            hTu ((hKT (hON hxO)).resolve_left hxK)
          exact (hd ▸ ⟨hxK, hxu, hxv⟩ : x ∈ (∅ : Set S3))
      rw [← isOpen_compl_iff, h1]
      exact (hKc.isOpen_compl.inter hu).union hO
    rcases isClopen_iff.1 hW with h | h
    · intro x hx
      exact (huv hx).resolve_right fun hxv => (h ▸ ⟨hx, hxv⟩ : x ∈ (∅ : Set S3))
    · have h0 : ν (1, 0) ∈ Kᶜ := (h ▸ mem_univ _ : ν (1, 0) ∈ Kᶜ ∩ v).1
      exact absurd (hνK ▸ ⟨_, rfl, rfl⟩) h0
  refine ⟨hTc.nonempty.mono hTK, isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_⟩
  refine (isPreconnected_iff_subset_of_disjoint.1 hTc.isPreconnected u v hu hv (hTK.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hTK) hd)).imp (key u v hu hv huv hd) ?_
  exact key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd)

/-- A homomorphism carries the classes that are `n`-th powers to such classes. -/
theorem map_mem_kerModPow {G H : Type*} [Group G] [Group H] (f : G →* H) {a : G}
    (ha : a ∈ Abelianization.kerModPow G n) : f a ∈ Abelianization.kerModPow H n := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨Abelianization.map f b, ?_⟩
  rw [powMonoidHom_apply, ← map_pow, ← powMonoidHom_apply, hb, Abelianization.map_of]

/-- If the loops that lift are those of class divisible by `n`, this stays so under another name of
the base point. -/
theorem range_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    {y : Y} (e : f x = y)
    (hf : (FundamentalGroup.map f x).range = Abelianization.kerModPow _ n) :
    (FundamentalGroup.mapOfEq f e).range = Abelianization.kerModPow _ n := by
  subst e
  rw [← hf]
  congr 1
  ext γ
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- **A knot determines its `n`-fold cyclic branched cover.**  A homeomorphism of the 3-sphere that
carries one knot to another lifts to their `n`-fold cyclic branched covers. -/
theorem exists_homeomorph (g : S3 ≃ₜ S3) (hg : g '' K = K')
    (h : IsCyclicBranchedCoveringOverKnot K n p) (h' : IsCyclicBranchedCoveringOverKnot K' n p') :
    ∃ Φ : M ≃ₜ M', ∀ x, p' (Φ x) = g (p x) := by
  have hKK' : Kᶜ = g ⁻¹' K'ᶜ := by rw [← hg, preimage_compl, preimage_image_eq _ g.injective]
  let gK : ↥Kᶜ ≃ₜ ↥K'ᶜ := g.sets hKK'
  have hq : IsCoveringMap (Kᶜ.restrictPreimage p) :=
    h.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hq' : IsCoveringMap (K'ᶜ.restrictPreimage p') :=
    h'.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hgq : IsCoveringMap (gK ∘ Kᶜ.restrictPreimage p) := hq.homeomorph_comp gK
  -- the parts off the knots are path connected and locally path connected
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace S3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hK' : IsOpen K'ᶜ := (isClosed_of_isTame h'.isTame).isOpen_compl
  have : LocallyPathConnectedSpace ↥K'ᶜ := hK'.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(p' ⁻¹' K'ᶜ) := hq'.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(p ⁻¹' Kᶜ) := hgq.locallyPathConnectedSpace
  have : ConnectedSpace ↥(p ⁻¹' Kᶜ) := isConnected_iff_connectedSpace.1 h.isConnected_preimage_compl
  have : PathConnectedSpace ↥(p ⁻¹' Kᶜ) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace ↥(p' ⁻¹' K'ᶜ) :=
    isConnected_iff_connectedSpace.1 h'.isConnected_preimage_compl
  have : PathConnectedSpace ↥(p' ⁻¹' K'ᶜ) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace ↥K'ᶜ :=
    isConnected_iff_connectedSpace.1 (isConnected_compl_of_isTame h'.isTame)
  have : PathConnectedSpace ↥K'ᶜ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty ↥(p ⁻¹' Kᶜ) := inferInstance
  obtain ⟨x', hx'⟩ := hq'.surjective_of_pathConnectedSpace (gK (Kᶜ.restrictPreimage p x))
  have hr : (FundamentalGroup.map ⟨gK ∘ Kᶜ.restrictPreimage p, hgq.continuous⟩ x).range =
      Abelianization.kerModPow _ n := by
    have hc := FundamentalGroup.map_comp_apply (gK : C(↥Kᶜ, ↥K'ᶜ))
      ⟨Kᶜ.restrictPreimage p, hq.continuous⟩ x
    let e := MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective gK (Kᶜ.restrictPreimage p x))
    ext y
    constructor
    · rintro ⟨γ, rfl⟩
      exact (hc γ).symm ▸ map_mem_kerModPow e.toMonoidHom ((h.range_map x).le ⟨γ, rfl⟩)
    · intro hy
      obtain ⟨γ, hγ⟩ := (h.range_map x).ge (map_mem_kerModPow e.symm.toMonoidHom hy)
      exact ⟨γ, (hc γ).trans ((congrArg e hγ).trans (e.apply_symm_apply y))⟩
  obtain ⟨φ, hφ, -⟩ := hgq.exists_homeomorph_of_range_eq hq' ⟨x, rfl⟩ ⟨x', hx'⟩
    ((range_mapOfEq _ _ hr).trans (range_mapOfEq _ _ (h'.range_map x')).symm)
  exact exists_homeomorph_extension g h.toIsBranchedCoveringOverLink
    h'.toIsBranchedCoveringOverLink φ fun z => congrArg Subtype.val (hφ z)

/-- The same for the smooth cyclic branched covers of smooth knots: with the identity for `g`, any
two of one knot are homeomorphic over the 3-sphere. -/
theorem exists_homeomorph_of_isSmoothCyclicBranchedCover [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {J J' : Knot.Link (𝓡 3) S3 1} {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} (g : S3 ≃ₜ S3) (hg : g '' J.carrier = J'.carrier)
    (h : Knot.IsSmoothCyclicBranchedCover n J o p)
    (h' : Knot.IsSmoothCyclicBranchedCover n J' o' p') : ∃ Φ : M ≃ₜ M', ∀ x, p' (Φ x) = g (p x) :=
  exists_homeomorph g hg h.1 h'.1

end Uniqueness

end Checks.CyclicCovers
