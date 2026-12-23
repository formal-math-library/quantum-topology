import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.FlipSetup
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere

/-!
# Carrying the conclusions between signed subdivisions

When the sides of one signed subdivision are carried onto those of another, the inner side of one
is a cone over its level if that of the other is, and the outer side of one is a cell bounded by
its level if that of the other is.

* `Canon.Ends.SameRegions.symm`: the inverse.
* `Canon.Ends.exists_coneMap`: a bijection of bases extends to the cones with apex off them.
* `Canon.Ends.IsConeLike.of_sameRegions`, `Canon.Ends.IsPLCell.of_sameRegions`: transport.
-/

open Set Geometry

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {K₀ K K' : SimplicialComplex ℝ E} {v : E} {P P' : E → ℝ} {pos : Prop}

/-- A piecewise-affine bijection from the space of a finite complex has an inverse. -/
theorem exists_symm_space [FiniteDimensional ℝ F] {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {t : Set F} {f : E → F} (hf : IsPiecewiseAffineBijOn f L.space t) :
    ∃ g, IsPiecewiseAffineBijOn g t L.space ∧ InvOn g f L.space t := by
  have := hL.to_subtype
  refine exists_symm (C := fun s : L.faces ↦ convexHull ℝ ((s : Finset E) : Set E))
    (fun _ ↦ convex_convexHull ℝ _) (fun s ↦ s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) ?_ hf
  ext x
  simp [SimplicialComplex.mem_space_iff]

/-- A bijection of compact sets extends to their cones from a point off their hyperplane, apex
to apex. -/
theorem exists_coneMap {S : Set E} {S' : Set F} (hS : IsCompact S) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ S S') :
    ∃ Φ : E × ℝ → F × ℝ, IsPiecewiseAffineBijOn Φ
      (coneOver (((0 : E), (1 : ℝ))) ((fun y ↦ (y, (0 : ℝ))) '' S))
      (coneOver (((0 : F), (1 : ℝ))) ((fun y ↦ (y, (0 : ℝ))) '' S')) ∧
      (∀ y ∈ S, Φ (y, 0) = (φ y, 0)) ∧ (S.Nonempty → Φ (0, 1) = (0, 1)) := by
  let a : E × ℝ := (0, 1)
  let B := (fun y ↦ (y, (0 : ℝ))) '' S
  have hφ' : IsPiecewiseAffineOn (fun p : E × ℝ ↦ ((φ p.1, 0) : F × ℝ)) B := by
    refine ((isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.inl ℝ F ℝ).toContinuousAffineMap) _).comp
      (hφ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap B) ?_) (mapsTo_univ _ _)).congr
      fun p _ ↦ rfl
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have huniq : ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + t • (z - a) → y = z ∧ s = t := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ s hs t - he
    have h1 : s = t := by simpa [a] using congrArg Prod.snd he
    subst h1
    have h2 : s • y = s • z := by simpa [a] using congrArg Prod.fst he
    exact ⟨Prod.ext ((smul_right_inj hs.1.ne').1 h2) rfl, rfl⟩
  obtain ⟨Φ, hΦ, hval⟩ := exists_isPiecewiseAffineOn_coneOver (hS.image (by fun_prop)) hφ' a
    ((0 : F), (1 : ℝ)) (Λ := {ContinuousAffineMap.const ℝ (E × ℝ) 1 -
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap}) (finite_singleton _)
    (fun y hy ↦ ⟨_, rfl, by simp [a], by obtain ⟨z, -, rfl⟩ := hy; simp⟩) huniq
  have hform : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ (a + t • (((y, 0) : E × ℝ) - a)) = (t • φ y, 1 - t) := fun y hy t ht ↦ by
    rw [hval _ (mem_image_of_mem _ hy) t ht]
    ext <;> simp [sub_eq_add_neg]
  have hpt : ∀ (y : E) (t : ℝ), a + t • (((y, 0) : E × ℝ) - a) = (t • y, 1 - t) := fun y t ↦ by
    ext <;> simp [a, sub_eq_add_neg]
  refine ⟨Φ, ⟨hΦ, ?_, ?_, ?_⟩, fun y hy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rintro _ ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
    refine ⟨((φ y, 0), t), ⟨mem_image_of_mem _ (hφ.bijOn.mapsTo hy), ht⟩, ?_⟩
    rw [hform y hy t ht]
    ext <;> simp [sub_eq_add_neg]
  · rintro _ ⟨⟨_, s⟩, ⟨⟨y, hy, rfl⟩, hs⟩, rfl⟩ _ ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩ he
    simp only at he ⊢
    rw [hform y hy s hs, hform z hz t ht, Prod.mk.injEq, sub_right_inj] at he
    obtain ⟨he, rfl⟩ := he
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [hφ.bijOn.injOn hy hz ((smul_right_inj hs0).1 he)]
  · rintro _ ⟨⟨_, t⟩, ⟨⟨y', hy', rfl⟩, ht⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.bijOn.surjOn hy'
    refine ⟨a + t • (((y, 0) : E × ℝ) - a),
      add_smul_mem_coneOver (mem_image_of_mem _ hy) ht, ?_⟩
    rw [hform y hy t ht]
    ext <;> simp [sub_eq_add_neg]
  · have := hform y hy 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt] at this
    simpa using this
  · have := hform y hy 0 ⟨le_rfl, zero_le_one⟩
    rw [hpt] at this
    simpa using this

variable [FiniteDimensional ℝ E]

/-- The level is compact. -/
theorem isCompact_levelSet (hK : K.faces.Finite) : IsCompact (levelSet K P) := by
  have hc : IsCompact K.space := hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  exact hc.of_isClosed_subset
    ((isPiecewiseAffineOn_vertexMap hK P).1.preimage_isClosed_of_isClosed hc.isClosed
      isClosed_singleton) fun _ hy ↦ hy.1

omit [FiniteDimensional ℝ E] in
/-- The level is the common part of the sides. -/
theorem levelSet_subset : levelSet K P ⊆ nonposSet K P ∩ nonnegSet K P :=
  fun _ hy ↦ ⟨⟨hy.1, hy.2.le⟩, hy.1, hy.2.ge⟩

omit [FiniteDimensional ℝ E] in
/-- On the base the values are negative or positive, as the sign says. -/
theorem IsSignedSubdivision.vertexMap_pos_iff (h : IsSignedSubdivision K₀ K v P pos) {y : E}
    (hy : y ∈ baseSet K₀ v) : 0 < vertexMap K P y ↔ pos := by
  classical
  have hyK : y ∈ K.space := by
    rw [h.subdivision.space_eq]
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    exact K₀.convexHull_subset_space hs.1 hys
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyK
  have hsub := (isCellUnion_baseSet.of_isSubdivision h.subdivision).convexHull_subset s hs
    ⟨y, hys, hy⟩
  have hb : ∀ w ∈ s, 0 < P w ↔ pos := fun w hw ↦
    h.base_sign s hs w hw (hsub (subset_convexHull ℝ _ hw))
  have hw₀ : ∀ w ∈ s, 0 < bary K w y := fun w hw ↦ (bary_pos_iff hs hys w).2 hw
  rw [vertexMap_eq_sum hs (openFace_subset_convexHull s hys)]
  refine ⟨fun hlt ↦ by_contra fun hp ↦ hlt.not_ge
    (Finset.sum_nonpos fun w hw ↦ mul_nonpos_of_nonneg_of_nonpos (hw₀ w hw).le
      (not_lt.1 fun h0 ↦ hp ((hb w hw).1 h0))), fun hp ↦ ?_⟩
  exact Finset.sum_pos (fun w hw ↦ smul_pos (hw₀ w hw) ((hb w hw).2 hp))
    (K.nonempty_of_mem_faces hs)

variable [DecidableEq E]

/-- Sides carried onto sides are carried back. -/
theorem SameRegions.symm (hK₀ : IsConeOnSurface K₀ v) (hP : IsSignedSubdivision K₀ K v P pos)
    (h : IsSignedSubdivision K₀ K' v P' pos) (hR : SameRegions K₀ K v P K' P') :
    SameRegions K₀ K' v P' K P := by
  classical
  obtain ⟨⟨g, hg, hgl, hgv⟩, k, hk, hkl, hkb⟩ := hR
  obtain ⟨⟨Kp, hKp, hKps, -⟩, Km, hKm, hKms, -⟩ := h.exists_complex hK₀
  rw [← hKms] at hg
  rw [← hKps] at hk
  obtain ⟨g', hg', hgg⟩ := exists_symm_space hKm hg
  obtain ⟨k', hk', hkk⟩ := exists_symm_space hKp hk
  have hlm : levelSet K' P' ⊆ Km.space := hKms ▸ levelSet_subset.trans inter_subset_left
  have hlp : levelSet K' P' ⊆ Kp.space := hKps ▸ levelSet_subset.trans inter_subset_right
  have hv : v ∈ Km.space := hKms ▸ by
    have hs := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
    exact ⟨K'.convexHull_subset_space hs (by simp),
      (vertexMap_vertex hs (Finset.mem_singleton_self v) P').trans_le h.vertex_neg.le⟩
  let k'' : E → E := fun y ↦ if y ∈ baseSet K₀ v then y else k' y
  have hkeq : EqOn k'' k' (nonnegSet K P) := fun y hy ↦ by
    by_cases hyB : y ∈ baseSet K₀ v
    swap
    · exact if_neg hyB
    have hp : pos := (hP.vertexMap_pos_iff hyB).1 (hy.2.lt_of_ne fun h0 ↦
      (hP.notMem_levelSet hK₀.vertex_mem).2 y hyB ⟨hy.1, h0.symm⟩)
    have hyp : y ∈ Kp.space := hKps ▸ ⟨by
      rw [h.subdivision.space_eq, ← hP.subdivision.space_eq]; exact hy.1,
      ((h.vertexMap_pos_iff hyB).2 hp).le⟩
    have := hkk.1 hyp
    rw [hkb y hyB] at this
    exact (if_pos hyB).trans this.symm
  refine ⟨⟨g', hKms ▸ hg', ?_, ?_⟩, k'', (hKps ▸ hk').congr hkeq, ?_, fun y hy ↦ if_pos hy⟩
  · rw [← hgl, (hgg.1.mono hlm).image_image]
  · conv_lhs => rw [← hgv]
    exact hgg.1 hv
  · rw [(hkeq.mono (levelSet_subset.trans inter_subset_right)).image_eq, ← hkl,
      (hkk.1.mono hlp).image_image]

/-- A cone-like inner side is carried back. -/
theorem IsConeLike.of_sameRegions (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K' v P' pos) (hR : SameRegions K₀ K v P K' P')
    (hne : (levelSet K' P').Nonempty) (hC : IsConeLike K' v P') : IsConeLike K v P := by
  obtain ⟨⟨g, hg, hgl, hgv⟩, -⟩ := hR
  obtain ⟨q, hq, hql, hqv⟩ := hC
  obtain ⟨-, Km, hKm, hKms, -⟩ := h.exists_complex hK₀
  rw [← hKms] at hg
  obtain ⟨g', hg', hgg⟩ := exists_symm_space hKm hg
  have hlm : levelSet K' P' ⊆ Km.space := hKms ▸ levelSet_subset.trans inter_subset_left
  have hφ : IsPiecewiseAffineBijOn g (levelSet K' P') (levelSet K P) :=
    ⟨hg.isPiecewiseAffineOn.mono hlm, hgl ▸ (hg.bijOn.injOn.mono hlm).bijOn_image⟩
  obtain ⟨Φ, hΦ, hΦl, hΦa⟩ := exists_coneMap (isCompact_levelSet h.finite) hφ
  refine ⟨Φ ∘ q ∘ g', hΦ.comp (hq.comp (hKms ▸ hg')), fun y hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ : y ∈ g '' levelSet K' P' := hgl.symm ▸ hy
    rw [Function.comp_apply, Function.comp_apply, hgg.1 (hlm hx), hql x hx, hΦl x hx]
  · have hv : v ∈ Km.space := hKms ▸ by
      have hs := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
      exact ⟨K'.convexHull_subset_space hs (by simp),
        (vertexMap_vertex hs (Finset.mem_singleton_self v) P').trans_le h.vertex_neg.le⟩
    have hgv' : g' v = v := by
      conv_lhs => rw [← hgv]
      exact hgg.1 hv
    rw [Function.comp_apply, Function.comp_apply, hgv', hqv, hΦa hne]

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- A cell on the outer side is carried back. -/
theorem IsPLCell.of_sameRegions (hR : SameRegions K₀ K v P K' P')
    (hB : IsPLCell 2 (nonnegSet K' P') (levelSet K' P')) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  obtain ⟨-, k, hk, hkl, -⟩ := hR
  exact hkl ▸ hB.image hk

end Canon.Ends
