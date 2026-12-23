/-
A sphere inside a piece whose capping is irreducible.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.BallChart
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Splitting a piece along a sphere

If the capping of a piece is irreducible, a bicollared sphere in the piece bounds a ball in the
capping.  So the sphere cuts the piece into two pieces, of which the one inside the ball is
trivial and the other has the same capping, by a map that is unchanged somewhere.

* `KneserMilnor.exists_split`
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

private theorem isPreconnected_side {T : Set ℝ} (hT : IsPreconnected T) :
    IsPreconnected ((univ : Set S2) ×ˢ T) := by
  refine IsPreconnected.prod ?_ hT
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A bicollared sphere in a piece with irreducible capping cuts off a trivial piece and leaves
a piece with the same capping. -/
theorem exists_split [T2Space X] [CompactSpace Y] (hY : IsTopologicalManifold 3 Y)
    (hirr : Manifold3.IsIrreducible Y) {U : Set X} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {e : X → Y} (he : IsPuncturing U e) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hcU : range c ⊆ U) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧
      A ∪ B = U \ (range fun x => c (x, 0)) ∧
      ((∀ x t, 0 < t → c (x, t) ∈ B) ∧ (∀ x t, t < 0 → c (x, t) ∈ A) ∨
        (∀ x t, 0 < t → c (x, t) ∈ A) ∧ ∀ x t, t < 0 → c (x, t) ∈ B) ∧
      IsTrivialPiece A ∧ ∃ e' : X → Y, IsPuncturing B e' ∧
        ∃ V ⊆ B, IsOpen V ∧ V.Nonempty ∧ EqOn e' e V := by
  have := hY.t2Space
  obtain ⟨x₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hcc : IsOpenEmbedding (e ∘ c) := by
    refine he.1.comp (f := fun q => (⟨c q, hcU ⟨q, rfl⟩⟩ : U)) ?_
    exact hUo.isOpenEmbedding_subtypeVal.of_comp _ hc
  obtain ⟨f, hf, hfo, hfS⟩ := hirr _ hcc
  -- turn the collar so that it leaves the ball in the positive direction
  obtain ⟨d, hd, hdS, hdr, hdside, hdflip⟩ : ∃ d : S2 × ℝ → X, IsOpenEmbedding d ∧
      (range fun x => d (x, 0)) = (range fun x => c (x, 0)) ∧ range d = range c ∧
      (∀ x t, 0 < t → e (d (x, t)) ∉ range f) ∧
      ((∀ x t, d (x, t) = c (x, t)) ∨ ∀ x t, d (x, t) = c (x, -t)) := by
    rcases exists_side_disjoint hcc hf hfo hfS with h | h
    · exact ⟨c, hc, rfl, rfl, h, .inl fun _ _ => rfl⟩
    · let r : S2 × ℝ ≃ₜ S2 × ℝ := (Homeomorph.refl S2).prodCongr (Homeomorph.neg ℝ)
      refine ⟨c ∘ r, hc.comp r.isOpenEmbedding, ?_, r.surjective.range_comp c, fun x t ht => ?_,
        .inr fun _ _ => rfl⟩
      · simp [r]
      · exact h x (-t) (neg_neg_of_pos ht)
  have hdc : IsOpenEmbedding (e ∘ d) := by
    refine he.1.comp (f := fun q => (⟨d q, hcU (hdr ▸ ⟨q, rfl⟩)⟩ : U)) ?_
    exact hUo.isOpenEmbedding_subtypeVal.of_comp _ hd
  have hfS' : f '' {x | ‖(x : E3)‖ = 1} = range fun x => (e ∘ d) (x, 0) := by
    rw [hfS, show (fun x => (e ∘ c) (x, (0 : ℝ))) = e ∘ fun x => c (x, 0) from rfl,
      show (fun x => (e ∘ d) (x, (0 : ℝ))) = e ∘ fun x => d (x, 0) from rfl, range_comp,
      range_comp, hdS]
  obtain ⟨i, hi, hiB, hiS, -⟩ := exists_ballChart hdc hf hfo hfS' hdside
  set Z : Set Y := (e '' U)ᶜ with hZdef
  have hmem : ∀ y ∉ Z, ∃ x ∈ U, e x = y := fun y hy => not_not.1 hy
  have hec : ContinuousOn e U := he.continuousOn
  set A : Set X := U ∩ e ⁻¹' (i '' ball 0 1)
  set B : Set X := U ∩ e ⁻¹' (i '' closedBall 0 1)ᶜ
  have hcl : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : E3) 1).image hi.continuous).isClosed
  have hAo : IsOpen A := hec.isOpen_inter_preimage hUo (hi.isOpenMap _ isOpen_ball)
  have hBo : IsOpen B := hec.isOpen_inter_preimage hUo hcl.isOpen_compl
  have hS : e '' (range fun x => c (x, 0)) = i '' sphere 0 1 := by
    rw [← hdS, ← range_comp, hiS]
    rfl
  have hAimg : e '' A = i '' ball 0 1 \ Z := by
    rw [image_inter_preimage, inter_comm, hZdef, sdiff_compl]
  have hBimg : e '' B = (i '' closedBall 0 1)ᶜ \ Z := by
    rw [image_inter_preimage, inter_comm, hZdef, sdiff_compl]
  have hYc : PreconnectedSpace Y := he.preconnectedSpace hY hUc
  have hZf : Z.Finite := he.2
  -- the trivial side
  have hAc : IsPreconnected A := by
    refine he.isPreconnected_of_image inter_subset_left (hAimg ▸ ?_)
    exact isPreconnected_diff_finite hY (hi.isOpenMap _ isOpen_ball)
      ((convex_ball _ _).isPreconnected.image _ hi.continuous.continuousOn) hZf
  have hAtriv : IsTrivialPiece A := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨w⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    let I := hi.toOpenPartialHomeomorph i
    let Ψ := (I.symm.trans OpenPartialHomeomorph.univUnitBall.symm).trans
      (stereographic' 3 w).symm
    have hΨs : Ψ.source = i '' ball 0 1 := by
      ext y
      simp only [Ψ, I, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, stereographic'_target, preimage_univ,
        inter_univ, OpenPartialHomeomorph.univUnitBall_target, mem_inter_iff, mem_range,
        mem_preimage]
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        exact ⟨z, by rwa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, by rwa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]⟩
    have hΨt : Ψ.target = {w}ᶜ := by
      ext y
      simp [Ψ, I, OpenPartialHomeomorph.univUnitBall]
    refine ⟨Ψ ∘ e, ?_, ?_⟩
    · have hA : A = U ∩ e ⁻¹' Ψ.source := by rw [hΨs]
      refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact continuousOn_iff_continuous_domRestrict.1
          (Ψ.continuousOn.comp (hec.mono inter_subset_left) fun x hx => hΨs.symm ▸ hx.2)
      · exact injOn_iff_injective.1 (Ψ.injOn.comp (he.injOn.mono inter_subset_left)
          fun x hx => hΨs.symm ▸ hx.2)
      · intro V hV
        rw [domRestrict_eq, image_comp, image_comp]
        exact Ψ.isOpen_image_of_subset_source
          (he.isOpen_image (fun x ⟨z, _, hz⟩ => hz ▸ z.2.1) (hAo.isOpenMap_subtype_val V hV))
          (by rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩; exact hΨs.symm ▸ z.2.2)
    · rw [image_comp, hAimg]
      refine ((hZf.image Ψ).insert w).subset fun y hy => ?_
      by_contra h
      rw [mem_insert_iff, not_or] at h
      obtain ⟨x, hx, rfl⟩ : y ∈ Ψ '' Ψ.source := by
        rw [show (Ψ : Y → _) '' Ψ.source = Ψ.target from Ψ.toPartialEquiv.image_source_eq_target,
          hΨt]
        exact h.1
      exact hy ⟨x, ⟨hΨs ▸ hx, fun hxZ => h.2 ⟨x, hxZ, rfl⟩⟩, rfl⟩
  -- the other side, by collapsing the ball
  obtain ⟨K, hKs, hKt, hKid⟩ := exists_collapse hi
  have hKB : K.source ∩ Zᶜ = e '' B := by rw [hKs, hBimg]; rfl
  have hW : univ \ insert (i 0) (K '' (Z ∩ K.source)) = K '' (K.source ∩ Zᶜ) := by
    ext y
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_insert_iff, not_or]
    constructor
    · rintro ⟨hy, hyZ⟩
      obtain ⟨x, hx, rfl⟩ : y ∈ K '' K.source := by
        rw [show (K : Y → Y) '' K.source = K.target from K.toPartialEquiv.image_source_eq_target,
          hKt]
        exact hy
      exact ⟨x, ⟨hx, fun h => hyZ ⟨x, ⟨h, hx⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxZ⟩, rfl⟩
      refine ⟨by simpa [hKt] using K.map_source hx, fun ⟨z, ⟨hz, hzs⟩, hzx⟩ => hxZ ?_⟩
      exact K.injOn hzs hx hzx ▸ hz
  have hfin' : (insert (i 0) (K '' (Z ∩ K.source))).Finite :=
    ((hZf.inter_of_left _).image K).insert _
  have hBc : IsPreconnected B := by
    refine he.isPreconnected_of_image inter_subset_left (hKB ▸ ?_)
    have h : K.source ∩ Zᶜ = K.symm '' (univ \ insert (i 0) (K '' (Z ∩ K.source))) := by
      rw [hW]
      exact (K.toPartialEquiv.symm_image_image_of_subset_source inter_subset_left).symm
    rw [h]
    refine (isPreconnected_diff_finite hY isOpen_univ hYc.isPreconnected_univ hfin').image _ ?_
    rw [hW]
    exact K.continuousOn_symm.mono (image_subset_iff.2 fun x hx => K.map_source hx.1)
  have hin : ∀ {x}, x ∈ B → e x ∈ K.source := fun hx => hKs.symm ▸ hx.2
  have he' : IsPuncturing B (K ∘ e) := by
    refine ⟨.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
        (K.continuousOn.comp (hec.mono inter_subset_left) fun x hx => hin hx))
      (injOn_iff_injective.1 (K.injOn.comp (he.injOn.mono inter_subset_left) fun x hx => hin hx))
      fun V hV => ?_, ?_⟩
    · rw [domRestrict_eq, image_comp, image_comp]
      exact K.isOpen_image_of_subset_source
        (he.isOpen_image (fun x ⟨z, _, hz⟩ => hz ▸ z.2.1) (hBo.isOpenMap_subtype_val V hV))
        (by rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩; exact hin z.2)
    · rw [image_comp, ← hKB, ← hW, ← compl_eq_univ_sdiff, compl_compl]
      exact hfin'
  -- where the collapse changes nothing
  have hcl2 : IsClosed (i '' closedBall 0 2) :=
    ((isCompact_closedBall (0 : E3) 2).image hi.continuous).isClosed
  have hV : ((i '' closedBall 0 2)ᶜ \ Z).Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E3 2
    refine ((dense_compl_finite hY hZf).inter_open_nonempty _
      hcl2.isOpen_compl ⟨i v, fun ⟨w, hw, hwv⟩ => ?_⟩).mono fun y hy => hy
    exact absurd (hi.injective hwv ▸ mem_closedBall_zero_iff.1 hw) (not_le.2 hv)
  obtain ⟨y, hy, hyZ⟩ := hV
  obtain ⟨z, hz, rfl⟩ := hmem y hyZ
  have hVB : U ∩ e ⁻¹' (i '' closedBall 0 2)ᶜ ⊆ B := fun x hx =>
    ⟨hx.1, fun h => hx.2 (image_mono (closedBall_subset_closedBall one_le_two) h)⟩
  -- the two sides of the collar
  have hdmem : ∀ q, d q ∈ U := fun q => hcU (hdr ▸ mem_range_self q)
  have hdA : ∀ x t, 0 < t → d (x, t) ∈ B := fun x t ht =>
    ⟨hdmem _, fun h => hdside x t ht (hiB ▸ h)⟩
  have hAB : A ∪ B = U \ (range fun x => c (x, 0)) := by
    ext x
    constructor
    · rintro (⟨hxU, z, hz, hzx⟩ | ⟨hxU, hx⟩) <;> refine ⟨hxU, fun hxS => ?_⟩ <;>
        obtain ⟨w, hw, hwx⟩ := hS.subset (mem_image_of_mem e hxS)
      · rw [hi.injective (hzx.trans hwx.symm), mem_ball_zero_iff] at hz
        exact absurd (mem_sphere_zero_iff_norm.1 hw) hz.ne
      · exact hx ⟨w, sphere_subset_closedBall hw, hwx⟩
    · rintro ⟨hxU, hxS⟩
      by_cases h : e x ∈ i '' closedBall 0 1
      · obtain ⟨w, hw, hwx⟩ := h
        refine .inl ⟨hxU, w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 =>
          hxS ?_), hwx⟩
        obtain ⟨s, hs, hse⟩ := hS.superset ⟨w, mem_sphere_zero_iff_norm.2 h1, rfl⟩
        rwa [← he.injOn (hcU (range_comp_subset_range (fun x => (x, (0 : ℝ))) c hs)) hxU
          (hse.trans hwx)]
      · exact .inr ⟨hxU, h⟩
  have hdisj : Disjoint A B := disjoint_left.2 fun x hx hx' =>
    hx'.2 (image_mono ball_subset_closedBall hx.2)
  have hdB : ∀ x t, t < 0 → d (x, t) ∈ A := by
    have hneg : d '' univ ×ˢ Iio 0 ⊆ A ∪ B := by
      rw [hAB, ← hdS]
      rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨hdmem _, fun ⟨w, hw⟩ => (ne_of_lt (mem_Iio.1 ht))
        (congrArg Prod.snd (hd.injective hw)).symm⟩
    have hne : (d '' univ ×ˢ Iio 0 ∩ A).Nonempty := by
      -- a point of the sphere is a limit of the open ball
      set z₀ := e (d (x₀, 0))
      obtain ⟨w, hw, hwz⟩ : z₀ ∈ i '' sphere 0 1 := hiS.superset ⟨x₀, rfl⟩
      have hnh : i ⁻¹' (range (e ∘ d) \ Z) ∈ 𝓝 w := by
        refine hi.continuous.continuousAt.preimage_mem_nhds
          ((hdc.isOpen_range.sdiff hZf.isClosed).mem_nhds ?_)
        rw [hwz]
        exact ⟨⟨(x₀, 0), rfl⟩, fun h => h ⟨_, hdmem _, rfl⟩⟩
      have hwc : w ∈ closure (ball (0 : E3) 1) := by
        rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hw
      obtain ⟨v, ⟨⟨⟨x, t⟩, hxt⟩, -⟩, hv⟩ := mem_closure_iff_nhds.1 hwc _ hnh
      have hxt' : e (d (x, t)) = i v := hxt
      refine ⟨d (x, t), ⟨(x, t), ⟨trivial, mem_Iio.2 (lt_of_le_of_ne (le_of_not_gt fun ht => ?_) fun ht => ?_)⟩,
        rfl⟩, hdmem _, v, hv, hxt'.symm⟩
      · exact hdside x t ht (hiB ▸ hxt' ▸ mem_image_of_mem i (ball_subset_closedBall hv))
      · subst ht
        obtain ⟨u, hu, huv⟩ : i v ∈ i '' sphere 0 1 := hiS.superset ⟨x, hxt'⟩
        rw [← hi.injective huv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hv
        exact lt_irrefl _ hv
    intro x t ht
    exact ((isPreconnected_side isPreconnected_Iio).image d hd.continuous.continuousOn)
      |>.subset_left_of_subset_union hAo hBo hdisj hneg hne ⟨(x, t), ⟨trivial, ht⟩, rfl⟩
  refine ⟨A, B, hAo, hBo, hAc, hBc, hdisj, hAB, ?_, hAtriv, K ∘ e, he',
    U ∩ e ⁻¹' (i '' closedBall 0 2)ᶜ, hVB,
    hec.isOpen_inter_preimage hUo hcl2.isOpen_compl, ⟨z, hz, hy⟩, fun x hx => hKid _ hx.2⟩
  rcases hdflip with h | h
  · exact .inl ⟨fun x t ht => h x t ▸ hdA x t ht, fun x t ht => h x t ▸ hdB x t ht⟩
  · refine .inr ⟨fun x t ht => ?_, fun x t ht => ?_⟩
    · have := hdB x (-t) (neg_neg_of_pos ht)
      rwa [h, neg_neg] at this
    · have := hdA x (-t) (neg_pos.2 ht)
      rwa [h, neg_neg] at this

end KneserMilnor
