/-
Trivial pieces and planar pieces.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Bridge.Proofs.KneserMilnor.SphereCollar
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Trivial pieces and planar pieces

* `KneserMilnor.isTrivialPiece_range`: a product of the sphere and the line is trivial.
* `KneserMilnor.IsTrivialPiece.exists_openEmbedding_space`: a trivial piece which is not a whole
  sphere is open in space.
* `KneserMilnor.isTrivialPiece_of_isPlanar`: a component of a cut space with compact planar
  closure is trivial.
* `KneserMilnor.IsSphereSystem.exists_collar_univ`, `KneserMilnor.IsSphereSystem.finite_spheres`.
* `KneserMilnor.IsSphereSystem.exists_pushIn`,
  `KneserMilnor.IsSphereSystem.connectedComponentIn_pos_eq`.
* `KneserMilnor.IsSphereSystem.isPlanar_piece`: a piece whose positive part is open in space is
  planar, the zeros being pushed into the positive part.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem isPreconnected_univ_S2 : IsPreconnected (univ : Set S2) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A product of the sphere and the line is trivial. -/
theorem isTrivialPiece_range [Nonempty X] {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) :
    IsTrivialPiece (range c) := by
  obtain ⟨r, hr, -, hrange⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  set g : X → S3 := fun x => Canon.toSphereThree (r (invFun c x))
  have : Nonempty (S2 × ℝ) := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have hgc : g ∘ c = Canon.toSphereThree ∘ r := funext fun p => by
    simp [g, leftInverse_invFun hc.injective p]
  refine ⟨g, ?_, ?_⟩
  · rw [show (range c).domRestrict g = (g ∘ c) ∘ hc.isEmbedding.toHomeomorph.symm from
      funext fun x => by
        simp only [Set.domRestrict_apply, comp_apply]
        exact congrArg g (congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply x)).symm,
      hgc]
    exact (Canon.isOpenEmbedding_toSphereThree.comp hr).comp
      (Homeomorph.isOpenEmbedding _)
  · rw [← range_comp, hgc, range_comp, hrange, image_compl_eq_range_sdiff_image
      Canon.isOpenEmbedding_toSphereThree.injective,
      Canon.range_toSphereThree, compl_sdiff, image_singleton, compl_compl]
    exact (finite_singleton _).union (finite_singleton _)

/-- A trivial piece which is not a whole sphere is open in space. -/
theorem IsTrivialPiece.exists_openEmbedding_space {U : Set X} (hU : IsTrivialPiece U)
    (hUo : IsOpen U) (hne : ∀ e : X → S3, IsPuncturing U e → e '' U ≠ univ) :
    ∃ f : X → E3, IsOpenEmbedding (U.domRestrict f) := by
  obtain ⟨e, he⟩ := hU
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 (hne e he)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set st := stereographic' 3 p
  have hsrc : MapsTo e U st.source := fun x hx => by
    rw [stereographic'_source]
    exact fun h => hp ⟨x, hx, h⟩
  refine ⟨st ∘ e, isOpenEmbedding_domRestrict hUo (st.continuousOn.comp he.continuousOn hsrc)
    (st.injOn.comp he.injOn hsrc) fun V hVU hV => ?_⟩
  rw [image_comp]
  exact st.isOpen_image_of_subset_source (he.isOpen_image hVU hV)
    ((image_mono hVU).trans hsrc.image_subset)

/-- An open connected part of the three-sphere with frontier in disjoint spheres and finitely many
points is the sphere less finitely many points. -/
private theorem exists_puncturing_of_frontier (n : ℕ) :
    ∀ 𝔉 : Set (Set S3), 𝔉.Finite → 𝔉.ncard ≤ n → 𝔉.PairwiseDisjoint id →
      (∀ S ∈ 𝔉, IsBicollared S) → ∀ Z : Set S3, Z.Finite → ∀ Q, IsOpen Q → IsPreconnected Q →
        Q.Nonempty → Disjoint Q (⋃₀ 𝔉 ∪ Z) → frontier Q ⊆ ⋃₀ 𝔉 ∪ Z →
          ∃ e : S3 → S3, IsPuncturing Q e := by
  induction n with
  | zero =>
    intro 𝔉 hfin hcard _ _ Z hZ Q hQ _ hQn hd hfr
    obtain rfl : 𝔉 = ∅ := (ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
    rw [sUnion_empty, empty_union] at hd hfr
    refine ⟨id, hQ.isOpenEmbedding_subtypeVal, ?_⟩
    rw [image_id]
    refine hZ.subset fun x hx => by_contra fun hxZ => hx ?_
    have hM : TopManifold.IsTopologicalManifold 3 S3 := .of_chartedSpace_euclideanSpace
    have hconn : IsPreconnected (univ \ Z : Set S3) := isPreconnected_diff_finite hM isOpen_univ
      (by
        rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
        exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1) hZ
    have hmeet : ((univ \ Z) ∩ Q : Set S3).Nonempty :=
      hQn.mono fun y hy => ⟨⟨mem_univ y, fun hyZ => disjoint_left.1 hd hy hyZ⟩, hy⟩
    refine hconn.subset_left_of_subset_union hQ isClosed_closure.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) (fun y hy => ?_) hmeet
      (show x ∈ univ \ Z from ⟨mem_univ x, hxZ⟩)
    by_cases hyc : y ∈ closure Q
    · exact .inl (by_contra fun hyQ => hy.2 (hfr (hQ.frontier_eq.superset ⟨hyc, hyQ⟩)))
    · exact .inr hyc
  | succ n ih =>
    intro 𝔉 hfin hcard hpd hbic Z hZ Q hQ hQc hQn hd hfr
    rcases 𝔉.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · exact ih ∅ hfin (by simp) hpd hbic Z hZ Q hQ hQc hQn hd hfr
    obtain ⟨c₀, hc₀, hc₀S⟩ := hbic S hS
    obtain ⟨f, hf, hfo, hfS⟩ := Manifold3.exists_ball_of_bicollar_sphere hc₀
    obtain ⟨c, hc, hcS, hside⟩ : ∃ c : S2 × ℝ → S3, IsOpenEmbedding c ∧
        (range fun x => c (x, 0)) = S ∧ ∀ x t, 0 < t → c (x, t) ∉ range f := by
      rcases exists_side_disjoint hc₀ hf hfo hfS with h | h
      · exact ⟨c₀, hc₀, hc₀S, h⟩
      · refine ⟨fun q => c₀ (q.1, -q.2), hc₀.comp
          (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding), ?_,
          fun x t ht => h x (-t) (by linarith)⟩
        simp [hc₀S]
    obtain ⟨i₀, hi₀, -, hi₀S, -⟩ :=
      exists_ballChart hc hf hfo (hfS.trans (hc₀S.trans hcS.symm)) hside
    rw [hcS] at hi₀S
    have hQS : Disjoint Q S :=
      hd.mono_right ((subset_sUnion_of_mem hS).trans subset_union_left)
    obtain ⟨i, hi, hiS, hQi⟩ : ∃ i : E3 → S3, IsOpenEmbedding i ∧ i '' sphere 0 1 = S ∧
        Disjoint Q (i '' closedBall 0 1) := by
      have hsplit : i₀ '' closedBall 0 1 = i₀ '' ball 0 1 ∪ S := by
        rw [← hi₀S, ← image_union, ball_union_sphere]
      rcases (Q ∩ i₀ '' ball 0 1).eq_empty_or_nonempty with h | h
      · exact ⟨i₀, hi₀, hi₀S, by
          rw [hsplit]
          exact (disjoint_iff_inter_eq_empty.2 h).union_right hQS⟩
      obtain ⟨k, hk, -, hkc, hkS⟩ := exists_ball_compl (Homeomorph.refl S3) hi₀
      refine ⟨k, hk, hkS.trans hi₀S, ?_⟩
      rw [hkc, disjoint_compl_right_iff_subset]
      refine hQc.subset_left_of_subset_union (hi₀.isOpenMap _ isOpen_ball)
        (((isCompact_closedBall _ _).image hi₀.continuous).isClosed.isOpen_compl)
        (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy))
        (fun y hy => ?_) h
      by_cases hyb : y ∈ i₀ '' closedBall 0 1
      · exact .inl ((hsplit.subset hyb).resolve_right (disjoint_left.1 hQS hy))
      · exact .inr hyb
    obtain ⟨K, hKs, hKt, -⟩ := exists_collapse hi
    have hQK : Q ⊆ K.source := hKs ▸ subset_compl_iff_disjoint_right.2 hQi
    have hiball : Disjoint (closure Q) (i '' ball 0 1) :=
      ((hQi.mono_right (image_mono ball_subset_closedBall)).closure_left
        (hi.isOpenMap _ isOpen_ball))
    set 𝔉' : Set (Set S3) := {T ∈ 𝔉 | T ≠ S ∧ T ⊆ K.source}
    have hsub : 𝔉' ⊆ 𝔉 \ {S} := fun T hT => ⟨hT.1, hT.2.1⟩
    have hcard' : ((K '' ·) '' 𝔉').ncard ≤ n := by
      have h1 : ((K '' ·) '' 𝔉').ncard ≤ 𝔉'.ncard := ncard_image_le (hfin.sdiff.subset hsub)
      have h2 : 𝔉'.ncard ≤ (𝔉 \ {S}).ncard := ncard_le_ncard hsub hfin.sdiff
      have h3 := ncard_sdiff_singleton_add_one hS hfin
      omega
    obtain ⟨e, he⟩ := ih ((K '' ·) '' 𝔉') ((hfin.sdiff.subset hsub).image _) hcard' (by
        rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
        exact (hpd hT.1 hT'.1 fun h => hne (by rw [h])).image K.injOn hT.2.2 hT'.2.2) (by
        rintro _ ⟨T, hT, rfl⟩
        obtain ⟨cT, hcT, hcTT, hcTK⟩ := (hbic T hT.1).exists_collar_subset K.open_source hT.2.2
        refine ⟨K ∘ cT, ?_, ?_⟩
        · exact IsOpenEmbedding.of_continuous_injective_isOpenMap
            (K.continuousOn.comp_continuous hcT.continuous fun p => hcTK (mem_range_self p))
            (fun p q h => hcT.injective
              (K.injOn (hcTK (mem_range_self p)) (hcTK (mem_range_self q)) h))
            fun V hV => by
              rw [image_comp]
              exact K.isOpen_image_of_subset_source (hcT.isOpenMap _ hV)
                ((image_subset_range _ _).trans hcTK)
        · rw [← hcTT]
          exact range_comp K fun x => cT (x, (0 : ℝ)))
      (K '' (Z ∩ K.source) ∪ {i 0}) (((hZ.inter_of_left _).image _).union (finite_singleton _))
      (K '' Q) (K.isOpen_image_of_subset_source hQ hQK)
      (hQc.image _ (K.continuousOn.mono hQK)) (hQn.image _) (by
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ (⟨_, ⟨T, hT, rfl⟩, y, hy, hyx⟩ | ⟨y, ⟨hy, hys⟩, hyx⟩ | h)
        · exact disjoint_left.1 hd hx
            (.inl ⟨T, hT.1, K.injOn (hT.2.2 hy) (hQK hx) hyx ▸ hy⟩)
        · exact disjoint_left.1 hd hx (.inr (K.injOn hys (hQK hx) hyx ▸ hy))
        · exact (hKt.subset (K.map_source (hQK hx))) h) (by
        intro y hy
        rw [(K.isOpen_image_of_subset_source hQ hQK).frontier_eq] at hy
        by_cases hyt : y ∈ K.target
        swap
        · exact .inr (.inr (not_not.1 fun h => hyt (hKt ▸ h)))
        obtain ⟨x, hx, rfl⟩ : ∃ x ∈ K.source, K x = y :=
          ⟨K.symm y, K.map_target hyt, K.right_inv hyt⟩
        have hxcl : x ∈ closure Q := mem_closure_iff.2 fun W hW hxW => by
          obtain ⟨_, ⟨w, ⟨hwW, hws⟩, rfl⟩, q, hq, hqw⟩ := mem_closure_iff.1 hy.1
            (K '' (W ∩ K.source))
            (K.isOpen_image_of_subset_source (hW.inter K.open_source) inter_subset_right)
            ⟨x, ⟨hxW, hx⟩, rfl⟩
          exact ⟨w, hwW, K.injOn (hQK hq) hws hqw ▸ hq⟩
        have hxQ : x ∉ Q := fun h => hy.2 ⟨x, h, rfl⟩
        rcases hfr (hQ.frontier_eq.superset ⟨hxcl, hxQ⟩) with ⟨T, hT, hxT⟩ | hxZ
        · refine .inl ⟨K '' T, ⟨T, ⟨hT, ?_, ?_⟩, rfl⟩, x, hxT, rfl⟩
          · rintro rfl
            exact (hKs ▸ hx) ((image_mono sphere_subset_closedBall) (hiS.superset hxT))
          · rw [hKs, subset_compl_iff_disjoint_right]
            have hTc := (hbic T hT).isConnected.isPreconnected
            have hTS : Disjoint T (i '' sphere 0 1) := hiS ▸ hpd hT hS (fun h => by
              subst h
              exact (hKs ▸ hx) (image_mono sphere_subset_closedBall (hiS.superset hxT)))
            have hcl : i '' closedBall 0 1 = i '' ball 0 1 ∪ i '' sphere 0 1 := by
              rw [← image_union, ball_union_sphere]
            rw [hcl]
            refine Disjoint.union_right (disjoint_iff_inter_eq_empty.2 ?_) hTS
            by_contra hne
            have := hTc.subset_left_of_subset_union (hi.isOpenMap _ isOpen_ball)
              (((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl)
              (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy))
              (fun y hy => by
                by_cases hyb : y ∈ i '' closedBall 0 1
                · exact .inl ((hcl.subset hyb).resolve_right (disjoint_left.1 hTS hy))
                · exact .inr hyb) (nonempty_iff_ne_empty.2 hne) hxT
            exact disjoint_left.1 hiball hxcl this
        · exact .inr (.inl ⟨x, ⟨hxZ, hx⟩, rfl⟩))
    refine ⟨e ∘ K, ?_, by rw [image_comp]; exact he.2⟩
    refine isOpenEmbedding_domRestrict hQ
      (he.continuousOn.comp (K.continuousOn.mono hQK) (mapsTo_image K Q))
      (he.injOn.comp (K.injOn.mono hQK) (mapsTo_image K Q)) fun V hVQ hV => ?_
    rw [image_comp]
    exact he.isOpen_image (image_mono hVQ)
      (K.isOpen_image_of_subset_source hV (hVQ.trans hQK))

variable [T2Space X] [LocallyConnectedSpace X]

/-- A component of a cut space with compact planar closure is trivial. -/
theorem isTrivialPiece_of_isPlanar {F : Set (Set X)} (hF : IsSphereFamily F) {P : Set X}
    (hP : P ∈ cutComponents F) (hcpt : IsCompact (closure P)) (hpl : IsPlanar (closure P)) :
    IsTrivialPiece P := by
  obtain ⟨U, hU, hPU, f, hf⟩ := hpl
  obtain ⟨hPc, hPn, hPcut⟩ := cutComponents_spec hP
  have hPo := hF.isOpen_of_mem hP
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hfi : InjOn f U := injOn_iff_injective.2 hf.injective
  set s := Canon.toSphereThree
  have hs : IsOpenEmbedding s := Canon.isOpenEmbedding_toSphereThree
  set g := s ∘ f
  have hgc : ContinuousOn g U := hs.continuous.comp_continuousOn hfc
  have hgi : InjOn g U := hs.injective.comp_injOn hfi
  have hgo : ∀ V ⊆ U, IsOpen V → IsOpen (g '' V) := fun V hVU hV => by
    rw [image_comp]
    exact hs.isOpenMap _ (isOpen_image_of_domRestrict hf hVU hV)
  set F' := {S ∈ F | S ⊆ closure P}
  have hfr : closure P \ P ⊆ ⋃₀ F' := by
    rintro y ⟨hy, hyP⟩
    obtain ⟨S, hS, hyS⟩ : y ∈ ⋃₀ F := by
      by_contra hyF
      obtain ⟨z, hz, hzP⟩ := mem_closure_iff.1 hy _
        (hF.isOpen_cut.connectedComponentIn (x := y)) (mem_connectedComponentIn hyF)
      exact hyP (subset_of_mem_cutComponents hP isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ⟨z, hz, hzP⟩ (mem_connectedComponentIn hyF))
    refine ⟨S, ⟨hS, ?_⟩, hyS⟩
    obtain ⟨c, hc, hcS, hcF⟩ := hF.exists_collar hS
    obtain ⟨v, hv⟩ := hcS.superset hyS
    obtain ⟨_, ⟨⟨x, t⟩, rfl⟩, hxP⟩ := mem_closure_iff.1 hy _ hc.isOpen_range ⟨_, hv⟩
    have ht : t ≠ 0 := by
      rintro rfl
      exact hPcut hxP ⟨S, hS, hcS.subset ⟨x, rfl⟩⟩
    obtain ⟨J, hJc, hJ0, htJ, hJcl⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ (0 : ℝ) ∉ J ∧ t ∈ J ∧
        (0 : ℝ) ∈ closure J := by
      rcases ht.lt_or_gt with h | h
      · exact ⟨Iio 0, isPreconnected_Iio, self_notMem_Iio, h, by simp⟩
      · exact ⟨Ioi 0, isPreconnected_Ioi, self_notMem_Ioi, h, by simp⟩
    have hsub : c '' univ ×ˢ J ⊆ P := subset_of_mem_cutComponents hP
      ((isPreconnected_univ_S2.prod hJc).image _ hc.continuous.continuousOn)
      (by
        rintro _ ⟨⟨u, w⟩, ⟨-, hw⟩, rfl⟩
        exact collar_mem_cut hc hcS hcF u fun h => hJ0 (h ▸ hw))
      ⟨_, ⟨(x, t), ⟨trivial, htJ⟩, rfl⟩, hxP⟩
    rintro z hz
    obtain ⟨u, rfl⟩ := hcS.superset hz
    refine closure_mono hsub (image_closure_subset_closure_image hc.continuous ⟨(u, 0), ?_, rfl⟩)
    rw [closure_prod_eq, closure_univ]
    exact ⟨trivial, hJcl⟩
  have hF'U : ∀ S ∈ F', S ⊆ U := fun S hS => hS.2.trans hPU
  have hPU' : P ⊆ U := subset_closure.trans hPU
  obtain ⟨e, he⟩ := exists_puncturing_of_frontier ((g '' ·) '' F').ncard ((g '' ·) '' F')
    ((hF.finite.subset fun S hS => hS.1).image _) le_rfl (by
      rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      exact (hF.pairwiseDisjoint hS.1 hT.1 fun h => hne (by rw [h])).image hgi (hF'U S hS)
        (hF'U T hT)) (by
      rintro _ ⟨S, hS, rfl⟩
      obtain ⟨c, hc, hcS, hcU⟩ := (hF.isBicollared S hS.1).exists_collar_subset hU (hF'U S hS)
      refine ⟨g ∘ c, IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hgc.comp_continuous hc.continuous fun p => hcU (mem_range_self p))
        (fun p q h => hc.injective (hgi (hcU (mem_range_self p)) (hcU (mem_range_self q)) h))
        fun V hV => by
          rw [image_comp]
          exact hgo _ ((image_subset_range _ _).trans hcU) (hc.isOpenMap _ hV), ?_⟩
      rw [← hcS]
      exact range_comp g fun x => c (x, (0 : ℝ)))
    ∅ finite_empty (g '' P) (hgo P hPU' hPo) (hPc.image _ (hgc.mono hPU')) (hPn.image _) (by
      rw [union_empty, disjoint_sUnion_right]
      rintro _ ⟨S, hS, rfl⟩
      refine (disjoint_left.2 fun x hxP hxS => ?_ : Disjoint P S).image hgi hPU' (hF'U S hS)
      exact hPcut hxP ⟨S, hS.1, hxS⟩) (by
      have hK : IsClosed (g '' closure P) := (hcpt.image_of_continuousOn (hgc.mono hPU)).isClosed
      intro y hy
      rw [(hgo P hPU' hPo).frontier_eq] at hy
      obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) hK hy.1
      obtain ⟨S, hS, hxS⟩ := hfr ⟨hx, fun h => hy.2 ⟨x, h, rfl⟩⟩
      exact .inl ⟨g '' S, ⟨S, hS, rfl⟩, x, hxS, rfl⟩)
  refine ⟨e ∘ g, ?_, by rw [image_comp]; exact he.2⟩
  refine isOpenEmbedding_domRestrict hPo (he.continuousOn.comp (hgc.mono hPU') (mapsTo_image g P))
    (he.injOn.comp (hgi.mono hPU') (mapsTo_image g P)) fun V hVP hV => ?_
  rw [image_comp]
  exact he.isOpen_image (image_mono hVP) (hgo V (hVP.trans hPU') hV)

end Topological

section System

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A sphere of a system has a bicollar with the nonnegative side below. -/
theorem IsSphereSystem.exists_collar_univ (hh : IsSphereSystem h) {x : N} (hx : h x = 0) :
    ∃ c : S2 × ℝ → N, IsOpenEmbedding c ∧
      (range fun v => c (v, 0)) = connectedComponentIn {y | h y = 0} x ∧
      ∀ v t, (0 ≤ h (c (v, t)) ↔ t ≤ 0) ∧ (h (c (v, t)) = 0 ↔ t = 0) := by
  obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar hx
  set φ := orderIsoIooNegOneOne ℝ
  have h0 : φ 0 = ⟨0, by simp⟩ := Subtype.ext (by simp [φ, orderIsoIooNegOneOne, Set.codRestrict])
  refine ⟨fun p => c (p.1, φ p.2), hc.comp
    (IsOpenEmbedding.id.prodMap φ.toHomeomorph.isOpenEmbedding), ?_, fun v t => ?_⟩
  · simp only [h0]
    exact hmid
  · obtain ⟨h1, h2⟩ := hs v (φ t)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [← φ.le_iff_le (x := t) (y := 0), h0]
      rfl
    · rw [← φ.injective.eq_iff (a := t) (b := 0), h0]
      exact (Subtype.ext_iff (a1 := φ t) (a2 := ⟨0, by simp⟩)).symm

/-- A system has finitely many spheres. -/
theorem IsSphereSystem.finite_spheres (hh : IsSphereSystem h) :
    {S | ∃ x, h x = 0 ∧ connectedComponentIn {y | h y = 0} x = S}.Finite := by
  obtain ⟨s, hs, hcov⟩ := hh.isCompact_zeros.elim_nhds_subcover
    (fun x => {y | h y = 0 → y ∈ connectedComponentIn {z | h z = 0} x})
    fun x hx => hh.eventually_mem_zeros hx
  refine ((s.finite_toSet).image fun x => connectedComponentIn {z | h z = 0} x).subset ?_
  rintro S ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact ⟨x, hx, connectedComponentIn_eq (hyx hy)⟩

omit [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- A homeomorphism supported in a bicollar which moves it down past its middle. -/
private theorem exists_pushBack {c : S2 × ℝ → N} (hc : IsOpenEmbedding c) :
    ∃ Ψ : N ≃ₜ N, (∀ y ∉ range c, Ψ y = y) ∧
      ∀ v t, ∃ s, Ψ (c (v, t)) = c (v, s) ∧ s ≤ t ∧ (t ≤ 0 → s < 0) := by
  let σ : ℝ → ℝ := fun t => t - max 0 (1 - |t|) / 2
  have hmono : StrictMono σ := fun a b hab => by
    simp only [σ]
    rcases max_cases 0 (1 - |b|) with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rcases max_cases 0 (1 - |a|) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rw [hb, ha] <;> nlinarith [abs_sub_abs_le_abs_sub a b, abs_sub_abs_le_abs_sub b a,
        abs_of_pos (sub_pos.2 hab), abs_sub_comm a b]
  have hout : ∀ t, 1 ≤ |t| → σ t = t := fun t ht => by simp [σ, max_eq_left (sub_nonpos.2 ht)]
  have hsurj : Surjective σ := by
    refine Continuous.surjective (by fun_prop) ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact (hout t (ht.trans (le_abs_self t))).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (-1)] with t ht
      exact (hout t ((le_neg.1 ht).trans (neg_le_abs t))).symm
  let T : S2 × ℝ ≃ₜ S2 × ℝ := (Homeomorph.refl S2).prodCongr
    (hmono.orderIsoOfSurjective σ hsurj).toHomeomorph
  obtain ⟨Ψ, hΨ, hfix⟩ := Canon.exists_homeomorph_extend hc T
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp => by
      have : 1 ≤ |p.2| := le_of_not_gt fun h => hp ⟨trivial, abs_le.1 h.le⟩
      exact Prod.ext rfl (hout _ this)
  refine ⟨Ψ, fun y hy => hfix y fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩, fun v t => ⟨σ t, hΨ (v, t), ?_, ?_⟩⟩
  · have := le_max_left (0 : ℝ) (1 - |t|)
    simp only [σ]; linarith
  · intro ht
    simp only [σ]
    rcases max_cases 0 (1 - |t|) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; rw [abs_of_nonpos ht] at h2; linarith
    · rw [h1]; linarith

/-- A homeomorphism pushes the nonnegative side into the positive part, each positive component
into itself. -/
theorem IsSphereSystem.exists_pushIn (hh : IsSphereSystem h) :
    ∃ Φ : N ≃ₜ N, (∀ z, 0 < h z → Φ z ∈ connectedComponentIn {w | 0 < h w} z) ∧
      ∀ z, 0 ≤ h z → 0 < h (Φ z) := by
  -- push the spheres into the positive part one after another
  suffices key : ∀ 𝒮 : Set (Set N), 𝒮.Finite →
      (∀ S ∈ 𝒮, ∃ x, h x = 0 ∧ connectedComponentIn {z | h z = 0} x = S) →
      ∃ Φ : N ≃ₜ N, (∀ z, 0 < h z → Φ z ∈ connectedComponentIn {w | 0 < h w} z) ∧
        (∀ z, h z = 0 → Φ z = z ∨ 0 < h (Φ z)) ∧ ∀ z ∈ ⋃₀ 𝒮, 0 < h (Φ z) by
    obtain ⟨Φ, hΦ, hΦ0, hΦS⟩ := key _ hh.finite_spheres fun S hS => hS
    refine ⟨Φ, hΦ, fun z hz => ?_⟩
    rcases hz.lt_or_eq with hlt | heq
    · exact connectedComponentIn_subset {w | 0 < h w} z (hΦ z hlt)
    · exact hΦS z ⟨_, ⟨z, heq.symm, rfl⟩, mem_connectedComponentIn heq.symm⟩
  intro 𝒮 h𝒮
  induction 𝒮, h𝒮 using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨.refl N, fun z hz => mem_connectedComponentIn hz, fun _ _ => .inl rfl,
      by simp⟩
  | @insert S 𝒮 _ _ ih =>
    intro hmem
    obtain ⟨Φ, hΦ, hΦ0, hΦS⟩ := ih fun T hT => hmem T (mem_insert_of_mem S hT)
    obtain ⟨x, hx, rfl⟩ := hmem S (mem_insert S 𝒮)
    obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar_univ hx
    obtain ⟨Ψ, hfix, hΨ⟩ := exists_pushBack hc
    have hlt : ∀ v t, 0 < h (c (v, t)) ↔ t < 0 := fun v t => by
      rw [lt_iff_le_and_ne, (hs v t).1, ne_comm, Ne, (hs v t).2, ← lt_iff_le_and_ne]
    have hcomp : ∀ z, 0 < h z → Ψ z ∈ connectedComponentIn {w | 0 < h w} z := fun z hz => by
      by_cases hzc : z ∈ range c
      · obtain ⟨⟨v, t⟩, rfl⟩ := hzc
        obtain ⟨s, hs', hst, -⟩ := hΨ v t
        rw [hs']
        have ht := (hlt v t).1 hz
        refine (isPreconnected_Icc.image (fun r => c (v, r)) (hc.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
          ⟨t, right_mem_Icc.2 hst, rfl⟩ ?_ ⟨s, left_mem_Icc.2 hst, rfl⟩
        rintro _ ⟨r, hr, rfl⟩
        exact (hlt v r).2 (hr.2.trans_lt ht)
      · rw [hfix z hzc]
        exact mem_connectedComponentIn hz
    have hin : ∀ z ∈ connectedComponentIn {w | h w = 0} x, 0 < h (Ψ z) := fun z hzS => by
      obtain ⟨v, rfl⟩ := hmid.superset hzS
      obtain ⟨s, hs', -, hneg⟩ := hΨ v 0
      rw [hs']
      exact (hlt v s).2 (hneg le_rfl)
    have hout : ∀ z, h z = 0 → z ∉ connectedComponentIn {w | h w = 0} x → Ψ z = z :=
      fun z hz hzS => by
        refine hfix z ?_
        rintro ⟨⟨v, t⟩, rfl⟩
        obtain rfl := (hs v t).2.1 hz
        exact hzS (hmid.subset ⟨v, rfl⟩)
    refine ⟨Φ.trans Ψ, fun z hz => ?_, fun z hz => ?_, ?_⟩
    · rw [connectedComponentIn_eq (hΦ z hz)]
      exact hcomp _ (connectedComponentIn_subset {w | 0 < h w} z (hΦ z hz))
    · rw [Homeomorph.trans_apply]
      rcases hΦ0 z hz with h1 | h1
      · rw [h1]
        by_cases hzS : z ∈ connectedComponentIn {w | h w = 0} x
        exacts [.inr (hin z hzS), .inl (hout z hz hzS)]
      · exact .inr (connectedComponentIn_subset {w | 0 < h w} _ (hcomp _ h1))
    · rintro z ⟨T, rfl | hT, hzT⟩
      · have hz : h z = 0 := connectedComponentIn_subset {w | h w = 0} x hzT
        rw [Homeomorph.trans_apply]
        rcases hΦ0 z hz with h1 | h1
        · rw [h1]
          exact hin z hzT
        · exact connectedComponentIn_subset {w | 0 < h w} _ (hcomp _ h1)
      · exact connectedComponentIn_subset {w | 0 < h w} _ (hcomp _ (hΦS z ⟨T, hT, hzT⟩))

/-- Positive points of one piece are in one positive component. -/
theorem IsSphereSystem.connectedComponentIn_pos_eq (hh : IsSphereSystem h) {y z : N} (hy : 0 < h y)
    (hz : z ∈ piece h y) (hz0 : 0 < h z) :
    connectedComponentIn {w | 0 < h w} z = connectedComponentIn {w | 0 < h w} y := by
  obtain ⟨Φ, hΦ, hpos⟩ := hh.exists_pushIn
  have hsub : Φ '' piece h y ⊆ connectedComponentIn {w | 0 < h w} (Φ y) := by
    refine (isPreconnected_connectedComponentIn.image _ Φ.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy.le, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hpos w (connectedComponentIn_subset {w | 0 ≤ h w} y hw)
  rw [connectedComponentIn_eq (hΦ z hz0), connectedComponentIn_eq (hΦ y hy),
    connectedComponentIn_eq (hsub ⟨z, hz, rfl⟩)]

/-- A piece whose positive part is open in space is planar. -/
theorem IsSphereSystem.isPlanar_piece (hh : IsSphereSystem h) {y : N} (hy : 0 < h y) {e : N → E3}
    (he : IsOpenEmbedding ((connectedComponentIn {z | 0 < h z} y).domRestrict e)) :
    IsPlanar (piece h y) := by
  have hhc := hh.contMDiff.continuous
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E3 N
  obtain ⟨Φ, hΦ, hpos⟩ := hh.exists_pushIn
  set O := connectedComponentIn {z | 0 < h z} y
  have hO : IsOpen O := (isOpen_lt continuous_const hhc).connectedComponentIn
  refine ⟨Φ ⁻¹' O, hO.preimage Φ.continuous, ?_, e ∘ Φ, ?_⟩
  · rw [← image_subset_iff]
    have hO' : O = connectedComponentIn {z | 0 < h z} (Φ y) := connectedComponentIn_eq (hΦ y hy)
    rw [hO']
    refine (isPreconnected_connectedComponentIn.image _ Φ.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy.le, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hpos z (connectedComponentIn_subset {w | 0 ≤ h w} y hz)
  · exact he.comp (Φ.subtype (p := (· ∈ Φ ⁻¹' O)) (q := (· ∈ O))
      fun _ => Iff.rfl).isOpenEmbedding

end System

end KneserMilnor
