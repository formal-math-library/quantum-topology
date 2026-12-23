/-
The sphere cut off by a disc along a parallel of a reducing curve.
-/
import Canon.Bridge.Proofs.Waldhausen.ParallelDisc
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapNonseparating

/-!
# The sphere cut off along a parallel

The parallel separates the surface of the summand into the cap below it and the rest.  So the cut
along the disc of the other side has in its edge a sphere, the cap closed by one centre, and the
rest of the edge is connected.

## Main results

* `WaldhausenSphere.ReducingCut.ParallelDisc.exists_sphere`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {R : ReducingCut h} {f : N → ℝ}

/-- In the coordinates of the chart the cap is the edge of the summand in an open box. -/
theorem cap_eq (hs : R.IsSummand f) {t : ℝ} (ht : t ≤ R.T) :
    R.cap t = {x | f x = 0} ∩ R.chart '' (ball 0 (1 + R.T) ×ˢ Ioo 0 t) := by
  refine Subset.antisymm (fun x hx => ⟨R.cap_subset hs ht hx, ?_⟩) ?_
  · obtain ⟨p, ⟨h0, h1, h2⟩, rfl⟩ := hx
    exact mem_image_of_mem _ ⟨mem_ball_zero_iff.2
      ((R.norm_le_one h2.ge).trans_lt (by linarith [R.T_pos])), h0, h1⟩
  · rintro _ ⟨hx, p, hp, rfl⟩
    have hsrc : p ∈ R.chart.source := R.mem_source (mem_ball_zero_iff.1 hp.1).le
      (by rw [abs_of_pos hp.2.1]; exact (hp.2.2.trans_le ht).le)
    exact ⟨p, ⟨hp.2.1, hp.2.2, (R.isHandleCut.eq_zero_iff_chart p hsrc).1 (hs.zeros_eq.le hx).2⟩,
      rfl⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The edge of the cut along the parallel disc contains a sphere, open and closed in it, with
connected rest; off the slab it is the cap below the parallel. -/
theorem ParallelDisc.exists_sphere (hs : R.IsSummand f) (D : R.ParallelDisc f) :
    ∃ P : Set N, P ⊆ {x | D.cut x = 0} ∧
      IsClopen (Subtype.val ⁻¹' P : Set {x // D.cut x = 0}) ∧
      IsPreconnected ({x | D.cut x = 0} \ P) ∧
      Nonempty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ x ∉ D.chart '' slab D.width, f x = 0 → (x ∈ P ↔ x ∈ R.cap R.mid) := by
  have hmid := R.τ_lt_mid
  have hmT : R.mid < R.T := R.mid_lt_far.trans R.far_lt
  have hm0 : 0 < R.mid := R.τ_pos.trans hmid
  have hz : IsCompact {x | -f x = 0} := by simpa using hs.isCompactSide.isCompact_zeros
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, hp, hq, hrest, hps, hqs, hj⟩ :=
    D.isHandleCut.exists_cutCap D.isMeridianChart
  have hY := isTopologicalManifoldWithBoundary_zeros D.isHandleCut.contMDiff D.isHandleCut.regular
    (D.isHandleCut.isCompact_zeros hz)
  have hint : ∀ y : {x // D.cut x = 0}, y ∈ manifoldInterior 2 {x // D.cut x = 0} := fun y =>
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty D.isHandleCut.contMDiff
      D.isHandleCut.regular)).symm ▸ mem_univ y
  have hcc : IsCutAndCap hco j p q := ⟨hjo, hne, hint p, hint q, hr, hp, hq⟩
  have : CompactSpace {x // -f x = 0} := isCompact_iff_compactSpace.1 hz
  have : CompactSpace {x // D.cut x = 0} :=
    isCompact_iff_compactSpace.1 (D.isHandleCut.isCompact_zeros hz)
  have : PreconnectedSpace {x // -f x = 0} := Subtype.preconnectedSpace
    (show IsPreconnected {x | -f x = 0} by simpa using hs.isConnected_zeros.isPreconnected)
  -- the cap, the wall and the rest
  set W : Set N := (fun z : ℂ => R.chart (z, R.mid)) '' sphere 0 1
  set A : Set {x // -f x = 0} := Subtype.val ⁻¹' R.cap R.mid
  set B : Set {x // -f x = 0} := Subtype.val ⁻¹' (R.cap R.mid ∪ W)ᶜ
  have hbox : closedBall (0 : ℂ) 1 ×ˢ Icc 0 R.mid ⊆ R.chart.source := fun p hp =>
    R.mem_source ((mem_closedBall_zero_iff.1 hp.1).trans (by linarith [R.T_pos]))
      (by rw [abs_of_nonneg hp.2.1]; linarith [hp.2.2])
  have hW : ∀ x ∈ W, x ∉ R.cap R.mid := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have := congrArg Prod.snd (R.chart.injOn
      (R.mem_source_of_eq_zero (by rw [abs_of_pos hw.1]; linarith [hw.2.1]) hw.2.2)
      (hbox ⟨sphere_subset_closedBall hz, hm0.le, le_rfl⟩) hwz)
    simp only at this
    linarith [hw.2.1]
  have hA : IsOpen A := by
    rw [show A = Subtype.val ⁻¹' (R.chart '' (ball 0 (1 + R.T) ×ˢ Ioo 0 R.mid)) from
      Set.ext fun x => by
        rw [mem_preimage, cap_eq hs hmT.le]
        exact and_iff_right (neg_eq_zero.1 x.2)]
    exact (R.chart.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) fun p hp =>
      R.mem_source (mem_ball_zero_iff.1 hp.1).le (by
        rw [abs_of_pos hp.2.1]
        exact (hp.2.2.trans hmT).le)).preimage continuous_subtype_val
  have hB : IsOpen B := by
    refine (isOpen_compl_iff.2 ?_).preimage continuous_subtype_val
    have hcl : R.cap R.mid ∪ W =
        R.chart '' ({p | handleModel R.τ p = 0} ∩ closedBall 0 1 ×ˢ Icc 0 R.mid) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ (⟨w, ⟨h0, h1, h2⟩, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact mem_image_of_mem _
            ⟨h2, mem_closedBall_zero_iff.2 (R.norm_le_one h2.ge), h0.le, h1.le⟩
        · refine ⟨(z, R.mid), ⟨?_, sphere_subset_closedBall hz, hm0.le, le_rfl⟩, rfl⟩
          show handleModel R.τ (z, R.mid) = 0
          rw [handleModel_of_le R.τ_pos (by rw [abs_of_pos hm0]; exact hmid.le)]
          simp [mem_sphere_zero_iff_norm.1 hz]
      · rintro _ ⟨⟨z, s⟩, ⟨h2, h3, h4⟩, rfl⟩
        rcases h4.2.lt_or_eq with hlt | heq
        · refine .inl ⟨(z, s), ⟨h4.1.lt_of_ne fun h0 => (handleModel_neg (τ := R.τ) z).ne ?_,
            hlt, h2⟩, rfl⟩
          obtain rfl : s = 0 := h0.symm
          exact h2
        · obtain rfl : s = R.mid := heq
          refine .inr ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
          have h5 : handleModel R.τ (z, R.mid) = 0 := h2
          rw [handleModel_of_le R.τ_pos (by rw [abs_of_pos hm0]; exact hmid.le)] at h5
          nlinarith [norm_nonneg z]
    rw [hcl]
    exact ((((isCompact_closedBall _ _).prod isCompact_Icc).inter_left
      (isClosed_eq (contDiff_handleModel R.τ).continuous continuous_const)).image_of_continuousOn
        (R.chart.continuousOn.mono (inter_subset_right.trans hbox))).isClosed
  have hrest' : ∀ x : {x // -f x = 0}, x ∈ Collar.rest c ↔ (x : N) ∉ W := fun x => by
    rw [hrest, D.rim_eq]
  have hsplit : ∀ x ∈ Collar.rest c, x ∈ A ∨ x ∈ B := fun x hx =>
    (em (x ∈ A)).imp_right fun hxA h => h.elim hxA ((hrest' x).1 hx)
  have hAB : Disjoint A B := disjoint_left.2 fun x hx hxB => hxB (.inl hx)
  have hArest : ∀ x ∈ A, x ∈ Collar.rest c := fun x hx => (hrest' x).2 fun h => hW _ h hx
  have hBrest : ∀ x ∈ B, x ∈ Collar.rest c := fun x hx => (hrest' x).2 fun h => hx (.inr h)
  -- each side of the wall lies in one of the two
  have hconn : ∀ J : Set ℝ, Convex ℝ J → IsPreconnected (c '' (univ ×ˢ J)) := fun J hJ =>
    ((Circle.exp_surjective.connectedSpace Circle.exp.continuous).isPreconnected_univ.prod
      hJ.isPreconnected).image _ c.continuous.continuousOn
  have hone : ∀ J : Set ℝ, Convex ℝ J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ A ∨ c '' (univ ×ˢ J) ⊆ B := fun J hJ hJ0 =>
    (hconn J hJ).subset_or_subset hA hB hAB (by
      rintro _ ⟨⟨u, s⟩, ⟨-, hs'⟩, rfl⟩
      exact hsplit _ (Collar.apply_mem_rest hco u fun h => hJ0 (h ▸ hs')))
  -- the two are met near the wall
  have hnear : ∀ (S : Set ℝ), R.mid ∈ closure S → (∀ t ∈ S, R.τ ≤ t ∧ t ≤ R.T ∧ t ≠ R.mid) →
      ∀ V : Set {x // -f x = 0}, (∀ t ∈ S, ∀ x : {x // -f x = 0},
        (x : N) = R.chart ((1 : ℂ), t) → x ∈ V) →
      ∃ x ∈ V, ∃ (u : Circle) (s : ℝ), s ≠ 0 ∧ c (u, s) = x := by
    intro S hS hSb V hV
    have hsrc : ∀ t ∈ Icc R.τ R.T, ((1 : ℂ), t) ∈ R.chart.source := fun t ht =>
      R.mem_source (by simp [R.T_pos.le]) (by rw [abs_of_pos (R.τ_pos.trans_le ht.1)]; exact ht.2)
    let x : Icc R.τ R.T → {x // -f x = 0} := fun t => ⟨R.chart ((1 : ℂ), (t : ℝ)),
      neg_eq_zero.2 (R.eq_zero_of_rim hs (p := ((1 : ℂ), (t : ℝ))) norm_one t.2.1 t.2.2).1⟩
    have hx : Continuous x := (R.chart.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun t : Icc R.τ R.T => hsrc t t.2
        ).subtype_mk _
    let t₀ : Icc R.τ R.T := ⟨R.mid, hmid.le, hmT.le⟩
    have hwall : x t₀ ∈ range c := by
      have h : x t₀ ∉ Collar.rest c := fun h => (hrest' _).1 h ⟨1, by simp, rfl⟩
      obtain ⟨z, -, hz⟩ := not_not.1 h
      exact ⟨z, hz⟩
    obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1 (hco.isOpen_range.preimage hx)
    obtain ⟨t, htU, htS⟩ := mem_closure_iff.1 hS U hU
      (show (t₀ : ℝ) ∈ U from hUc.ge hwall)
    obtain ⟨h1, h2, h3⟩ := hSb t htS
    obtain ⟨⟨u, s⟩, hus⟩ : x ⟨t, h1, h2⟩ ∈ range c := hUc.le htU
    refine ⟨_, hV t htS (x ⟨t, h1, h2⟩) rfl, u, s, ?_, hus⟩
    rintro rfl
    have : x ⟨t, h1, h2⟩ ∉ Collar.rest c := fun h => h ⟨(u, 0), ⟨trivial, rfl⟩, hus⟩
    obtain ⟨z, hz, he⟩ := not_not.1 ((hrest' _).not.1 this)
    exact h3 (congrArg Prod.snd (R.chart.injOn
      (hbox ⟨sphere_subset_closedBall hz, hm0.le, le_rfl⟩) (hsrc t ⟨h1, h2⟩) he)).symm
  have hmeetA : ¬ (c '' (univ ×ˢ Ioi 0) ⊆ B ∧ c '' (univ ×ˢ Iio 0) ⊆ B) := fun ⟨h1, h2⟩ => by
    obtain ⟨x, hx, u, s, hs0, rfl⟩ := hnear (Ico R.τ R.mid) (by
      rw [closure_Ico hmid.ne]
      exact right_mem_Icc.2 hmid.le) (fun t ht => ⟨ht.1, (ht.2.trans hmT).le, ht.2.ne⟩) A
      fun t ht x hx => by
        show (x : N) ∈ R.cap R.mid
        rw [hx]
        exact mem_image_of_mem _ ⟨R.τ_pos.trans_le ht.1, ht.2, by
          rw [handleModel_of_le R.τ_pos (by rw [abs_of_pos (R.τ_pos.trans_le ht.1)]; exact ht.1)]
          simp⟩
    exact disjoint_left.1 hAB hx (hs0.lt_or_gt.elim (fun h => h2 ⟨(u, s), ⟨trivial, h⟩, rfl⟩)
      fun h => h1 ⟨(u, s), ⟨trivial, h⟩, rfl⟩)
  have hmeetB : ¬ (c '' (univ ×ˢ Ioi 0) ⊆ A ∧ c '' (univ ×ˢ Iio 0) ⊆ A) := fun ⟨h1, h2⟩ => by
    obtain ⟨x, hx, u, s, hs0, rfl⟩ := hnear (Ioc R.mid R.T) (by
      rw [closure_Ioc hmT.ne]
      exact left_mem_Icc.2 hmT.le) (fun t ht => ⟨(hmid.trans ht.1).le, ht.2, ht.1.ne'⟩) B
      fun t ht x hx => by
        show (x : N) ∉ R.cap R.mid ∪ W
        rw [hx]
        have hsrc : ((1 : ℂ), t) ∈ R.chart.source := R.mem_source (by simp [R.T_pos.le])
          (by rw [abs_of_pos (hm0.trans ht.1)]; exact ht.2)
        rintro (⟨w, hw, he⟩ | ⟨z, hz, he⟩)
        · have := congrArg Prod.snd (R.chart.injOn
            (R.mem_source_of_eq_zero (by rw [abs_of_pos hw.1]; linarith [hw.2.1]) hw.2.2) hsrc he)
          simp only at this
          linarith [hw.2.1, ht.1]
        · exact ht.1.ne (congrArg Prod.snd (R.chart.injOn
            (hbox ⟨sphere_subset_closedBall hz, hm0.le, le_rfl⟩) hsrc he))
    exact disjoint_right.1 hAB hx (hs0.lt_or_gt.elim (fun h => h2 ⟨(u, s), ⟨trivial, h⟩, rfl⟩)
      fun h => h1 ⟨(u, s), ⟨trivial, h⟩, rfl⟩)
  obtain ⟨p', q', SA, SB, hpq, hran, hpin, hqin, hSA, hSB, hSBc, hband, ⟨U, hU, hUA⟩,
      ⟨U', hU', hUB⟩, hqlim⟩ :
      ∃ (p' q' : {x // D.cut x = 0}) (SA SB : Set {x // -f x = 0}), p' ≠ q' ∧
        range j = {p', q'}ᶜ ∧ (p' : N) ∈ D.chart '' slab D.width ∧
        (q' : N) ∈ D.chart '' slab D.width ∧ SA ⊆ A ∧ SB ⊆ B ∧ IsPreconnected SB ∧
        (∀ u s, s ≠ 0 → c (u, s) ∈ SA ∪ SB) ∧
        (∃ U ∈ 𝓝 p', ∀ x : Collar.rest c, j x ∈ U → x.1 ∈ SA) ∧
        (∃ U ∈ 𝓝 q', ∀ x : Collar.rest c, j x ∈ U → x.1 ∈ SB) ∧
        q' ∈ closure (j '' {x | x.1 ∈ SB}) := by
    have hclos : ∀ {J : Set ℝ} (hJ : (0 : ℝ) ∉ J) (h0 : (0 : ℝ) ∈ closure J)
        {r : {x // D.cut x = 0}},
        Tendsto (fun z => j (Collar.side hco hJ z)) (towardWall J) (𝓝 r) →
        r ∈ closure (j '' {x | x.1 ∈ c '' (univ ×ˢ J)}) := fun {J} hJ h0 {r} hlim => by
      have := towardWall_neBot (J := J) h0
      exact mem_closure_of_tendsto hlim (Eventually.of_forall fun z =>
        ⟨Collar.side hco hJ z, ⟨(z.1, z.2), ⟨trivial, z.2.2⟩, rfl⟩, rfl⟩)
    have hcov : ∀ (u : Circle) (s : ℝ), s ≠ 0 →
        c (u, s) ∈ c '' (univ ×ˢ Ioi 0) ∪ c '' (univ ×ˢ Iio 0) := fun u s hs0 =>
      hs0.lt_or_gt.elim (fun h => .inr ⟨(u, s), ⟨trivial, h⟩, rfl⟩)
        fun h => .inl ⟨(u, s), ⟨trivial, h⟩, rfl⟩
    obtain ⟨U, hU, hUs⟩ := hcc.exists_nhds_side_left
    obtain ⟨U', hU', hUs'⟩ := hcc.exists_nhds_side_right
    rcases hone _ (convex_Ioi (0 : ℝ)) (lt_irrefl (0 : ℝ)) with h1 | h1 <;>
      rcases hone _ (convex_Iio (0 : ℝ)) (lt_irrefl (0 : ℝ)) with h2 | h2
    · exact absurd ⟨h1, h2⟩ hmeetB
    · exact ⟨p, q, _, _, hne, hr, hps, hqs, h1, h2, hconn _ (convex_Iio _), hcov,
        ⟨U, hU, hUs⟩, ⟨U', hU', hUs'⟩, hclos _ (by simp [closure_Iio]) hq⟩
    · exact ⟨q, p, _, _, hne.symm, by rw [hr, pair_comm], hqs, hps, h2, h1,
        hconn _ (convex_Ioi _), fun u s hs0 => (hcov u s hs0).symm,
        ⟨U', hU', hUs'⟩, ⟨U, hU, hUs⟩, hclos _ (by simp [closure_Ioi]) hp⟩
    · exact absurd ⟨h1, h2⟩ hmeetA
  -- the rest of the old edge is connected
  have hBc : IsPreconnected B := by
    rw [isPreconnected_iff_subset_of_disjoint]
    intro u v hu hv hcov hdis
    have key : ∀ u v : Set {x // -f x = 0}, IsOpen u → IsOpen v → B ⊆ u ∪ v →
        B ∩ (u ∩ v) = ∅ → SB ⊆ u → B ⊆ u := fun u v hu hv hcov hdis hSu => by
      have hclop : IsClopen (B ∩ v) := by
        refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), hB.inter hv⟩
        by_cases hxr : x ∈ Collar.rest c
        · rcases hsplit x hxr with hxA | hxB
          · exact ⟨A, fun y hy hy' => disjoint_left.1 hAB hy hy'.1, hA, hxA⟩
          · refine ⟨B ∩ u, fun y hy hy' => ?_, hB.inter hu, hxB,
              (hcov hxB).resolve_right fun h => hx ⟨hxB, h⟩⟩
            exact eq_empty_iff_forall_notMem.1 hdis y ⟨hy.1, hy.2, hy'.2⟩
        · obtain ⟨z, -, hz⟩ := not_not.1 hxr
          refine ⟨range c, ?_, hco.isOpen_range, z, hz⟩
          rintro _ ⟨⟨u', s⟩, rfl⟩ ⟨hyB, hyv⟩
          rcases eq_or_ne s 0 with rfl | hs0
          · exact hBrest _ hyB ⟨(u', 0), ⟨trivial, rfl⟩, rfl⟩
          · rcases hband u' s hs0 with h | h
            · exact disjoint_left.1 hAB (hSA h) hyB
            · exact eq_empty_iff_forall_notMem.1 hdis _ ⟨hyB, hSu h, hyv⟩
      intro x hx
      by_contra hxu
      have huniv := hclop.eq_univ ⟨x, hx, (hcov hx).resolve_left hxu⟩
      obtain ⟨e⟩ := R.nonempty_homeomorph_cap hmid hmT.le
      have hmem := R.cap_subset hs hmT.le (e 0).2
      exact disjoint_left.1 hAB (show (⟨_, neg_eq_zero.2 hmem⟩ : {x // -f x = 0}) ∈ A from (e 0).2)
        (huniv.ge (mem_univ _)).1
    rcases isPreconnected_iff_subset_of_disjoint.1 hSBc u v hu hv (hSB.trans hcov)
        (subset_empty_iff.1 (hdis ▸ inter_subset_inter_left _ hSB)) with h | h
    · exact .inl (key u v hu hv hcov hdis h)
    · exact .inr (key v u hv hu (hcov.trans_eq (union_comm _ _)) (by rwa [inter_comm v u]) h)
  -- the sphere
  set A' : Set (Collar.rest c) := {x | x.1 ∈ A}
  set B' : Set (Collar.rest c) := {x | x.1 ∈ B}
  set P : Set {x // D.cut x = 0} := insert p' (j '' A')
  set Z : Set {x // D.cut x = 0} := insert q' (j '' B')
  have hcomp : Pᶜ = Z := by
    ext y
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      have hp' : j x ≠ p' := fun h => (hran ▸ mem_range_self x : j x ∈ ({p', q'}ᶜ : Set _))
        (.inl h)
      have hq' : j x ≠ q' := fun h => (hran ▸ mem_range_self x : j x ∈ ({p', q'}ᶜ : Set _))
        (.inr h)
      simp only [P, Z, mem_compl_iff, mem_insert_iff, hp', hq', false_or,
        hjo.injective.mem_set_image, A', B', mem_ofPred_eq]
      exact ⟨fun h => (hsplit _ x.2).resolve_left h, fun h h' => disjoint_left.1 hAB h' h⟩
    · rw [hran, mem_compl_iff, not_not] at hy
      have hnj : ∀ T : Set (Collar.rest c), y ∉ j '' T := fun T ⟨x, _, hx⟩ =>
        (hran ▸ mem_range_self x : j x ∈ ({p', q'}ᶜ : Set _)) (hx ▸ hy)
      rcases hy with rfl | rfl
      · exact iff_of_false (not_not.2 (mem_insert _ _))
          fun h => h.elim hpq (hnj _)
      · exact iff_of_true (fun h => h.elim hpq.symm (hnj _)) (mem_insert _ _)
  have hopen : ∀ (r r' : {x // D.cut x = 0}) (T : Set {x // -f x = 0}) (S : Set {x // -f x = 0})
      (U : Set {x // D.cut x = 0}), IsOpen T → S ⊆ T → U ∈ 𝓝 r → r ≠ r' →
      range j = {r, r'}ᶜ → (∀ x : Collar.rest c, j x ∈ U → x.1 ∈ S) →
      IsOpen (insert r (j '' {x | x.1 ∈ T})) := by
    intro r r' T S U hT hST hU hrr hrj hUS
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with rfl | hy
    · filter_upwards [hU, isOpen_compl_singleton.mem_nhds hrr] with z hz hzr
      by_cases hzy : z = y
      · exact .inl hzy
      · obtain ⟨x, rfl⟩ : z ∈ range j := hrj ▸ fun h => h.elim hzy hzr
        exact .inr (mem_image_of_mem j (hST (hUS x hz)))
    · exact mem_of_superset ((hjo.isOpenMap _ (hT.preimage continuous_subtype_val)).mem_nhds hy)
        (subset_insert _ _)
  have hP : IsClopen P :=
    ⟨isOpen_compl_iff.1 (hcomp ▸ hopen q' p' B SB U' hB hSB hU' hpq.symm
      (hran.trans (by rw [pair_comm])) hUB), hopen p' q' A SA U hA hSA hU hpq hran hUA⟩
  refine ⟨Subtype.val '' P, image_subset_iff.2 fun y _ => y.2,
    by rwa [preimage_image_eq _ Subtype.val_injective], ?_, ?_, ?_⟩
  · have hB' : IsPreconnected B' := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rwa [show Subtype.val '' B' = B from
        Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ⟨⟨x, hBrest x hx⟩, hx, rfl⟩]
    have hZ : IsPreconnected Z := (hB'.image j j.continuous.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset
        (closure_mono (show j '' {x | x.1 ∈ SB} ⊆ j '' B' from image_mono fun x hx => hSB hx)
          hqlim) subset_closure)
    rw [show {x | D.cut x = 0} \ Subtype.val '' P = Subtype.val '' Z from
      Set.ext fun x => ⟨fun ⟨hx, hxP⟩ => ⟨⟨x, hx⟩, hcomp.le fun h => hxP ⟨_, h, rfl⟩, rfl⟩,
        fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, fun ⟨y', hy', e'⟩ =>
          (hcomp.ge hy) (Subtype.val_injective e' ▸ hy')⟩⟩]
    exact hZ.image _ continuous_subtype_val.continuousOn
  · obtain ⟨e⟩ := R.nonempty_homeomorph_cap hmid hmT.le
    have hzero : ∀ z, -f (e z : N) = 0 := fun z => neg_eq_zero.2 (R.cap_subset hs hmT.le (e z).2)
    let ι : ℂ → Collar.rest c := fun z => ⟨⟨e z, hzero z⟩, hArest _ (e z).2⟩
    have hι : Continuous ι :=
      ((continuous_subtype_val.comp e.continuous).subtype_mk _).subtype_mk _
    have hιe : IsEmbedding ι := IsEmbedding.of_comp hι continuous_subtype_val
      (IsEmbedding.of_comp (continuous_subtype_val.comp hι) continuous_subtype_val
        (show IsEmbedding fun z => (e z : N) from IsEmbedding.subtypeVal.comp e.isEmbedding))
    let κ : ℂ → N := fun z => (j (ι z) : N)
    have hκ : IsEmbedding κ := IsEmbedding.subtypeVal.comp (hjo.isEmbedding.comp hιe)
    have hκr : range κ = Subtype.val '' P \ {(p' : N)} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨mem_image_of_mem _ (.inr (mem_image_of_mem j (e z).2)), fun h => ?_⟩
        exact (hran ▸ mem_range_self (ι z) : j (ι z) ∈ ({p', q'}ᶜ : Set _))
          (.inl (Subtype.val_injective h))
      · rintro ⟨⟨y, hy, rfl⟩, hne'⟩
        rcases hy with rfl | ⟨w, hw, rfl⟩
        · exact absurd rfl hne'
        · refine ⟨e.symm ⟨w.1, hw⟩, ?_⟩
          simp [κ, ι]
    exact nonempty_homeomorph_sphere_of_plane (hP.isClosed.isCompact.image continuous_subtype_val)
      (mem_image_of_mem _ (mem_insert _ _)) (hκ.toHomeomorph.trans (Homeomorph.setCongr hκr))
  · intro x hx hfx
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with rfl | ⟨w, hw, rfl⟩
      · exact absurd hpin hx
      · rcases hj w with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd h2 hx
        · exact h2.symm ▸ hw
    · intro hcap
      let w : Collar.rest c := ⟨⟨x, neg_eq_zero.2 hfx⟩, hArest _ hcap⟩
      refine ⟨j w, .inr ⟨w, hcap, rfl⟩, ?_⟩
      rcases hj w with ⟨h1, -⟩ | ⟨-, h2⟩
      exacts [absurd h1 hx, h2]

end WaldhausenSphere.ReducingCut
