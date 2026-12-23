/-
First stages of discs with geometrically dual spheres.
-/
import Canon.Lemmas.DiscEmbedding.Grope.HoledDisc
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Flat
import Canon.Lemmas.DiscEmbedding.Grope.TransverseSphere

/-!
# First stages with simply connected complement

Let paired discs be attached to a closed set `X`, each disc with a sphere off `X` meeting the
discs once, in it, transversely and off the segments of the second sheets.  The thin first stages
then miss what the discs are attached to and meet each sphere once; so, being connected flat
surfaces, they have null meridians and are negligible, and when the interior less `X` is simply
connected so is what is left of it after removing them.

## Main definitions

* `DiscEmbedding.PairedDiscs.IsDualSphere`: a geometrically dual sphere of one of the discs.

## Main results

* `DiscEmbedding.isSimplyConnected_diff_of_isNegligible`.
* `DiscEmbedding.PairedDiscs.isPreconnected_stage_diff_rim`.
* `DiscEmbedding.PairedDiscs.eventually_disjoint_tubeCores`: thin tubes miss what the discs are
  attached to.
* `DiscEmbedding.PairedDiscs.eventually_dualSphere_position`: thin tubes miss dual spheres.
* `DiscEmbedding.PairedDiscs.eventually_isNegligible_stages`: the first stages are negligible.
-/

open Set Metric Function Filter Complex SimplyConnectedFour
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

section Flat

variable {M : Type*} [TopologicalSpace M] {W C : Set M}

/-- A negligible flat set leaves a simply connected open set simply connected. -/
theorem isSimplyConnected_diff_of_isNegligible [LocallyPathConnectedSpace M] (hW : IsOpen W)
    (hWs : IsSimplyConnected W) (hC : IsClosed (Subtype.val ⁻¹' C : Set W))
    (hflat : ∀ y ∈ W ∩ C, IsFlatAt C y) (h : IsNegligible W C) :
    IsSimplyConnected (W \ C) := by
  have := hWs.simplyConnectedSpace
  have hpc : IsPathConnected (W \ C) := isPathConnected_diff_of_isFlatAt hW
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) hC hflat
  rw [IsSimplyConnected, simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1 hpc, fun x γ => ?_⟩
  have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
    h.injective_map x (Subsingleton.elim _ _)
  exact Quotient.exact this

end Flat

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {ε : ℝ}

/-- A point of the rim of a disc is no other point of the disc. -/
theorem eq_of_rim {i : ι} {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1)
    (he : P.toFun i (y, 0) = P.toFun i (x, 0)) : y = x := by
  have hr : ‖(0 : ℂ)‖ < P.radius := by simpa using P.radius_pos
  rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx.le)
    hr hr he with ⟨-, h, -⟩ | ⟨pq, hpq, ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩⟩
  · exact h
  · rw [sheetFlip_zero, add_zero] at h
    linarith [h ▸ hx, (P.norm_pairs pq hpq).2, P.radius_pos]
  · rw [sheetFlip_zero, add_zero] at h
    linarith [h ▸ hx, (P.norm_pairs pq hpq).1, P.radius_pos]

/-- The kept points inside a disc form a connected set. -/
theorem isPreconnected_kept_inner (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (i : ι) :
    IsPreconnected {x | x ∈ P.kept ε i ∧ ‖x‖ < 1} := by
  classical
  set S : Set ℂ := (fun kb : ((ι × ℂ) × (ι × ℂ)) × Bool =>
      kb.1.1.2 + endShift P.halfLength kb.2) ''
    ↑((P.couples.filter fun k => k.1.1 = i) ×ˢ (Finset.univ : Finset Bool))
  have hmem : ∀ {c}, c ∈ S ↔
      ∃ k ∈ P.couples, k.1.1 = i ∧ ∃ b, k.1.2 + endShift P.halfLength b = c := by
    intro c
    simp [S, and_assoc]
  have hset : {x | x ∈ P.kept ε i ∧ ‖x‖ < 1} =
      {x : ℂ | ‖x‖ < 1 ∧ ∀ c ∈ S, 2 * ε ≤ ‖x - c‖} := by
    ext x
    refine ⟨fun ⟨h, h1⟩ => ⟨h1, fun c hc => ?_⟩, fun ⟨h1, h⟩ => ⟨⟨h1.le, fun k hk hi b =>
      h _ (hmem.2 ⟨k, hk, hi, b, rfl⟩)⟩, h1⟩⟩
    obtain ⟨k, hk, hi, b, rfl⟩ := hmem.1 hc
    exact h.2 k hk hi b
  rw [hset]
  refine isPreconnected_holedDisc (Set.Finite.image _ (Finset.finite_toSet _)) (by positivity)
    (fun c hc d hd hne => ?_) fun c hc => ?_
  · obtain ⟨k, hk, hi, b, rfl⟩ := hmem.1 hc
    obtain ⟨k', hk', hi', b', rfl⟩ := hmem.1 hd
    have h := (P.separated _ (P.mem_pairs k hk b).1 _ (P.mem_pairs k' hk' b').1).1
      (hi.trans hi'.symm) fun he => hne (congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2) he)
    simp only [endPair] at h
    linarith
  · obtain ⟨k, hk, hi, b, rfl⟩ := hmem.1 hc
    linarith [norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
      (P.norm_couples k hk).1]

/-- The cores of the tubes miss the rims. -/
theorem disjoint_tubeCore_rim (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius)
    {k : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) (i : ι) :
    Disjoint (P.tubeCore ε k) (P.rim i) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, he⟩
  rw [mem_sphere_zero_iff_norm] at hx
  have hsq : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im, hz.out]
  rcases P.eq_cases_of_tubeCore hε hεr h (hz.out.trans one_le_two)
    (mem_closedBall_zero_iff.2 hx.le) (by simpa using P.radius_pos) he.symm with
    ⟨-, -, h3⟩ | ⟨b, -, h2, -⟩
  · have h4 := congrArg norm h3
    rw [norm_zero, norm_tubeFibre hε] at h4
    nlinarith [sq_nonneg z.im]
  · have h4 := norm_le_norm_add_norm_sub' x (k.1.2 + endShift P.halfLength b)
    rw [hx, h2] at h4
    have h5 : ε * (1 + z.im ^ 2) ≤ 2 * ε := by nlinarith
    linarith [norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
      (P.norm_couples k h).1]

/-- **A first stage less its rim is connected.** -/
theorem isPreconnected_stage_diff_rim (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (i : ι) :
    IsPreconnected (P.stage ε i \ P.rim i) := by
  set K := (fun x => P.toFun i (x, 0)) '' {x | x ∈ P.kept ε i ∧ ‖x‖ < 1}
  have hKc : IsPreconnected K := (P.isPreconnected_kept_inner hε hεr i).image _
    ((P.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => P.mk_zero_mem_domain hx.1.1)
  have hKsub : K ⊆ P.stage ε i \ P.rim i := by
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    refine ⟨P.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩), ?_⟩
    rintro ⟨x', hx', he⟩
    rw [mem_sphere_zero_iff_norm] at hx'
    exact hx1.ne (P.eq_of_rim hx' hx1.le he.symm ▸ hx')
  -- a point of the tube of a couple, and one of the disc
  have hfoot : ∀ k ∈ P.couples, k.1.1 = i → (K ∩ P.tubeCore ε k).Nonempty := by
    rintro k h rfl
    obtain ⟨z, hz, he⟩ := P.exists_tubeMap_eq_foot hε hεr h true (a := ((2 * ε : ℝ) : ℂ))
      (by rw [norm_real, Real.norm_of_nonneg (by linarith)])
    refine ⟨_, ⟨k.1.2 + endShift P.halfLength true + ((2 * ε : ℝ) : ℂ), ⟨?_, ?_⟩, rfl⟩,
      z, hz.le, he⟩
    · obtain ⟨x, hx, hxe⟩ := P.exists_kept_of_tubeMap hε hεr h hz.ge (hz.le.trans one_le_two)
      have hn : ‖k.1.2 + endShift P.halfLength true + ((2 * ε : ℝ) : ℂ)‖ < 1 := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
        linarith [norm_add_le k.1.2 (endShift P.halfLength true),
          norm_endShift P.halfLength_pos.le true, (P.norm_couples k h).1]
      refine ⟨hn.le, fun k' hk' hi b' => ?_⟩
      by_cases hc : k'.1.2 + endShift P.halfLength b' = k.1.2 + endShift P.halfLength true
      · rw [hc, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith)]
      · have h1 := (P.separated _ (P.mem_pairs k h true).1 _ (P.mem_pairs k' hk' b').1).1 hi.symm
          fun he => hc (congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2) he).symm
        have h2 := norm_sub_norm_le (k.1.2 + endShift P.halfLength true -
          (k'.1.2 + endShift P.halfLength b')) (-((2 * ε : ℝ) : ℂ))
        rw [norm_neg, norm_real, Real.norm_of_nonneg (by linarith), sub_neg_eq_add,
          sub_add_eq_add_sub] at h2
        simp only [endPair] at h1
        linarith
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [norm_add_le k.1.2 (endShift P.halfLength true),
        norm_endShift P.halfLength_pos.le true, (P.norm_couples k h).1]
  obtain ⟨y₀, hy₀⟩ : K.Nonempty := by
    by_cases hS : ∃ k ∈ P.couples, k.1.1 = i
    · obtain ⟨k, h, hi⟩ := hS
      exact (hfoot k h hi).left
    · exact ⟨_, 0, ⟨⟨by simp, fun k h hi => absurd ⟨k, h, hi⟩ hS⟩, by simp⟩, rfl⟩
  refine isPreconnected_of_forall y₀ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ | ⟨k, h, rfl, z, hz, rfl⟩ := P.mem_stage_iff.1 hy.1
  · refine ⟨K, hKsub, hy₀, ⟨x, ⟨hx, hx.1.lt_of_ne fun h1 => ?_⟩, rfl⟩, hKc⟩
    exact hy.2 ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
  · refine ⟨K ∪ P.tubeCore ε k, union_subset hKsub fun w hw => ⟨?_, ?_⟩, Or.inl hy₀,
      Or.inr ⟨z, hz, rfl⟩, hKc.union' (hfoot k h rfl) ?_⟩
    · obtain ⟨z', hz', rfl⟩ := hw
      exact P.mem_stage_iff.2 (Or.inr ⟨k, h, rfl, z', hz', rfl⟩)
    · exact disjoint_left.1 (P.disjoint_tubeCore_rim hε hεr h _) hw
    · refine IsPreconnected.image ?_ _ (P.contMDiffOn_tubeMap.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun z hz' =>
          P.mk_zero_mem_tubeDomain hε hεr h ((show |z.im| ≤ 1 from hz').trans one_le_two))
      have hconv : Convex ℝ {z : ℂ | |z.im| ≤ 1} := by
        rw [show {z : ℂ | |z.im| ≤ 1} = Complex.imLm ⁻¹' Icc (-1) 1 from
          Set.ext fun z => by simp [abs_le]]
        exact (convex_Icc _ _).linear_preimage _
      exact hconv.isPreconnected

/-- Thin tubes miss a closed set missed by the segments of the second sheets. -/
theorem eventually_disjoint_tubeCore {K : Set M} (hK : IsClosed K) {k : (ι × ℂ) × (ι × ℂ)}
    (h : k ∈ P.couples)
    (hseg : ∀ t ∈ Icc (-P.halfLength) P.halfLength, P.toFun k.2.1 (k.2.2 + (t : ℂ), 0) ∉ K) :
    ∀ᶠ ε in 𝓝[>] 0, Disjoint (P.tubeCore ε k) K := by
  set φ : ℝ × ℂ → ℂ × ℂ := fun p => (k.2.2 + (p.1 : ℂ), p.2)
  have hU : IsOpen (φ ⁻¹' (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius ∩ P.toFun k.2.1 ⁻¹' Kᶜ)) :=
    ((P.contMDiffOn k.2.1).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
      hK.isOpen_compl).preimage (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℂ))))
    |>.exists_thickening_subset_open hU
    (by
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      obtain rfl : w = 0 := hw
      refine ⟨P.mk_zero_mem_domain (mem_closedBall_zero_iff.1 (P.add_mem_closedBall_snd h ?_)),
        hseg t ht⟩
      rw [norm_real, Real.norm_eq_abs]
      exact (abs_le.2 ht).trans_lt (lt_add_of_pos_right _ P.radius_pos))
  filter_upwards [(eventually_lt_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hεδ (hε : 0 < ε)
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzK
  replace hzK : P.tubeMap ε k (z, 0) ∈ K := hzK
  rw [P.tubeMap_zero z] at hzK
  refine (hsub (a := (P.halfLength * PairTube.step z.im,
    polarPoint (ε * (1 + z.im ^ 2), z.re + (1 - PairTube.step z.im) / 4)))
    (mem_thickening_iff.2 ⟨(P.halfLength * PairTube.step z.im, 0),
      ⟨?_, mem_singleton _⟩, ?_⟩)).2 hzK
  · refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos P.halfLength_pos]
    exact mul_le_of_le_one_right P.halfLength_pos.le (PairTube.abs_step_le_one _)
  · rw [Prod.dist_eq, dist_self, dist_zero_right, norm_tubeFibre hε, max_lt_iff]
    have h2 : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im, hz.out]
    exact ⟨hδ, by nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]⟩

/-- Thin tubes miss what the discs are attached to. -/
theorem eventually_disjoint_tubeCores {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X := by
  refine (Filter.eventually_all_finset P.couples).2 fun k hk =>
    P.eventually_disjoint_tubeCore hXc hk fun t ht hm => ?_
  have h1 : ‖k.2.2 + (t : ℂ)‖ < 1 := by
    linarith [norm_add_le k.2.2 (t : ℂ), (P.norm_couples k hk).2, P.radius_pos,
      show ‖(t : ℂ)‖ ≤ P.halfLength by
        rw [norm_real, Real.norm_eq_abs]; exact abs_le.2 ht]
  exact h1.ne ((hX k.2.1 _ (mem_closedBall_zero_iff.2 h1.le)).1 hm)

/-- A dual sphere of the disc `i`: it meets the discs once, at a point of the disc `i` off the
segments of the second sheets, transversely. -/
structure IsDualSphere (X : Set M) (i : ι) (g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : ℂ) : Prop where
  /-- The sphere is smooth. -/
  contMDiff : ContMDiff (𝓡 2) J ∞ g
  /-- It lies in the interior, off `X`. -/
  mem : ∀ a, g a ∈ J.interior M \ X
  /-- It passes through the point `x` of the disc `i`. -/
  apply_eq : P.toFun i (x, 0) = g p
  /-- The point is inside the disc. -/
  norm_lt : ‖x‖ < 1
  /-- The sphere meets the discs there only. -/
  eq_imp : ∀ a j, ∀ y ∈ closedBall (0 : ℂ) 1, P.toFun j (y, 0) = g a → a = p ∧ j = i ∧ y = x
  /-- The point is on none of the segments of second sheets. -/
  ne_segment : ∀ k ∈ P.couples, k.2.1 = i → ∀ t ∈ Icc (-P.halfLength) P.halfLength,
    x ≠ k.2.2 + (t : ℂ)
  /-- The sphere crosses the disc. -/
  transverse : ∀ (u : ℂ) (v : EuclideanSpace ℝ (Fin 2)),
    (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (P.toFun i) (x, 0) (u, 0)) = mfderiv (𝓡 2) J g p v → v = 0

variable {P} [T2Space M] [IsManifold J ∞ M] [Finite ι] {X : Set M}
  {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
  {p : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}

omit [IsManifold J ∞ M] in
/-- **Thin tubes miss the dual spheres.**  For thin tubes each dual sphere meets the stages only
at its point, which is kept strictly off the holes. -/
theorem eventually_dualSphere_position (hXc : IsClosed X) (hX : P.AttachedTo X)
    (hg : ∀ i, P.IsDualSphere X i (g i) (p i) (x i)) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ 16 * ε ≤ P.radius ∧ (∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) ∧
      (∀ i, ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
        2 * ε < ‖x i - (k.1.2 + endShift P.halfLength b)‖) ∧
      ∀ i a, g i a ∈ ⋃ j, P.stage ε j → a = p i := by
  have hl : ∀ b, endShift P.halfLength b ∈
      (fun t : ℝ => (t : ℂ)) '' Icc (-P.halfLength) P.halfLength := fun b => by
    cases b
    · exact ⟨-P.halfLength, ⟨le_rfl, by linarith [P.halfLength_pos]⟩, by simp [endShift]⟩
    · exact ⟨P.halfLength, ⟨by linarith [P.halfLength_pos], le_rfl⟩, by simp [endShift]⟩
  have hin : ∀ k ∈ P.couples, ∀ t ∈ Icc (-P.halfLength) P.halfLength,
      ‖k.2.2 + (t : ℂ)‖ < 1 := fun k h t ht => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith [abs_le.2 ht, (P.norm_couples k h).2, P.radius_pos]
  -- the dual spheres miss the segments, and their points the holes
  have hne : ∀ i, ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
      x i ≠ k.1.2 + endShift P.halfLength b := by
    rintro i k h rfl b he
    obtain ⟨hb, hs⟩ := P.mem_pairs k h b
    have hp := P.plumbed _ hb 0 0 (by simpa using P.radius_pos) (by simpa using P.radius_pos)
    rw [hs] at hp
    simp only [endPair, sheetFlip_zero, add_zero] at hp
    obtain ⟨t, ht, hte⟩ := hl b
    dsimp only at hte
    rw [← he, (hg k.1.1).apply_eq, ← hte] at hp
    obtain ⟨-, h2, h3⟩ := (hg k.1.1).eq_imp _ _ _
      (mem_closedBall_zero_iff.2 (hin k h t ht).le) hp.symm
    exact (hg k.1.1).ne_segment k h h2 t ht h3.symm
  have hclosed : IsClosed (X ∪ ⋃ i, range (g i)) :=
    hXc.union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hg i).contMDiff.continuous).isClosed)
  have hmiss : ∀ᶠ ε in 𝓝[>] 0,
      ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) (X ∪ ⋃ i, range (g i)) :=
    P.couples.eventually_all.2 fun k h => P.eventually_disjoint_tubeCore hclosed h
      fun t ht hmem => by
        rcases hmem with hm | hm
        · exact ((hX k.2.1 _ (mem_closedBall_zero_iff.2 (hin k h t ht).le)).1 hm).not_lt
            (hin k h t ht)
        · obtain ⟨i, a, ha⟩ := mem_iUnion.1 hm
          obtain ⟨-, h2, h3⟩ := (hg i).eq_imp a _ _ (mem_closedBall_zero_iff.2 (hin k h t ht).le)
            ha.symm
          exact (hg i).ne_segment k h h2 t ht h3.symm
  have hsmall : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
      2 * ε < ‖x i - (k.1.2 + endShift P.halfLength b)‖ := by
    refine (eventually_all.2 fun i => P.couples.eventually_all.2 fun k h => ?_)
    by_cases hi : k.1.1 = i
    · simp only [hi, forall_const, eventually_all]
      exact fun b => ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)
        |>.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (hne i k h hi b)))).filter_mono
          nhdsWithin_le_nhds
    · exact .of_forall fun _ hi' => absurd hi' hi
  filter_upwards [hmiss, hsmall, self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos P.radius_pos (by norm_num : (0 : ℝ) < 16))).filter_mono
      nhdsWithin_le_nhds] with ε hε₁ hε₂ (hε : 0 < ε) hε₃
  have hεr : 16 * ε ≤ P.radius := by linarith
  have hX' : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X := fun k h =>
    (hε₁ k h).mono_right subset_union_left
  refine ⟨hε, hεr, hX', hε₂, fun i a ha => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 ha
  obtain ⟨x', hx', he⟩ | ⟨k, h, -, z, hz, he⟩ := P.mem_stage_iff.1 hj
  · exact ((hg i).eq_imp a j x' (mem_closedBall_zero_iff.2 hx'.1) he).1
  · exact absurd (Or.inr (mem_iUnion.2 ⟨i, a, rfl⟩) : g i a ∈ X ∪ ⋃ i, range (g i))
      (disjoint_left.1 (hε₁ k h) ⟨z, hz, he⟩)

/-- **Thin first stages have null meridians.**  If each disc has a dual sphere, then for thin
tubes the stages miss `X` off their rims, are flat there, and their small loops die off `X`. -/
theorem eventually_hasNullMeridianAt_stages (hXc : IsClosed X) (hX : P.AttachedTo X)
    (hg : ∀ i, P.IsDualSphere X i (g i) (p i) (x i)) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ 16 * ε ≤ P.radius ∧
      (∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) ∧
      ∀ y ∈ (J.interior M \ X) ∩ ⋃ i, P.stage ε i,
        IsFlatAt (⋃ i, P.stage ε i) y ∧
          HasNullMeridianAt (J.interior M \ X) (⋃ i, P.stage ε i) y := by
  filter_upwards [eventually_dualSphere_position hXc hX hg] with ε ⟨hε, hεr, hX', hε₂, hsphere⟩
  refine ⟨hε, hεr, hX', ?_⟩
  have hrimX : ∀ i, P.stage ε i \ X = P.stage ε i \ P.rim i := fun i => by
    rw [← P.stage_inter_eq_rim hX (by linarith) hX' i, sdiff_self_inter]
  have hflat : ∀ i, ∀ y ∈ P.stage ε i \ X, IsFlatAt (⋃ j, P.stage ε j) y := fun i y hy =>
    P.isFlatAt_stages hε hεr hy.1 ((hrimX i).subset hy).2
  have hW : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  rintro y ⟨hy, hyS⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hyS
  refine ⟨hflat i y ⟨hi, hy.2⟩, ?_⟩
  have hx0 : x i ∈ P.kept ε i := ⟨(hg i).norm_lt.le, fun k h hi b => (hε₂ i k h hi b).le⟩
  have hnull : HasNullMeridianAt (J.interior M \ X) (⋃ j, P.stage ε j) (g i (p i)) := by
    refine hasNullMeridianAt_of_dualSphere hW (hg i).contMDiff (hg i).mem (fun a ha => ?_)
      (isOpen_ball.prod isOpen_ball) (P.contMDiffOn i) (P.mk_zero_mem_domain (hg i).norm_lt.le)
      (P.bijective_mfderiv i _ (P.mk_zero_mem_domain (hg i).norm_lt.le))
      (P.mem_interior i _ (P.mk_zero_mem_domain (hg i).norm_lt.le))
      (P.eventually_mem_stages_iff hε hεr (hg i).norm_lt (hε₂ i)) (hg i).apply_eq
      (hg i).transverse
    exact hsphere i a ha
  refine hasNullMeridianAt_of_isPreconnected (S := P.stage ε i \ X) (W := J.interior M \ X) ?_
    (fun z hz => ⟨⟨P.stage_subset_interior hε hεr i hz.1, hz.2⟩, mem_iUnion.2 ⟨i, hz.1⟩⟩) hW
    (hflat i) ⟨P.mem_stage_iff.2 (Or.inl ⟨x i, hx0, (hg i).apply_eq⟩), ((hg i).mem _).2⟩ hnull
    ⟨hi, hy.2⟩
  rw [hrimX]
  exact P.isPreconnected_stage_diff_rim hε hεr i

/-- **First stages of discs with dual spheres are negligible**: for thin tubes they meet `X` in
their rims, are disjoint, and leave the interior less `X` simply connected if it is so. -/
theorem eventually_isNegligible_stages [LocallyPathConnectedSpace M] (hXc : IsClosed X)
    (hX : P.AttachedTo X) (hg : ∀ i, P.IsDualSphere X i (g i) (p i) (x i)) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ 16 * ε ≤ P.radius ∧ (∀ i, P.stage ε i ∩ X = P.rim i) ∧
      IsNegligible (J.interior M \ X) (⋃ i, P.stage ε i) ∧
      (IsSimplyConnected (J.interior M \ X) →
        IsSimplyConnected ((J.interior M \ X) \ ⋃ i, P.stage ε i)) := by
  filter_upwards [eventually_hasNullMeridianAt_stages hXc hX hg] with ε ⟨hε, hεr, htube, hy⟩
  have hW : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hC : IsClosed (Subtype.val ⁻¹' (⋃ i, P.stage ε i) : Set ↥(J.interior M \ X)) :=
    (isClosed_iUnion_of_finite fun i => (P.isCompact_stage hε hεr i).isClosed).preimage
      continuous_subtype_val
  have hneg := isNegligible_of_hasNullMeridianAt hW hC (fun y h => (hy y h).1) fun y h => (hy y h).2
  exact ⟨hε, hεr, P.stage_inter_eq_rim hX (by linarith) htube, hneg, fun hs =>
    isSimplyConnected_diff_of_isNegligible hW hs hC (fun y h => (hy y h).1) hneg⟩

end PairedDiscs

end DiscEmbedding
