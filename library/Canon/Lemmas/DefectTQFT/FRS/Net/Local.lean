/-
Local connectedness of nets in discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Union

/-!
# Nets inside discs

* `DefectTQFT.Net.IsNet.exists_linked_rim`: a point of a net that the net joins to a point outside
  the open disc is linked to the circle.
* `DefectTQFT.Net.Anchored`: every point of one set is joined in it to another set.
* `DefectTQFT.Net.IsStar.finite_sectors`: a star has finitely many sectors.
* `DefectTQFT.Net.IsNet.exists_linked_exhaust`: what a net joins inside a chart onto a round disc
  it joins inside large concentric discs.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A star reaches the circle. -/
theorem IsStar.exists_mem_rim {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) : ∃ p ∈ G ∩ D.carrier, p ∈ D.rim := by
  set z := polar D.centre D.radius (θ ⟨0, h.pos⟩ D.radius) with hz
  have hm : z ∈ rays D.centre θ D.radius :=
    mem_insert_of_mem _ (mem_iUnion.2 ⟨_, D.radius, right_mem_Icc.2 D.radius_pos.le, rfl⟩)
  have ht : z ∈ D.coord.target :=
    D.mem_target (rays_subset_closedBall _ _ D.radius_pos.le hm) (h.rays_subset_upper hm)
  refine ⟨D.coord.symm z, by rw [h.inter_carrier_eq]; exact mem_image_of_mem _ hm,
    D.coord_source ▸ D.coord.map_target ht, ?_⟩
  rw [mem_preimage, D.coord.right_inv ht, mem_sphere, hz, dist_polar, abs_of_pos D.radius_pos]

/-- The circle is adherent to the open disc. -/
theorem Disc.rim_subset_closure (D : Disc X) : D.rim ⊆ closure D.openPart := by
  intro x hx
  obtain ⟨t, ht⟩ := exists_polar_eq D.centre (D.coord x)
  rw [mem_sphere.1 hx.2] at ht
  have hR := D.radius_pos
  set S := {z | z ∈ ball D.centre D.radius ∧ z ∈ upper}
  have hseg : ∀ ρ ∈ Ico 0 D.radius, polar D.centre ρ t ∈ S := by
    intro ρ hρ
    refine ⟨by rw [mem_ball, dist_polar, abs_of_nonneg hρ.1]; exact hρ.2, ?_⟩
    have h0 : 0 ≤ D.centre 0 + D.radius * Real.cos t := by
      have h : 0 ≤ polar D.centre D.radius t 0 := ht ▸ D.coord_nonneg hx.1
      simpa [polar] using h
    have hc := D.centre_mem
    show 0 ≤ polar D.centre ρ t 0
    have : polar D.centre ρ t 0 = D.centre 0 + ρ * Real.cos t := by simp [polar]
    rw [this]
    rcases le_total 0 (Real.cos t) with hcos | hcos
    · nlinarith [hρ.1]
    · nlinarith [hρ.2]
  have hcl : D.coord x ∈ closure S := by
    have h1 : D.radius ∈ closure (Ico 0 D.radius) := by
      rw [closure_Ico hR.ne]; exact right_mem_Icc.2 hR.le
    have := (continuous_polar D.centre continuous_id (continuous_const (y := t))).continuousWithinAt
      (s := Ico 0 D.radius) (x := D.radius) |>.mem_closure h1 hseg
    simpa [ht] using this
  have hsub : S ⊆ closedBall D.centre D.radius ∩ upper :=
    fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
  have hxs : D.coord.symm (D.coord x) = x :=
    D.coord.left_inv (by rw [D.coord_source]; exact hx.1)
  rw [← hxs]
  refine ((D.continuousOn_coord_symm _ ⟨sphere_subset_closedBall hx.2,
    D.coord_nonneg hx.1⟩).mono hsub).mem_closure hcl fun z hz => ?_
  have htg := D.mem_target (hsub hz).1 hz.2
  exact ⟨D.coord_source ▸ D.coord.map_target htg,
    by rw [mem_preimage, D.coord.right_inv htg]; exact hz.1⟩

/-- The circle of a disc is connected. -/
theorem Disc.isPreconnected_rim (D : Disc X) : IsPreconnected D.rim := by
  classical
  set S := sphere D.centre D.radius ∩ upper with hS
  have hR := D.radius_pos
  have heq : D.rim = D.coord.symm '' S := by
    refine Subset.antisymm (fun x hx => ⟨D.coord x, ⟨hx.2, D.coord_nonneg hx.1⟩,
      D.coord.left_inv (by rw [D.coord_source]; exact hx.1)⟩) ?_
    rintro _ ⟨z, ⟨hz, hzu⟩, rfl⟩
    have ht := D.mem_target (sphere_subset_closedBall hz) hzu
    exact ⟨D.coord_source ▸ D.coord.map_target ht,
      by rw [mem_preimage, D.coord.right_inv ht]; exact hz⟩
  rw [heq]
  refine IsPreconnected.image ?_ _ (D.continuousOn_coord_symm.mono fun z hz =>
    ⟨sphere_subset_closedBall hz.1, hz.2⟩)
  set I : Set ℝ := if D.centre 0 = 0 then Icc (-(Real.pi / 2)) (Real.pi / 2) else univ with hI
  have hSeq : S = (fun t => polar D.centre D.radius t) '' I := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨t, ht⟩ := exists_polar_eq D.centre z
      rw [mem_sphere.1 hz.1] at ht
      by_cases h0 : D.centre 0 = 0
      · have hc : 0 ≤ Real.cos t := by
          have h : 0 ≤ polar D.centre D.radius t 0 := ht ▸ hz.2
          simp [polar, h0] at h
          exact nonneg_of_mul_nonneg_right (by linarith) hR
        refine ⟨Real.arcsin (Real.sin t), by
          rw [hI, if_pos h0]; exact Real.arcsin_mem_Icc _, ?_⟩
        have hd : dir (Real.arcsin (Real.sin t)) = dir t := by
          ext i
          fin_cases i
          · simp [Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq hc]
          · simp [Real.sin_arcsin (Real.neg_one_le_sin t) (Real.sin_le_one t)]
        rw [← ht]
        simp only [polar, hd]
      · exact ⟨t, by rw [hI, if_neg h0]; trivial, ht⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨by rw [mem_sphere, dist_polar, abs_of_pos hR], ?_⟩
      show 0 ≤ polar D.centre D.radius t 0
      have hval : polar D.centre D.radius t 0 = D.centre 0 + D.radius * Real.cos t := by
        simp [polar]
      rw [hval]
      by_cases h0 : D.centre 0 = 0
      · rw [hI, if_pos h0] at ht
        have := mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ht)
        linarith
      · have hlt := D.centred.resolve_left h0
        nlinarith [Real.neg_one_le_cos t]
  rw [hSeq]
  refine IsPreconnected.image ?_ _ (continuous_polar _ continuous_const continuous_id).continuousOn
  rw [hI]
  split_ifs
  exacts [isPreconnected_Icc, isPreconnected_univ]

/-- The circle of a disc has points. -/
theorem Disc.rim_nonempty (D : Disc X) : D.rim.Nonempty := by
  have hR := D.radius_pos
  have hz : polar D.centre D.radius 0 ∈ upper := by
    show 0 ≤ polar D.centre D.radius 0 0
    have := D.centre_mem
    simp [polar]
    linarith
  have hs : polar D.centre D.radius 0 ∈ sphere D.centre D.radius := by
    rw [mem_sphere, dist_polar, abs_of_pos hR]
  have ht := D.mem_target (sphere_subset_closedBall hs) hz
  exact ⟨D.coord.symm _, D.coord_source ▸ D.coord.map_target ht,
    by rw [mem_preimage, D.coord.right_inv ht]; exact hs⟩

/-- Near each point of the disc a net that cuts its circle cleanly is connected inside it. -/
theorem IsNet.exists_connected_nhd {M G : Set X} {D : Disc X} (hG : IsNet G)
    (hcut : CutsCleanly M G D) {x : X} (hx : x ∈ G ∩ D.carrier) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ C, IsPreconnected C ∧ x ∈ C ∧ C ⊆ G ∩ D.carrier ∧
      G ∩ D.carrier ∩ V ⊆ C := by
  by_cases hxo : x ∈ D.openPart
  · obtain ⟨E, n, θ, rfl, hs⟩ := hG.hasStar x hx.1
    obtain ⟨r, hr, hrE, hsub⟩ := E.exists_shrink_subset (D.isOpen_openPart.mem_nhds hxo)
    have h' := hs.shrink hr hrE
    refine ⟨(E.shrink r hr hrE).openPart, (E.shrink r hr hrE).isOpen_openPart,
      (E.shrink r hr hrE).centrePt_mem_openPart, G ∩ (E.shrink r hr hrE).carrier,
      h'.isConnected_inter_carrier.isPreconnected,
      ⟨hx.1, (E.shrink r hr hrE).openPart_subset_carrier (E.shrink r hr hrE).centrePt_mem_openPart⟩,
      inter_subset_inter_right _ ((hsub r hr hrE le_rfl).trans D.openPart_subset_carrier),
      fun y hy => ⟨hy.1.1, (E.shrink r hr hrE).openPart_subset_carrier hy.2⟩⟩
  · have hxr : x ∈ D.rim := by
      have h := D.openPart_union_rim.symm ▸ hx.2
      exact h.resolve_left hxo
    obtain ⟨E, θ, hEc, rfl, hs, hout, hin⟩ := hcut.crossing x ⟨hx.1, hxr⟩
    obtain ⟨r, hr, hrE, hin'⟩ := exists_star_inward hEc hxr hs hout hin
    have h' := hin' r hr hrE le_rfl
    exact ⟨(E.shrink r hr hrE).openPart, (E.shrink r hr hrE).isOpen_openPart,
      (E.shrink r hr hrE).centrePt_mem_openPart, G ∩ D.carrier ∩ (E.shrink r hr hrE).carrier,
      h'.isConnected_inter_carrier.isPreconnected,
      ⟨hx, (E.shrink r hr hrE).openPart_subset_carrier (E.shrink r hr hrE).centrePt_mem_openPart⟩,
      inter_subset_left, fun y hy => ⟨hy.1, (E.shrink r hr hrE).openPart_subset_carrier hy.2⟩⟩

/-- **Linked to the circle.** A point of a disc in a net which is joined in the net to a point
outside the open disc is linked to the circle. -/
theorem IsNet.exists_linked_rim [T2Space X] {M G : Set X} {D : Disc X} (hG : IsNet G)
    (hcut : CutsCleanly M G D) {x : X} (hx : x ∈ G ∩ D.carrier) {C : Set X}
    (hC : IsPreconnected C) (hCG : C ⊆ G) (hxC : x ∈ C) {y : X} (hyC : y ∈ C)
    (hy : y ∉ D.openPart) : ∃ p ∈ G ∩ D.rim, Linked G D x p := by
  by_contra hne
  push Not at hne
  set Q := connectedComponentIn (G ∩ D.carrier) x with hQ
  have hQsub : Q ⊆ D.openPart := fun z hz => by
    have hz' := connectedComponentIn_subset _ _ hz
    exact (D.openPart_union_rim.symm ▸ hz'.2).resolve_right fun hr => hne z ⟨hz'.1, hr⟩ hz
  have hopen : ∀ z ∈ Q, ∃ V, IsOpen V ∧ z ∈ V ∧ G ∩ D.carrier ∩ V ⊆ Q := by
    intro z hz
    obtain ⟨V, hVo, hzV, C', hC', hzC', hC'sub, hVC'⟩ :=
      hG.exists_connected_nhd hcut (connectedComponentIn_subset _ _ hz)
    refine ⟨V, hVo, hzV, hVC'.trans ?_⟩
    rw [hQ, connectedComponentIn_eq hz]
    exact hC'.subset_connectedComponentIn hzC' hC'sub
  choose! V hVo hVm hVsub using hopen
  set O := D.openPart ∩ ⋃ z ∈ Q, V z with hO
  have hOo : IsOpen O := D.isOpen_openPart.inter (isOpen_biUnion hVo)
  have hQc : IsClosed Q := by
    rw [hQ, connectedComponentIn_eq_image hx]
    exact (hG.isClosed.inter D.isClosed_carrier).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  have hxQ : x ∈ Q := mem_connectedComponentIn hx
  obtain ⟨z, hzC, hzO, hzQ⟩ := hC O Qᶜ hOo hQc.isOpen_compl
    (fun z _ => by
      by_cases hz : z ∈ Q
      · exact Or.inl ⟨hQsub hz, mem_biUnion hz (hVm z hz)⟩
      · exact Or.inr hz)
    ⟨x, hxC, hQsub hxQ, mem_biUnion hxQ (hVm x hxQ)⟩
    ⟨y, hyC, fun h => hy (hQsub h)⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzO.2
  exact hzQ (hVsub w hw ⟨⟨hCG hzC, D.openPart_subset_carrier hzO.1⟩, hzw⟩)

/-- Every point of `G` is joined inside `G` to a point of `T`. -/
def Anchored (G T : Set X) : Prop :=
  ∀ x ∈ G, ∃ C, IsPreconnected C ∧ C ⊆ G ∧ x ∈ C ∧ (C ∩ T).Nonempty

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A set is anchored in itself. -/
theorem anchored_self (T : Set X) : Anchored T T :=
  fun x hx => ⟨{x}, isPreconnected_singleton, singleton_subset_iff.2 hx, rfl, x, rfl, hx⟩

/-- In a disc where the anchor is a star, or where there is none, all points of an anchored net
are linked to the circle. -/
theorem IsNet.exists_linked_rim_of_anchored [T2Space X] {M G T : Set X} {D : Disc X}
    (hG : IsNet G) (hTG : T ⊆ G) (hanch : Anchored G T) (hcut : CutsCleanly M G D)
    (hT : Disjoint T D.openPart ∨ ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar T D θ) {x : X}
    (hx : x ∈ G ∩ D.carrier) : ∃ p ∈ G ∩ D.rim, Linked G D x p := by
  obtain ⟨C, hC, hCG, hxC, t, htC, htT⟩ := hanch x hx.1
  by_cases hto : t ∈ D.openPart
  · obtain ⟨n, θ, hs⟩ := hT.resolve_left fun hd => hd.notMem_of_mem_left htT hto
    obtain ⟨p, hp, hpr⟩ := hs.exists_mem_rim
    refine hG.exists_linked_rim hcut hx
      (hC.union t htC (show t ∈ T ∩ D.carrier from ⟨htT, D.openPart_subset_carrier hto⟩)
        hs.isConnected_inter_carrier.isPreconnected)
      (union_subset hCG (inter_subset_left.trans hTG)) (Or.inl hxC) (Or.inr hp) ?_
    exact fun h => (mem_ball.1 h.2).ne (mem_sphere.1 hpr.2)
  · exact hG.exists_linked_rim hcut hx hC hCG hxC htC hto

/-- **Finitely many sectors.** -/
theorem IsStar.finite_sectors [T2Space X] {n : ℕ} {G : Set X} {D : Disc X}
    {θ : Fin n → ℝ → ℝ} (h : IsStar G D θ) (hG : (𝓡∂ 2).boundary X ⊆ G) :
    (connectedComponentIn (D.openPart \ G) '' (D.openPart \ G)).Finite := by
  set R := D.radius with hR
  have hR0 : 0 < R := D.radius_pos
  set U := ball D.centre R \ rays D.centre θ R with hU
  have hRh : R / 2 ∈ Icc 0 R := ⟨by linarith, by linarith⟩
  have hev : ∀ j, ∃ ε > 0, ∀ i (k : ℤ), θ i (R / 2) + k * (2 * Real.pi) ∉
      Ioc (θ j (R / 2)) (θ j (R / 2) + ε) := by
    intro j
    set L : Set ℝ := ⋃ i, (fun k : ℤ => θ i (R / 2) + k * (2 * Real.pi)) ''
      Icc (⌊(θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi)⌋)
        (⌊(θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi)⌋ + 2) with hL
    have hLc : IsClosed (L ∩ Ioi (θ j (R / 2))) :=
      ((finite_iUnion fun i => (finite_Icc _ _).image _).inter_of_left _).isClosed
    obtain ⟨e, he, hesub⟩ := Metric.isOpen_iff.1 hLc.isOpen_compl (θ j (R / 2))
      fun hm => lt_irrefl (θ j (R / 2)) hm.2
    refine ⟨min (e / 2) 1, lt_min (by linarith) one_pos, fun i k hm => hesub
      (a := θ i (R / 2) + k * (2 * Real.pi)) ?_ ⟨mem_iUnion.2 ⟨i, k, ⟨?_, ?_⟩, rfl⟩, hm.1⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hm.1])]
      linarith [hm.2, min_le_left (e / 2) 1]
    · refine Int.le_of_lt_add_one ?_
      have h1 := Int.floor_le ((θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi))
      have h2 : (θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi) < k := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [hm.1]
      exact_mod_cast (h1.trans_lt (h2.trans (lt_add_one _)))
    · have h1 := Int.lt_floor_add_one ((θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi))
      have h2 : (k : ℝ) < (θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi) + 1 := by
        rw [div_add_one (by positivity), lt_div_iff₀ (by positivity)]
        linarith [hm.2, min_le_right (e / 2) 1, Real.pi_gt_three]
      have h3 : (k : ℝ) < (⌊(θ j (R / 2) - θ i (R / 2)) / (2 * Real.pi)⌋ + 2 : ℤ) := by
        push_cast
        linarith
      exact (Int.cast_lt.1 h3).le
  choose ε hε hεgap using hev
  set cand := fun j => connectedComponentIn U (polar D.centre (R / 2) (θ j (R / 2) + ε j))
  refine ((finite_range cand).image fun S => D.openPart ∩ D.coord ⁻¹' S).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hy', -, hSeq⟩ := h.connectedComponentIn_eq hG hy
  refine ⟨connectedComponentIn U (D.coord y), ?_, hSeq.symm⟩
  obtain ⟨t, hyt⟩ := exists_polar_eq D.centre (D.coord y)
  set ρ₀ := dist (D.coord y) D.centre with hρ₀
  have hρ₀0 : 0 < ρ₀ := dist_pos.2 fun he => hy'.2 (by rw [he]; exact mem_insert _ _)
  have hρ₀R : ρ₀ < R := mem_ball.1 hy'.1
  obtain ⟨a, b, ha, hb, ⟨j, k, haj⟩, ⟨i, l, hbi⟩, ht, hgap⟩ :=
    exists_gap h.continuous h.separated h.pos ⟨hρ₀0.le, hρ₀R.le⟩
      fun j k he => hy'.2 (by
        rw [← hyt]
        exact (polar_mem_rays_iff hρ₀0).2 ⟨hρ₀R.le, j, k, he⟩)
  -- the strip between the two rays is connected and off the rays
  set W : Set Plane := (fun q : ℝ × ℝ => polar D.centre q.1 (a q.1 + q.2 * (b q.1 - a q.1))) ''
    Ioo 0 R ×ˢ Ioo 0 1 with hW
  have hWU : W ⊆ U := by
    rintro _ ⟨⟨ρ, u⟩, ⟨hρ, hu⟩, rfl⟩
    obtain ⟨hab, hno⟩ := hgap ρ (Ioo_subset_Icc_self hρ)
    refine ⟨by rw [mem_ball, dist_polar, abs_of_pos hρ.1]; exact hρ.2, fun hm => ?_⟩
    obtain ⟨-, j', k', he⟩ := (polar_mem_rays_iff hρ.1).1 hm
    refine hno j' k' (he ▸ ⟨?_, ?_⟩)
    · simp only; nlinarith [hu.1]
    · simp only; nlinarith [hu.2]
  have hWc : IsPreconnected W :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (continuous_polar _ continuous_fst
      ((ha.comp continuous_fst).add
        (continuous_snd.mul ((hb.comp continuous_fst).sub (ha.comp continuous_fst))))).continuousOn
  have hyW : D.coord y ∈ W := by
    refine ⟨(ρ₀, (t - a ρ₀) / (b ρ₀ - a ρ₀)), ⟨⟨hρ₀0, hρ₀R⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos (by linarith [ht.1]) (by linarith [ht.1, ht.2])
    · rw [div_lt_one (by linarith [ht.1, ht.2])]
      linarith [ht.2]
    · show polar D.centre ρ₀ (a ρ₀ + (t - a ρ₀) / (b ρ₀ - a ρ₀) * (b ρ₀ - a ρ₀)) = D.coord y
      rw [div_mul_cancel₀ _ (by linarith [ht.1, ht.2] : b ρ₀ - a ρ₀ ≠ 0), add_sub_cancel, hyt]
  have hcW : polar D.centre (R / 2) (θ j (R / 2) + ε j) ∈ W := by
    obtain ⟨hab, -⟩ := hgap (R / 2) hRh
    have hA : a (R / 2) = θ j (R / 2) + k * (2 * Real.pi) := congrFun haj _
    have hlt : a (R / 2) + ε j < b (R / 2) := by
      by_contra hle
      push Not at hle
      have hB : b (R / 2) = θ i (R / 2) + l * (2 * Real.pi) := congrFun hbi _
      refine hεgap j i (l - k) ⟨?_, ?_⟩ <;> push_cast <;> linarith
    refine ⟨(R / 2, ε j / (b (R / 2) - a (R / 2))), ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos (hε j) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
    · show polar D.centre (R / 2) (a (R / 2) + ε j / (b (R / 2) - a (R / 2)) *
        (b (R / 2) - a (R / 2))) = _
      rw [div_mul_cancel₀ _ (by linarith : b (R / 2) - a (R / 2) ≠ 0), hA, polar, polar,
        dir_eq_dir_iff.2 ⟨k, show θ j (R / 2) + k * (2 * Real.pi) + ε j =
          θ j (R / 2) + ε j + k * (2 * Real.pi) by ring⟩]
  exact ⟨j, _root_.connectedComponentIn_eq (hWc.subset_connectedComponentIn hcW hWU hyW)⟩

/-- The disc of radius `r` in a chart whose image is the round disc of radius `1` around `c`. -/
def faceDisc {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {c : Plane} (hc : 1 < c 0)
    (himg : (φ.extend (𝓡∂ 2)).target = ball c 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Disc X where
  chart := φ
  chart_mem := hφ
  centre := c
  centre_mem := by linarith
  radius := r
  radius_pos := hr.1
  subset_target := himg ▸ inter_subset_left.trans (closedBall_subset_ball hr.2)
  centred := Or.inr (hr.2.trans hc)

/-- A compact set in such a chart lies in every large concentric disc. -/
theorem exists_subset_faceDisc {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {c : Plane} (hc : 1 < c 0)
    (himg : (φ.extend (𝓡∂ 2)).target = ball c 1) {K : Set X} (hK : IsCompact K)
    (hKF : K ⊆ φ.source) :
    ∃ r₀ < (1 : ℝ), 0 < r₀ ∧ ∀ r (hr : r ∈ Ioo (0 : ℝ) 1), r₀ < r →
      K ⊆ (faceDisc hφ hc himg r hr).openPart := by
  have hKc : IsCompact (φ.extend (𝓡∂ 2) '' K) :=
    hK.image_of_continuousOn (φ.continuousOn_extend.mono (by rwa [φ.extend_source]))
  have hlt : ∀ z ∈ φ.extend (𝓡∂ 2) '' K, dist z c < 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have := (φ.extend (𝓡∂ 2)).map_source (by rw [φ.extend_source]; exact hKF hx)
    rw [himg] at this
    exact this
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun r hr _ => empty_subset _⟩
  obtain ⟨z, hz, hmax⟩ := hKc.exists_isMaxOn (hne.image _)
    (continuous_id.dist continuous_const (g := fun _ => c)).continuousOn
  refine ⟨max (dist z c) (1 / 2), max_lt (hlt z hz) (by norm_num),
    lt_max_of_lt_right (by norm_num), fun r hr hlt' x hx => ⟨hKF hx, ?_⟩⟩
  exact lt_of_le_of_lt (hmax (mem_image_of_mem _ hx))
    (lt_of_le_of_lt (le_max_left _ _) hlt')

/-- **Exhaustion.** Points of a compact set which the net joins inside a chart onto a round disc
are linked by it in every large concentric disc. -/
theorem IsNet.exists_linked_exhaust [T2Space X] {G : Set X} (hG : IsNet G)
    {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {c : Plane} (hc : 1 < c 0)
    (himg : (φ.extend (𝓡∂ 2)).target = ball c 1) {Z : Set X} (hZ : IsPreconnected Z)
    (hZG : Z ⊆ G ∩ φ.source) {K : Set X} (hK : IsCompact K) (hKZ : K ⊆ Z) :
    ∃ r₀ < (1 : ℝ), 0 < r₀ ∧ ∀ r (hr : r ∈ Ioo (0 : ℝ) 1), r₀ < r →
      ∀ x ∈ K, ∀ y ∈ K, Linked G (faceDisc hφ hc himg r hr) x y := by
  -- a neighbourhood of each point linked to it in large discs
  have hloc : ∀ z ∈ G ∩ φ.source, ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ r₀ < (1 : ℝ), 0 < r₀ ∧
      ∀ r (hr : r ∈ Ioo (0 : ℝ) 1), r₀ < r →
        ∀ y ∈ G ∩ V, Linked G (faceDisc hφ hc himg r hr) z y := by
    intro z hz
    obtain ⟨E, n, θ, rfl, hs⟩ := hG.hasStar z hz.1
    obtain ⟨e, he, heE, hsub⟩ := E.exists_shrink_subset (φ.open_source.mem_nhds hz.2)
    have h' := hs.shrink he heE
    obtain ⟨r₀, hr₀, hr₀0, hin⟩ := exists_subset_faceDisc hφ hc himg
      (E.shrink e he heE).isCompact_carrier (hsub e he heE le_rfl)
    refine ⟨(E.shrink e he heE).openPart, (E.shrink e he heE).isOpen_openPart,
      (E.shrink e he heE).centrePt_mem_openPart, r₀, hr₀, hr₀0, fun r hr hlt y hy => ?_⟩
    refine h'.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn
      ⟨hz.1, (E.shrink e he heE).openPart_subset_carrier
        (E.shrink e he heE).centrePt_mem_openPart⟩
      (inter_subset_inter_right _ ((hin r hr hlt).trans (Disc.openPart_subset_carrier _)))
      ⟨hy.1, (E.shrink e he heE).openPart_subset_carrier hy.2⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨1 / 2, by norm_num, by norm_num, fun r hr _ x hx => hx.elim⟩
  set P : X → Prop := fun y => ∃ r₀ < (1 : ℝ), 0 < r₀ ∧ ∀ r (hr : r ∈ Ioo (0 : ℝ) 1), r₀ < r →
    Linked G (faceDisc hφ hc himg r hr) q y with hP
  choose! V hVo hVm e he1 he0 hlink using hloc
  have hstep : ∀ z ∈ G ∩ φ.source, ∀ y ∈ G ∩ V z, P z ↔ P y := by
    intro z hz y hy
    constructor <;> rintro ⟨r₀, h1, h0, h⟩ <;>
      refine ⟨max r₀ (e z), max_lt h1 (he1 z hz), lt_max_of_lt_left h0, fun r hr hlt => ?_⟩
    · exact (h r hr ((le_max_left _ _).trans_lt hlt)).trans
        (hlink z hz r hr ((le_max_right _ _).trans_lt hlt) y hy)
    · exact (h r hr ((le_max_left _ _).trans_lt hlt)).trans
        (hlink z hz r hr ((le_max_right _ _).trans_lt hlt) y hy).symm
  set O := ⋃ z ∈ {z | z ∈ G ∩ φ.source ∧ P z}, V z with hO
  set O' := ⋃ z ∈ {z | z ∈ G ∩ φ.source ∧ ¬ P z}, V z with hO'
  have hPq : P q := by
    refine ⟨max (1 / 2) (e q), max_lt (by norm_num) (he1 q (hZG (hKZ hq))),
      lt_max_of_lt_left (by norm_num), fun r hr hlt => ?_⟩
    exact hlink q (hZG (hKZ hq)) r hr ((le_max_right _ _).trans_lt hlt) q
      ⟨(hZG (hKZ hq)).1, hVm q (hZG (hKZ hq))⟩
  have hall : ∀ y ∈ Z, P y := by
    intro y hy
    by_contra hn
    obtain ⟨w, hwZ, hwO, hwO'⟩ := hZ O O' (isOpen_biUnion fun z hz => hVo z hz.1)
      (isOpen_biUnion fun z hz => hVo z hz.1)
      (fun w hw => by
        by_cases hw' : P w
        · exact Or.inl (mem_biUnion ⟨hZG hw, hw'⟩ (hVm w (hZG hw)))
        · exact Or.inr (mem_biUnion ⟨hZG hw, hw'⟩ (hVm w (hZG hw))))
      ⟨q, hKZ hq, mem_biUnion ⟨hZG (hKZ hq), hPq⟩ (hVm q (hZG (hKZ hq)))⟩
      ⟨y, hy, mem_biUnion ⟨hZG hy, hn⟩ (hVm y (hZG hy))⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hwO
    obtain ⟨z', hz', hwz'⟩ := mem_iUnion₂.1 hwO'
    exact hz'.2 ((hstep z' hz'.1 w ⟨(hZG hwZ).1, hwz'⟩).2
      ((hstep z hz.1 w ⟨(hZG hwZ).1, hwz⟩).1 hz.2))
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun z : K => V z) (fun z => hVo z (hZG (hKZ z.2)))
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hVm y (hZG (hKZ hy))⟩
  choose r₁ hr₁ hr₁0 hr₁link using fun z : K => hall z (hKZ z.2)
  set f : K → ℝ := fun z => max (r₁ z) (e z)
  obtain ⟨r₀, hr₀, hr₀0, hle⟩ : ∃ r₀ < (1 : ℝ), 0 < r₀ ∧ ∀ z ∈ T, f z ≤ r₀ := by
    refine ⟨(insert (1 / 2 : ℝ) (T.image f)).max' (Finset.insert_nonempty _ _), ?_, ?_,
      fun z hz => Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hz))⟩
    · refine (Finset.max'_lt_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · norm_num
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
        exact max_lt (hr₁ z) (he1 z (hZG (hKZ z.2)))
    · exact lt_of_lt_of_le (by norm_num) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  refine ⟨r₀, hr₀, hr₀0, fun r hr hlt => ?_⟩
  have hq' : ∀ x ∈ K, Linked G (faceDisc hφ hc himg r hr) q x := by
    intro x hx
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 (hT hx)
    exact (hr₁link z r hr (((le_max_left _ _).trans (hle z hzT)).trans_lt hlt)).trans
      (hlink z (hZG (hKZ z.2)) r hr (((le_max_right _ _).trans (hle z hzT)).trans_lt hlt) x
        ⟨(hZG (hKZ hx)).1, hxz⟩)
  exact fun x hx y hy => (hq' x hx).symm.trans (hq' y hy)

end

end DefectTQFT.Net
