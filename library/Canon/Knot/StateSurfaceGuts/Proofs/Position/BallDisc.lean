/-
A two-sided disc in the ball is standard.
-/
import Canon.Lemmas.Topology.ConvexCuts
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall

/-!
# A two-sided disc in the ball is standard

A two-sided disc in the closed 3-ball is parallel into the sphere on one side.  So this side is a
ball, and pushing it across the band of the disc shows that the other side is a ball as well.
With the straightening of the band on the sphere this gives a homeomorphism of the ball that
carries the disc onto the equatorial one, with the given coordinates on it.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_equator`: the homeomorphism.
* `SkeinStructure.Guts.isGoodCut_of_disc`: a two-sided disc is a good cut of the ball.
-/

open Set Metric Function Topology Canon Canon.DiscInBall BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {c : closedBall (0 : Plane) 1 × ℝ → closedBall (0 : Space) 1}

/-- The side of a two-sided disc which is a product: it meets the band in one closed half and is
open off the disc. -/
theorem exists_product_side (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1) :
    ∃ (H : closedBall (0 : Plane) 1 × I → closedBall (0 : Space) 1) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧ IsClosedEmbedding H ∧ (∀ z, H (z, 0) = c (z, 0)) ∧
      (∀ q, ‖(H q : Space)‖ = 1 ↔ (q.2 : ℝ) = 1 ∨ ‖(q.1 : Plane)‖ = 1) ∧
      IsOpen (range H \ range fun z => c (z, 0)) ∧
      ∀ z t, c (z, sgn * t) ∈ range H ↔ t ≤ 0 := by
  classical
  let D : Set (closedBall (0 : Space) 1) := range fun z => c (z, 0)
  have hc0 : IsEmbedding fun z : closedBall (0 : Plane) 1 => c (z, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hDc : IsClosed D :=
    (isCompact_range hc0.continuous).isClosed
  let e : D ≃ₜ closedBall (0 : Plane) 1 := hc0.toHomeomorph.symm
  have he : ∀ x : D, c (e x, 0) = x := fun x =>
    congrArg Subtype.val (hc0.toHomeomorph.apply_symm_apply x)
  let g : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
  have hg0 : g ⟨0, by norm_num⟩ = 0 :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm_apply_eq.2
      (Subtype.ext (by simp [orderIsoIooNegOneOne]; exact (zero_div _).symm))
  have hside : IsTwoSided D := ⟨c ∘ e.prodCongr g,
    hc.comp (e.prodCongr g).isOpenEmbedding, fun x => by
      show c (e x, g _) = x
      rw [hg0, he]⟩
  obtain ⟨h, hh, hh0, hh1, hhb⟩ := isBoundaryParallel_of_disc e hside
  let H : closedBall (0 : Plane) 1 × I → closedBall (0 : Space) 1 := fun q => h (e.symm q.1, q.2)
  have hH : IsClosedEmbedding H :=
    hh.comp (e.symm.prodCongr (Homeomorph.refl I)).isClosedEmbedding
  have hH0 : ∀ z, H (z, 0) = c (z, 0) := fun z => by
    show h (e.symm z, 0) = _
    rw [hh0, ← he (e.symm z), e.apply_symm_apply]
  -- the open cylinder goes into the open ball
  let U : Set Space := {y | ‖flat y‖ < 1 ∧ height y ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := (isOpen_lt continuous_flat.norm continuous_const).inter
    (isOpen_Ioo.preimage continuous_height)
  let Hs : Space → Space := fun y =>
    if hy : y ∈ U then H (⟨flat y, mem_closedBall_zero_iff.2 hy.1.le⟩,
      ⟨height y, Ioo_subset_Icc_self hy.2⟩) else 0
  have hHs : ContinuousOn Hs U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hH.continuous.comp
      (((continuous_flat.comp continuous_subtype_val).subtype_mk fun y : U =>
        mem_closedBall_zero_iff.2 y.2.1.le).prodMk
      ((continuous_height.comp continuous_subtype_val).subtype_mk fun y : U =>
        Ioo_subset_Icc_self y.2.2)))).congr fun y => ?_
    simp [Hs, y.2]
  have hHsi : InjOn Hs U := fun y hy y' hy' h => by
    simp only [Hs, dif_pos hy, dif_pos hy'] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hH.injective (Subtype.ext h))
    rw [← pt_flat_height y, ← pt_flat_height y']
    exact pt_inj.2 ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hO : IsOpen (Hs '' U) := isOpen_image_of_continuousOn_injOn hU hHs hHsi
  have hOball : Hs '' U ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : Space) one_ne_zero]
    refine interior_maximal ?_ hO
    rintro _ ⟨y, hy, rfl⟩
    simp only [Hs, dif_pos hy]
    exact Subtype.prop _
  have hUmem : ∀ q : closedBall (0 : Plane) 1 × I, ‖(q.1 : Plane)‖ < 1 → (q.2 : ℝ) ∈ Ioo 0 1 →
      pt (q.1 : Plane) q.2 ∈ U ∧ Hs (pt (q.1 : Plane) q.2) = H q := fun q h1 h2 => by
    have hm : pt (q.1 : Plane) q.2 ∈ U := by simpa [U] using And.intro h1 h2
    refine ⟨hm, ?_⟩
    simp only [Hs, dif_pos hm, flat_pt, height_pt, Subtype.coe_eta]
  have hHn : ∀ q, ‖(H q : Space)‖ = 1 ↔ (q.2 : ℝ) = 1 ∨ ‖(q.1 : Plane)‖ = 1 := by
    intro q
    refine ⟨fun h1 => ?_, ?_⟩
    · by_contra hq
      push Not at hq
      have hz : ‖(q.1 : Plane)‖ < 1 := (mem_closedBall_zero_iff.1 q.1.2).lt_of_ne hq.2
      rcases q.2.2.1.eq_or_lt with h0 | h0
      · have hq0 : q = (q.1, 0) := Prod.ext rfl (Subtype.ext h0.symm)
        rw [hq0, hH0, hcn] at h1
        exact hz.ne h1
      · obtain ⟨hm, he'⟩ := hUmem q hz ⟨h0, q.2.2.2.lt_of_ne hq.1⟩
        exact ((mem_ball_zero_iff.1 (hOball (mem_image_of_mem _ hm))).trans_eq h1.symm).ne
          (congrArg norm he')
    · rintro (h1 | h1)
      · rw [← mem_manifoldBoundary_closedBall_iff]
        show h (e.symm q.1, q.2) ∈ _
        rw [show q.2 = 1 from Subtype.ext h1]
        exact hh1 _
      · rw [← mem_manifoldBoundary_closedBall_iff]
        refine hhb _ ?_ q.2
        refine (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph
          (mem_univ _)).2 ?_
        show e (e.symm q.1) ∈ _
        rw [e.apply_symm_apply, mem_manifoldBoundary_closedBall_iff]
        exact h1
  -- the side is open off the disc
  let A := range H
  have hA : IsClosed A := hH.isClosed_range
  have hDA : D ⊆ A := by rintro _ ⟨z, rfl⟩; exact ⟨(z, 0), hH0 z⟩
  have hinner : ∀ x : closedBall (0 : Space) 1, x ∈ A → x ∉ D → ‖(x : Space)‖ < 1 →
      (x : Space) ∈ Hs '' U := by
    rintro _ ⟨q, rfl⟩ hxD hx
    have hq : ¬((q.2 : ℝ) = 1 ∨ ‖(q.1 : Plane)‖ = 1) := fun h => hx.ne ((hHn q).2 h)
    push Not at hq
    have h0 : (0 : ℝ) < q.2 := q.2.2.1.lt_of_ne fun h => hxD ⟨q.1, by
      show c (q.1, 0) = H q
      rw [← hH0, show q = (q.1, 0) from Prod.ext rfl (Subtype.ext h.symm)]⟩
    obtain ⟨hm, he'⟩ := hUmem q ((mem_closedBall_zero_iff.1 q.1.2).lt_of_ne hq.2)
      ⟨h0, q.2.2.2.lt_of_ne hq.1⟩
    exact ⟨_, hm, he'⟩
  have hOA : ∀ x : closedBall (0 : Space) 1, (x : Space) ∈ Hs '' U → x ∈ A ∧ x ∉ D := by
    rintro x ⟨y, hy, hyx⟩
    simp only [Hs, dif_pos hy] at hyx
    refine ⟨⟨_, Subtype.ext hyx⟩, ?_⟩
    rintro ⟨z, hz⟩
    have hz' : H (z, 0) = x := (hH0 z).trans hz
    have := congrArg (fun q : closedBall (0 : Plane) 1 × I => (q.2 : ℝ))
      (hH.injective (hz'.trans (Subtype.ext hyx).symm))
    simp only [Icc.coe_zero] at this
    exact hy.2.1.ne this
  have hopen : IsOpen (A \ D) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨⟨q, rfl⟩, hxD⟩
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDc.isOpen_compl (H q) hxD
    let N : Set (closedBall (0 : Space) 1) := ball (H q) r
    have hNo : IsOpen N := isOpen_ball
    let N₀ : Set Space := ball (H q : Space) r ∩ ball 0 1
    have hN₀ : IsPreconnected N₀ := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hsplit : N₀ ⊆ Hs '' U ∪ ((↑) '' A)ᶜ := by
      rintro y ⟨hy1, hy2⟩
      by_cases hyA : y ∈ ((↑) '' A : Set Space)
      · obtain ⟨x, hx, rfl⟩ := hyA
        exact Or.inl (hinner x hx (hrD hy1) (mem_ball_zero_iff.1 hy2))
      · exact Or.inr hyA
    have hAc : IsClosed ((↑) '' A : Set Space) :=
      ((isCompact_range hH.continuous).image continuous_subtype_val).isClosed
    have hmeet : (N₀ ∩ Hs '' U).Nonempty := by
      have hcl : H q ∈ closure (H '' {p | ‖(p.1 : Plane)‖ < 1 ∧ (p.2 : ℝ) ∈ Ioo 0 1}) := by
        refine image_closure_subset_closure_image hH.continuous ⟨q, ?_, rfl⟩
        have : {p : closedBall (0 : Plane) 1 × I | ‖(p.1 : Plane)‖ < 1 ∧ (p.2 : ℝ) ∈ Ioo 0 1} =
            (Subtype.val ⁻¹' ball (0 : Plane) 1) ×ˢ (Subtype.val ⁻¹' Ioo (0 : ℝ) 1) := by
          ext p; simp
        rw [this, closure_prod_eq, IsInducing.subtypeVal.closure_eq_preimage_closure_image,
          IsInducing.subtypeVal.closure_eq_preimage_closure_image,
          Subtype.image_preimage_coe, Subtype.image_preimage_coe,
          inter_eq_right.2 ball_subset_closedBall, inter_eq_right.2 Ioo_subset_Icc_self,
          closure_ball _ one_ne_zero, closure_Ioo zero_ne_one]
        exact ⟨q.1.2, q.2.2⟩
      obtain ⟨_, hy, p, hp, rfl⟩ := mem_closure_iff.1 hcl N hNo (mem_ball_self hr)
      have hm : (H p : Space) ∈ Hs '' U :=
        ⟨_, (hUmem p hp.1 hp.2).1, (hUmem p hp.1 hp.2).2⟩
      exact ⟨_, ⟨hy, hOball hm⟩, hm⟩
    have hN₀O : N₀ ⊆ Hs '' U := hN₀.subset_left_of_subset_union hO
      hAc.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (by
        obtain ⟨z, hz, rfl⟩ := hy
        refine ⟨⟨Hs z, mem_closedBall_zero_iff.2
          (mem_ball_zero_iff.1 (hOball ⟨z, hz, rfl⟩)).le⟩, ?_, rfl⟩
        exact (hOA _ ⟨z, hz, rfl⟩).1)) hsplit hmeet
    refine Filter.mem_of_superset (hNo.mem_nhds (mem_ball_self hr)) fun x hx => ⟨?_, hrD hx⟩
    have hcl : (x : Space) ∈ closure N₀ := by
      have h1 : (x : Space) ∈ closure (ball (0 : Space) 1) := by
        rw [closure_ball _ one_ne_zero]; exact x.2
      refine mem_closure_iff.2 fun V hV hxV => ?_
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ :=
        mem_closure_iff.1 h1 (V ∩ ball (H q : Space) r) (hV.inter isOpen_ball) ⟨hxV, hx⟩
      exact ⟨y, hy1, hy2, hy3⟩
    obtain ⟨x', hx', hxx'⟩ := closure_minimal (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hN₀O hy
      exact ⟨⟨Hs z, mem_closedBall_zero_iff.2
        (mem_ball_zero_iff.1 (hOball ⟨z, hz, rfl⟩)).le⟩, (hOA _ ⟨z, hz, rfl⟩).1, rfl⟩) hAc hcl
    exact Subtype.ext hxx' ▸ hx'
  -- each half of the band lies on one side
  have hhalf : ∀ τ : ℝ, τ ≠ 0 → (∀ z t, 0 < t → c (z, τ * t) ∈ A) ∨
      ∀ z t, 0 < t → c (z, τ * t) ∉ A := by
    intro τ hτ
    let J : Set (closedBall (0 : Space) 1) :=
      (fun p : closedBall (0 : Plane) 1 × ℝ => c (p.1, τ * p.2)) '' (univ ×ˢ Ioi 0)
    have hPlane : PreconnectedSpace (closedBall (0 : Plane) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have hJ : IsPreconnected J := (isPreconnected_univ.prod isPreconnected_Ioi).image _
      (hc.continuous.comp (by fun_prop)).continuousOn
    have hJD : Disjoint J D := disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨z, hz⟩ => by
      have := congrArg Prod.snd (hc.injective (hpx.trans hz.symm))
      exact (mul_ne_zero hτ (ne_of_gt (hp.2 : (0 : ℝ) < p.2))) this
    have hsub : J ⊆ (A \ D) ∪ Aᶜ := fun x hx => (em (x ∈ A)).imp
      (fun h => ⟨h, disjoint_left.1 hJD hx⟩) id
    by_cases hne : (J ∩ (A \ D)).Nonempty
    · refine Or.inl fun z t ht => (hJ.subset_left_of_subset_union hopen hA.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' hx.1) hsub hne ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩).1
    · exact Or.inr fun z t ht h => hne ⟨_, ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩, h,
        disjoint_left.1 hJD ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  -- not both halves are inside, and one is
  have hnotboth : ¬∀ p, c p ∈ A := by
    intro hall
    let U₁ : Set Space := {y | ‖flat y‖ < 1}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_flat.norm continuous_const
    let eH := hH.isEmbedding.toHomeomorph
    let F : Space → Space := fun y =>
      if hy : y ∈ U₁ then
        pt (eH.symm ⟨_, hall (⟨flat y, mem_closedBall_zero_iff.2 (le_of_lt hy)⟩, height y)⟩).1
          (eH.symm ⟨_, hall (⟨flat y, mem_closedBall_zero_iff.2 (le_of_lt hy)⟩, height y)⟩).2
      else 0
    have hF : ContinuousOn F U₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hin : Continuous fun y : U₁ => eH.symm ⟨_, hall
          (⟨flat (y : Space), mem_closedBall_zero_iff.2 (le_of_lt y.2)⟩, height (y : Space))⟩ :=
        eH.symm.continuous.comp ((hc.continuous.comp
          (((continuous_flat.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_height.comp continuous_subtype_val))).subtype_mk _)
      refine (continuous_pt_comp (continuous_subtype_val.comp (continuous_fst.comp hin))
        (continuous_subtype_val.comp (continuous_snd.comp hin))).congr fun y => ?_
      simp [F, y.2]
    have hFi : InjOn F U₁ := fun y hy y' hy' h => by
      simp only [F, dif_pos hy, dif_pos hy'] at h
      obtain ⟨h1, h2⟩ := pt_inj.1 h
      obtain ⟨h1', h2'⟩ := Prod.mk.inj (hc.injective (congrArg Subtype.val
        (eH.symm.injective (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))))
      rw [← pt_flat_height y, ← pt_flat_height y']
      exact pt_inj.2 ⟨congrArg Subtype.val h1', h2'⟩
    have h0 : pt 0 0 ∈ U₁ := by simp [U₁]
    have hF0 : F (pt 0 0) = pt 0 0 := by
      simp only [F, dif_pos h0]
      have hsym : eH.symm ⟨_, hall (⟨flat (pt 0 0), mem_closedBall_zero_iff.2 (le_of_lt h0)⟩,
          height (pt 0 0))⟩ = (⟨0, mem_closedBall_self zero_le_one⟩, 0) := by
        rw [eH.symm_apply_eq]
        refine Subtype.ext ?_
        show c _ = H _
        rw [hH0]
        simp
      rw [hsym]
      simp
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1
      (isOpen_image_of_continuousOn_injOn hU₁ hF hFi) (pt 0 0) ⟨_, h0, hF0⟩
    have hmem : pt 0 (-(ε / 2)) ∈ ball (pt 0 0) ε := by
      rw [mem_ball, dist_eq_norm]
      have : pt 0 (-(ε / 2)) - pt 0 0 = pt 0 (-(ε / 2)) := by
        rw [show pt (0 : Plane) 0 = 0 by
          have := smul_pt (0 : ℝ) (0 : Plane) 0
          simpa using this.symm, sub_zero]
      rw [this]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [norm_pt_sq]
      simp only [norm_zero]
      nlinarith
    obtain ⟨y, hy, hFy⟩ := hεU hmem
    simp only [F, dif_pos hy] at hFy
    have h2 := (pt_inj.1 hFy).2
    linarith [(eH.symm ⟨_, hall (⟨flat y, mem_closedBall_zero_iff.2 (le_of_lt hy)⟩,
      height y)⟩).2.2.1]
  have hsome : ¬∀ z t, t ≠ 0 → c (z, t) ∉ A := by
    intro hnone
    let z₀ : closedBall (0 : Plane) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have h00 : (z₀, (0 : I)) ∈ closure {p : closedBall (0 : Plane) 1 × I | p.2 ≠ 0} := by
      have : (z₀, (0 : I)) ∈ (fun t : I => (z₀, t)) '' closure {t : I | t ≠ 0} := by
        refine ⟨0, ?_, rfl⟩
        have hd : Dense ({(0 : I)}ᶜ : Set I) := dense_compl_singleton 0
        exact hd 0
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht)
        (image_closure_subset_closure_image (by fun_prop) this)
    obtain ⟨_, ⟨p, hp⟩, q, hq, rfl⟩ := mem_closure_iff.1
      (image_closure_subset_closure_image hH.continuous ⟨_, h00, rfl⟩) _ hc.isOpen_range
      ⟨(z₀, 0), (hH0 z₀).symm⟩
    by_cases hp0 : p.2 = 0
    · have : H (p.1, 0) = H q := by rw [hH0, ← hp, ← hp0]
      exact hq (congrArg Prod.snd (hH.injective this)).symm
    · exact hnone p.1 p.2 hp0 (hp ▸ mem_range_self q)
  obtain ⟨sgn, hsgn, hneg, hpos⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (∀ z t, 0 < t → c (z, -sgn * t) ∈ A) ∧ ∀ z t, 0 < t → c (z, sgn * t) ∉ A := by
    rcases hhalf 1 one_ne_zero with h1 | h1 <;> rcases hhalf (-1) (by norm_num) with h2 | h2
    · refine absurd (fun p => ?_) hnotboth
      rcases lt_trichotomy p.2 0 with h | h | h
      · simpa using h2 p.1 (-p.2) (neg_pos.2 h)
      · exact hDA ⟨p.1, by show c (p.1, 0) = c p; rw [← h]⟩
      · simpa using h1 p.1 p.2 h
    · exact ⟨-1, Or.inr rfl, by simpa using h1, h2⟩
    · exact ⟨1, Or.inl rfl, h2, h1⟩
    · refine absurd (fun z t ht => ?_) hsome
      rcases ht.lt_or_gt with h | h
      · simpa using h2 z (-t) (neg_pos.2 h)
      · simpa using h1 z t h
  refine ⟨H, sgn, hsgn, hH, hH0, hHn, hopen, fun z t => ⟨fun h => not_lt.1 fun ht => hpos z t ht h,
    fun ht => ?_⟩⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [mul_zero]
    exact hDA ⟨z, rfl⟩
  · have := hneg z (-t) (neg_pos.2 ht)
    rwa [neg_mul_neg] at this

/-- A compact convex body in space with the part of a larger set on its frontier is a ball. -/
theorem isBallPair_of_cylinder {A T : Set (closedBall (0 : Space) 1)}
    {H : closedBall (0 : Plane) 1 × I → closedBall (0 : Space) 1} (hH : IsClosedEmbedding H)
    (hA : range H = A)
    (hT : ∀ q, H q ∈ T ↔ (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 ∨ ‖(q.1 : Plane)‖ = 1) :
    IsBallPair Space A T := by
  subst hA
  let L : (Plane × ℝ) ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let K : Set Space := L '' closedBall 0 1
  have hK : Convex ℝ K := (convex_closedBall (0 : Plane × ℝ) 1).linear_image L.toLinearMap
  have hKc : IsCompact K := (isCompact_closedBall _ _).image L.continuous
  have hKi : (interior K).Nonempty := by
    show (interior (L.toHomeomorph '' closedBall 0 1)).Nonempty
    rw [← L.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).image _
  obtain ⟨φ, hφ⟩ :=
    exists_homeomorph_closedBall_of_convex hK hKc.isClosed hKi hKc.isBounded
  have hKf : ∀ y, L y ∈ frontier K ↔ ‖y‖ = 1 := fun y => by
    show L.toHomeomorph y ∈ frontier (L.toHomeomorph '' closedBall 0 1) ↔ _
    rw [← L.toHomeomorph.image_frontier, L.toHomeomorph.injective.mem_set_image,
      frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
  -- the cylinder in the coordinates of the body
  let j : closedBall (0 : Plane) 1 × I → K := fun q =>
    ⟨L ((q.1 : Plane), 2 * (q.2 : ℝ) - 1), mem_image_of_mem _ (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨mem_closedBall_zero_iff.1 q.1.2, ?_⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [q.2.2.1, q.2.2.2])⟩
  have hj : Continuous j := Continuous.subtype_mk (L.continuous.comp (by fun_prop)) _
  have hjb : Bijective j := by
    refine ⟨fun q q' h => ?_, fun k => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (L.injective (congrArg Subtype.val h :))
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
    · obtain ⟨y, hy, hyk⟩ := k.2
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hy
      refine ⟨(⟨y.1, mem_closedBall_zero_iff.2 hy.1⟩,
        ⟨(y.2 + 1) / 2, by constructor <;> linarith [hy.2.1, hy.2.2]⟩), Subtype.ext ?_⟩
      rw [← hyk]
      show L (y.1, 2 * ((y.2 + 1) / 2) - 1) = L y
      congr 1
      exact Prod.ext rfl (by ring)
  have : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let jh : closedBall (0 : Plane) 1 × I ≃ₜ K :=
    hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  refine ⟨hH.isEmbedding.toHomeomorph.symm.trans (jh.trans φ), fun x => ?_⟩
  obtain ⟨q, rfl⟩ := hH.isEmbedding.toHomeomorph.surjective x
  show H q ∈ T ↔ _
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.trans_apply, hφ, hT]
  show _ ↔ L ((q.1 : Plane), 2 * (q.2 : ℝ) - 1) ∈ frontier K
  rw [hKf, Prod.norm_def, Real.norm_eq_abs]
  have h1 := mem_closedBall_zero_iff.1 q.1.2
  have h2 : |2 * (q.2 : ℝ) - 1| ≤ 1 := abs_le.2 (by constructor <;> linarith [q.2.2.1, q.2.2.2])
  constructor
  · rintro (h | h | h)
    · rw [h]; simpa using h1
    · rw [h]; norm_num; exact h1
    · rw [h]; exact max_eq_left h2
  · intro h
    rcases max_cases ‖(q.1 : Plane)‖ |2 * (q.2 : ℝ) - 1| with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [h'] at h
    · exact Or.inr (Or.inr h)
    · rcases abs_eq zero_le_one |>.1 h with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)

/-- The side of a product side across the disc is a ball. -/
theorem isBallPair_other_side (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1)
    {H : closedBall (0 : Plane) 1 × I → closedBall (0 : Space) 1} (hH : IsClosedEmbedding H)
    (hH0 : ∀ z, H (z, 0) = c (z, 0))
    (hHn : ∀ q, ‖(H q : Space)‖ = 1 ↔ (q.2 : ℝ) = 1 ∨ ‖(q.1 : Plane)‖ = 1)
    (hopen : IsOpen (range H \ range fun z => c (z, 0)))
    (hside : ∀ z t, c (z, t) ∈ range H ↔ t ≤ 0) :
    IsBallPair Space ((range H \ range fun z => c (z, 0))ᶜ)
      ({x | ‖(x : Space)‖ = 1} ∪ range fun z => c (z, 0)) := by
  classical
  set D := range fun z => c (z, 0) with hD
  set A := range H with hAdef
  have : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (closedBall (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let B : Set (closedBall (0 : Space) 1) := (A \ D)ᶜ
  have hcB : ∀ z t, 0 ≤ t → c (z, t) ∈ B := fun z t ht h => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h.2 ⟨z, rfl⟩
    · exact ht.not_ge ((hside z t).1 h.1)
  -- the push across the band
  let Z : Set (closedBall (0 : Space) 1) := c '' (univ ×ˢ Icc (0 : ℝ) 1)
  let O : Set (closedBall (0 : Space) 1) := (A \ D) ∪ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  have hO : IsOpen O := hopen.union (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hA : IsClosed A := hH.isClosed_range
  have hZ : IsClosed Z := ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hcov : ∀ x, x ∈ A ∨ x ∈ Z ∨ x ∈ Oᶜ := by
    intro x
    by_cases hx : x ∈ O
    · rcases hx with h | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      · exact Or.inl h.1
      · rcases le_total t 0 with h | h
        · exact Or.inl ((hside z t).2 h)
        · exact Or.inr (Or.inl ⟨(z, t), ⟨mem_univ _, h, ht.2.le⟩, rfl⟩)
    · exact Or.inr (Or.inr hx)
  let up : closedBall (0 : Plane) 1 × I → closedBall (0 : Space) 1 := fun q =>
    c (q.1, (1 - (q.2 : ℝ)) / 2)
  let down : closedBall (0 : Plane) 1 × ℝ → closedBall (0 : Space) 1 := fun p =>
    c (p.1, (1 + p.2) / 2)
  let k : closedBall (0 : Space) 1 → closedBall (0 : Space) 1 := fun x =>
    if hx : x ∈ A then up hx.choose
    else if hx' : x ∈ Z then down hx'.choose else x
  have hkA : ∀ q, k (H q) = up q := fun q => by
    have hx : H q ∈ A := mem_range_self q
    simp only [k, dif_pos hx]
    rw [hH.injective hx.choose_spec]
  have hkZ : ∀ z t, t ∈ Icc (0 : ℝ) 1 → k (c (z, t)) = down (z, t) := fun z t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [← hH0, hkA]
      simp [up, down]
    · have hx : c (z, t) ∉ A := fun h => h0.not_ge ((hside z t).1 h)
      have hx' : c (z, t) ∈ Z := ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
      simp only [k, dif_neg hx, dif_pos hx']
      rw [hc.injective hx'.choose_spec.2]
  have hkO : ∀ x, x ∉ O → k x = x := fun x hx => by
    have hxA : x ∉ A := fun h => hx (by
      by_cases hxD : x ∈ D
      · obtain ⟨z, rfl⟩ := hxD
        exact Or.inr ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
      · exact Or.inl ⟨h, hxD⟩)
    by_cases hx' : x ∈ Z
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      obtain rfl : t = 1 := ht.2.eq_of_not_lt fun h =>
        hx (Or.inr ⟨(z, t), ⟨mem_univ _, by linarith [ht.1], h⟩, rfl⟩)
      rw [hkZ z 1 ht]
      norm_num [down]
    · simp [k, hxA, hx']
  have hkc : Continuous k := by
    have h1 : ContinuousOn k A := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hc.continuous.comp (by fun_prop : Continuous fun q : closedBall (0 : Plane) 1 × I =>
        (q.1, (1 - (q.2 : ℝ)) / 2))).comp hH.isEmbedding.toHomeomorph.symm.continuous).congr
          fun x => ?_
      obtain ⟨q, rfl⟩ := hH.isEmbedding.toHomeomorph.surjective x
      simp only [comp_apply, Homeomorph.symm_apply_apply]
      exact (hkA q).symm
    have h2 : ContinuousOn k Z := by
      rintro _ ⟨⟨z, t⟩, ht, rfl⟩
      let ec := hc.isEmbedding.toHomeomorph
      have hg : ContinuousOn (fun x => if hx : x ∈ range c then down (ec.symm ⟨x, hx⟩) else x)
          (range c) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((hc.continuous.comp (by fun_prop :
          Continuous fun p : closedBall (0 : Plane) 1 × ℝ => (p.1, (1 + p.2) / 2))).comp ec.symm.continuous).congr fun x => ?_
        show _ = dite ((x : closedBall (0 : Space) 1) ∈ range c) _ _
        rw [dif_pos x.2]
        rfl
      refine ((hg.mono (image_subset_range _ _)).congr ?_) _ ⟨(z, t), ht, rfl⟩
      rintro _ ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩
      show k (c (z', t')) = dite (c (z', t') ∈ range c) _ _
      rw [hkZ z' t' ht', dif_pos (mem_range_self _)]
      congr 1
      exact (ec.symm_apply_apply (z', t')).symm
    have h3 : ContinuousOn k Oᶜ := continuousOn_id.congr hkO
    refine continuousOn_univ.1 (((h1.union_of_isClosed h2 hA hZ).union_of_isClosed h3
      (hA.union hZ) hO.isClosed_compl).mono fun x _ => ?_)
    rcases hcov x with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  have hkB : ∀ x, k x ∈ B := fun x => by
    rcases hcov x with ⟨q, rfl⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ | h
    · rw [hkA]
      exact hcB _ _ (by linarith [q.2.2.2])
    · rw [hkZ z t ht]
      exact hcB _ _ (by linarith [ht.1])
    · rw [hkO x h]
      exact fun h' => h (Or.inl h')
  have hOmid : ∀ z t, t ∈ Ioo (-1 : ℝ) 1 → c (z, t) ∈ O := fun z t ht =>
    Or.inr ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hki : Injective k := by
    intro x y hxy
    rcases hcov x with ⟨q, rfl⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ | hx <;>
      rcases hcov y with ⟨q', rfl⟩ | ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩ | hy
    · rw [hkA, hkA] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective hxy)
      rw [Prod.ext h1 (Subtype.ext (by linarith) : q.2 = q'.2)]
    · rw [hkA, hkZ z' t' ht'] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective hxy)
      obtain ⟨hq0, rfl⟩ : (q.2 : ℝ) = 0 ∧ t' = 0 :=
        ⟨by linarith [q.2.2.1, ht'.1], by linarith [q.2.2.1, ht'.1]⟩
      rw [← hH0]
      exact congrArg H (Prod.ext h1 (Subtype.ext hq0))
    · rw [hkA, hkO y hy] at hxy
      exact absurd (hxy ▸ hOmid _ _ ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩) hy
    · rw [hkZ z t ht, hkA] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective hxy)
      obtain ⟨hq0, rfl⟩ : (q'.2 : ℝ) = 0 ∧ t = 0 :=
        ⟨by linarith [q'.2.2.1, ht.1], by linarith [q'.2.2.1, ht.1]⟩
      rw [← hH0]
      exact congrArg H (Prod.ext h1 (Subtype.ext hq0.symm))
    · rw [hkZ z t ht, hkZ z' t' ht'] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective hxy)
      have h1' : z = z' := h1
      have h2' : (1 + t) / 2 = (1 + t') / 2 := h2
      rw [h1', show t = t' by linarith]
    · rw [hkZ z t ht, hkO y hy] at hxy
      have h1 : t = 1 := ht.2.eq_of_not_lt fun h =>
        hy (hxy ▸ hOmid _ _ ⟨by linarith [ht.1], by linarith⟩)
      subst h1
      rw [← hxy]
      norm_num [down]
    · rw [hkO x hx, hkA] at hxy
      exact absurd (hxy.symm ▸ hOmid _ _ ⟨by linarith [q'.2.2.2], by linarith [q'.2.2.1]⟩) hx
    · rw [hkO x hx, hkZ z' t' ht'] at hxy
      have h1 : t' = 1 := ht'.2.eq_of_not_lt fun h =>
        hx (hxy.symm ▸ hOmid _ _ ⟨by linarith [ht'.1], by linarith⟩)
      subst h1
      rw [hxy]
      norm_num [down]
    · rwa [hkO x hx, hkO y hy] at hxy
  have hks : ∀ y ∈ B, ∃ x, k x = y := by
    intro y hy
    by_cases hy' : y ∈ O
    · rcases hy' with h | ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
      · exact absurd h hy
      · have hs0 : 0 ≤ s := by
          by_contra hs0
          refine hy ⟨(hside z s).2 (le_of_not_ge hs0), ?_⟩
          rintro ⟨z', hz'⟩
          exact hs0 (congrArg Prod.snd (hc.injective hz')).le
        rcases le_or_gt s (1 / 2) with h | h
        · refine ⟨H (z, ⟨1 - 2 * s, by constructor <;> linarith⟩), ?_⟩
          rw [hkA]
          simp only [up]
          ring_nf
        · refine ⟨c (z, 2 * s - 1), ?_⟩
          rw [hkZ _ _ ⟨by linarith, by linarith [hs.2]⟩]
          simp only [down]
          ring_nf
    · exact ⟨y, hkO y hy'⟩
  let kB : closedBall (0 : Space) 1 → B := fun x => ⟨k x, hkB x⟩
  have hkBb : Bijective kB := ⟨fun x y h => hki (congrArg Subtype.val h),
    fun y => (hks y y.2).imp fun x hx => Subtype.ext hx⟩
  let kh : closedBall (0 : Space) 1 ≃ₜ B :=
    (hkc.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective kB hkBb)
  have hsphere : ∀ x, k x ∈ ({x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1} ∪ D) ↔
      ‖(x : Space)‖ = 1 := by
    intro x
    have hcmem : ∀ z t, c (z, t) ∈ ({x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1} ∪ D) ↔
        ‖(z : Plane)‖ = 1 ∨ t = 0 := fun z t => by
      refine or_congr (hcn _) ⟨?_, fun h => ⟨z, by rw [h]⟩⟩
      rintro ⟨z', hz'⟩
      exact (congrArg Prod.snd (hc.injective hz')).symm
    rcases hcov x with ⟨q, rfl⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ | h
    · rw [hkA, hHn]
      refine (hcmem _ _).trans ⟨?_, ?_⟩
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by rw [h]; norm_num)
        · exact Or.inl h
    · rw [hkZ z t ht, hcn]
      refine (hcmem _ _).trans ⟨?_, Or.inl⟩
      rintro (h | h)
      · exact h
      · linarith [ht.1]
    · rw [hkO x h]
      refine ⟨fun h' => h'.elim id fun ⟨z, hz⟩ => absurd ?_ h, Or.inl⟩
      rw [← hz]
      exact hOmid z 0 (by norm_num)
  refine ⟨kh.symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := kh.surjective x
  rw [Homeomorph.symm_apply_apply]
  exact hsphere y

/-- The open hemispheres are connected. -/
theorem isPreconnected_hemisphere {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsPreconnected
      {x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1 ∧ 0 < ε * height (x : Space)} := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have himg : (Subtype.val '' {x : closedBall (0 : Space) 1 |
      ‖(x : Space)‖ = 1 ∧ 0 < ε * height (x : Space)}) =
      (fun v : Plane => pt v (ε * √(1 - ‖v‖ ^ 2))) '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hsq := norm_sq_eq (x : Space)
      rw [hx1] at hsq
      have hne : height (x : Space) ≠ 0 := right_ne_zero_of_mul hx2.ne'
      refine ⟨flat (x : Space), mem_ball_zero_iff.2 ?_, ?_⟩
      · nlinarith [mul_self_pos.2 hne, norm_nonneg (flat (x : Space))]
      · show pt (flat (x : Space)) _ = x
        rw [show 1 - ‖flat (x : Space)‖ ^ 2 = (ε * height (x : Space)) ^ 2 by
          rw [mul_pow, hε2]; linarith, Real.sqrt_sq hx2.le, ← mul_assoc, ← sq, hε2, one_mul,
          pt_flat_height]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff] at hv
      have h0 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      have h1 : ‖pt v (ε * √(1 - ‖v‖ ^ 2))‖ = 1 := by
        rw [norm_pt_eq_one_iff, mul_pow, hε2, Real.sq_sqrt h0.le]
        ring
      refine ⟨⟨_, mem_closedBall_zero_iff.2 h1.le⟩, ⟨h1, ?_⟩, rfl⟩
      show 0 < ε * height (pt v _)
      rw [height_pt, ← mul_assoc, ← sq, hε2, one_mul]
      exact Real.sqrt_pos.2 h0
  rw [himg]
  exact (convex_ball (0 : Plane) 1).isPreconnected.image _
    (by fun_prop : Continuous fun v : Plane => pt v (ε * √(1 - ‖v‖ ^ 2))).continuousOn

/-- A point on the axis between the poles is in the ball. -/
theorem pt_zero_mem_ball {s : ℝ} (hs : |s| ≤ 1) : pt 0 s ∈ closedBall (0 : Space) 1 := by
  rw [mem_closedBall_zero_iff]
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_pt_sq, norm_zero]
  nlinarith [abs_le.1 hs]

/-- The closed half balls are balls. -/
theorem isBallPair_halfBall {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBallPair Space {x : closedBall (0 : Space) 1 | 0 ≤ ε * height (x : Space)}
      ({x | ‖(x : Space)‖ = 1} ∪ {x | height (x : Space) = 0}) := by
  let g : Space →ᵃ[ℝ] ℝ :=
    (ε • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap).toAffineMap
  have hg : ∀ x : Space, g x = ε * height x := fun x => by simp [g, height, planeProdLine]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine (hyperplane_side (f := g) rfl (convex_closedBall _ _) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ⟨pt 0 (-ε), pt_zero_mem_ball (by rw [abs_neg, hε1]), by
      rw [hg, height_pt]; nlinarith [mul_self_pos.2 hε0]⟩
    ⟨pt 0 ε, pt_zero_mem_ball hε1.le, by rw [hg, height_pt]; exact mul_self_pos.2 hε0⟩
    (S := {x | ‖(x : Space)‖ = 1}) (D := {x | height (x : Space) = 0}) ?_ ?_ ?_).1
  · ext x
    simp [frontier_closedBall (0 : Space) one_ne_zero]
  · ext x
    simp [hg, hε0]
  · ext x
    simp [hg]

/-- The rim of a two-sided disc is carried onto the equator by a homeomorphism of the ball. -/
theorem exists_rim_straightening (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1) :
    ∃ e : closedBall (0 : Space) 1 ≃ₜ closedBall (0 : Space) 1,
      (∀ x, ‖(e x : Space)‖ = ‖(x : Space)‖) ∧
      ∀ z : closedBall (0 : Plane) 1, ‖(z : Plane)‖ = 1 → (e (c (z, 0)) : Space) = pt z 0 := by
  classical
  let a : Plane × ℝ → Space := fun p =>
    if h : p.1 ∈ closedBall (0 : Plane) 1 then c (⟨p.1, h⟩, p.2) else 0
  have ha : ∀ (z : closedBall (0 : Plane) 1) t, a ((z : Plane), t) = c (z, t) := fun z t => by
    simp only [a, dif_pos z.2]
  let M : Set (Plane × ℝ) := {p | p.1 ∈ closedBall (0 : Plane) 1}
  have hsub : sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ M :=
    fun p hp => sphere_subset_closedBall hp.1
  have hac : ContinuousOn a M := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hc.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk fun p : M => p.2).prodMk
        (continuous_snd.comp continuous_subtype_val)))).congr fun p => ?_
    exact (ha ⟨_, p.2⟩ _).symm
  obtain ⟨E, hE, hEa⟩ := exists_band_straightening (a := a) (hac.mono hsub)
    (fun p hp q hq h => by
      rw [show a p = _ from ha ⟨p.1, hsub hp⟩ p.2, show a q = _ from ha ⟨q.1, hsub hq⟩ q.2] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective (Subtype.ext h))
      exact Prod.ext (congrArg Subtype.val h1) h2)
    fun p hp => by
      rw [show a p = _ from ha ⟨p.1, hsub hp⟩ p.2, hcn]
      exact mem_sphere_zero_iff_norm.1 hp.1
  have hEs : ∀ x, ‖E.symm x‖ = ‖x‖ := fun x => by rw [← hE (E.symm x), E.apply_symm_apply]
  refine ⟨E.symm.subtype fun x => by rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hEs],
    fun x => hEs _, fun z hz => E.symm_apply_eq.2 ?_⟩
  rw [← band_zero_right, hEa z hz 0 (by norm_num), ha]

/-- A two-sided disc with the equator for rim is carried onto the equatorial disc. -/
theorem exists_homeomorph_equator_of_rim (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1)
    (hrim : ∀ z : closedBall (0 : Plane) 1, ‖(z : Plane)‖ = 1 → (c (z, 0) : Space) = pt z 0) :
    ∃ h : closedBall (0 : Space) 1 ≃ₜ closedBall (0 : Space) 1,
      (∀ x, ‖(h x : Space)‖ = 1 ↔ ‖(x : Space)‖ = 1) ∧
      ∀ z, (h (c (z, 0)) : Space) = pt z 0 := by
  classical
  have : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (closedBall (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨H, sgn, hsgn, hH, hH0, hHn, hopen, hside⟩ := exists_product_side hc hcn
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  let c' : closedBall (0 : Plane) 1 × ℝ → closedBall (0 : Space) 1 := fun p => c (p.1, sgn * p.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ sgn hsgn0)).isOpenEmbedding
  have hDc' : (fun z => c' (z, 0)) = fun z => c (z, 0) := by simp [c']
  set D := range fun z => c (z, 0) with hD
  set A := range H
  let S : Set (closedBall (0 : Space) 1) := {x | ‖(x : Space)‖ = 1}
  let Q : Set (closedBall (0 : Space) 1) := {x | height (x : Space) = 0}
  have hBp : IsBallPair Space (A \ D)ᶜ (S ∪ D) := by
    have := isBallPair_other_side (c := c') hc' (fun p => hcn _) hH (by simpa [c'] using hH0) hHn
      (by rw [hDc']; exact hopen) hside
    rwa [hDc'] at this
  have hDA : D ⊆ A := by rintro _ ⟨z, rfl⟩; exact ⟨(z, 0), hH0 z⟩
  have hAp : IsBallPair Space A (S ∪ D) := isBallPair_of_cylinder hH rfl fun q => by
    have hq : H q ∈ D ↔ (q.2 : ℝ) = 0 := by
      refine ⟨?_, fun h => ⟨q.1, ?_⟩⟩
      · rintro ⟨z, hz⟩
        exact congrArg Subtype.val
          (congrArg Prod.snd (hH.injective ((hH0 z).trans hz))).symm
      · show c (q.1, 0) = H q
        rw [← hH0, show q = (q.1, 0) from Prod.ext rfl (Subtype.ext h)]
    show ‖(H q : Space)‖ = 1 ∨ H q ∈ D ↔ _
    rw [hHn, hq]
    tauto
  -- the boundary values
  let flatDisc : closedBall (0 : Plane) 1 → closedBall (0 : Space) 1 := fun z =>
    ⟨pt z 0, mem_closedBall_zero_iff.2 (by
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_pt_sq]
      nlinarith [mem_closedBall_zero_iff.1 z.2, norm_nonneg (z : Plane)])⟩
  have hflatc : Continuous flatDisc :=
    (continuous_pt_comp continuous_subtype_val continuous_const).subtype_mk _
  have hQ : ∀ x ∈ Q, ∃ z, flatDisc z = x := fun x hx => by
    refine ⟨⟨flat (x : Space), mem_closedBall_zero_iff.2
      ((norm_flat_le _).trans (mem_closedBall_zero_iff.1 x.2))⟩, Subtype.ext ?_⟩
    show pt (flat (x : Space)) 0 = x
    rw [show (0 : ℝ) = height (x : Space) from hx.symm, pt_flat_height]
  have hSQ : ∀ x ∈ S ∩ Q, x ∈ D := by
    rintro x ⟨hxS, hxQ⟩
    obtain ⟨z, rfl⟩ := hQ x hxQ
    have hz : ‖(z : Plane)‖ = 1 := by
      have h2 := norm_pt_eq_one_iff.1 (show ‖pt (z : Plane) 0‖ = 1 from hxS)
      nlinarith [norm_nonneg (z : Plane)]
    exact ⟨z, Subtype.ext (hrim z hz)⟩
  have hc0 : IsEmbedding fun z : closedBall (0 : Plane) 1 => c (z, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let f : closedBall (0 : Space) 1 → closedBall (0 : Space) 1 :=
    Function.extend (fun z => c (z, 0)) flatDisc id
  have hfD : ∀ z, f (c (z, 0)) = flatDisc z := fun z => hc0.injective.extend_apply _ _ z
  have hfS : EqOn f id S := fun x hx => by
    by_cases hxD : x ∈ D
    · obtain ⟨z, rfl⟩ := hxD
      have hz : ‖(z : Plane)‖ = 1 := (hcn (z, 0)).1 hx
      rw [hfD z]
      refine Subtype.ext ?_
      show pt (z : Plane) 0 = (c (z, 0) : Space)
      exact (hrim z hz).symm
    · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hxD ⟨z, hz⟩
  have hfc : ContinuousOn f (S ∪ D) := by
    refine (continuousOn_id.congr hfS).union_of_isClosed ?_
      (isClosed_eq (by fun_prop) continuous_const) (isCompact_range hc0.continuous).isClosed
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hflatc.comp hc0.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨z, rfl⟩ := hc0.toHomeomorph.surjective x
    simp only [comp_apply, Homeomorph.symm_apply_apply]
    exact (hfD z).symm
  have hfi : InjOn f (S ∪ D) := by
    have hflati : ∀ z z', flatDisc z = flatDisc z' → z = z' := fun z z' h =>
      Subtype.ext (pt_inj.1 (congrArg Subtype.val h :)).1
    have hmix : ∀ x ∈ S, ∀ z, f x = f (c (z, 0)) → x = c (z, 0) := fun x hx z h => by
      rw [hfS hx, hfD] at h
      obtain ⟨z', rfl⟩ := hSQ x ⟨hx, by
        show height (x : Space) = 0
        rw [show x = flatDisc z from h]
        exact height_pt _ _⟩
      have h2 : flatDisc z' = flatDisc z := by rw [← hfD z', hfS hx]; exact h
      rw [hflati _ _ h2]
    intro x hx y hy h
    rcases hx with hx | ⟨z, rfl⟩ <;> rcases hy with hy | ⟨z', rfl⟩
    · rwa [hfS hx, hfS hy] at h
    · exact hmix x hx z' h
    · exact (hmix y hy z h.symm).symm
    · rw [hfD, hfD] at h
      rw [hflati _ _ h]
  -- each hemisphere is on one side
  let Hm : ℝ → Set (closedBall (0 : Space) 1) := fun ε =>
    {x | ‖(x : Space)‖ = 1 ∧ 0 < ε * height (x : Space)}
  have hoff : ∀ ε : ℝ, ∀ x ∈ Hm ε, x ∉ D := by
    rintro ε x ⟨hx1, hx2⟩ ⟨z, rfl⟩
    have hz : ‖(z : Plane)‖ = 1 := (hcn (z, 0)).1 hx1
    have h0 : height (c (z, 0) : Space) = 0 := by rw [hrim z hz, height_pt]
    change 0 < ε * height (c (z, 0) : Space) at hx2
    rw [h0, mul_zero] at hx2
    exact lt_irrefl 0 hx2
  have hA : IsClosed A := hH.isClosed_range
  have hhemi : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Hm ε ⊆ A \ D ∨ Hm ε ⊆ Aᶜ := fun ε hε => by
    by_cases hne : (Hm ε ∩ (A \ D)).Nonempty
    · exact Or.inl ((isPreconnected_hemisphere hε).subset_left_of_subset_union hopen
        hA.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' hx.1)
        (fun x hx => (em (x ∈ A)).imp (fun h => ⟨h, hoff ε x hx⟩) id) hne)
    · exact Or.inr fun x hx h => hne ⟨x, hx, h, hoff ε x hx⟩
  have hor : ∀ x ∈ S, x ∉ D → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → x ∈ Hm ε ∨ x ∈ Hm (-ε) := by
    intro x hx hxD ε hε
    have h0 : height (x : Space) ≠ 0 := fun h => hxD (hSQ x ⟨hx, h⟩)
    rcases lt_or_gt_of_ne (mul_ne_zero (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) h0)
      with h | h
    · exact Or.inr ⟨hx, by linarith⟩
    · exact Or.inl ⟨hx, h⟩
  obtain ⟨τ, hτ, hin, hout⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ Hm τ ⊆ A \ D ∧ Hm (-τ) ⊆ Aᶜ := by
    let z₀ : closedBall (0 : Plane) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : Plane)) (r := 1)).2 zero_le_one
    have hS1 : H (z₀, 1) ∈ S := (hHn _).2 (Or.inl Icc.coe_one)
    have hD1 : H (z₀, 1) ∉ D := fun ⟨z, hz⟩ => zero_ne_one
      (congrArg Prod.snd (hH.injective ((hH0 z).trans hz)))
    let y := c' (⟨u, sphere_subset_closedBall hu⟩, 1)
    have hyS : y ∈ S := (hcn _).2 (mem_sphere_zero_iff_norm.1 hu)
    have hyA : y ∉ A := fun h => absurd ((hside _ _).1 h) (by norm_num)
    rcases hhemi 1 (Or.inl rfl) with h1 | h1 <;> rcases hhemi (-1) (Or.inr rfl) with h2 | h2
    · exact absurd ((hor y hyS (fun h => hyA (hDA h)) 1 (Or.inl rfl)).elim
        (fun h => (h1 h).1) fun h => (h2 h).1) hyA
    · exact ⟨1, Or.inl rfl, h1, h2⟩
    · exact ⟨-1, Or.inr rfl, h2, by rwa [neg_neg]⟩
    · exact absurd (mem_range_self _)
        ((hor _ hS1 hD1 1 (Or.inl rfl)).elim (fun h => h1 h) fun h => h2 h)
  -- the two halves of the map
  have hhalf : ∀ (C : Set (closedBall (0 : Space) 1)) (ε : ℝ), ε = 1 ∨ ε = -1 →
      IsBallPair Space C (S ∪ D) → D ⊆ C → Hm ε ⊆ C → Disjoint (Hm (-ε)) C →
      ∃ k : closedBall (0 : Space) 1 → closedBall (0 : Space) 1, ContinuousOn k C ∧
        BijOn k C {x | 0 ≤ ε * height (x : Space)} ∧ EqOn k f (C ∩ (S ∪ D)) := by
    intro C ε hε hC hDC hin hout
    refine exists_extend hC (isBallPair_halfBall hε) (hfc.mono inter_subset_right)
      ⟨?_, hfi.mono inter_subset_right, ?_⟩
    · rintro x ⟨hxC, hx⟩
      by_cases hxD : x ∈ D
      · obtain ⟨z, rfl⟩ := hxD
        rw [hfD]
        exact ⟨by show 0 ≤ ε * height (pt (z : Plane) 0); simp, Or.inr (height_pt _ _)⟩
      · have hxS := hx.resolve_right hxD
        rw [hfS hxS]
        refine ⟨?_, Or.inl hxS⟩
        exact ((hor x hxS hxD ε hε).resolve_right fun h => disjoint_left.1 hout h hxC).2.le
    · rintro y ⟨hy1, hy2⟩
      by_cases hyQ : y ∈ Q
      · obtain ⟨z, rfl⟩ := hQ y hyQ
        exact ⟨c (z, 0), ⟨hDC ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩⟩, hfD z⟩
      · have hyS := hy2.resolve_right hyQ
        have hy0 : (0 : ℝ) ≤ ε * height (y : Space) := hy1
        have hpos : 0 < ε * height (y : Space) := hy0.lt_of_ne fun h =>
          hyQ (show height (y : Space) = 0 from (mul_eq_zero.1 h.symm).resolve_left
            (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num))
        exact ⟨y, ⟨hin ⟨hyS, hpos⟩, Or.inl hyS⟩, hfS hyS⟩
  obtain ⟨kA, hkA, hkAb, hkAf⟩ := hhalf A τ hτ hAp hDA (fun x hx => (hin hx).1)
    (disjoint_left.2 fun x hx hxA => hout hx hxA)
  obtain ⟨kB, hkB, hkBb, hkBf⟩ := hhalf (A \ D)ᶜ (-τ)
    (by rcases hτ with rfl | rfl <;> norm_num) hBp (fun x hx h => h.2 hx)
    (fun x hx h => hout hx h.1) (by rw [neg_neg]; exact disjoint_left.2 fun x hx h => h (hin hx))
  let k : closedBall (0 : Space) 1 → closedBall (0 : Space) 1 := A.piecewise kA kB
  have hkAeq : EqOn k kA A := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hkBeq : EqOn k kB (A \ D)ᶜ := fun x hx => by
    by_cases hxA : x ∈ A
    · have hxD : x ∈ D := by_contra fun h => hx ⟨hxA, h⟩
      rw [hkAeq hxA, hkAf ⟨hxA, Or.inr hxD⟩, hkBf ⟨hx, Or.inr hxD⟩]
    · exact Set.piecewise_eq_of_notMem _ _ _ hxA
  have hkf : EqOn k f (S ∪ D) := fun x hx => by
    by_cases hxA : x ∈ A
    · rw [hkAeq hxA, hkAf ⟨hxA, hx⟩]
    · rw [hkBeq fun h => hxA h.1, hkBf ⟨fun h => hxA h.1, hx⟩]
  have hcov : A ∪ (A \ D)ᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ A)).imp id fun h h' => h h'.1
  have hkc : ContinuousOn k univ := hcov ▸
    (hkA.congr hkAeq).union_of_isClosed (hkB.congr hkBeq) hA hopen.isClosed_compl
  -- points with image in the equator are on the disc
  have hDonly : ∀ x, k x ∈ Q → x ∈ D := by
    intro x hx
    obtain ⟨z, hz⟩ := hQ _ hx
    have hzA : c (z, 0) ∈ A := hDA ⟨z, rfl⟩
    have hzB : c (z, 0) ∈ (A \ D)ᶜ := fun h => h.2 ⟨z, rfl⟩
    have hkz : k (c (z, 0)) = k x := by rw [hkf (Or.inr ⟨z, rfl⟩), hfD, hz]
    by_cases hxA : x ∈ A
    · rw [hkAeq hzA, hkAeq hxA] at hkz
      exact ⟨z, hkAb.injOn hzA hxA hkz⟩
    · have hxB : x ∈ (A \ D)ᶜ := fun h => hxA h.1
      rw [hkBeq hzB, hkBeq hxB] at hkz
      exact ⟨z, hkBb.injOn hzB hxB hkz⟩
  have hki : Injective k := by
    intro x y h
    by_cases hQx : k x ∈ Q
    · have hxD := hDonly x hQx
      have hyD := hDonly y (h ▸ hQx)
      rw [hkf (Or.inr hxD), hkf (Or.inr hyD)] at h
      exact hfi (Or.inr hxD) (Or.inr hyD) h
    · have hsame : ∀ {x y}, x ∈ A → y ∉ A → k x = k y → k x ∈ Q := fun {x y} hx hy h => by
        have h1 := hkAb.mapsTo hx
        have h2 := hkBb.mapsTo (show y ∈ (A \ D)ᶜ from fun h => hy h.1)
        rw [← hkAeq hx] at h1
        rw [← hkBeq (show y ∈ (A \ D)ᶜ from fun h => hy h.1), ← h] at h2
        have h1' : 0 ≤ τ * height (k x : Space) := h1
        have h2' : 0 ≤ -τ * height (k x : Space) := h2
        show height (k x : Space) = 0
        rcases hτ with rfl | rfl <;> linarith
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · rw [hkAeq hxA, hkAeq hyA] at h
        exact hkAb.injOn hxA hyA h
      · exact absurd (hsame hxA hyA h) hQx
      · exact absurd (h ▸ hsame hyA hxA h.symm) hQx
      · have hxB : x ∈ (A \ D)ᶜ := fun h' => hxA h'.1
        have hyB : y ∈ (A \ D)ᶜ := fun h' => hyA h'.1
        rw [hkBeq hxB, hkBeq hyB] at h
        exact hkBb.injOn hxB hyB h
  have hks : Surjective k := fun y => by
    rcases le_total 0 (τ * height (y : Space)) with h | h
    · obtain ⟨x, hx, hxy⟩ := hkAb.surjOn h
      exact ⟨x, (hkAeq hx).trans hxy⟩
    · obtain ⟨x, hx, hxy⟩ := hkBb.surjOn (show 0 ≤ -τ * height (y : Space) by linarith)
      exact ⟨x, (hkBeq hx).trans hxy⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_of_bijOn hkc (bijOn_univ.2 ⟨hki, hks⟩)
  refine ⟨h, fun x => ?_, fun z => by rw [hh, hkf (Or.inr ⟨z, rfl⟩), hfD]⟩
  rw [hh]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 : k (k x) = k x := by
      show k (k x) = id (k x)
      rw [hkf (Or.inl hx), hfS hx]
    rw [← hki h1]
    exact hx
  · rw [hkf (Or.inl hx), hfS hx]
    exact hx

/-- **A two-sided disc in the ball is standard**: a homeomorphism of the ball onto itself carries
it onto the equatorial disc, with the given coordinates on it. -/
theorem exists_homeomorph_equator (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1) :
    ∃ h : closedBall (0 : Space) 1 ≃ₜ closedBall (0 : Space) 1,
      (∀ x, ‖(h x : Space)‖ = 1 ↔ ‖(x : Space)‖ = 1) ∧
      ∀ z, (h (c (z, 0)) : Space) = pt z 0 := by
  obtain ⟨e, he, hrim⟩ := exists_rim_straightening hc hcn
  obtain ⟨h, hS, hD⟩ := exists_homeomorph_equator_of_rim (e.isOpenEmbedding.comp hc)
    (fun p => by rw [comp_apply, he]; exact hcn p) hrim
  exact ⟨e.trans h, fun x => by rw [Homeomorph.trans_apply, hS, he], fun z => hD z⟩

/-- **A two-sided disc is a good cut of the ball.** -/
theorem isGoodCut_of_disc (hc : IsOpenEmbedding c)
    (hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1) :
    IsGoodCut Space Plane {x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1}
      (range fun z => c (z, 0)) := by
  obtain ⟨h, hS, hD⟩ := exists_homeomorph_equator hc hcn
  let g : Space →ᵃ[ℝ] ℝ :=
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap).toAffineMap
  have hg : ∀ x : Space, g x = height x := fun x => by simp [g, height, planeProdLine]
  have hsame : ∀ s : ℝ, |s| ≤ 1 → pt 0 s ∈ closedBall (0 : Space) 1 := fun s hs => by
    rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_pt_sq, norm_zero]
    nlinarith [abs_le.1 hs]
  have key := (isGoodCut_hyperplane (E := Space) (F := Plane) (f := g) rfl (by simp)
    (convex_closedBall (0 : Space) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ⟨pt 0 (-1), hsame _ (by norm_num), by rw [hg, height_pt]; norm_num⟩
    ⟨pt 0 1, hsame _ (by norm_num), by rw [hg, height_pt]; norm_num⟩).image h.symm
      (S' := {x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1}) (by
        rw [h.image_symm]
        ext x
        simp [frontier_closedBall (0 : Space) one_ne_zero, hS])
  convert key using 1
  rw [h.image_symm]
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩
    show g (h (c (z, 0)) : Space) = 0
    rw [hD, hg, height_pt]
  · have hx0 : height (h x : Space) = 0 := by rw [← hg]; exact hx
    refine ⟨⟨flat (h x : Space), mem_closedBall_zero_iff.2
      ((norm_flat_le _).trans (mem_closedBall_zero_iff.1 (h x).2))⟩, h.injective (Subtype.ext ?_)⟩
    rw [hD, ← hx0, pt_flat_height]

end SkeinStructure.Guts

end
