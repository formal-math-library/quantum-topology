/-
Lemmas only: the exterior of tunnels in a cut page is a handlebody with one circle of angle `π`.
-/
import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallHandlebody
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageSweep
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold3.TunnelFilling.Neighbourhood

/-!
# The exterior of tunnels in a cut page

Let tunnels be swept by strips of a page whose complement of the open profiles is a closed disc.
The product of the cut page with the interval glued along this disc is then the exterior of the
tube with the tunnels, so the exterior is a smooth handlebody and its surface carries a full
system of circles bounding discs in it, one of them the points of angle `π` of the surface.

Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Section 4: the large
surgeries on a knot are read on one diagram.

## Main results

* `FarFloer.LensSpace.exists_isSideBicollar_closure_compl`: the other side of a bicollar.
* `FarFloer.LensSpace.IsPageTunnels.isSmoothHandlebody_and_exists_circles`: the handlebody and
  its circles.
-/

open Set Metric Filter Function Topology Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

/-- A side with a bicollar gives a bicollar of the other side, turned over. -/
theorem exists_isSideBicollar_closure_compl {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {P : Type*}
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {A : Set P} {u : S × ℝ → P}
    (hu : Bridge.IsSideBicollar A u) (hA : frontier (closure Aᶜ) = frontier A) :
    ∃ v : S × ℝ → P, Bridge.IsSideBicollar (closure Aᶜ) v := by
  have hsymm : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => -t :=
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hflip : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : S → S) fun t : ℝ => -t) :=
    (Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap hsymm
  refine ⟨fun z => u (z.1, -z.2), ⟨isClosed_closure, fun z => (hflip z).comp _ _
    (hu.isLocalDiffeomorph _), fun z w e => ?_, fun p t => ?_, ?_⟩⟩
  · have h1 := hu.injective e
    exact Prod.ext (Prod.ext_iff.1 h1).1 (neg_injective (Prod.ext_iff.1 h1).2)
  · show u (p, -t) ∈ closure Aᶜ ↔ t ≤ 0
    have hfr : u (p, -t) ∈ frontier A ↔ t = 0 := by
      rw [hu.frontier_eq]
      constructor
      · rintro ⟨p', he⟩
        have : (0 : ℝ) = -t := (Prod.ext_iff.1 (hu.injective he)).2
        linarith
      · rintro rfl
        exact ⟨p, by simp⟩
    rw [closure_compl, mem_compl_iff, ← self_sdiff_frontier, Set.mem_sdiff, hfr, hu.mem_iff]
    constructor
    · intro hn
      by_contra ht
      exact hn ⟨(neg_lt_zero.2 (not_le.1 ht)).le, fun e => ht e.le⟩
    · rintro ht ⟨h1, h2⟩
      exact h2 (le_antisymm ht (sub_nonpos.1 (sub_le_iff_le_add.2 (neg_le_iff_add_nonneg.1 h1))))
  · rw [hA, hu.frontier_eq]
    simp

namespace IsPageTunnels

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

/-- **The handlebody and its circles.**  If the page off the tube is cut by `d` arcs to a disc,
`δ₀` is the closed disc left of it by the open profiles of the tunnels, missing the arcs, and a
disc off the rim holds the image of `δ₀` under the inverse monodromy pushed in along a collar of
the rim, then the exterior of the tube with the tunnels is a handlebody of genus `d + 1` and
`d + 1` disjoint circles of its surface bound discs in it, the last one made of the points of
angle `π` of the surface and their complement connected. -/
theorem isSmoothHandlebody_and_exists_circles (h : IsPageTunnels θ H T G)
    (oM : Manifold.Orientation (𝓡 3) M) {π' : M → ℂ} {Q : ℂ → M}
    {a : Fin d × Bool → ℝ → ℂ} {α : Fin d → ℝ → M}
    (hQ : Contact.IsPageCut (pageRim T) π' Q a α)
    (hY : pageRim T ∪ {q | π' q = -1} = cutPage θ T) {c : M × ℝ → M}
    (hc : IsRimCollar (cutPage θ T) (pageRim T) c) {δ₀ δ : ℂ → M}
    (hδ₀ : ContinuousOn δ₀ (closedBall 0 1)) (hδ₀i : InjOn δ₀ (closedBall 0 1))
    (hδ₀Y : δ₀ '' closedBall 0 1 = cutPage θ T \ pageProfile G)
    (hδ₀b : δ₀ '' ball 0 1 = cutPage θ T \ (pageProfileClosure G ∪ pageRim T))
    (hoff : ∀ z ∈ closedBall (0 : ℂ) 1, δ₀ z ∉ ⋃ i, α i '' Icc (-1) 1)
    (hδc : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hδY : MapsTo δ (closedBall 0 1) (cutPage θ T))
    (hδo : IsClosed (cutPage θ T \ δ '' ball 0 1)) (hδR : Disjoint (pageRim T) (δ '' ball 0 1))
    (hpush : ∀ z ∈ closedBall (0 : ℂ) 1,
      collarPush c (pageRim T) (H (-(2 * π)) (δ₀ z)) ∈ δ '' ball 0 1) :
    IsSmoothHandlebody (d + 1) (tunnelExterior T (pageTunnel H G)) ∧
      ∃ a' : Fin (d + 1) → Circle → M, (∀ i, IsEmbedding (a' i)) ∧
        (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
        (∀ i, range (a' i) ⊆ frontier (tunnelBody T (pageTunnel H G))) ∧
        range (a' (Fin.last d)) = {x ∈ frontier (tunnelBody T (pageTunnel H G)) | θ x = -1} ∧
        (∀ i, i ≠ Fin.last d → ∀ u, θ (a' i u) ≠ -1) ∧
        IsConnected (frontier (tunnelBody T (pageTunnel H G)) \ ⋃ i, range (a' i)) ∧
        ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T (pageTunnel H G)) (range (a' i)) := by
  set φ := H (2 * π) with hφ
  set Y := cutPage θ T with hYdef
  set U := tunnelExterior T (pageTunnel H G) with hU
  set F := frontier (tunnelBody T (pageTunnel H G)) with hF
  set P := pageSweep H G with hP
  have hbody : IsSmoothHandlebody (d + 1) (tunnelBody T (pageTunnel H G)) :=
    isSmoothHandlebody_union_tunnels oM T h.isTunnelCharts
  have hφinv : ∀ x, φ (H (-(2 * π)) x) = x := fun x => by
    rw [hφ, ← h.turn_add, add_neg_cancel]
    exact h.isPageTurn.2.1 x
  have hinvφ : ∀ x, H (-(2 * π)) (φ x) = x := h.turn_neg (2 * π)
  have hinvY : ∀ {q}, q ∈ Y → H (-(2 * π)) q ∈ Y := fun {q} hq => by
    refine ⟨?_, fun hm => hq.2 ((h.turn_mem_tube_iff _ _).1.1 hm)⟩
    show θ (H (-(2 * π)) q) = -1
    rw [h.angle_turn hq.1 (notMem_binding hq.2), Circle.exp_neg, Circle.exp_two_pi, inv_one,
      Circle.coe_one]
  have hδ₀mem : ∀ {q}, q ∈ Y → q ∉ pageProfile G → ∃ z ∈ closedBall (0 : ℂ) 1, δ₀ z = q :=
    fun hq hn => hδ₀Y.ge ⟨hq, hn⟩
  have hδ₀maps : MapsTo δ₀ (closedBall 0 1) Y := fun z hz =>
    (hδ₀Y.le (mem_image_of_mem _ hz)).1
  have hrimφ : ∀ {q}, φ q ∈ pageRim T ↔ q ∈ pageRim T := fun {q} =>
    ⟨fun hm => φ.injective (h.rim_subset hm).2.2 ▸ hm, fun hm => (h.rim_subset hm).2.2.symm ▸ hm⟩
  have hball : ∀ {q}, q ∈ Y →
      (q ∉ δ₀ '' ball 0 1 ↔ q ∈ pageProfileClosure G ∨ q ∈ pageRim T) := fun {q} hq => by
    rw [hδ₀b]
    exact ⟨fun hn => by_contra fun hc' => hn ⟨hq, hc'⟩, fun hm hn => hn.2 hm⟩
  have hball₁ : ∀ {q},
      (q ∈ (fun z => H (-(2 * π)) (δ₀ z)) '' ball 0 1 ↔ φ q ∈ δ₀ '' ball 0 1) := fun {q} => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hφinv _).symm⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, by simp only [he, hinvφ]⟩
  have hFU : F ⊆ U := by
    rw [hF, hU, ← frontier_tunnelExterior h.isTunnelCharts]
    exact isClosed_closure.frontier_subset
  obtain ⟨C, B, D, hcut, hnone⟩ := exists_isBallCut_product hQ hY hc (U := U) (F := F) (P := P)
    h.continuousOn_pageSweep h.image_pageSweep hFU (δ₀ := δ₀)
    (δ₁ := fun z => H (-(2 * π)) (δ₀ z)) (δ := δ) hδ₀ hδ₀i hδ₀maps hoff
    ((H _).continuous.comp_continuousOn hδ₀)
    (fun z hz w hw he => hδ₀i hz hw ((H _).injective he))
    (fun z hz => hinvY (hδ₀maps hz))
    (fun z hz => (h.pageSweep_eq_iff (hinvY (hδ₀maps hz)) (hδ₀maps hz) (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one)).2 (Or.inr (Or.inl ⟨rfl, rfl, (hφinv _).symm,
        (hδ₀Y.le (mem_image_of_mem _ hz)).2⟩)))
    (fun p hp p' hp' he => by
      rcases (h.pageSweep_eq_iff hp.1 hp'.1 hp.2 hp'.2).1 he with
        ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl (Prod.ext h1 h2)
      · obtain ⟨z, hz, hze⟩ := hδ₀mem hp'.1 h4
        exact Or.inr ⟨z, hz, Or.inr ⟨Prod.ext (by rw [hze, h3, hinvφ]) h1,
          Prod.ext hze.symm h2⟩⟩
      · obtain ⟨z, hz, hze⟩ := hδ₀mem hp.1 h4
        exact Or.inr ⟨z, hz, Or.inl ⟨Prod.ext hze.symm h1,
          Prod.ext (by rw [hze, h3, hinvφ]) h2⟩⟩)
    (fun p hp => by
      obtain ⟨q, s⟩ := p
      rw [h.pageSweep_mem_frontier_iff hp.1 hp.2]
      constructor
      · rintro (hm | ⟨rfl, hm⟩ | ⟨rfl, hm⟩)
        · exact ⟨Or.inl hm, fun hn => (hball hp.1).2 (Or.inr hm) hn.2,
            fun hn => (hball (h.turn_two_pi_mem hp.1)).2 (Or.inr (hrimφ.2 hm))
              (hball₁.1 hn.2)⟩
        · exact ⟨Or.inr (Or.inl rfl), fun hn => (hball hp.1).2 (Or.inl hm) hn.2,
            fun hn => zero_ne_one hn.1⟩
        · exact ⟨Or.inr (Or.inr rfl), fun hn => one_ne_zero hn.1,
            fun hn => (hball (h.turn_two_pi_mem hp.1)).2 (Or.inl hm) (hball₁.1 hn.2)⟩
      · rintro ⟨hm | h0 | h0, hn₀, hn₁⟩
        · exact Or.inl hm
        · rcases (hball hp.1).1 fun hm => hn₀ ⟨h0, hm⟩ with hm | hm
          exacts [Or.inr (Or.inl ⟨h0, hm⟩), Or.inl hm]
        · rcases (hball (h.turn_two_pi_mem hp.1)).1 fun hm => hn₁ ⟨h0, hball₁.2 hm⟩ with hm | hm
          exacts [Or.inr (Or.inr ⟨h0, hm⟩), Or.inl (hrimφ.1 hm)])
    hδc hδi hδY hδo hδR hpush
  -- the circles
  let w : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let σ : Fin (d + 1) ≃ Option (Fin d) := finSuccEquivLast
  have hsph : ∀ u : Circle, w.symm u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 ((w.symm.norm_map _).trans (Circle.norm_coe u))
  set a' : Fin (d + 1) → Circle → M := fun i u => B (D (σ i, true) (w.symm u)) with ha'
  have hrange : ∀ i, range (a' i) = C (σ i) := fun i => by
    rw [← hcut.rim_eq (σ i, true)]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hsph u))
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨w v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩, by simp [ha']⟩
  have hemb : ∀ i, IsEmbedding (a' i) := fun i => by
    have hcont : Continuous (a' i) := hcut.continuousOn_map.comp_continuous
      ((hcut.continuousOn_disc _).comp_continuous
        (w.symm.continuous.comp continuous_subtype_val)
        fun u => sphere_subset_closedBall (hsph u))
      fun u => sphere_subset_closedBall (hcut.mapsTo_disc _ (sphere_subset_closedBall (hsph u)))
    refine (hcont.isClosedEmbedding fun u v he => ?_).toIsEmbedding
    have hu := sphere_subset_closedBall (hsph u)
    have hv := sphere_subset_closedBall (hsph v)
    rcases hcut.eq_or_of_apply_eq (sphere_subset_closedBall (hcut.mapsTo_disc _ hu))
      (sphere_subset_closedBall (hcut.mapsTo_disc _ hv)) he with h1 | ⟨j, b, z, hz, h1, h2⟩
    · exact Subtype.ext (w.symm.injective (hcut.disc_injective hu hv h1).2)
    · have e1 := (Prod.ext_iff.1 (hcut.disc_injective hu hz h1).1).2
      have e2 := (Prod.ext_iff.1 (hcut.disc_injective hv hz h2).1).2
      subst e1
      simp at e2
  have hinF : ∀ i, range (a' i) ⊆ F := by
    rintro i _ ⟨u, rfl⟩
    have hu := sphere_subset_closedBall (hsph u)
    refine (hcut.mem_iff (sphere_subset_closedBall (hcut.mapsTo_disc _ hu))).2
      ⟨hcut.mapsTo_disc _ hu, fun p hp => ?_⟩
    obtain ⟨v, hv, he⟩ := hp
    obtain ⟨-, rfl⟩ := hcut.disc_injective (ball_subset_closedBall hv) hu he
    exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 (hsph u))
  have hdisj : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)) := fun i j hij => by
    show Disjoint (range (a' i)) (range (a' j))
    rw [hrange, hrange]
    exact disjoint_curves_of_isBallCut hcut (σ.injective.ne hij)
  -- the angle is `π` on the last circle only
  have hlast : range (a' (Fin.last d)) = {x ∈ F | θ x = -1} := by
    rw [hrange, show σ (Fin.last d) = none from finSuccEquivLast_last, hnone]
    have hzero : ∀ {q}, q ∈ Y → q ∉ pageProfile G → P (q, 0) = q := fun {q} hq hn => by
      have : pageOffset G q = 0 := le_antisymm
        (not_lt.1 fun hlt => hn ((h.pageOffset_pos_iff hq).1 hlt)) (h.pageOffset_mem q).1
      simp [hP, pageSweep, this, h.isPageTurn.2.1]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := sphere_subset_closedBall hz
      refine ⟨(h.pageSweep_mem_frontier_iff (hδ₀maps hz') (left_mem_Icc.2 zero_le_one)).2 ?_, ?_⟩
      · have hnb : δ₀ z ∉ δ₀ '' ball 0 1 := by
          rintro ⟨v, hv, he⟩
          exact (mem_ball_zero_iff.1 hv).ne
            (hδ₀i (ball_subset_closedBall hv) hz' he ▸ mem_sphere_zero_iff_norm.1 hz)
        rcases (hball (hδ₀maps hz')).1 hnb with hm | hm
        exacts [Or.inr (Or.inl ⟨rfl, hm⟩), Or.inl hm]
      · beta_reduce
        rw [hzero (hδ₀maps hz') (hδ₀Y.le (mem_image_of_mem _ hz')).2]
        exact (hδ₀maps hz').1
    · rintro ⟨hxF, hxθ⟩
      obtain ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩ := h.image_pageSweep.ge (hFU hxF)
      obtain ⟨q', hq', hn', he⟩ : ∃ q' ∈ Y, q' ∉ pageProfile G ∧ P (q, s) = P (q', 0) := by
        obtain ⟨hb0, hb1⟩ := h.pageOffset_mem q
        obtain ⟨hc0, hc1⟩ := h.pageOffset_mem (φ q)
        have hang := hxθ
        rw [pageSweep, h.angle_turn hq.1 (notMem_binding hq.2), neg_inj] at hang
        obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (Subtype.ext hang)
        set b := pageOffset G q
        set b' := pageOffset G (φ q)
        have hu0 : 0 ≤ (1 - s) * b + s * (2 * π - b') := by
          have := mul_nonneg (sub_nonneg.2 hs.2) hb0
          have := mul_nonneg hs.1 (show 0 ≤ 2 * π - b' by linarith [Real.pi_pos])
          linarith
        have hu1 : (1 - s) * b + s * (2 * π - b') ≤ 2 * π := by
          have := mul_nonneg (sub_nonneg.2 hs.2) (show 0 ≤ 2 * π - b by linarith [Real.pi_pos])
          have := mul_nonneg hs.1 hc0
          linarith
        have hk0 : (0 : ℤ) ≤ k := by
          by_contra hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          nlinarith [Real.pi_pos]
        have hk1 : k ≤ 1 := by
          by_contra hlt
          have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
          nlinarith [Real.pi_pos]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · -- the bottom
          rw [Int.cast_zero, zero_mul] at hk
          have hs0 : s = 0 := by
            by_contra hne
            have := mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hne))
              (show 0 < 2 * π - b' by linarith [Real.pi_pos])
            have := mul_nonneg (sub_nonneg.2 hs.2) hb0
            linarith
          subst hs0
          exact ⟨q, hq, fun hm => ((h.pageOffset_pos_iff hq).2 hm).ne' (by linarith), rfl⟩
        · -- the top
          rw [Int.cast_one, one_mul] at hk
          have hs1 : s = 1 := by
            by_contra hne
            have := mul_pos (sub_pos.2 (lt_of_le_of_ne hs.2 hne))
              (show 0 < 2 * π - b by linarith [Real.pi_pos])
            have := mul_nonneg hs.1 hc0
            linarith
          subst hs1
          have hn : φ q ∉ pageProfile G := fun hm =>
            ((h.pageOffset_pos_iff (h.turn_two_pi_mem hq)).2 hm).ne' (by linarith)
          exact ⟨φ q, h.turn_two_pi_mem hq, hn, (h.pageSweep_eq_iff hq (h.turn_two_pi_mem hq) hs
            (left_mem_Icc.2 zero_le_one)).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl, hn⟩))⟩
      rw [show pageSweep H G (q, s) = P (q', 0) from he] at hxF ⊢
      obtain ⟨z, hz, rfl⟩ := hδ₀mem hq' hn'
      refine ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm
        (not_lt.1 fun hlt => ?_)), rfl⟩
      have hzb : δ₀ z ∈ δ₀ '' ball 0 1 := ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
      refine (hball hq').2 ?_ hzb
      rcases (h.pageSweep_mem_frontier_iff hq' (left_mem_Icc.2 zero_le_one)).1 hxF with
        hm | ⟨-, hm⟩ | ⟨h01, -⟩
      exacts [Or.inr hm, Or.inl hm, absurd h01 zero_ne_one]
  have hconn : IsConnected (F \ ⋃ i, range (a' i)) := by
    simp only [hrange]
    rw [σ.surjective.iUnion_comp C]
    exact isConnected_sdiff_curves hcut
  have hball2 : ∀ z : closedBall (0 : ℂ) 1,
      w.symm (z : ℂ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    mem_closedBall_zero_iff.2 ((w.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 z.2))
  refine ⟨?_, a', hemb, hdisj, hinF, hlast, fun i hi u he => ?_, hconn, fun i => ?_⟩
  · -- the handlebody
    have hF' : Surface.IsOfType F (d + 1) 0 0 :=
      Surface.isOfType_of_homeomorph_standard hbody.nonempty_homeomorph_frontier.some
    have hs : ∀ o, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' C o : Set F) := fun o => by
      rw [← σ.apply_symm_apply o, ← hrange]
      refine ⟨fun u => ⟨a' (σ.symm o) u, hinF _ (mem_range_self u)⟩,
        IsEmbedding.subtypeVal.of_comp_iff.1 (hemb _), ?_⟩
      ext ⟨x, hx⟩
      simp [Subtype.ext_iff]
    obtain ⟨e, he⟩ := hcut.exists_homeomorph_handlebody σ isClosed_frontier hF' hs
      (fun i j hij => disjoint_curves_of_isBallCut hcut hij) (isConnected_sdiff_curves hcut)
    obtain ⟨u, hu⟩ := Bridge.exists_isSideBicollar_of_isSmoothHandlebody hbody
    obtain ⟨v, hv⟩ := exists_isSideBicollar_closure_compl hu
      (frontier_tunnelExterior h.isTunnelCharts)
    exact Bridge.isSmoothHandlebody_of_isSideBicollar hv e fun x => by
      rw [show frontier U = F from frontier_tunnelExterior h.isTunnelCharts]
      exact he x
  · have hm : a' i u ∈ range (a' (Fin.last d)) := hlast ▸ ⟨hinF i (mem_range_self u), he⟩
    exact disjoint_left.1 (hdisj hi) (mem_range_self u) hm
  · refine Bridge.BoundsSingularDisc.of_disc (hemb i) rfl
      (F := fun z => B (D (σ i, true) (w.symm z))) ?_ (fun z => ?_) fun z u he => ?_
    · exact hcut.continuousOn_map.comp_continuous
        ((hcut.continuousOn_disc _).comp_continuous
          (w.symm.continuous.comp continuous_subtype_val) fun z => hball2 z)
        fun z => sphere_subset_closedBall (hcut.mapsTo_disc _ (hball2 z))
    · exact hcut.image_eq.le (mem_image_of_mem _
        (sphere_subset_closedBall (hcut.mapsTo_disc _ (hball2 z))))
    · simp only [ha', he]

end IsPageTunnels

end FarFloer.LensSpace
