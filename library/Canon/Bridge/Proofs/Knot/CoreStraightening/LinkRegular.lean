/-
Homeomorphisms carrying smooth links onto smooth links, made regular along the links.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.Side
import Canon.Bridge.Proofs.Knot.CoreStraightening.TubeHomotopy
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Regular replacement along a smooth link

A homeomorphism of smooth 3-manifolds that carries one smooth link onto another is homotopic to
one that does so and is a local diffeomorphism along the link, and, when the manifold is compact,
to a diffeomorphism that does so.

Route: the homeomorphism is made regular along the first link by a motion in thin tubes about the
second; in each tube the smooth image of the component is then carried back onto the core by the
straightening of `Canon.CoreStraightening.exists_straightening`; the homeomorphism so obtained is
smoothed away from the link by displacements supported in balls.

## Main results

* `Knot.Link.exists_regular_of_image_carrier`
* `Knot.Link.exists_diffeomorph_image_carrier_homotopic`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace Knot.Link

attribute [local instance] finrank_real_complex_fact'

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- An open embedding conjugates a homeomorphism that keeps its range to one of its domain. -/
theorem exists_conj_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → Y} (hj : IsOpenEmbedding j) (F : Y ≃ₜ Y) (hF : ∀ y, y ∈ range j ↔ F y ∈ range j) :
    ∃ ψ : X ≃ₜ X, ∀ p, j (ψ p) = F (j p) := by
  let e := hj.isEmbedding.toHomeomorph
  refine ⟨e.trans ((F.subtype hF).trans e.symm), fun p => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ((F.subtype hF) (e p)))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A component of a link goes under a homeomorphism that carries the link onto another into the
image of a component, and fills it. -/
theorem exists_range_eq_preimage [T2Space M] [T2Space N] (L : Link (𝓡 3) M n) (L' : Link (𝓡 3) N n')
    (g : M ≃ₜ N)
    (hg : g '' L.carrier = L'.carrier) (i : Fin n') : ∃ k, range (L k) = g ⁻¹' range (L' i) := by
  obtain ⟨k, hk⟩ := L.exists_subset_range_of_subset_carrier
    (isPreconnected_range (g.symm.continuous.comp (L'.contMDiff i).continuous))
    (range_nonempty _) (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, e⟩ := hg.ge (L'.apply_mem_carrier i t)
      rwa [comp_apply, ← e, g.symm_apply_apply])
  obtain ⟨m, hm⟩ := L'.exists_subset_range_of_subset_carrier
    (isPreconnected_range (g.continuous.comp (L.contMDiff k).continuous))
    (range_nonempty _) (by
      rintro _ ⟨t, rfl⟩
      exact hg ▸ mem_image_of_mem g (L.apply_mem_carrier k t))
  obtain ⟨t, ht⟩ := hk ⟨0, rfl⟩
  obtain ⟨s, hs⟩ := hm ⟨t, rfl⟩
  have e : L' m s = L' i 0 := by
    rw [hs, comp_apply, ht, comp_apply, g.apply_symm_apply]
  obtain ⟨rfl, -⟩ := L'.injective e
  refine ⟨k, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨r, rfl⟩ := hx
    exact hm ⟨r, rfl⟩
  · obtain ⟨r, hr⟩ := hx
    exact hk ⟨r, by rw [comp_apply, hr, g.symm_apply_apply]⟩

/-- **Regular replacement.**  A homeomorphism that carries a smooth link onto another, both with
tubes, is homotopic to one that does so, is regular along the link and differs from it on a compact
set only. -/
theorem exists_regular_of_image_carrier [T2Space M] [T2Space N] {L : Link (𝓡 3) M n}
    {L' : Link (𝓡 3) N n'} (B : Tube L) (A : Tube L') (g : M ≃ₜ N)
    (hg : g '' L.carrier = L'.carrier) :
    ∃ G : M ≃ₜ N, G '' L.carrier = L'.carrier ∧ L.carrier ⊆ Canon.Smoothing.regularSet G ∧
      (G : C(M, N)).Homotopic (g : C(M, N)) ∧ ∃ Z, IsCompact Z ∧ ∀ x ∉ Z, G x = g x := by
  classical
  let j : Fin n' → Circle × ℂ → N := A.circleTube
  have hj : ∀ i, IsOpenEmbedding (j i) := A.isOpenEmbedding_circleTube
  have hjl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (j i) :=
    A.isLocalDiffeomorph_circleTube
  have hjd : ∀ i k, i ≠ k → Disjoint (range (j i)) (range (j k)) := fun i k =>
    A.disjoint_range_circleTube
  have hjc : ∀ i, (fun p : Circle × ℂ => j i p) '' range (fun z : Circle => (z, (0 : ℂ))) =
      range (L' i) := fun i => by
    rw [← range_comp]
    exact A.range_circleTube_core i
  set W : Fin n' → Set N := fun i => j i '' (univ ×ˢ ball 0 1)
  set C : Fin n' → Set N := fun i => j i '' (univ ×ˢ closedBall 0 1)
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    (isCompact_univ.prod (isCompact_closedBall _ _)).image (hj i).continuous
  have hU : L.carrier ⊆ g ⁻¹' ⋃ i, W i := fun x hx => by
    obtain ⟨i, t, e⟩ := mem_carrier.1 (hg ▸ mem_image_of_mem g hx)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hjc i).ge ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, hz.trans e⟩
  obtain ⟨T, CT, hCT, hCTU, hT, -, hreg, hTh⟩ :=
    Manifold3.SmoothUniqueness.exists_regular_on_compact g isClosed_empty
    (empty_subset _) L.isCompact_carrier
    ((isOpen_iUnion fun i => (hj i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage
      g.continuous) hU
  rw [empty_union] at hreg
  set h₀ : M ≃ₜ N := T.trans g
  set Ψ : N ≃ₜ N := g.symm.trans h₀
  set K := g '' CT
  have hKW : K ⊆ ⋃ i, W i := image_subset_iff.2 hCTU
  have hKc : IsCompact K := hCT.image g.continuous
  have hΨ : ∀ y ∉ K, Ψ y = y := fun y hy => by
    show g (T (g.symm y)) = y
    rw [hT _ fun h => hy ⟨_, h, g.apply_symm_apply y⟩, g.apply_symm_apply]
  have hfar : ∀ i, j i (1, 2) ∉ ⋃ k, C k := fun i h => by
    obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 h
    obtain rfl : k = i := by
      by_contra hne
      exact disjoint_left.1 (hjd k i hne) ⟨p, e⟩ (mem_range_self _)
    have := mem_closedBall_zero_iff.1 hp.2
    rw [(hj k).injective e] at this
    norm_num at this
  have hWC : (⋃ i, W i) ⊆ ⋃ i, C i :=
    iUnion_mono fun i => image_mono (prod_mono subset_rfl ball_subset_closedBall)
  -- each tube is kept
  have hkeep : ∀ i, ∀ F : N ≃ₜ N, (∀ y ∉ K, F y = y) → ∀ y ∈ range (j i), F y ∈ range (j i) := by
    intro i F hF
    have hone : ConnectedSpace (Circle × ℂ) := by
      have : ConnectedSpace Circle :=
        Circle.exp_surjective.connectedSpace Circle.exp.continuous
      infer_instance
    have hsub : F '' range (j i) ⊆ range (j i) ∪ ⋃ k ∈ ({i}ᶜ : Set (Fin n')), range (j k) := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyK : y ∈ K
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hKW (Homeomorph.apply_mem_of_eq_id_off hF hyK))
        rcases eq_or_ne k i with rfl | hne
        exacts [.inl (image_subset_range _ _ hk),
          .inr (mem_biUnion hne (image_subset_range _ _ hk))]
      · exact .inl (by rwa [hF y hyK])
    have hdis : Disjoint (range (j i)) (⋃ k ∈ ({i}ᶜ : Set (Fin n')), range (j k)) :=
      disjoint_iUnion₂_right.2 fun k hk => hjd i k (Ne.symm hk)
    rcases ((isPreconnected_range (hj i).continuous).image F F.continuous.continuousOn
      ).subset_or_subset (hj i).isOpen_range (isOpen_biUnion fun k _ => (hj k).isOpen_range) hdis
      hsub with h | h
    · exact fun y hy => h (mem_image_of_mem F hy)
    · have h1 := h ⟨_, mem_range_self (1, 2), rfl⟩
      rw [hF _ fun h' => hfar i (hWC (hKW h'))] at h1
      exact absurd h1 (disjoint_left.1 hdis (mem_range_self _))
  have hψex : ∀ i, ∃ ψ : Circle × ℂ ≃ₜ Circle × ℂ, ∀ p, j i (ψ p) = Ψ (j i p) := fun i =>
    exists_conj_of_isOpenEmbedding (hj i) Ψ fun y =>
      ⟨hkeep i Ψ hΨ y, fun h => by
        simpa using hkeep i Ψ.symm (fun z hz => Homeomorph.symm_eq_id_off hΨ hz) _ h⟩
  choose ψ hψ using hψex
  -- the straightening in one tube
  have hstraight : ∀ i, ∃ φ : Circle × ℂ ≃ₜ Circle × ℂ, (∀ p, 1 ≤ ‖p.2‖ → φ p = p) ∧
      range (fun z => φ (ψ i (z, 0))) = range (fun z : Circle => (z, (0 : ℂ))) ∧
      ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ (ψ i (z, 0)) := by
    intro i
    -- the radius of the support
    have hpre : IsCompact (j i ⁻¹' K) := by
      rw [(hj i).isInducing.isCompact_iff, image_preimage_eq_inter_range]
      have : K ∩ range (j i) = K \ ⋃ k ∈ ({i}ᶜ : Set (Fin n')), range (j k) := by
        ext y
        refine ⟨fun h => ⟨h.1, fun h' => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
        · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h'
          exact disjoint_left.1 (hjd i k (Ne.symm hk)) h.2 hk'
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (hKW h.1)
          rcases eq_or_ne k i with rfl | hne
          exacts [image_subset_range _ _ hk,
            absurd (mem_iUnion₂.2 ⟨k, hne, image_subset_range _ _ hk⟩) h.2]
      rw [this]
      exact hKc.diff (isOpen_biUnion fun k _ => (hj k).isOpen_range)
    have hlt : ∀ p ∈ j i ⁻¹' K, ‖p.2‖ < 1 := fun p hp => by
      obtain ⟨k, r, hr, e⟩ := mem_iUnion.1 (hKW hp)
      obtain rfl : k = i := by
        by_contra hne
        exact disjoint_left.1 (hjd k i hne) ⟨r, e⟩ (mem_range_self p)
      exact (hj k).injective e ▸ mem_ball_zero_iff.1 hr.2
    obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ < (1 : ℝ), ∀ p ∈ j i ⁻¹' K, ‖p.2‖ < ρ := by
      rcases (j i ⁻¹' K).eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, one_pos, by simp [h0]⟩
      · obtain ⟨p, hp, hmax⟩ := hpre.exists_isMaxOn h0 continuous_snd.norm.continuousOn
        exact ⟨(‖p.2‖ + 1) / 2, by linarith [hlt p hp], fun q hq =>
          (hmax hq).trans_lt (by linarith [hlt p hp])⟩
    have hψid : ∀ p, ρ ≤ ‖p.2‖ → ψ i p = p := fun p hp => (hj i).injective (by
      rw [hψ, hΨ _ fun h => not_lt.2 hp (hρK p h)])
    -- a thin tube about the component that goes to this one
    obtain ⟨k, hk⟩ := exists_range_eq_preimage L L' g hg i
    let b := B.circleTube k
    have hbcore : ∀ z, b (z, 0) ∈ L.carrier := fun z => by
      obtain ⟨t, ht⟩ : b (z, 0) ∈ range (L k) := B.range_circleTube_core k ▸ mem_range_self z
      exact ht ▸ L.apply_mem_carrier k t
    have hcim : range (fun z => h₀ (b (z, 0))) = range fun z => j i (ψ i (z, 0)) := by
      have e₁ : range (fun z => b (z, 0)) = g ⁻¹' range (fun z => j i (z, 0)) := by
        rw [B.range_circleTube_core k, hk, A.range_circleTube_core i]
      have e₂ : range (fun z => h₀ (b (z, 0))) = h₀ '' range (fun z => b (z, 0)) := by
        rw [← range_comp]; rfl
      have e₃ : range (fun z => j i (ψ i (z, 0))) = Ψ '' range (fun z => j i (z, 0)) := by
        rw [← range_comp]
        exact congrArg range (funext fun z => hψ i _)
      rw [e₂, e₃, e₁, ← Homeomorph.image_symm, ← image_comp]
      rfl
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ)))
      ((show IsOpen {p | ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h₀ (b q) ∧
        h₀ (b q) ∈ W i} from isOpen_setOfPred_eventually_nhds)) (by
        rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
        have h1 : ∀ᶠ y in 𝓝 (b (z, 0)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h₀ y := by
          obtain ⟨Φ, hx, he⟩ := hreg (hbcore z)
          exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩
        have h2 : h₀ (b (z, 0)) ∈ W i := by
          obtain ⟨w, hw⟩ := hcim.le ⟨z, rfl⟩
          refine ⟨ψ i (w, 0), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 fun h => ?_)⟩, hw⟩
          rw [(ψ i).injective (hψid _ (hρ.le.trans h))] at h
          exact not_lt.2 h (by simp)
        have hbc : ContinuousAt b (z, 0) := (B.isOpenEmbedding_circleTube k).continuous.continuousAt
        exact (hbc.eventually h1).and ((h₀.continuous.continuousAt.comp hbc).preimage_mem_nhds
          (((hj i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds h2)))
    obtain ⟨ε, hε, hεv⟩ := nhds_basis_ball.mem_iff.1 (hv.mem_nhds (hv0 rfl))
    let s := OpenPartialHomeomorph.univBall (0 : ℂ) ε
    have hssrc : s.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hsball : ∀ w, s w ∈ ball (0 : ℂ) ε := fun w => by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
      exact s.map_source (hssrc ▸ mem_univ w)
    have hgood : ∀ p : Circle × ℂ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h₀ (b (p.1, s p.2)) ∧
        h₀ (b (p.1, s p.2)) ∈ W i := fun p => by
      have h := huv (show (p.1, s p.2) ∈ u ×ˢ v from ⟨hu (mem_univ p.1), hεv (hsball p.2)⟩)
      exact h.self_of_nhds
    have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := fun w =>
      ⟨{ s.toPartialEquiv with
          open_source := s.open_source
          open_target := s.open_target
          contMDiffOn_toFun :=
            (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
          contMDiffOn_invFun := by
            show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.symm s.target
            rw [OpenPartialHomeomorph.univBall_target _ hε]
            exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn },
        hssrc.symm ▸ mem_univ w, fun _ _ => rfl⟩
    let F : Circle × ℂ → N := fun p => h₀ (b (p.1, s p.2))
    have hF : IsOpenEmbedding F := h₀.isOpenEmbedding.comp
      ((B.isOpenEmbedding_circleTube k).comp
        (IsOpenEmbedding.id.prodMap (s.isOpenEmbedding hssrc)))
    have hFr : ∀ p, F p ∈ range (j i) := fun p => image_subset_range _ _ (hgood p).2
    let q₀ : Circle × ℂ → Circle × ℂ := fun p => invFun (j i) (F p)
    have hq₀ : ∀ p, j i (q₀ p) = F p := fun p => invFun_eq (hFr p)
    have hq₀e : IsOpenEmbedding q₀ := (hj i).of_comp _ (by
      rwa [show j i ∘ q₀ = F from funext hq₀])
    have hq₀l : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ q₀ := fun p => by
      refine (hjl i (q₀ p)).of_comp hq₀e.continuous.continuousAt ?_
      rw [show j i ∘ q₀ = F from funext hq₀]
      exact ((((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hsl p.2)).comp
        (K := 𝓡 3) (P := M) (B.isLocalDiffeomorph_circleTube k _)).comp
        (K := 𝓡 3) (P := N) (hgood p).1
    refine Canon.CoreStraightening.exists_straightening hρ hψid
      (q := Canon.CoreStraightening.axisTube ∘ q₀)
      (Canon.CoreStraightening.isOpenEmbedding_axisTube.comp hq₀e)
      (fun p => (hq₀l p).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3))
        (Canon.CoreStraightening.isLocalDiffeomorph_axisTube _)) ?_ ?_
    · rintro _ ⟨p, rfl⟩
      obtain ⟨r, hr, e⟩ := (hgood p).2
      refine mem_image_of_mem _ ?_
      rw [(hj i).injective ((hq₀ p).trans e.symm)]
      exact hr
    · have hs0 : s 0 = (0 : ℂ) := OpenPartialHomeomorph.univBall_apply_zero _ _
      have : range (fun z => q₀ (z, 0)) = range fun z => ψ i (z, 0) := by
        refine (hj i).injective.image_injective ?_
        rw [← range_comp, ← range_comp]
        convert hcim using 2
        · funext z
          simp [hq₀, F, hs0]
        · rfl
      rw [show (fun z => (Canon.CoreStraightening.axisTube ∘ q₀) (z, 0)) =
        Canon.CoreStraightening.axisTube ∘ fun z => q₀ (z, 0) from rfl,
        range_comp, this, ← range_comp]
      rfl
  choose φ hφid hφc hφl using hstraight
  -- the motion in all the tubes
  have hEex : ∀ i, ∃ E : N ≃ₜ N, (∀ p, E (j i p) = j i (φ i p)) ∧ ∀ y ∉ C i, E y = y := fun i =>
    Canon.exists_homeomorph_extend (hj i) (φ i)
      (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)) fun p hp =>
      hφid i p (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩))
  choose E hE hEC using hEex
  obtain ⟨H, hH, hHid⟩ := Homeomorph.exists_eq_of_disjoint_supports E
    (fun i => (hCc i).isClosed) (locallyFinite_of_finite _)
    (fun i k hik => (hjd i k hik).mono (image_subset_range _ _) (image_subset_range _ _)) hEC
  have hHj : ∀ i p, H (j i p) = j i (φ i p) := fun i p => by
    rw [hH i _ fun k hk h => disjoint_left.1 (hjd k i hk) (image_subset_range _ _ h)
      (mem_range_self p), hE]
  have himage : ∀ i, H '' (Ψ '' range (L' i)) = range (L' i) := fun i => by
    rw [← hjc i]
    simp only [← range_comp]
    calc range (H ∘ Ψ ∘ j i ∘ fun z : Circle => (z, (0 : ℂ)))
        = range (j i ∘ fun z => φ i (ψ i (z, 0))) := congrArg range (funext fun z => by
          simp only [comp_apply]
          rw [← hψ, hHj])
      _ = range (j i ∘ fun z : Circle => (z, (0 : ℂ))) := by rw [range_comp, hφc i, ← range_comp]
  refine ⟨h₀.trans H, ?_, fun x hx => ?_, ?_, CT ∪ g ⁻¹' ⋃ i, C i,
    hCT.union (g.isCompact_preimage.2 (isCompact_iUnion hCc)), fun x hx => ?_⟩
  · have e : h₀ '' L.carrier = Ψ '' L'.carrier := by
      rw [← hg, ← image_comp]
      exact image_congr fun x _ => by simp [Ψ]
    show (H ∘ h₀) '' L.carrier = _
    rw [image_comp, e, show L'.carrier = ⋃ i, range (L' i) from rfl, image_iUnion, image_iUnion]
    exact iUnion_congr himage
  · obtain ⟨i, t, e⟩ := mem_carrier.1 (hg ▸ mem_image_of_mem g hx)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hjc i).ge ⟨t, rfl⟩
    have hy : h₀ x = j i (ψ i (z, 0)) := by
      rw [hψ, show j i (z, 0) = g x from hz.trans e]
      simp [Ψ]
    show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (H ∘ h₀) x
    refine (hreg hx).comp (K := 𝓡 3) (P := N) ?_
    rw [hy]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hjl i _)
      ((hφl i z).comp (K := 𝓡 3) (P := N) (hjl i _)) (.of_forall fun p => hHj i p)
  · have hEh : ∀ i, (E i : C(N, N)).Homotopic (ContinuousMap.id N) := fun i =>
      Canon.CoreStraightening.homotopic_id_of_tube (hj i) (φ i).continuous
        (fun p hp => hφid i p hp) (E i : C(N, N)) (hE i) (hEC i)
    have hHh : (H : C(N, N)).Homotopic (ContinuousMap.id N) :=
      Homeomorph.homotopic_id_of_disjoint_supports E
        (fun i k hik => (hjd i k hik).mono (image_subset_range _ _) (image_subset_range _ _))
        hEC hEh H hH hHid
    simpa [h₀] using hHh.comp ((ContinuousMap.Homotopic.refl (g : C(M, N))).comp hTh)
  · rw [mem_union, not_or, mem_preimage, mem_iUnion, not_exists] at hx
    show H (g (T x)) = g x
    rw [hT x hx.1, hHid _ hx.2]

/-- A homeomorphism of compact smooth 3-manifolds that carries a smooth link onto another, both
with tubes, is homotopic to a diffeomorphism that does so. -/
theorem exists_diffeomorph_image_carrier_homotopic [T2Space M] [T2Space N] [CompactSpace M]
    {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) N n'} (B : Tube L) (A : Tube L') (g : M ≃ₜ N)
    (hg : g '' L.carrier = L'.carrier) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, D '' L.carrier = L'.carrier ∧
      (D.toHomeomorph : C(M, N)).Homotopic (g : C(M, N)) := by
  obtain ⟨G, hG, hGr, hGh, -⟩ := exists_regular_of_image_carrier B A g hg
  obtain ⟨P, hP, hLP, hPr⟩ := exists_compact_between L.isCompact_carrier
    (show IsOpen (Canon.Smoothing.regularSet G) from Canon.Smoothing.isOpen_regularSet _) hGr
  obtain ⟨D, hD, hDh⟩ :=
      Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic G hP.isClosed hPr
  exact ⟨D, (hD.mono (hLP.trans interior_subset)).image_eq.trans hG, hDh.trans hGh⟩

end Knot.Link

end
