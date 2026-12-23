/-
A chain of stages moved into a side cut along a meridian disc.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.PlanePosition
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.PlaneSwap
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.SidePush
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction

/-!
# Chains off a meridian disc

A chain of stages in a side into which discs retreat from the manifold is moved into the side cut
along a meridian disc: it is pushed above a small height, its edges are cleared off the planes of
the top and the bottom of the slab, and then its connected first stage lies on one side of them,
outside the slab.  A map to the circle with a lift on the first stage keeps one.

## Main results

* `Canon.Chartwise.IsStageChain.exists_off_plane`
* `Canon.Chartwise.IsHandleCut.exists_chain`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}

/-- A chain of the manifold with first stage in an open set is a chain there. -/
theorem IsStageChain.restrict (hc : IsStageChain univ h g n) (hO : {x | 0 ≤ h 0 x} ⊆ O) :
    IsStageChain O h g n :=
  { hc with
    zero_subset := hO
    exists_disc_in_edge := fun j hj f hf _ hfz =>
      hc.exists_disc_in_edge j hj f hf (mapsTo_univ _ _) hfz
    exists_lift_rim := fun j hj f hf _ hfz =>
      hc.exists_lift_rim j hj f hf (mapsTo_univ _ _) hfz }

/-- A chain in a set into which discs retreat from the manifold is a chain of the manifold. -/
theorem IsStageChain.of_discsRetreat (hc : IsStageChain O h g n) (hr : DiscsRetreat univ O) :
    IsStageChain univ h g n :=
  { hc with
    zero_subset := subset_univ _
    exists_disc_in_edge := fun j hj f hf hfO hfz => by
      obtain ⟨f₁, hf₁, hf₁O, he₁⟩ := hr f hf hfO fun z hz =>
        hc.subset hj (show 0 ≤ h j (f z) from (show h j (f z) = 0 from hfz hz).ge)
      obtain ⟨f₂, hf₂, hf₂z, he₂⟩ :=
        hc.exists_disc_in_edge j hj f₁ hf₁ hf₁O fun z hz => he₁ hz ▸ hfz hz
      exact ⟨f₂, hf₂, hf₂z, he₂.trans he₁⟩
    exists_lift_rim := fun j hj f hf hfO hfz => by
      obtain ⟨f₁, hf₁, hf₁O, he₁⟩ := hr f hf hfO fun z hz => hc.subset hj.le (hfz hz)
      obtain ⟨θ, hθ, hθg⟩ :=
        hc.exists_lift_rim j hj f₁ hf₁ hf₁O fun z hz => he₁ hz ▸ hfz hz
      exact ⟨θ, hθ, fun z hz => he₁ hz ▸ hθg z hz⟩ }

/-- A connected set that is not inside `O` and misses an edge of a chain in `O` misses the stage. -/
theorem IsStageChain.disjoint_stage (hc : IsStageChain O h g n) {j : ℕ} (hj : j ≤ n) {A : Set N}
    (hAc : IsPreconnected A) (hAO : A.Nonempty → ¬ A ⊆ O) (hAe : Disjoint A {x | h j x = 0}) :
    Disjoint A {x | 0 ≤ h j x} := by
  have hcont := (hc.isCompactSide j hj).contMDiff.continuous
  rcases eq_empty_or_nonempty A with rfl | hne
  · exact empty_disjoint _
  rcases hAc.subset_or_subset (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const)
      (disjoint_left.2 fun x (h1 : 0 < h j x) (h2 : h j x < 0) => lt_asymm h1 h2)
      (u := {x | 0 < h j x})
      (v := {x | h j x < 0}) fun x hx => (lt_or_gt_of_ne
        fun h0 : h j x = 0 => disjoint_left.1 hAe hx h0).symm with hpos | hneg
  · exact absurd
      (fun x hx => hc.subset hj (show 0 ≤ h j x from (show 0 < h j x from hpos hx).le))
      (hAO hne)
  · exact disjoint_left.2 fun x hx => (show h j x < 0 from hneg hx).not_ge

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- The chain is moved off a plane whose trace in `O` is a round disc, its edges staying off a
given closed set. -/
theorem IsStageChain.exists_off_plane (hO : IsOpen O) (hr : DiscsRetreat univ O)
    (hB : SpheresBoundBalls O) (hc : IsStageChain univ h g n) (hhO : {x | 0 ≤ h 0 x} ⊆ O)
    {c : OpenPartialHomeomorph (ℂ × ℝ) N} (hcs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ c c.source)
    (hcs' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ c.symm c.target)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ c.source) {r : ℝ} (hr0 : 0 < r)
    (hmem : ∀ w : ℂ, c (w, (0 : ℝ)) ∈ O ↔ ‖w‖ < r) {A : Set N} (hA : IsClosed A)
    (hAc : IsPreconnected A) (hAO : A.Nonempty → ¬ A ⊆ O)
    (hAh : Disjoint A {x | 0 ≤ h 0 x}) (hAp : ∀ w : ℂ, c (w, (0 : ℝ)) ∉ A)
    {φ : N → Circle} (hφ : ContinuousOn φ O) (hl : Sutured.HasLiftOn φ {x | 0 ≤ h 0 x}) :
    ∃ h' g', IsStageChain univ h' g' n ∧ {x | 0 ≤ h' 0 x} ⊆ O ∧
      (∀ w : ℂ, h' 0 (c (w, 0)) ≠ 0) ∧ Disjoint A {x | 0 ≤ h' 0 x} ∧
      Sutured.HasLiftOn φ {x | 0 ≤ h' 0 x} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨W, hW, hhW, hlW⟩ := exists_isOpen_hasLiftOn
    ((hc.isCompactSide 0 (Nat.zero_le n)).isCompact.isClosed) hhO hφ hl
  obtain ⟨h₁, g₁, hc₁, hh₁, htr⟩ := hc.exists_transverse_plane hcs hes r
    ((hW.inter hO).inter hA.isOpen_compl)
    fun x hx => ⟨⟨hhW hx, hhO hx⟩, fun hxA => disjoint_left.1 hAh hxA hx⟩
  have hc₁O := hc₁.restrict fun x hx => (hh₁ hx).1.2
  obtain ⟨h₂, g₂, hc₂, hoff, hdis, hl₂⟩ := hc₁O.exists_clear_plane hO hB hcs hcs' hes hr0 hmem
    (fun i hi w h0 => htr i hi w (mem_closedBall_zero_iff.2 ((hmem w).1
      (hc₁O.subset hi (show 0 ≤ h₁ i (c (w, 0)) from h0.ge))).le) h0)
    hA hAc hAO (fun i hi => disjoint_left.2 fun x hxA hx =>
      (hh₁ (hc₁.subset_of_le (Nat.zero_le i) hi (show 0 ≤ h₁ i x from (Eq.ge hx)))).2 hxA)
    hAp hφ (hlW.mono fun x hx => (hh₁ hx).1)
  exact ⟨h₂, g₂, hc₂.of_discsRetreat hr, hc₂.zero_subset, hoff 0 (Nat.zero_le n),
    hc₂.disjoint_stage (Nat.zero_le n) hAc hAO (hdis 0 (Nat.zero_le n)), hl₂⟩

/-- Discs retreat from a compact side into its open part. -/
theorem IsCompactSide.discsRetreat_pos {k : N → ℝ} (hk : IsCompactSide k) :
    DiscsRetreat {x | 0 ≤ k x} {x | 0 < k x} := by
  obtain ⟨δ, hδ, hs⟩ := hk.exists_shrink
  obtain ⟨G, F, hF, hG, -⟩ := hs δ hδ.le le_rfl
  refine .of_nullhomotopic fun γ γ' heq hnull => ?_
  let push : C({x | 0 ≤ k x}, {x | 0 < k x}) :=
    ⟨fun x => ⟨G x, hδ.trans_le ((hG x).2 x.2)⟩, by fun_prop⟩
  have h1 : γ.Homotopic (push.comp γ') := ⟨{
    toFun := fun q => ⟨F (q.1, γ q.2), (show 0 < k (γ q.2) from (γ q.2).2).trans_le (hF _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (F.apply_zero _)
    map_one_left := fun z => Subtype.ext ((F.apply_one _).trans (congrArg G (heq z))) }⟩
  obtain ⟨y, hy⟩ := hnull.comp_right push
  exact ⟨y, h1.trans hy⟩

variable [ConnectedSpace N] {k h₁ : N → ℝ} {ε τ : ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A chain in a side into which discs retreat from the manifold is moved into the side cut along
a meridian disc, a map to the circle with a lift on the first stage keeping one. -/
theorem IsHandleCut.exists_chain (hc : IsHandleCut (fun x => k x - ε) e τ h₁)
    (he : IsMeridianChart (fun x => k x - ε) e) (hk : IsCompactSide k)
    (hr : DiscsRetreat univ {x | 0 ≤ k x}) (hε : 0 < ε) (hs : IsShrinkHeight k ε)
    (hp : HasPush k ε) (hB : SpheresBoundBalls {x | 0 < k x - ε}) {s : ℕ → N → ℝ}
    (hsc : IsStageChain univ s g n) (hsk : {x | 0 ≤ s 0 x} ⊆ {x | 0 ≤ k x}) {φ : N → Circle}
    (hφ : ContinuousOn φ {x | 0 ≤ k x}) (hl : Sutured.HasLiftOn φ {x | 0 ≤ s 0 x}) :
    ∃ s' g', IsStageChain univ s' g' n ∧ {x | 0 ≤ s' 0 x} ⊆ {x | 0 ≤ h₁ x} ∧
      Sutured.HasLiftOn φ {x | 0 ≤ s' 0 x} := by
  set O := {x | 0 < k x - ε} with hOdef
  have hOk : O = {x | ε < k x} := Set.ext fun x => sub_pos (a := k x) (b := ε)
  have hO : IsOpen O := isOpen_lt continuous_const (hk.contMDiff.continuous.sub continuous_const)
  have hOp : O ⊆ {x | 0 < k x} := fun x (hx : 0 < k x - ε) => hε.trans (sub_pos.1 hx)
  have hrO : DiscsRetreat univ O := by
    rw [hOk] at hOp ⊢
    exact (hr.trans hk.discsRetreat_pos fun x (hx : 0 < k x) => show 0 ≤ k x from hx.le).trans
      hs.discsRetreat hOp
  have hφO : ContinuousOn φ O := hφ.mono fun x hx => show 0 ≤ k x from (hOp hx).le
  obtain ⟨s₁, g₁, hs₁, hs₁O, hl₁⟩ := hp.exists_chain hsc hsk hφ hl
  rw [← hOk] at hs₁O
  -- the discs at the two ends of the slab
  let A : ℝ → Set N := fun t => e '' (closedBall 0 1 ×ˢ {t})
  have hAsub : ∀ {t}, |t| ≤ τ → closedBall (0 : ℂ) 1 ×ˢ {t} ⊆ e.source := fun {t} ht p hp =>
    hc.slab_subset ⟨closedBall_subset_closedBall (by linarith [hc.pos]) hp.1,
      hp.2.symm ▸ abs_le.1 ht⟩
  have hAcl : ∀ {t}, |t| ≤ τ → IsClosed (A t) := fun ht =>
    (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
      (e.continuousOn.mono (hAsub ht))).isClosed
  have hAc : ∀ {t}, |t| ≤ τ → IsPreconnected (A t) := fun ht =>
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_singleton).image _
      (e.continuousOn.mono (hAsub ht))
  have hAO : ∀ {t}, |t| ≤ τ → ¬ A t ⊆ O := fun {t} ht hsub => by
    have hmem : ((1 : ℂ), t) ∈ closedBall (0 : ℂ) 1 ×ˢ ({t} : Set ℝ) := ⟨by simp, rfl⟩
    exact absurd ((he.pos_iff _ (hAsub ht hmem)).1 (hsub ⟨_, hmem, rfl⟩)) (by simp)
  have hτ : |τ| ≤ τ := (abs_of_pos hc.pos).le
  have hτ' : |-τ| ≤ τ := by rw [abs_neg]; exact hτ
  obtain ⟨c₁, r₁, hr₁, hc₁, hc₁', hes₁, hmem₁, hcov₁, -⟩ :=
    he.exists_planeChart hc.pos hc.slab_subset hτ'
  obtain ⟨c₂, r₂, hr₂, hc₂, hc₂', hes₂, hmem₂, hcov₂, hlev₂⟩ :=
    he.exists_planeChart hc.pos hc.slab_subset hτ
  obtain ⟨s₂, g₂, hs₂, hs₂O, hoff₁, -, hl₂⟩ := hs₁.exists_off_plane hO hrO hB hs₁O hc₁ hc₁' hes₁
    hr₁ hmem₁ isClosed_empty isPreconnected_empty (fun h => absurd h not_nonempty_empty)
    (empty_disjoint _) (fun w => notMem_empty _) hφO hl₁
  have hA₁ : Disjoint (A (-τ)) {x | 0 ≤ s₂ 0 x} :=
    (hs₂.restrict hs₂O).disjoint_stage (Nat.zero_le n) (hAc hτ') (fun _ => hAO hτ') <|
      disjoint_left.2 fun x hx => by
        obtain ⟨⟨u, t⟩, ⟨hu, rfl : t = -τ⟩, rfl⟩ := hx
        obtain ⟨w, hw⟩ := hcov₁ u (mem_closedBall_zero_iff.1 hu)
        exact hw ▸ hoff₁ w
  obtain ⟨s₃, g₃, hs₃, hs₃O, hoff₂, hB₁, hl₃⟩ := hs₂.exists_off_plane hO hrO hB hs₂O hc₂ hc₂'
    hes₂ hr₂ hmem₂ (hAcl hτ') (hAc hτ') (fun _ => hAO hτ') hA₁ (fun w hw => by
      obtain ⟨u, hu, huw⟩ := hlev₂ w
      obtain ⟨⟨v, t⟩, ⟨hv, rfl : t = -τ⟩, hvw⟩ := hw
      have := congrArg Prod.snd
        (e.injOn (hAsub hτ' ⟨hv, rfl⟩) hu (hvw.trans huw))
      linarith [hc.pos, show -τ = τ from this]) hφO hl₂
  have hB₂ : Disjoint (A τ) {x | 0 ≤ s₃ 0 x} :=
    (hs₃.restrict hs₃O).disjoint_stage (Nat.zero_le n) (hAc hτ) (fun _ => hAO hτ) <|
      disjoint_left.2 fun x hx => by
        obtain ⟨⟨u, t⟩, ⟨hu, rfl : t = τ⟩, rfl⟩ := hx
        obtain ⟨w, hw⟩ := hcov₂ u (mem_closedBall_zero_iff.1 hu)
        exact hw ▸ hoff₂ w
  -- the first stage lies outside the cell between them
  set C := closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ
  have hCs : C ⊆ e.source := fun p hp => hc.slab_subset
    ⟨closedBall_subset_closedBall (by linarith [hc.pos]) hp.1, hp.2⟩
  have hCc : IsCompact C := (isCompact_closedBall _ _).prod isCompact_Icc
  set U := e '' (ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ)
  have hUC : U ⊆ e '' C := image_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hU : IsOpen U := e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
    ((Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hCs)
  have hcover : {x | 0 ≤ s₃ 0 x} ⊆ U ∪ (e '' C)ᶜ := fun x hx => by
    by_cases hxC : x ∈ e '' C
    · obtain ⟨⟨w, t⟩, hp, rfl⟩ := hxC
      have hw : ‖w‖ < 1 := (he.pos_iff _ (hCs hp)).1 (hs₃O hx)
      refine .inl ⟨(w, t), ⟨mem_ball_zero_iff.2 hw, ?_, ?_⟩, rfl⟩
      · exact hp.2.1.lt_of_ne fun heq : -τ = t =>
          disjoint_left.1 hB₁ ⟨(w, t), ⟨hp.1, heq.symm⟩, rfl⟩ hx
      · exact hp.2.2.lt_of_ne fun heq : t = τ =>
          disjoint_left.1 hB₂ ⟨(w, t), ⟨hp.1, heq⟩, rfl⟩ hx
    · exact .inr hxC
  have hout : {x | 0 ≤ s₃ 0 x} ⊆ (e '' C)ᶜ := by
    refine ((hs₃.isConnected 0 (Nat.zero_le n)).isPreconnected.subset_or_subset hU
      (hCc.image_of_continuousOn (e.continuousOn.mono hCs)).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left hUC) hcover).resolve_left fun hin => ?_
    obtain ⟨x, hx⟩ := (hs₃.isCompactSide 0 (Nat.zero_le n)).nonempty_edge
      (hs₃.isConnected 0 (Nat.zero_le n)).nonempty
      fun hu => hAO hτ fun y _ => hs₃O (hu.symm.subset (mem_univ y))
    exact hs₃.not_component_subset_cell (Nat.zero_le n) hx hCc
      ((convex_closedBall _ _).prod (convex_Icc _ _)) (e.continuousOn.mono hCs)
      (e.injOn.mono hCs) (mapsTo_univ _ _)
      ((connectedComponentIn_subset _ _).trans fun y hy =>
        hUC (hin (show 0 ≤ s₃ 0 y from (Eq.ge hy))))
  refine ⟨s₃, g₃, hs₃, fun x hx => show 0 ≤ h₁ x from le_of_lt ((hc.pos_iff x ?_).2 (hs₃O hx)),
    hl₃⟩
  rintro ⟨p, hp, rfl⟩
  exact hout hx ⟨p, ⟨mem_closedBall_zero_iff.2
    ((he.pos_iff p (hc.slab_subset hp)).1 (hs₃O hx)).le, hp.2⟩, rfl⟩

end Canon.Chartwise
