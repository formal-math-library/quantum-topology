/-
A chain of stages cleared off a plane by disc swaps.
-/
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapMesh
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# Clearing a plane of a chain of stages

In a chart whose plane at height zero leaves an open set outside a round disc, the edges of a chain
of stages transverse to the plane cut it in circles inside the disc.  A disc swap at an innermost
circle removes it and makes no new one, so some chain of the same length misses the plane; a map
to the circle with a lift on the first stage keeps one.

## Main results

* `Canon.Chartwise.IsStageChain.exists_innerChart`
* `Canon.Chartwise.IsStageChain.exists_clear_plane`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O A : Set N}
  {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {r : ℝ}

/-- The zeros of the stages on the plane at height zero of the chart. -/
def planeTrace (h : ℕ → N → ℝ) (n : ℕ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Set ℂ :=
  {w | ∃ i ≤ n, h i (e (w, 0)) = 0}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Along a plane in the source of a smooth chart a smooth function is smooth. -/
private theorem contDiff_plane (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => e (w, (0 : ℝ)) := fun w =>
  (he.contMDiffAt (e.open_source.mem_nhds (hes w))).comp w
    ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)

omit [T2Space N] [SigmaCompactSpace N] in
/-- Along a plane a function regular at a zero keeps the transversality of one that is positive
only where it is positive nearby. -/
private theorem fderiv_plane_ne_zero {p : ℂ → N} (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ p)
    {k₁ k₂ : N → ℝ} (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₁) (h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₂)
    {w : ℂ} (h₁0 : k₁ (p w) = 0) (h₂0 : k₂ (p w) = 0)
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k₂ (p w) ≠ 0)
    (hev : ∀ᶠ y in 𝓝 (p w), 0 < k₁ y → 0 < k₂ y)
    (hd : fderiv ℝ (fun z => k₁ (p z)) w ≠ 0) : fderiv ℝ (fun z => k₂ (p z)) w ≠ 0 := by
  have hcomp : ∀ {k : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k → ∀ v : ℂ,
      fderiv ℝ (fun z => k (p z)) w v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (p w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) p w v) := fun {k} hk v => by
    rw [← mfderiv_eq_fderiv, show (fun z => k (p z)) = k ∘ p from rfl,
      mfderiv_comp w (hk.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun z => k₁ (p z)) w v ≠ 0 := by
    by_contra! hall
    exact hd (ContinuousLinearMap.ext hall)
  rw [hcomp h₁] at hv
  refine fun h0 => mfderiv_apply_ne_zero_of_eventually_pos (h₁.mdifferentiableAt (by simp))
    (h₂.mdifferentiableAt (by simp)) h₁0 h₂0 hne hev hv ?_
  rw [← hcomp h₂, h0]
  rfl

namespace IsStageChain

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The trace is closed. -/
theorem isClosed_planeTrace (hc : IsStageChain O h g n)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source) : IsClosed (planeTrace h n e) := by
  rw [show planeTrace h n e = ⋃ i ∈ Finset.range (n + 1), {w | h i (e (w, 0)) = 0} from
    Set.ext fun w => by simp [planeTrace]]
  exact isClosed_biUnion_finset fun i hi => isClosed_eq
    ((hc.isCompactSide i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).contMDiff.continuous.comp
      (e.continuousOn.comp_continuous (by fun_prop) hes)) continuous_const

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Edges of different stages do not meet on the plane. -/
theorem eq_of_eq_zero (hc : IsStageChain O h g n) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) {x : N}
    (h1 : h i x = 0) (h2 : h k x = 0) : i = k := by
  rcases lt_trichotomy i k with hl | he | hl
  exacts [absurd h2 (disjoint_left.1 (hc.disjoint_edge hl hk) h1), he,
    absurd h1 (disjoint_left.1 (hc.disjoint_edge hl hi) h2)]


omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A trace transverse to the plane inside a round disc consists of finitely many circles, each the
image of the unit circle under a diffeomorphism of the plane. -/
theorem exists_traceCircles (hc : IsStageChain O h g n)
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source)
    (hmem : ∀ w : ℂ, e (w, (0 : ℝ)) ∈ O ↔ ‖w‖ < r)
    (htr : ∀ i ≤ n, ∀ w : ℂ, h i (e (w, 0)) = 0 → fderiv ℝ (fun z => h i (e (z, 0))) w ≠ 0) :
    planeTrace h n e ⊆ ball 0 r ∧ ∃ (m : ℕ) (ψ : Fin m → ℂ ≃ₘ[ℝ] ℂ),
      Pairwise (Disjoint on fun i => ψ i '' sphere 0 1) ∧
        ⋃ i, ψ i '' sphere 0 1 = planeTrace h n e := by
  classical
  set f : ℕ → ℂ → ℝ := fun i w => h i (e (w, 0))
  have hf : ∀ i ≤ n, ContDiff ℝ ∞ (f i) := fun i hi =>
    ((hc.isCompactSide i hi).contMDiff.comp (contDiff_plane he hes)).contDiff
  have hball : planeTrace h n e ⊆ ball 0 r := fun w ⟨i, hi, h0⟩ =>
    mem_ball_zero_iff.2 ((hmem w).1 (hc.subset hi (show 0 ≤ h i (e (w, 0)) from h0.ge)))
  have hKc : IsCompact (planeTrace h n e) := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
    (hc.isClosed_planeTrace hes) (hball.trans ball_subset_closedBall)
  -- the trace is a regular level of the product
  set F : ℂ → ℝ := fun w => ∏ i ∈ Finset.range (n + 1), f i w
  have hle : ∀ {i}, i ∈ Finset.range (n + 1) → i ≤ n := fun hi =>
    Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have hKmem : ∀ w, w ∈ planeTrace h n e ↔ F w = 0 := fun w => by
    simp [planeTrace, F, f, Finset.prod_eq_zero_iff]
  have hFd : ∀ w ∈ planeTrace h n e, fderiv ℝ F w ≠ 0 := by
    rintro w ⟨i, hi, hi0⟩
    have him : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    have hFi : F = fun z => f i z * ∏ k ∈ (Finset.range (n + 1)).erase i, f k z :=
      funext fun z => (Finset.mul_prod_erase _ (fun k => f k z) him).symm
    have hgd : DifferentiableAt ℝ
        (fun z => ∏ k ∈ (Finset.range (n + 1)).erase i, f k z) w :=
      (contDiff_prod fun k hk => hf k (hle (Finset.mem_of_mem_erase hk))).differentiable
        (by simp) w
    rw [hFi, fderiv_fun_mul ((hf i hi).differentiable (by simp) w) hgd,
      show f i w = 0 from hi0, zero_smul, zero_add]
    exact smul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk hk0 => Finset.ne_of_mem_erase hk
      (hc.eq_of_eq_zero (hle (Finset.mem_of_mem_erase hk)) hi hk0 hi0)) (htr i hi w hi0)
  refine ⟨hball, ?_⟩
  exact Alexander.exists_circles isOpen_univ hKc (subset_univ _)
    (contDiff_prod fun i hi => hf i (hle hi)).contDiffOn (fun w _ => hKmem w) hFd

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- An innermost circle of the trace is the rim of a meridian chart of the stage through it, in
which the plane is the level zero of the vertical coordinate and which misses the other edges and a
given closed set. -/
theorem exists_innerChart (hO : IsOpen O) (hc : IsStageChain O h g n)
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source) (hr : 0 < r)
    (hmem : ∀ w : ℂ, e (w, (0 : ℝ)) ∈ O ↔ ‖w‖ < r)
    (htr : ∀ i ≤ n, ∀ w : ℂ, h i (e (w, 0)) = 0 → fderiv ℝ (fun z => h i (e (z, 0))) w ≠ 0)
    (hA : IsClosed A) (hAp : ∀ w : ℂ, e (w, (0 : ℝ)) ∉ A) (hne : (planeTrace h n e).Nonempty) :
    ∃ j ≤ n, ∃ (σ : ℝ) (c : OpenPartialHomeomorph (ℂ × ℝ) N), (σ = 1 ∨ σ = -1) ∧
      IsMeridianChart (fun x => σ * h j x) c ∧ c.target ⊆ O ∧ Disjoint c.target A ∧
      (∀ i ≤ n, i ≠ j → Disjoint c.target {x | h i x = 0}) ∧
      ∀ p ∈ c.source, c p ∈ e.target ∧ ((e.symm (c p)).2 = 0 ↔ p.2 = 0) := by
  classical
  have hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => e (w, (0 : ℝ)) := contDiff_plane he hes
  set f : ℕ → ℂ → ℝ := fun i w => h i (e (w, 0))
  have hf : ∀ i ≤ n, ContDiff ℝ ∞ (f i) := fun i hi =>
    ((hc.isCompactSide i hi).contMDiff.comp hp).contDiff
  obtain ⟨hball, m, ψ, hψd, hψK⟩ := hc.exists_traceCircles he hes hmem htr
  have hle : ∀ {i}, i ∈ Finset.range (n + 1) → i ≤ n := fun hi =>
    Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  -- an innermost circle
  have : Nonempty (Fin m) := by
    obtain ⟨j, -⟩ := mem_iUnion.1 (hψK.ge hne.some_mem)
    exact ⟨j⟩
  let inside : Fin m → Finset (Fin m) := fun j =>
    Finset.univ.filter fun k => ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1
  obtain ⟨a, -, hmin⟩ := Finset.univ.exists_min_image (fun j => (inside j).card)
    Finset.univ_nonempty
  have hinner : ∀ k, ¬ ψ k '' sphere 0 1 ⊆ ψ a '' ball 0 1 := fun k hka => by
    refine (hmin k (Finset.mem_univ k)).not_gt
      (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩))
    · intro l hl
      simp only [inside, Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans ((image_mono ball_subset_closedBall).trans
        (Alexander.closedDisc_subset_disc hka))⟩
    · simp only [inside, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hka⟩
    · simp only [inside, Finset.mem_filter, not_and]
      exact fun _ h => Alexander.not_subset_disc_both h h
  have hoff : ∀ w ∈ ψ a '' closedBall 0 1, w ∈ planeTrace h n e → w ∈ ψ a '' sphere 0 1 :=
    fun w hw hwK => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hψK.ge hwK)
    by_cases hka : k = a
    · exact hka ▸ hk
    rcases Alexander.subset_disc_or_compl (ψ a)
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image (ψ k)
        (ψ k).continuous.continuousOn) (hψd hka) with h | h
    · exact absurd h (hinner k)
    · exact absurd hk fun _ => disjoint_left.1
        ((disjoint_image_iff (ψ a).injective).2 disjoint_compl_left) (h hk) hw
  have hin : ∀ z : ℂ, ‖z‖ < 1 → ψ a z ∉ planeTrace h n e := fun z hz hzK => by
    obtain ⟨y, hy, hyz⟩ := hoff _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.le)) hzK
    rw [(ψ a).injective hyz] at hy
    exact hz.ne (mem_sphere_zero_iff_norm.1 hy)
  -- its disc is in the open set
  let D : ℂ ≃ₘ[ℝ] ℂ := (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).toDiffeomorph
  have hD : D '' ball 0 1 = ball 0 r := by
    refine (image_smul (a := r) (t := ball (0 : ℂ) 1)).trans ?_
    rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]
  have hcirc : ψ a '' sphere 0 1 ⊆ planeTrace h n e := fun w hw =>
    hψK.le (mem_iUnion.2 ⟨a, hw⟩)
  have hdiscO : ∀ z : ℂ, ‖z‖ ≤ 1 → e (ψ a z, (0 : ℝ)) ∈ O := fun z hz => (hmem _).2 <|
    mem_ball_zero_iff.1 (hD.subset (Alexander.closedDisc_subset_disc
      (φ := D) (hD.symm ▸ hcirc.trans hball) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))))
  -- the stage through it
  obtain ⟨i, hi, hi1⟩ := hcirc ⟨1, by simp, rfl⟩
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → f i (ψ a z) = 0 := fun z hz => by
    by_contra hnz
    obtain ⟨k, hk, hk0⟩ := hcirc ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    obtain ⟨y, hy, hy1, hy2⟩ := (isPreconnected_sphere (by simp [Complex.rank_real_complex])
      (0 : ℂ) 1) ({y | f i (ψ a y) ≠ 0}) (⋂ k ∈ (Finset.range (n + 1)).erase i,
        {y | f k (ψ a y) ≠ 0})
      (isOpen_ne_fun ((hf i hi).continuous.comp (ψ a).continuous) continuous_const)
      (isOpen_biInter_finset fun k hk => isOpen_ne_fun
        ((hf k (hle (Finset.mem_of_mem_erase hk))).continuous.comp (ψ a).continuous)
          continuous_const)
      (fun y hy => by
        by_cases h0 : f i (ψ a y) = 0
        · exact .inr (mem_iInter₂.2 fun k hk hk0 => Finset.ne_of_mem_erase hk
            (hc.eq_of_eq_zero (hle (Finset.mem_of_mem_erase hk)) hi hk0 h0))
        · exact .inl h0)
      ⟨z, mem_sphere_zero_iff_norm.2 hz, hnz⟩
      ⟨1, by simp, mem_iInter₂.2 fun k hk hk0 => Finset.ne_of_mem_erase hk
        (hc.eq_of_eq_zero (hle (Finset.mem_of_mem_erase hk)) hi hk0 hi1)⟩
    obtain ⟨l, hl, hl0⟩ := hcirc (mem_image_of_mem _ hy)
    by_cases hli : l = i
    · exact hy1 (hli ▸ hl0)
    · exact mem_iInter₂.1 hy2 l
        (Finset.mem_erase.2 ⟨hli, Finset.mem_range.2 (Nat.lt_succ_of_le hl)⟩) hl0
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → 0 < σ * f i (ψ a z) := by
    have h0 : ∀ z : ℂ, ‖z‖ < 1 → f i (ψ a z) ≠ 0 := fun z hz h0 => hin z hz ⟨i, hi, h0⟩
    have hcont : ContinuousOn (fun z => f i (ψ a z)) (ball 0 1) :=
      ((hf i hi).continuous.comp (ψ a).continuous).continuousOn
    rcases (h0 0 (by simp)).lt_or_gt with hs | hs
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      by_contra hle'
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_self one_pos) (mem_ball_zero_iff.2 hz) hcont ⟨hs.le, by linarith⟩
      exact h0 y (mem_ball_zero_iff.1 hy) hy0
    · refine ⟨1, .inl rfl, fun z hz => ?_⟩
      by_contra hle'
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_zero_iff.2 hz) (mem_ball_self one_pos) hcont ⟨by linarith, hs.le⟩
      exact h0 y (mem_ball_zero_iff.1 hy) hy0
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- the chart over the disc, clear of the other edges
  let S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (ψ a p.1, p.2), fun p => ((ψ a).symm p.1, p.2), fun p => by simp,
      fun p => by simp⟩,
      (((ψ a).contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff,
      (((ψ a).symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff⟩
  let e₀ := S.toHomeomorph.toOpenPartialHomeomorph.trans e
  set G := O ∩ Aᶜ ∩ ⋂ k ∈ (Finset.range (n + 1)).erase i, {x | h k x ≠ 0}
  have hG : IsOpen G := (hO.inter hA.isOpen_compl).inter (isOpen_biInter_finset fun k hk =>
    isOpen_ne_fun (hc.isCompactSide k (hle (Finset.mem_of_mem_erase hk))).contMDiff.continuous
      continuous_const)
  let e₁ := (e₀.symm.restrOpen G hG).symm
  have hdisc : closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ e₁.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    refine ⟨⟨mem_univ _, hes _⟩, ⟨hdiscO z (mem_closedBall_zero_iff.1 hz), hAp _⟩,
      mem_iInter₂.2 fun k hk h0 => ?_⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact hin z hlt ⟨k, hle (Finset.mem_of_mem_erase hk), h0⟩
    · exact Finset.ne_of_mem_erase hk
        (hc.eq_of_eq_zero (hle (Finset.mem_of_mem_erase hk)) hi h0 (hrim z heq))
  have he₁d : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ e₁.source :=
    he.comp S.contDiff.contMDiff.contMDiffOn fun p hp => hp.1.2
  have he₁d' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₁.symm e₁.target :=
    S.symm.contDiff.contMDiff.comp_contMDiffOn (he'.mono fun x hx => hx.1.1)
  obtain ⟨c, hcd, hcd', hcs, hcsign, hclev, -⟩ :=
    exists_straightened_chart (h := fun x => σ * h i x)
      (contMDiff_const.mul (hc.isCompactSide i hi).contMDiff) he₁d he₁d' hdisc
      (fun z hz => hpos z hz)
      (fun z hz => by
        show σ * h i (e (ψ a z, 0)) = 0
        rw [show h i (e (ψ a z, 0)) = 0 from hrim z hz, mul_zero])
      fun z hz hd => by
        have h1 : HasFDerivAt (fun w => σ * f i (ψ a w))
            (σ • (fderiv ℝ (f i) (ψ a z)).comp (fderiv ℝ (ψ a) z)) z :=
          (((hf i hi).differentiable (by simp) _).hasFDerivAt.comp z
            ((ψ a).contDiff.differentiable (by simp) z).hasFDerivAt).const_mul σ
        rw [show (fun w => σ * h i (e₁ (w, 0))) = fun w => σ * f i (ψ a w) from rfl, h1.fderiv,
          smul_eq_zero, or_iff_right hσ0] at hd
        refine htr i hi _ (hrim z hz) (ContinuousLinearMap.ext fun x => ?_)
        obtain ⟨y, rfl⟩ := ((ψ a).mfderivToContinuousLinearEquiv (by simp) z).surjective x
        show fderiv ℝ (f i) (ψ a z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ a) z y) = 0
        rw [mfderiv_eq_fderiv]
        exact congrArg (· y) hd
  have hct : c.target ⊆ e.target ∩ G := fun y hy => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hclev _ (c.map_target hy)
    rw [c.right_inv hy] at h1 h2
    exact ⟨h1.1, h2⟩
  refine ⟨i, hi, σ, c, hσ, ⟨hcd, hcd', hcs, fun p hp => (hcsign p hp).1,
    fun p hp => (hcsign p hp).2⟩, fun y hy => (hct hy).2.1.1,
    disjoint_left.2 fun y hy => (hct hy).2.1.2, fun k hk hki => disjoint_left.2 fun y hy =>
      mem_iInter₂.1 (hct hy).2.2 k (Finset.mem_erase.2
        ⟨hki, Finset.mem_range.2 (Nat.lt_succ_of_le hk)⟩), fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hclev p hp
  exact ⟨(hct (c.map_source hp)).1, h2⟩

/-- A chain transverse to the plane is swapped to one that misses it and a set already missed, a
map to the circle with a lift on the first stage keeping one. -/
theorem exists_clear_plane (hO : IsOpen O) (hB : SpheresBoundBalls O)
    (hc : IsStageChain O h g n) (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source) (hr : 0 < r)
    (hmem : ∀ w : ℂ, e (w, (0 : ℝ)) ∈ O ↔ ‖w‖ < r)
    (htr : ∀ i ≤ n, ∀ w : ℂ, h i (e (w, 0)) = 0 → fderiv ℝ (fun z => h i (e (z, 0))) w ≠ 0)
    (hA : IsClosed A) (hAc : IsPreconnected A) (hAO : A.Nonempty → ¬ A ⊆ O)
    (hAe : ∀ i ≤ n, Disjoint A {x | h i x = 0}) (hAp : ∀ w : ℂ, e (w, (0 : ℝ)) ∉ A)
    {φ : N → Circle} (hφ : ContinuousOn φ O) (hl : Sutured.HasLiftOn φ {x | 0 ≤ h 0 x}) :
    ∃ h' g', IsStageChain O h' g' n ∧ (∀ i ≤ n, ∀ w : ℂ, h' i (e (w, 0)) ≠ 0) ∧
      (∀ i ≤ n, Disjoint A {x | h' i x = 0}) ∧ Sutured.HasLiftOn φ {x | 0 ≤ h' 0 x} := by
  classical
  -- finitely many connected pieces of the trace
  obtain ⟨P, hP, hPsub, hcov⟩ : ∃ P : Finset (Set ℂ), (∀ S ∈ P, IsPreconnected S) ∧
      (∀ S ∈ P, S ⊆ planeTrace h n e) ∧ planeTrace h n e ⊆ ⋃ S ∈ P, S := by
    obtain ⟨-, m, ψ, -, hψK⟩ := hc.exists_traceCircles he hes hmem htr
    refine ⟨Finset.univ.image fun k => ψ k '' sphere 0 1, fun S hS => ?_, fun S hS => ?_, ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hS
      exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image _
        (ψ k).continuous.continuousOn
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hS
      exact (subset_iUnion (fun i => ψ i '' sphere 0 1) k).trans hψK.le
    · simp [← hψK]
  induction hm : P.card using Nat.strong_induction_on generalizing h g P with
  | _ m ih =>
  rcases (planeTrace h n e).eq_empty_or_nonempty with hemp | hne
  · exact ⟨h, g, hc, fun i hi w h0 => (hemp.le ⟨i, hi, h0⟩ : _), hAe, hl⟩
  obtain ⟨j, hj, σ, c, hσ, hcm, hcO, hcA, hother, hclev⟩ :=
    hc.exists_innerChart hO he he' hes hr hmem htr hA hAp hne
  obtain ⟨τ₀, hτ₀, hslab⟩ := exists_slab_subset c.open_source hcm.disc_subset
  obtain ⟨s, f', R, g', hS, hc'⟩ :=
    hc.exists_swap hB hj hσ hcm (half_pos hτ₀) (hslab _ (by linarith)) hcO hother
  set τ := τ₀ / 2
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hsrc : slab (2 * τ) ⊆ c.source := hslab _ (by simp only [τ]; linarith)
  have hsub : slab τ ⊆ c.source := hslab _ (by simp only [τ]; linarith)
  set h' := update h j fun x => σ * f' x
  have hj' : h' j = fun x => σ * f' x := update_self _ _ _
  have hi' : ∀ i, i ≠ j → h' i = h i := fun i hij => update_of_ne hij _ _
  have hRi : ∀ i ≤ n, i ≠ j → Disjoint R {x | h i x = 0} := fun i hi hij =>
    hc.disjoint_region hj hσ0 hS hsub hi hij (hother i hi hij)
  have hsl : c '' slab τ ⊆ c.target := fun y ⟨p, hp, hpy⟩ => hpy ▸ c.map_source (hsub hp)
  -- the region misses the set
  have hAR : Disjoint A R := disjoint_left.2 fun x hxA hxR => by
    obtain ⟨q, -, -, hqO, hcell⟩ := hS.exists_cell
    refine hAO ⟨x, hxA⟩ ((hcell A hAc ⟨x, hxA, hxR⟩ ?_ ?_).trans hqO.image_subset)
    · refine disjoint_left.2 fun y hy hy0 => disjoint_left.1 (hAe j hj) hy ?_
      exact (mul_eq_zero.1 hy0).resolve_left hσ0
    · exact hcA.symm.mono_right hsl
  -- zeros on the plane are old zeros off the region
  have hplane : ∀ i ≤ n, ∀ w : ℂ, h' i (e (w, 0)) = 0 →
      h i (e (w, 0)) = 0 ∧ e (w, 0) ∉ R := fun i hi w h0 => by
    by_cases hij : i = j
    · subst hij
      rw [hj'] at h0
      have hnR : e (w, (0 : ℝ)) ∉ R := fun hR => by
        obtain ⟨z, hz, hze⟩ := hS.cap_eq.subset ⟨hR, (mul_eq_zero.1 h0).resolve_left hσ0⟩
        have hzn := mem_closedBall_zero_iff.1 hz
        have hs : -s = 1 ∨ -s = -1 := by rcases hS.side_eq with h | h <;> simp [h]
        have hmem : (z, -s * handleHeight τ z) ∈ c.source := hsub
          (mem_slab_of_height (half_pos hτ₀) hzn (by rcases hs with h | h <;> simp [h]))
        have h2 := (hclev _ hmem).2.1 (by
          rw [show c (z, -s * handleHeight τ z) = e (w, 0) from hze, e.left_inv (hes w)])
        have hH := (handleHeight_mem (half_pos hτ₀) hzn).1
        rcases hs with h | h <;> rw [h] at h2 <;> linarith
      exact ⟨(hS.sign_iff hσ hnR).2.1 h0, hnR⟩
    · rw [hi' i hij] at h0
      exact ⟨h0, fun hR => disjoint_left.1 (hRi i hi hij) hR h0⟩
  have hold : ∀ w : ℂ, w ∈ planeTrace h' n e ↔ w ∈ planeTrace h n e ∧ e (w, 0) ∉ R := fun w => by
    constructor
    · rintro ⟨i, hi, h0⟩
      exact ⟨⟨i, hi, (hplane i hi w h0).1⟩, (hplane i hi w h0).2⟩
    · rintro ⟨⟨i, hi, h0⟩, hnR⟩
      refine ⟨i, hi, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [hj']
        exact (hS.sign_iff hσ hnR).2.2 h0
      · rwa [hi' i hij]
  -- the pieces off the region are those of the new trace
  have hRc : IsClosed {w : ℂ | e (w, (0 : ℝ)) ∈ R} :=
    hS.isCompact.isClosed.preimage (e.continuousOn.comp_continuous (by fun_prop) hes)
  set P' := P.filter fun S => Disjoint S {w | e (w, (0 : ℝ)) ∈ R}
  have hP' : ∀ S ∈ P', S ⊆ planeTrace h' n e := fun S hS' w hw =>
    (hold w).2 ⟨hPsub S (Finset.mem_filter.1 hS').1 hw,
      disjoint_left.1 (Finset.mem_filter.1 hS').2 hw⟩
  have hcov' : planeTrace h' n e ⊆ ⋃ S ∈ P', S := fun w hw => by
    obtain ⟨hwK, hwR⟩ := (hold w).1 hw
    obtain ⟨S, hS', hwS⟩ := mem_iUnion₂.1 (hcov hwK)
    refine mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨hS', disjoint_left.2 fun z hz hzR => ?_⟩, hwS⟩
    obtain ⟨y, -, hy, hyR⟩ := isPreconnected_closed_iff.1 (hP S hS') (planeTrace h' n e)
      {w | e (w, (0 : ℝ)) ∈ R} (hc'.isClosed_planeTrace hes) hRc
      (fun u hu => (em (e (u, (0 : ℝ)) ∈ R)).elim .inr
        fun hn => .inl ((hold u).2 ⟨hPsub S hS' hu, hn⟩))
      ⟨w, hwS, hw⟩ ⟨z, hz, hzR⟩
    exact ((hold y).1 hy).2 hyR
  -- the piece through the circle is gone
  have hlt : P'.card < P.card := by
    have h1s : ((1 : ℂ), (0 : ℝ)) ∈ c.source := hcm.disc_subset ⟨by simp, rfl⟩
    obtain ⟨h1t, h12⟩ := hclev _ h1s
    set w := (e.symm (c ((1 : ℂ), (0 : ℝ)))).1
    have hw : e (w, (0 : ℝ)) = c ((1 : ℂ), (0 : ℝ)) := by
      rw [show (w, (0 : ℝ)) = e.symm (c ((1 : ℂ), (0 : ℝ))) from Prod.ext rfl (h12.2 rfl).symm,
        e.right_inv h1t]
    have hwR : e (w, (0 : ℝ)) ∈ R := hw ▸ (hS.mem_band_iff 1 0 (by simp)
      (by rw [abs_zero]; positivity)).2 (by rw [mul_zero]; exact neg_nonpos.2 (half_pos hτ₀).le)
    obtain ⟨S, hS', hwS⟩ := mem_iUnion₂.1 (hcov (show w ∈ planeTrace h n e from
      ⟨j, hj, (mul_eq_zero.1 (hw ▸ (hcm.eq_zero_iff _ h1s).2 (by simp))).resolve_left hσ0⟩))
    exact Finset.card_lt_card ((Finset.filter_ssubset).2
      ⟨S, hS', fun hd => disjoint_left.1 hd hwS hwR⟩)
  refine ih P'.card (hm ▸ hlt) hc' (fun i hi w h0 => ?_) (fun i hi => ?_) ?_ P'
    (fun S hS' => hP S (Finset.mem_filter.1 hS').1) hP' hcov' rfl
  · obtain ⟨h0', hnR⟩ := hplane i hi w h0
    by_cases hij : i = j
    · subst hij
      rw [show h' i = fun x => σ * f' x from hj'] at h0 ⊢
      exact fderiv_plane_ne_zero (contDiff_plane he hes) (hc.isCompactSide i hi).contMDiff
        (contMDiff_const.mul hS.contMDiff) h0' h0
        (mfderiv_sign_mul_ne_zero hσ hS.regular h0)
        (by
          filter_upwards [hS.isCompact.isClosed.isOpen_compl.mem_nhds hnR] with y hy
          exact (hS.sign_iff hσ hy).1.2)
        (htr i hi w h0')
    · rw [hi' i hij] at h0 ⊢
      exact htr i hi w h0
  · by_cases hij : i = j
    · subst hij
      rw [hj']
      exact disjoint_left.2 fun x hx h0 => disjoint_left.1 (hAe i hi) hx
        ((hS.sign_iff hσ (disjoint_left.1 hAR hx)).2.1 h0)
    · rw [hi' i hij]
      exact hAe i hi
  · by_cases hj0 : 0 = j
    swap
    · rwa [hi' 0 hj0]
    subst hj0
    rw [hj']
    obtain ⟨θ, hθ, hθe⟩ := hl
    rcases hσ with rfl | rfl
    · refine Sutured.HasLiftOn.mono ⟨θ, hθ, hθe⟩ fun x hx => ?_
      by_cases hxR : x ∈ R
      · simpa using hS.nonneg x hxR
      · rcases (show (0 : ℝ) ≤ 1 * f' x from hx).lt_or_eq with h1 | h1
        · exact ((hS.sign_iff (.inl rfl) hxR).1.1 h1).le
        · exact ((hS.sign_iff (.inl rfl) hxR).2.1 h1.symm).ge
    · obtain ⟨θ', hθ', hθ'e⟩ := exists_circleLift_union (g := φ)
        (hc.isCompactSide 0 hj).isCompact.isClosed hS.isCompact.isClosed
        (P := {x | 0 ≤ h 0 x}) (by
          rw [show {x | 0 ≤ h 0 x} ∩ R = R ∩ {x | -1 * h 0 x = 0} from Set.ext fun x =>
            ⟨fun hx => ⟨hx.2, show -1 * h 0 x = 0 by linarith [show 0 ≤ h 0 x from hx.1, hS.nonneg x hx.2]⟩,
              fun hx => ⟨show 0 ≤ h 0 x by linarith [show -1 * h 0 x = 0 from hx.2], hx.1⟩⟩]
          exact hS.isPreconnected_disc) ⟨θ, hθ, hθe⟩ (hS.exists_lift φ (hφ.mono hS.subset))
      have hsub' : {x | 0 ≤ -1 * f' x} ⊆ {x | 0 ≤ h 0 x} ∪ R := fun x hx => by
        by_cases hxR : x ∈ R
        · exact .inr hxR
        rcases (show (0 : ℝ) ≤ -1 * f' x from hx).lt_or_eq with h1 | h1
        · exact .inl ((hS.sign_iff (.inr rfl) hxR).1.1 h1).le
        · exact .inl ((hS.sign_iff (.inr rfl) hxR).2.1 h1.symm).ge
      exact ⟨θ', hθ'.mono hsub', fun x hx => hθ'e x (hsub' hx)⟩

end IsStageChain

end Canon.Chartwise
