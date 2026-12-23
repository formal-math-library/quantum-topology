/-
Spheres of a thin collar with slabs bound balls when those of a band of the cut surface do.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.Waldhausen.CollarModel
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Coordinates
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spheres of a collar with slabs

Let a system of discs cut the side `0 ≤ k` to the side `0 ≤ g`.  In every slab the model of the cut
takes a small negative value `-β` on two discs, the graphs of opposite functions over a round disc
slightly wider than the meridian disc.  Between them lies a cell, and beyond them the points of the
collar are close to the zeros of `g` once the collar is thin.  So a sphere of the collar is cut by
these discs, on which every loop is null, into the band of `g` and the cells.

## Main results

* `CassonGordon.exists_ballsIn_collar`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

open WaldhausenSphere

/-- The squared height at which the model of thickness `τ` takes the value `-β` above the squared
radius `u`. -/
private def sqHeight (τ β u : ℝ) : ℝ :=
  τ ^ 2 * (1 - (Real.log (2 * Real.exp 1 / (1 + β - u)))⁻¹)

/-- Below the squared radius `1 + β` the logarithm is more than one and the height lies strictly
inside the slab; above it, within the slab, the model is at least `-β`, with equality on the
graph. -/
private theorem sqHeight_spec {τ β u : ℝ} (hτ : 0 < τ) (hβ : β < 1) (hu : 0 ≤ u)
    (hu' : u < 1 + β) :
    1 < Real.log (2 * Real.exp 1 / (1 + β - u)) ∧ 0 < sqHeight τ β u ∧
      sqHeight τ β u < τ ^ 2 ∧ ∀ z : ℂ, ∀ s : ℝ, ‖z‖ ^ 2 = u → sqHeight τ β u ≤ s ^ 2 →
        -β ≤ handleModel τ (z, s) ∧
          (s ^ 2 = sqHeight τ β u → handleModel τ (z, s) = -β) := by
  have hq : 0 < 1 + β - u := by linarith
  have hl : 1 < Real.log (2 * Real.exp 1 / (1 + β - u)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hq]
    nlinarith [Real.exp_pos 1]
  set L := (Real.log (2 * Real.exp 1 / (1 + β - u)))⁻¹ with hL
  have hL0 : 0 < L := inv_pos.2 (by linarith)
  have hL1 : L < 1 := inv_lt_one_of_one_lt₀ hl
  have hS : sqHeight τ β u = τ ^ 2 * (1 - L) := rfl
  have hτ2 : 0 < τ ^ 2 := by positivity
  refine ⟨hl, by rw [hS]; nlinarith, by rw [hS]; nlinarith, fun z s hz hs => ?_⟩
  have hgl : 2 * Real.exp 1 * expNegInvGlue L = 1 + β - u := by
    rw [expNegInvGlue, if_neg hL0.not_ge, hL, inv_inv, Real.exp_neg,
      Real.exp_log (by positivity), inv_div, mul_div_cancel₀ _ (by positivity)]
  have hle : 1 - (s / τ) ^ 2 ≤ L := by
    rw [hS] at hs
    rw [div_pow, sub_le_comm, le_div_iff₀ hτ2]
    linarith
  have hmono := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hle)
    (show (0 : ℝ) ≤ 2 * Real.exp 1 by positivity)
  constructor
  · simp only [handleModel, hz]
    linarith
  · intro he
    have : 1 - (s / τ) ^ 2 = L := by rw [div_pow, he, hS]; field_simp; ring
    simp only [handleModel, hz, this]
    linarith

/-- On discs inside the squared radius `1 + β` the squared height is smooth. -/
private theorem contDiffAt_sqHeight {τ β : ℝ} (hτ : 0 < τ) (hβ : β < 1) {z : ℂ}
    (hz : ‖z‖ ^ 2 < 1 + β) : ContDiffAt ℝ ∞ (fun w : ℂ => sqHeight τ β (‖w‖ ^ 2)) z := by
  obtain ⟨hl, -⟩ := sqHeight_spec hτ hβ (sq_nonneg ‖z‖) hz
  have hq : 0 < 1 + β - ‖z‖ ^ 2 := by linarith
  exact contDiffAt_const.mul (contDiffAt_const.sub (((contDiffAt_const.div
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) hq.ne').log
      (div_ne_zero (by positivity) hq.ne')).inv (zero_lt_one.trans hl).ne'))

/-- A loop in one of finitely many pairs of graphs over a round disc bounds a disc in it. -/
private theorem exists_disc_in_graph {R : ℝ} (hR : 0 < R) {S : ℂ → ℝ}
    (hS : ContinuousOn S (ball 0 R)) (hS0 : ∀ z ∈ ball 0 R, 0 < S z) {q : ℂ → ℂ × ℝ}
    (hq : ContinuousOn q (sphere 0 1))
    (hq1 : ∀ z ∈ sphere (0 : ℂ) 1, (q z).1 ∈ ball (0 : ℂ) R ∧ (q z).2 ^ 2 = S (q z).1) :
    ∃ Q : ℂ → ℂ × ℝ, ContinuousOn Q (closedBall 0 1) ∧
      (∀ z, (Q z).1 ∈ ball (0 : ℂ) R ∧ (Q z).2 ^ 2 = S (Q z).1) ∧ EqOn Q q (sphere 0 1) := by
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have hut : u.target = ball 0 R := OpenPartialHomeomorph.univBall_target 0 hR
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source 0 R
  have hc : Continuous fun z : sphere (0 : ℂ) 1 => u.symm (q z).1 :=
    u.continuousOn_symm.comp_continuous
      (continuous_fst.comp hq.domRestrict) fun z => hut.symm ▸ (hq1 z z.2).1
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere ⟨_, hc⟩
  set p : ℂ → ℂ := fun z => u (G z)
  have hp : Continuous p := u.continuousOn.comp_continuous G.continuous fun z => by
    rw [hus]; exact mem_univ _
  have hpR : ∀ z, p z ∈ ball (0 : ℂ) R := fun z => hut ▸ u.map_source (hus ▸ mem_univ _)
  have hpq : ∀ z ∈ sphere (0 : ℂ) 1, p z = (q z).1 := fun z hz => by
    have : G z = u.symm (q z).1 := DFunLike.congr_fun hG ⟨z, hz⟩
    show u (G z) = _
    rw [this, u.right_inv (hut.symm ▸ (hq1 z hz).1)]
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, (q z).2 ≠ 0 := fun z hz h0 => by
    have := (hq1 z hz).2
    rw [h0, zero_pow two_ne_zero] at this
    exact (hS0 _ (hq1 z hz).1).ne this
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) := (isConnected_sphere
    (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
  obtain ⟨ς, hς, hsign⟩ : ∃ ς : ℝ, ς ^ 2 = 1 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (q z).2 = ς * √(S (q z).1) := by
    have h1 : ((fun z => (q z).2) '' sphere (0 : ℂ) 1) ⊆ Iio 0 ∪ Ioi 0 := by
      rintro _ ⟨z, hz, rfl⟩
      exact lt_or_gt_of_ne (hne z hz)
    rcases (hconn.image _ (continuous_snd.comp_continuousOn hq)).subset_or_subset isOpen_Iio
      isOpen_Ioi (disjoint_left.2 fun x hx hx' => lt_asymm hx hx') h1 with hs | hs
    · refine ⟨-1, by norm_num, fun z hz => ?_⟩
      rw [← (hq1 z hz).2, Real.sqrt_sq_eq_abs, abs_of_neg (hs (mem_image_of_mem _ hz))]
      ring
    · refine ⟨1, by norm_num, fun z hz => ?_⟩
      rw [← (hq1 z hz).2, one_mul, Real.sqrt_sq (hs (mem_image_of_mem _ hz)).le]
  refine ⟨fun z => (p z, ς * √(S (p z))), hp.continuousOn.prodMk (continuousOn_const.mul
    (hS.comp hp.continuousOn fun z _ => hpR z).sqrt), fun z => ⟨hpR z, ?_⟩, fun z hz => ?_⟩
  · show (ς * √(S (p z))) ^ 2 = S (p z)
    rw [mul_pow, hς, one_mul, Real.sq_sqrt (hS0 _ (hpR z)).le]
  · show (p z, ς * √(S (p z))) = q z
    rw [hpq z hz, ← hsign z hz]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Spheres of a round cylinder in a chart bound balls. -/
private theorem ballsIn_cylinder {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (hs : ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ ⊆ e.source) :
    BallsIn (e '' (ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ)) := by
  let u := (OpenPartialHomeomorph.univBall (0 : ℂ) R).prod
    (OpenPartialHomeomorph.univBall (0 : ℝ) τ)
  have hut : u.target = ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ := by
    simp [u, OpenPartialHomeomorph.univBall_target, hR, hτ]
  have hus : u.source = univ := by simp [u, OpenPartialHomeomorph.univBall_source]
  have hu : ContDiff ℝ ∞ u :=
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  have hu' : ContDiffOn ℝ ∞ u.symm u.target := by
    rw [hut]
    exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst
      fun p hp => hp.1).prodMk
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_snd fun p hp => hp.2)
  let L := Knot.cylCoord
  let κ := (L.toHomeomorph.toOpenPartialHomeomorph.trans (u.trans e)).symm
  have hκt : κ.target = univ := by
    ext v
    simp only [κ, OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage, mem_univ, iff_true,
      hus]
    exact hs (hut ▸ u.map_source (hus ▸ mem_univ _))
  have hκs : κ.source = e '' (ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ) := by
    rw [← κ.symm_image_target_eq_source, hκt, image_univ, ← hut, ← u.image_source_eq_target, hus,
      image_univ, ← range_comp]
    exact L.surjective.range_comp (e ∘ u)
  have hue : ∀ v, u v ∈ e.source := fun v => hs (hut ▸ u.map_source (hus ▸ mem_univ _))
  rw [← hκs]
  refine ballsIn_of_chart (φ := κ) ?_ ?_ hκt
  · refine (L.symm.contDiff.contMDiff.comp_contMDiffOn (hu'.contMDiffOn.comp
      (he'.mono ?_) ?_)).congr fun _ _ => rfl
    · rw [hκs]
      rintro _ ⟨p, hp, rfl⟩
      exact e.map_source (hs hp)
    · rw [hκs, hut]
      rintro _ ⟨p, hp, rfl⟩
      rw [mem_preimage, e.left_inv (hs hp)]
      exact hp
  · exact (he.comp (hu.contMDiff.comp L.contDiff.contMDiff).contMDiffOn fun v _ =>
      hue (L v)).congr fun _ _ => rfl

/-- **Spheres of a thin collar**: if those of a band of the cut surface bound balls, so do those of
a thin enough collar with slabs below it. -/
theorem exists_ballsIn_collar {k g : N → ℝ} (D : DiscSystem k) (hk : Continuous k)
    (hg : D.IsCut g) {δ : ℝ} (hδ : 0 < δ) (hband : BallsIn {x | |g x| < δ}) :
    ∃ η > 0, BallsIn {x | g x < 0 ∧ -η < k x} := by
  classical
  have hgc := hg.contMDiff.continuous
  -- the value of the model on the two discs
  obtain ⟨β, hβ, hβ1, hβ'⟩ : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ i, β ≤ D.height i ∧
      ∀ p ∈ slab (D.height i), g (D.chart i p) ≤ -δ → handleModel (D.height i) p < -β := by
    have hev : ∀ i, ∀ᶠ β in 𝓝 (0 : ℝ), β ≤ D.height i ∧
        ∀ p ∈ slab (D.height i), g (D.chart i p) ≤ -δ → handleModel (D.height i) p < -β := by
      intro i
      refine (eventually_le_nhds (D.height_pos i)).and ?_
      have hcg := hgc.comp_continuousOn ((D.chart i).continuousOn.mono (D.slab_subset i))
      have hC : IsCompact (slab (D.height i) ∩ (fun p => g (D.chart i p)) ⁻¹' Iic (-δ)) :=
        (isCompact_slab _).of_isClosed_subset
          (hcg.preimage_isClosed_of_isClosed (isCompact_slab _).isClosed isClosed_Iic)
          inter_subset_left
      obtain ⟨m, hm, hle⟩ := hC.exists_forall_le'
        (contDiff_handleModel (D.height i)).continuous.neg.continuousOn (a := 0) fun p hp => by
          have hneg : g (D.chart i p) < 0 := lt_of_le_of_lt hp.2 (neg_neg_of_pos hδ)
          refine neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h0 => ?_) fun h0 => ?_)
          · exact hneg.not_gt ((hg.pos_iff_chart i p hp.1).2 h0)
          · exact hneg.ne ((hg.eq_zero_iff_chart i p hp.1).2 h0)
      filter_upwards [eventually_lt_nhds hm] with β hβm p hp hgp
      have : m ≤ -handleModel (D.height i) p := hle p ⟨hp, hgp⟩
      linarith
    obtain ⟨β, ⟨hall, hb1⟩, hb0⟩ := (((eventually_all.2 hev).and
      (eventually_lt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (α := ℝ) (s := Ioi 0) (a := (0 : ℝ)))).exists
    exact ⟨β, hb0, hb1, hall⟩
  set R := √(1 + β / 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hR2 : R ^ 2 = 1 + β / 2 := Real.sq_sqrt (by linarith)
  have hR1 : 1 < R := by nlinarith
  have hRτ : ∀ i, R ≤ 1 + D.height i := fun i => by nlinarith [(hβ' i).1, D.height_pos i]
  have hu : ∀ {z : ℂ}, ‖z‖ ≤ R → ‖z‖ ^ 2 < 1 + β := fun {z} hz => by
    nlinarith [norm_nonneg z, mul_self_le_mul_self (norm_nonneg z) hz]
  -- the cylinders and the function of the discs
  set cyl : Fin D.card → Set (ℂ × ℝ) := fun i => ball 0 R ×ˢ ball 0 (D.height i)
  set ccyl : Fin D.card → Set (ℂ × ℝ) := fun i => closedBall 0 R ×ˢ closedBall 0 (D.height i)
  have hcc : ∀ i, ccyl i ⊆ slab (D.height i) := fun i p hp =>
    ⟨closedBall_subset_closedBall (hRτ i) hp.1, by simpa [Real.closedBall_eq_Icc] using hp.2⟩
  have hcs : ∀ i, cyl i ⊆ slab (D.height i) := fun i =>
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans (hcc i)
  have hcsrc : ∀ i, cyl i ⊆ (D.chart i).source := fun i => (hcs i).trans (D.slab_subset i)
  set C : Fin D.card → Set N := fun i => D.chart i '' cyl i
  have hCo : ∀ i, IsOpen (C i) := fun i =>
    (D.chart i).isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) (hcsrc i)
  have hCd : Pairwise (Disjoint on C) := fun i j hij =>
    (D.pairwise_disjoint hij).mono (image_mono (hcs i)) (image_mono (hcs j))
  set ψ : Fin D.card → ℂ × ℝ → ℝ :=
    fun i p => p.2 ^ 2 - sqHeight (D.height i) β (‖p.1‖ ^ 2)
  set φ : N → ℝ := fun x =>
    if h : ∃ i, x ∈ C i then ψ h.choose ((D.chart h.choose).symm x) else 0
  have hφ : ∀ i, ∀ p ∈ cyl i, φ (D.chart i p) = ψ i p := fun i p hp => by
    have h : ∃ j, D.chart i p ∈ C j := ⟨i, mem_image_of_mem _ hp⟩
    have hc : h.choose = i := by_contra fun hne =>
      disjoint_left.1 (hCd hne) h.choose_spec (mem_image_of_mem _ hp)
    simp only [φ, dif_pos h, hc, (D.chart _).left_inv (hcsrc _ hp)]
  have hψc : ∀ i, ∀ p ∈ ccyl i, ContDiffAt ℝ ∞ (ψ i) p := fun i p hp =>
    (contDiffAt_snd.pow 2).sub ((contDiffAt_sqHeight (D.height_pos i) hβ1
      (hu (mem_closedBall_zero_iff.1 hp.1))).comp p contDiffAt_fst)
  have hcylcc : ∀ i, cyl i ⊆ ccyl i := fun i =>
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hev : ∀ i, ∀ p ∈ cyl i,
      φ =ᶠ[𝓝 (D.chart i p)] fun y => ψ i ((D.chart i).symm y) := fun i p hp => by
    filter_upwards [(hCo i).mem_nhds (mem_image_of_mem _ hp)] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hφ i q hq, (D.chart i).left_inv (hcsrc i hq)]
  have hφsm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ (⋃ i, C i) := fun x hx => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    have hs := hcsrc i hp
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ (hev i p hp)).contMDiffWithinAt
    refine ContMDiffAt.comp (g := ψ i) _ ?_ ((D.isMeridianChart i).contMDiffOn_symm.contMDiffAt
      ((D.chart i).open_target.mem_nhds ((D.chart i).map_source hs)))
    rw [(D.chart i).left_inv hs]
    exact (hψc i p (hcylcc i hp)).contMDiffAt
  -- the band, the cells and the removed closed pieces
  set K : Set N := ⋃ i, D.chart i '' (ccyl i ∩ ψ i ⁻¹' Iic 0)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => by
    refine (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed (fun p hp => (hψc i p hp).continuousAt
        |>.continuousWithinAt) (isClosed_closedBall.prod isClosed_closedBall) isClosed_Iic)
      inter_subset_left |>.image_of_continuousOn ((D.chart i).continuousOn.mono ?_)).isClosed
    exact inter_subset_left.trans ((hcc i).trans (D.slab_subset i))
  set A : Set N := {x | |g x| < δ} \ K
  have hA : IsOpen A := (isOpen_lt hgc.abs continuous_const).sdiff hK
  set V : Set N := (⋃ i, C i) ∩ ({x | φ x < 0} ∪ {x | |g x| < δ})
  have hV : IsOpen V := by
    rw [show V = ((⋃ i, C i) ∩ φ ⁻¹' Iio 0) ∪ ((⋃ i, C i) ∩ {x | |g x| < δ}) from
      inter_union_distrib_left _ _ _]
    exact (hφsm.continuousOn.isOpen_inter_preimage (isOpen_iUnion hCo) isOpen_Iio).union
      ((isOpen_iUnion hCo).inter (isOpen_lt hgc.abs continuous_const))
  set B : Set N := (⋃ i, C i) ∩ φ ⁻¹' Iio 0
  have hB : IsOpen B :=
    hφsm.continuousOn.isOpen_inter_preimage (isOpen_iUnion hCo) isOpen_Iio
  have hmemK : ∀ x ∈ ⋃ i, C i, φ x ≤ 0 → x ∈ K := fun x hx h0 => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _
      ⟨hcylcc i hp, show ψ i p ≤ 0 from hφ i p hp ▸ h0⟩⟩
  have hnotK : ∀ x ∈ ⋃ i, C i, 0 < φ x → x ∉ K := fun x hx h0 hxK => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, q, ⟨hq, hq0⟩, he⟩ := mem_iUnion.1 hxK
    obtain ⟨rfl, rfl⟩ := D.chart_eq (hcc j hq) (hcs i hp) he
    rw [hφ _ _ hp] at h0
    exact (show ψ j q ≤ 0 from hq0).not_gt h0
  -- the two discs lie in the band
  have hgraph : ∀ i, ∀ p ∈ cyl i, p.2 ^ 2 = sqHeight (D.height i) β (‖p.1‖ ^ 2) →
      |g (D.chart i p)| < δ := fun i p hp he => by
    obtain ⟨-, -, -, hmod⟩ := sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg ‖p.1‖)
      (hu (mem_ball_zero_iff.1 hp.1).le)
    have hm : handleModel (D.height i) p = -β := (hmod p.1 p.2 rfl he.ge).2 he
    have hneg : g (D.chart i p) < 0 := lt_of_le_of_ne
      (not_lt.1 fun h0 => by linarith [(hg.pos_iff_chart i p (hcs i hp)).1 h0])
      fun h0 => by linarith [(hg.eq_zero_iff_chart i p (hcs i hp)).1 h0]
    rw [abs_of_neg hneg, neg_lt]
    exact not_le.1 fun hle => by linarith [(hβ' i).2 p (hcs i hp) hle]
  -- deep points of the cut side and the walls of the cylinders are off the surface
  set Q : Set N := ({x | g x ≤ -δ} \ B) ∪
    ⋃ i, D.chart i '' (sphere 0 R ×ˢ closedBall 0 (D.height i))
  have hQc : IsCompact Q := ((isClosed_le hgc continuous_const).sdiff hB).isCompact.union
    (isCompact_iUnion fun i => ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
      |>.image_of_continuousOn ((D.chart i).continuousOn.mono
        ((Set.prod_mono sphere_subset_closedBall Subset.rfl).trans
          ((hcc i).trans (D.slab_subset i)))))
  have hQk : ∀ x ∈ Q, 0 < -k x := by
    intro x hx
    refine neg_pos.2 (not_le.1 fun h0 => ?_)
    rcases hx with ⟨hxg : g x ≤ -δ, hxB⟩ | hx
    · rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
      · have : 0 ≤ g x := h0.lt_or_eq.elim (fun h1 => ((hg.pos_iff x hn).2 h1).le)
          fun h1 => ((hg.eq_zero_iff x hn).2 h1.symm).ge
        linarith
      · have h1 := ((D.isMeridianChart i).nonneg_iff (D.slab_subset i hp)).1 h0
        obtain ⟨-, -, hSτ, hmod⟩ := sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg ‖p.1‖)
          (hu (h1.trans hR1.le))
        have hlt : p.2 ^ 2 < sqHeight (D.height i) β (‖p.1‖ ^ 2) := not_le.1 fun hle => by
          linarith [(hmod p.1 p.2 rfl hle).1, (hβ' i).2 p hp hxg]
        have hpc : p ∈ cyl i := by
          refine ⟨mem_ball_zero_iff.2 (h1.trans_lt hR1), mem_ball_zero_iff.2 ?_⟩
          exact abs_lt_of_sq_lt_sq (hlt.trans hSτ) (D.height_pos i).le
        refine hxB ⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ hpc⟩, show φ _ < 0 from ?_⟩
        rw [hφ i p hpc]
        exact sub_neg.2 hlt
    · obtain ⟨i, p, ⟨hp1, hp2⟩, rfl⟩ := mem_iUnion.1 hx
      have h1 := ((D.isMeridianChart i).nonneg_iff
        (D.slab_subset i (hcc i ⟨sphere_subset_closedBall hp1, hp2⟩))).1 h0
      rw [mem_sphere_zero_iff_norm.1 hp1] at h1
      linarith
  obtain ⟨η, hη, hηQ⟩ := hQc.exists_forall_le' hk.neg.continuousOn (a := 0) hQk
  refine ⟨η, hη, fun Z hZ hZη => ?_⟩
  have hsub : ∀ x, g x < 0 → -η < k x → x ∈ A ∪ V := fun x hxg hxk => by
    have hnQ : x ∉ Q := fun hx => by linarith [show η ≤ -k x from hηQ x hx]
    have hsmall : x ∉ B → |g x| < δ := fun hxB => by
      rw [abs_of_neg hxg, neg_lt]
      exact not_le.1 fun hle => hnQ (.inl ⟨hle, hxB⟩)
    by_cases hxC : x ∈ ⋃ i, C i
    · by_cases hφx : φ x < 0
      · exact .inr ⟨hxC, .inl hφx⟩
      · exact .inr ⟨hxC, .inr (hsmall fun h => hφx h.2)⟩
    · refine .inl ⟨hsmall fun h => hxC h.1, fun hxK => ?_⟩
      obtain ⟨i, p, ⟨hp, hp0⟩, rfl⟩ := mem_iUnion.1 hxK
      refine hxC (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨?_, ?_⟩⟩)
      · refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).lt_of_ne fun he => hnQ ?_)
        exact .inr (mem_iUnion.2
          ⟨i, mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 he, hp.2⟩⟩)
      · obtain ⟨-, -, hSτ, -⟩ := sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg ‖p.1‖)
          (hu (mem_closedBall_zero_iff.1 hp.1))
        have hle : p.2 ^ 2 ≤ sqHeight (D.height i) β (‖p.1‖ ^ 2) := sub_nonpos.1 hp0
        exact mem_ball_zero_iff.2 (abs_lt_of_sq_lt_sq (hle.trans_lt hSτ) (D.height_pos i).le)
  set T : Set N := {x | x ∈ V ∧ φ x = 0}
  have hfill : ∀ E : Set N, Fillable E T (T ∩ univ) := by
    intro E F hF _ hFT
    have hFs := hF.mono (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    have hsc : IsPreconnected (sphere (0 : ℂ) 1) := (isConnected_sphere
      (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hFT h1).1.1.1
    have hsub' : F '' sphere (0 : ℂ) 1 ⊆ C i := by
      refine (hsc.image _ hFs).subset_left_of_subset_union (v := ⋃ j ≠ i, C j) (hCo i)
        (isOpen_biUnion fun j _ => hCo j)
        (disjoint_iUnion₂_right.2 fun j hj => hCd (Ne.symm hj)) ?_ ⟨_, mem_image_of_mem _ h1, hi⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hFT hz).1.1.1
      rcases eq_or_ne j i with rfl | hne
      exacts [.inl hj, .inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)]
    have hq : ∀ z ∈ sphere (0 : ℂ) 1,
        (D.chart i).symm (F z) ∈ cyl i ∧ D.chart i ((D.chart i).symm (F z)) = F z := fun z hz => by
      obtain ⟨p, hp, hpe⟩ := hsub' (mem_image_of_mem F hz)
      rw [← hpe, (D.chart i).left_inv (hcsrc i hp)]
      exact ⟨hp, rfl⟩
    obtain ⟨G, hG, hG1, hG2⟩ := exists_disc_in_graph (q := (D.chart i).symm ∘ F) hR
      (S := fun z => sqHeight (D.height i) β (‖z‖ ^ 2))
      (fun z hz => (contDiffAt_sqHeight (D.height_pos i) hβ1
        (hu (mem_ball_zero_iff.1 hz).le)).continuousAt.continuousWithinAt)
      (fun z hz => (sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg ‖z‖)
        (hu (mem_ball_zero_iff.1 hz).le)).2.1)
      ((D.chart i).continuousOn_symm.comp hFs fun z hz =>
        (hq z hz).2 ▸ (D.chart i).map_source (hcsrc i (hq z hz).1))
      fun z hz => ⟨(hq z hz).1.1, by
        have h0 : φ (F z) = 0 := (hFT hz).1.2
        rw [← (hq z hz).2, hφ i _ (hq z hz).1] at h0
        exact sub_eq_zero.1 h0⟩
    have hGc : ∀ z, G z ∈ cyl i := fun z => by
      refine ⟨(hG1 z).1, mem_ball_zero_iff.2 (abs_lt_of_sq_lt_sq ?_ (D.height_pos i).le)⟩
      rw [(hG1 z).2]
      exact (sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg _)
        (hu (mem_ball_zero_iff.1 (hG1 z).1).le)).2.2.1
    refine ⟨fun z => D.chart i (G z), (D.chart i).continuousOn.comp hG fun z _ => hcsrc i (hGc z),
      fun z _ => ⟨⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ (hGc z)⟩,
        .inr (hgraph i _ (hGc z) (hG1 z).2)⟩,
        (hφ i _ (hGc z)).trans (sub_eq_zero.2 (hG1 z).2)⟩, fun z hz => ?_⟩
    show D.chart i (G z) = F z
    rw [hG2 hz]
    exact (hq z hz).2
  have hBC : BallsIn B := (ballsIn_iUnion (fun i => ballsIn_cylinder
    (D.isMeridianChart i).contMDiffOn (D.isMeridianChart i).contMDiffOn_symm hR (D.height_pos i)
      (hcsrc i)) hCo hCd).mono inter_subset_left
  refine boundsSmoothBallIn_of_cut (φ := φ) (A := A) (B := B) (V := V) (hA.union hV) hA hB hV
    (disjoint_left.2 fun x hx hx' => hx.2 (hmemK x hx'.1 (le_of_lt hx'.2)))
    (hφsm.mono inter_subset_left) ?_ ?_ (fun x hx => ⟨fun h => ?_, fun h => ?_⟩)
    (fun x hx => ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩) isOpen_univ (hfill _) (hfill _)
    (hband.mono sdiff_subset) hBC hZ (fun x hx => hsub x (hZη hx).1 (hZη hx).2) (subset_univ _)
  · intro x hx h0 hd
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx.1
    rw [hφ i p hp] at h0
    have hne : p.2 ≠ 0 := fun h2 => by
      have hpos := (sqHeight_spec (D.height_pos i) hβ1 (sq_nonneg ‖p.1‖)
        (hu (mem_ball_zero_iff.1 hp.1).le)).2.1
      simp only [ψ, h2] at h0
      linarith
    have hd' : fderiv ℝ (ψ i) p = 0 := by
      by_contra hne'
      refine mfderiv_comp_ne_zero (e := (D.chart i).symm) (f := ψ i) (g := φ)
        (D.isMeridianChart i).contMDiffOn_symm (D.isMeridianChart i).contMDiffOn
        ((D.chart i).map_source (hcsrc i hp)) (hev i p hp) ?_ ?_ hd <;>
        rw [(D.chart i).left_inv (hcsrc i hp)]
      · exact ((hψc i p (hcylcc i hp)).differentiableAt (by simp)).mdifferentiableAt
      · rwa [mfderiv_eq_fderiv]
    have hline : HasDerivAt (fun t : ℝ => ψ i (p.1, t)) (2 * p.2) p.2 := by
      simpa [ψ] using ((hasDerivAt_id' p.2).pow 2).sub_const
        (sqHeight (D.height i) β (‖p.1‖ ^ 2))
    have hcomp := ((hψc i p (hcylcc i hp)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl
    rw [hd'] at hcomp
    exact mul_ne_zero two_ne_zero hne (hline.unique hcomp)
  · ext x
    constructor
    · rintro (hx | hx)
      · exact .inl (.inl hx)
      · rcases lt_trichotomy (φ x) 0 with h1 | h1 | h1
        exacts [.inl (.inr ⟨hx.1, h1⟩), .inr ⟨hx, h1⟩,
          .inl (.inl ⟨hx.2.resolve_left h1.not_gt, hnotK x hx.1 h1⟩)]
    · rintro ((hx | hx) | hx)
      exacts [.inl hx, .inr ⟨hx.1, .inl hx.2⟩, .inr hx.1]
  · exact not_le.1 fun h0 => h.2 (hmemK x hx.1 h0)
  · exact ⟨hx.2.resolve_left h.not_gt, hnotK x hx.1 h⟩

end CassonGordon
