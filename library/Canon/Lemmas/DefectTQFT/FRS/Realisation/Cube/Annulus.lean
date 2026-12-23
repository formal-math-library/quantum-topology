/-
A closed set of the plane crossing a circle along smooth rays, in a thin ring outside the circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.LocallyFinite

/-!
# The ring outside a circle that is crossed cleanly

A closed set whose points on a circle are apices of stars of two rays, one going out and one going
in, consists in a thin ring outside the circle of arcs going from one circle to the other.  Joining
the ring to the closed disc changes no linking.

## Main results

* `DefectTQFT.FRS.exists_ring`: the ring.
* `DefectTQFT.FRS.IsRingRetraction.linked_outer_iff`,
  `DefectTQFT.FRS.IsRingRetraction.exists_linked_outer`: linking in the larger
  disc.
-/

open Set Filter Metric Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir polar rays)

/-- The derivative of a ray with angle `θ`. -/
theorem exists_outward_ray {c p : Plane} {θ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hθ : ContDiffOn ℝ ∞ θ (Icc 0 R)) (hout : 0 < ⟪dir (θ 0), p - c⟫) :
    ∃ η ∈ Ioc 0 R, StrictMonoOn (fun s => dist (polar p s (θ s)) c) (Icc 0 η) ∧
      ∀ s ∈ Ioo 0 η, (∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ (fun u => polar p u (θ u)) u) ∧
        0 < ⟪deriv (fun u => polar p u (θ u)) s, polar p s (θ s) - c⟫ := by
  set γ : ℝ → Plane := fun u => polar p u (θ u) with hγ
  have hdir : ContDiff ℝ ∞ dir := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hγs : ContDiffOn ℝ ∞ γ (Icc 0 R) :=
    contDiffOn_const.add (contDiffOn_id.smul (hdir.comp_contDiffOn hθ))
  have huniq := uniqueDiffOn_Icc hR
  have h0 : derivWithin γ (Icc 0 R) 0 = dir (θ 0) := by
    have h := ((hdir.comp_contDiffOn hθ).differentiableOn (by simp) 0
      (left_mem_Icc.2 hR.le)).hasDerivWithinAt
    have := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 R)).fun_smul h).const_add p
    exact (this.congr_deriv (by simp)).derivWithin (huniq 0 (left_mem_Icc.2 hR.le))
  have hcont : ContinuousWithinAt (fun s => ⟪derivWithin γ (Icc 0 R) s, γ s - c⟫) (Icc 0 R) 0 :=
    ((hγs.continuousOn_derivWithin huniq (by simp)).inner
      (hγs.continuousOn.sub continuousOn_const)) 0 (left_mem_Icc.2 hR.le)
  have hpos : ∀ᶠ s in 𝓝[≥] (0 : ℝ), 0 < ⟪derivWithin γ (Icc 0 R) s, γ s - c⟫ := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hR]
    refine continuousWithinAt_const.eventually_lt hcont ?_
    show 0 < ⟪derivWithin γ (Icc 0 R) 0, γ 0 - c⟫
    rwa [h0, show γ 0 = p by simp [hγ]]
  obtain ⟨η, hη, hηpos⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hpos
  have hsmall : 0 < min η R := lt_min hη hR
  have hd : ∀ s ∈ Ioo (0 : ℝ) (min η R), HasDerivAt (fun u => ‖γ u - c‖ ^ 2)
      (2 * ⟪γ s - c, deriv γ s⟫) s ∧ 0 < ⟪deriv γ s, γ s - c⟫ ∧
        ∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ γ u := fun s hs => by
    have hsR : s ∈ Ioo 0 R := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ γ u := by
      filter_upwards [isOpen_Ioo.mem_nhds hsR] with u hu
      exact hγs.contDiffAt (Icc_mem_nhds hu.1 hu.2)
    refine ⟨((hev.self_of_nhds.differentiableAt (by simp)).hasDerivAt.sub_const c).norm_sq,
      ?_, hev⟩
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hsR.1 hsR.2)]
    exact hηpos ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  refine ⟨min η R, ⟨hsmall, min_le_right _ _⟩, ?_, fun s hs => ⟨(hd s hs).2.2, (hd s hs).2.1⟩⟩
  have hmono : StrictMonoOn (fun u => ‖γ u - c‖ ^ 2) (Icc 0 (min η R)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s => 2 * ⟪γ s - c, deriv γ s⟫)
      (convex_Icc _ _)
      (((hγs.continuousOn.mono (Icc_subset_Icc_right (min_le_right _ _))).sub
        continuousOn_const).norm.pow 2) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hd s hs).1.hasDerivWithinAt
    · rw [interior_Icc] at hs
      rw [real_inner_comm]
      exact mul_pos two_pos (hd s hs).2.1
  exact fun a ha b hb hab => (pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simpa only [dist_eq_norm, hγ] using hmono ha hb hab)

/-- An inward ray stays inside. -/
theorem eventually_inward_ray {c p : Plane} {θ : ℝ → ℝ} {r : ℝ} (hθ : Continuous θ)
    (hp : dist p c = r) (hin : ⟪dir (θ 0), p - c⟫ < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (polar p s (θ s)) c < r := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), s + 2 * ⟪dir (θ s), p - c⟫ < 0 := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_))
    linarith
  filter_upwards [h, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  have e : ‖polar p s (θ s) - c‖ ^ 2 = r ^ 2 + s * (s + 2 * ⟪dir (θ s), p - c⟫) := by
    rw [show polar p s (θ s) - c = s • dir (θ s) + (p - c) by simp [polar]; abel,
      norm_add_sq_real, norm_smul, Net.norm_dir, inner_smul_left, ← hp, dist_eq_norm,
      Real.norm_eq_abs, mul_one, sq_abs, RCLike.conj_to_real]
    ring
  rw [dist_eq_norm]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (hp ▸ dist_nonneg) two_ne_zero).1 ?_
  rw [e]
  have := mul_neg_of_pos_of_neg hs0 hs
  linarith

variable {c : Plane} {r : ℝ} {G : Set Plane}

/-- The part of `G` in the ring from the circle of radius `r` to that of radius `r₁`. -/
def ring (G : Set Plane) (c : Plane) (r r₁ : ℝ) : Set Plane :=
  G ∩ (closedBall c r₁ \ ball c r)

/-- The ring of arcs outside a circle that is crossed cleanly. -/
theorem exists_ring (hG : IsClosed G) (hfin : (G ∩ sphere c r).Finite)
    (hstar : ∀ p ∈ G ∩ sphere c r, ∃ (θ : Fin 2 → ℝ → ℝ) (R : ℝ), 0 < R ∧
      (∀ j, Continuous (θ j)) ∧ (∀ j, ContDiffOn ℝ ∞ (θ j) (Icc 0 R)) ∧
      G ∩ closedBall p R = rays p θ R ∧
      0 < ⟪dir (θ 0 0), p - c⟫ ∧ ⟪dir (θ 1 0), p - c⟫ < 0)
    {R : ℝ} (hR : r < R) :
    ∃ r₁ ∈ Ioo r R, ∃ ρ : Plane → Plane, (G ∩ sphere c r₁).Finite ∧
      (∀ p ∈ G ∩ sphere c r₁, ∃ γ : ℝ → Plane, γ 0 = p ∧
        (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧ 0 < ⟪deriv γ 0, p - c⟫ ∧
        ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z) ∧
      ContinuousOn ρ (ring G c r r₁) ∧
      (∀ z ∈ ring G c r r₁, ρ z ∈ G ∩ sphere c r ∧
        ρ z ∈ connectedComponentIn (ring G c r r₁) z) ∧
      (∀ p ∈ G ∩ sphere c r, ρ p = p ∧
        ∃ e ∈ G ∩ sphere c r₁, ρ e = p ∧ e ∈ connectedComponentIn (ring G c r r₁) p) ∧
      ∀ z ∈ ring G c r r₁, dist z c < r₁ →
        ρ z ∈ connectedComponentIn (ring G c r r₁ ∩ ball c r₁) z := by
  classical
  set P := hfin.toFinset with hP
  have hPmem : ∀ p, p ∈ P ↔ p ∈ G ∩ sphere c r := fun p => hfin.mem_toFinset
  choose! θ Rd hRd hθc hθs hθG hout hin using hstar
  -- a radius good for all points
  have hgood : ∀ p ∈ P, ∀ᶠ η in 𝓝[>] (0 : ℝ), η < Rd p ∧
      StrictMonoOn (fun s => dist (polar p s (θ p 0 s)) c) (Icc 0 η) ∧
      (∀ s ∈ Ioo 0 η, (∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ (fun u => polar p u (θ p 0 u)) u) ∧
        0 < ⟪deriv (fun u => polar p u (θ p 0 u)) s, polar p s (θ p 0 s) - c⟫) ∧
      (∀ s ∈ Ioc 0 η, dist (polar p s (θ p 1 s)) c < r) ∧
      ∀ q ∈ P, q ≠ p → 2 * η < dist p q := by
    intro p hp
    have hp' := (hPmem p).1 hp
    obtain ⟨η₁, hη₁, hmono, hd⟩ := exists_outward_ray (hRd p hp') (hθs p hp' 0) (hout p hp')
    obtain ⟨η₂, hη₂, hin2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (eventually_inward_ray (hθc p hp' 1) (mem_sphere.1 hp'.2) (hin p hp'))
    have hsep : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q ∈ P, q ≠ p → 2 * η < dist p q := by
      refine (eventually_all_finset P).2 fun q _ => ?_
      by_cases hq : q = p
      · exact Eventually.of_forall fun _ h => absurd hq h
      · refine (eventually_nhdsWithin_of_eventually_nhds
          ((continuous_const_mul (2 : ℝ)).continuousAt.eventually_lt continuousAt_const ?_)).mono
          fun _ h _ => h
        simpa using Ne.symm hq
    filter_upwards [Ioo_mem_nhdsGT (lt_min hη₁.1 hη₂), hsep] with η hη hs
    have h1 : η ≤ η₁ := hη.2.le.trans (min_le_left _ _)
    exact ⟨hη.2.trans_le ((min_le_left _ _).trans hη₁.2), hmono.mono (Icc_subset_Icc_right h1),
      fun s hs => hd s ⟨hs.1, hs.2.trans_le h1⟩,
      fun s hs => hin2 ⟨hs.1, hs.2.trans (hη.2.le.trans (min_le_right _ _))⟩, hs⟩
  obtain ⟨η, hη, hη0⟩ := (((eventually_all_finset P).2 hgood).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set γ : Plane → ℝ → Plane := fun p s => polar p s (θ p 0 s) with hγ
  have hγ0 : ∀ p, γ p 0 = p := fun p => by simp [hγ]
  have hγd : ∀ p s, 0 ≤ s → dist (γ p s) p = s := fun p s hs => by
    rw [hγ, Net.dist_polar, abs_of_nonneg hs]
  have hγc : ∀ p ∈ P, Continuous (γ p) := fun p hp =>
    Net.continuous_polar _ continuous_id (hθc p ((hPmem p).1 hp) 0)
  -- near a point of the circle, outside the open disc
  have hnear : ∀ p ∈ P, ∀ z ∈ G, dist z p ≤ η → r ≤ dist z c → γ p (dist z p) = z := by
    intro p hp z hz hd hzr
    obtain ⟨hηR, -, -, hin', -⟩ := hη p hp
    have hmem : z ∈ rays p (θ p) (Rd p) := by
      rw [← hθG p ((hPmem p).1 hp)]
      exact ⟨hz, mem_closedBall.2 (hd.trans hηR.le)⟩
    simp only [rays, mem_insert_iff, mem_iUnion, mem_image] at hmem
    rcases hmem with rfl | ⟨j, s, hs, rfl⟩
    · rw [dist_self, hγ0]
    · rw [Net.dist_polar, abs_of_nonneg hs.1] at hd ⊢
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp [hγ]
      · fin_cases j
        · rfl
        · exact absurd (hin' s ⟨hs0, hd⟩) hzr.not_gt
  have hγG : ∀ p ∈ P, ∀ s ∈ Icc 0 η, γ p s ∈ G := fun p hp s hs => by
    have : γ p s ∈ rays p (θ p) (Rd p) :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨0, s, ⟨hs.1, hs.2.trans (hη p hp).1.le⟩, rfl⟩)
    rw [← hθG p ((hPmem p).1 hp)] at this
    exact this.1
  -- the radius of the ring
  have hK : IsCompact ((G ∩ closedBall c R ∩ (ball c r)ᶜ) \ ⋃ p ∈ P, ball p η) :=
    (((isCompact_closedBall c R).inter_left hG).inter_right
      isOpen_ball.isClosed_compl).diff (isOpen_biUnion fun p _ => isOpen_ball)
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ > 0,
      ∀ z ∈ (G ∩ closedBall c R ∩ (ball c r)ᶜ) \ ⋃ p ∈ P, ball p η, r + δ ≤ dist z c := by
    rcases ((G ∩ closedBall c R ∩ (ball c r)ᶜ) \ ⋃ p ∈ P, ball p η).eq_empty_or_nonempty with
      he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
        (f := fun z => dist z c) (continuous_id.dist continuous_const).continuousOn
      have hle : r ≤ dist z₀ c := le_of_not_gt fun h => hz₀.1.2 (mem_ball.2 h)
      have hne' : r ≠ dist z₀ c := fun h => hz₀.2 (mem_biUnion ((hPmem z₀).2
        ⟨hz₀.1.1.1, mem_sphere.2 h.symm⟩) (mem_ball_self hη0))
      refine ⟨dist z₀ c - r, sub_pos.2 (lt_of_le_of_ne hle hne'), fun z hz => ?_⟩
      rw [add_sub_cancel]
      exact hmin hz
  obtain ⟨r₁, hr₁, hr₁R, hr₁δ, hr₁η⟩ : ∃ r₁, r < r₁ ∧ r₁ < R ∧ r₁ < r + δ ∧
      ∀ p ∈ P, r₁ < dist (γ p η) c := by
    have hev : ∀ᶠ r₁ in 𝓝[>] r, r₁ < R ∧ r₁ < r + δ ∧ ∀ p ∈ P, r₁ < dist (γ p η) c := by
      refine eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hR).and
        ((eventually_lt_nhds (by linarith)).and
          ((eventually_all_finset P).2 fun p hp => eventually_lt_nhds ?_)))
      have := (hη p hp).2.1 (left_mem_Icc.2 hη0.le) (right_mem_Icc.2 hη0.le) hη0
      dsimp only at this
      rwa [show dist (polar p 0 (θ p 0 0)) c = r by
        simpa using mem_sphere.1 ((hPmem p).1 hp).2] at this
    obtain ⟨r₁, h1, h2⟩ := (hev.and (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r)).exists
    exact ⟨r₁, h2, h1⟩
  -- the ring
  set A : Plane → Set Plane := fun p => ring G c r r₁ ∩ closedBall p η with hA
  have hAc : ∀ p, IsClosed (A p) := fun p =>
    (hG.inter (isClosed_closedBall.sdiff isOpen_ball)).inter isClosed_closedBall
  have hcover : ∀ z ∈ ring G c r r₁, ∃ p ∈ P, z ∈ A p ∧ dist z p < η := by
    intro z hz
    obtain ⟨hzG, hz1, hz2⟩ := hz
    have : z ∈ ⋃ p ∈ P, ball p η := by
      by_contra hcon
      have := hKδ z ⟨⟨⟨hzG, closedBall_subset_closedBall hr₁R.le hz1⟩, hz2⟩, hcon⟩
      linarith [mem_closedBall.1 hz1]
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 this
    exact ⟨p, hp, ⟨⟨hzG, hz1, hz2⟩, ball_subset_closedBall hzp⟩, hzp⟩
  have hAdisj : ∀ p ∈ P, ∀ q ∈ P, ∀ z, z ∈ A p → z ∈ A q → p = q := by
    intro p hp q hq z hzp hzq
    by_contra hpq
    have := (hη p hp).2.2.2.2 q hq (Ne.symm hpq)
    have := mem_closedBall.1 hzp.2
    have := mem_closedBall.1 hzq.2
    linarith [dist_triangle p z q, dist_comm z p]
  have hAp : ∀ p ∈ P, p ∈ A p := fun p hp => by
    have hp' := (hPmem p).1 hp
    exact ⟨⟨hp'.1, mem_closedBall.2 ((mem_sphere.1 hp'.2).le.trans hr₁.le),
      fun h => (mem_sphere.1 hp'.2).not_lt (mem_ball.1 h)⟩, mem_closedBall_self hη0.le⟩
  -- each piece is an arc from circle to circle
  have harc : ∀ p ∈ P, IsPreconnected (A p) ∧ IsPreconnected (A p ∩ ball c r₁) ∧
      ∃ s ∈ Ioo 0 η, dist (γ p s) c = r₁ := by
    intro p hp
    obtain ⟨-, hmono, -, -, -⟩ := hη p hp
    have hmono' : StrictMonoOn (fun s => dist (γ p s) c) (Icc 0 η) := hmono
    have hd0 : dist (γ p 0) c = r := by rw [hγ0, mem_sphere.1 ((hPmem p).1 hp).2]
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Ioo hη0.le
      (((hγc p hp).dist continuous_const).continuousOn)
      (show r₁ ∈ Ioo (dist (γ p 0) c) (dist (γ p η) c) by
        rw [hd0]; exact ⟨hr₁, hr₁η p hp⟩)
    have this : A p = γ p '' Icc 0 s := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · have hd : dist z p ≤ η := hz.2
        have hzr : r ≤ dist z c := le_of_not_gt fun h => hz.1.2.2 (mem_ball.2 h)
        have he := hnear p hp z hz.1.1 hd hzr
        refine ⟨dist z p, ⟨dist_nonneg, le_of_not_gt fun h => ?_⟩, he⟩
        have := hmono' ⟨hs.1.le, hs.2.le⟩ ⟨dist_nonneg, hd⟩ h
        simp only [he, hsr] at this
        exact absurd (mem_closedBall.1 hz.1.2.1) this.not_ge
      · rintro _ ⟨u, hu, rfl⟩
        have hu' : u ∈ Icc 0 η := ⟨hu.1, hu.2.trans hs.2.le⟩
        refine ⟨⟨hγG p hp u hu', mem_closedBall.2 ?_, fun h => ?_⟩,
          mem_closedBall.2 ((hγd p u hu.1).le.trans hu'.2)⟩
        · exact hsr ▸ hmono'.monotoneOn hu' ⟨hs.1.le, hs.2.le⟩ hu.2
        · exact (hd0 ▸ hmono'.monotoneOn (left_mem_Icc.2 hη0.le) hu' hu.1).not_gt (mem_ball.1 h)
    refine ⟨this ▸ isPreconnected_Icc.image _ (hγc p hp).continuousOn, ?_, s, hs, hsr⟩
    have hopen : A p ∩ ball c r₁ = γ p '' Ico 0 s := by
      rw [this, ← Set.image_inter_preimage]
      refine congrArg (γ p '' ·) (Set.ext fun u => ⟨fun h => ⟨h.1.1, ?_⟩, fun h => ⟨⟨h.1, h.2.le⟩,
        mem_ball.2 ?_⟩⟩)
      · refine lt_of_le_of_ne h.1.2 fun e => ?_
        exact (mem_ball.1 h.2).ne (e ▸ hsr)
      · exact hsr ▸ hmono' ⟨h.1, h.2.le.trans hs.2.le⟩ ⟨hs.1.le, hs.2.le⟩ h.2
    rw [hopen]
    exact isPreconnected_Ico.image _ (hγc p hp).continuousOn
  -- the retraction
  set ρ : Plane → Plane := fun z => if h : ∃ p ∈ P, z ∈ A p then h.choose else c with hρ
  have hρeq : ∀ p ∈ P, ∀ z ∈ A p, ρ z = p := fun p hp z hz => by
    have h : ∃ q ∈ P, z ∈ A q := ⟨p, hp, hz⟩
    rw [hρ]
    simp only [dif_pos h]
    exact hAdisj _ h.choose_spec.1 p hp z h.choose_spec.2 hz
  refine ⟨r₁, ⟨hr₁, hr₁R⟩, ρ, ?_, ?_, ?_, fun z hz => ?_, fun p hp => ?_, fun z hz hlt => ?_⟩
  · refine ((P.finite_toSet.biUnion fun p hp => Set.Subsingleton.finite
      (s := A p ∩ sphere c r₁) ?_)).subset fun z hz => ?_
    · rintro z ⟨hz, hzr⟩ w ⟨hw, hwr⟩
      have hz' := hnear p hp z hz.1.1 hz.2 (le_of_not_gt fun h => hz.1.2.2 (mem_ball.2 h))
      have hw' := hnear p hp w hw.1.1 hw.2 (le_of_not_gt fun h => hw.1.2.2 (mem_ball.2 h))
      rw [← hz', ← hw', (hη p hp).2.1.injOn ⟨dist_nonneg, hz.2⟩ ⟨dist_nonneg, hw.2⟩
        (show dist (γ p (dist z p)) c = dist (γ p (dist w p)) c by
          rw [hz', hw', mem_sphere.1 hzr, mem_sphere.1 hwr])]
    · obtain ⟨p, hp, hzA, -⟩ := hcover z ⟨hz.1, sphere_subset_closedBall hz.2,
        fun h => (hr₁.trans_eq (mem_sphere.1 hz.2).symm).not_gt (mem_ball.1 h)⟩
      exact mem_biUnion hp ⟨hzA, hz.2⟩
  · intro z hz
    obtain ⟨p, hp, hzA, hlt⟩ := hcover z ⟨hz.1, sphere_subset_closedBall hz.2,
      fun h => (hr₁.trans_eq (mem_sphere.1 hz.2).symm).not_gt (mem_ball.1 h)⟩
    have hzr : r < dist z c := hr₁.trans_eq (mem_sphere.1 hz.2).symm
    have he := hnear p hp z hz.1 hlt.le hzr.le
    have hs0 : 0 < dist z p := dist_pos.2 fun h => by
      rw [h, mem_sphere.1 ((hPmem p).1 hp).2] at hzr
      exact hzr.false
    obtain ⟨hsm, hpos⟩ := (hη p hp).2.2.1 _ ⟨hs0, hlt⟩
    refine ⟨fun t => γ p (t + dist z p), by simp [he], ?_, ?_,
      min (dist z p) (η - dist z p), lt_min hs0 (sub_pos.2 hlt), fun ε hε => ?_⟩
    · have hc : Tendsto (fun t : ℝ => t + dist z p) (𝓝 0) (𝓝 (dist z p)) := by
        simpa using (continuous_add_const (dist z p)).tendsto 0
      filter_upwards [hc.eventually hsm] with t ht
      exact ContDiffAt.comp (g := γ p) (f := fun t => t + dist z p) t ht
        (contDiffAt_id.add contDiffAt_const)
    · rw [deriv_comp_add_const, zero_add]
      simp only [hγ] at he hpos ⊢
      rwa [he] at hpos
    · have hdp : ContinuousAt (fun w : Plane => dist w p) z := by fun_prop
      have hdc : ContinuousAt (fun w : Plane => dist w c) z := by fun_prop
      filter_upwards [hdc.eventually (eventually_ge_nhds hzr),
        hdp.eventually (eventually_le_nhds hlt),
        hdp.preimage_mem_nhds (ball_mem_nhds _ hε.1)] with w hwr hwη hwε
      constructor
      · intro hw
        exact ⟨dist w p - dist z p, by simpa [Real.dist_eq] using hwε,
          by rw [sub_add_cancel]; exact hnear p hp w hw hwη hwr⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
        have := hε.2.trans_le (min_le_left _ _)
        have := hε.2.trans_le (min_le_right _ _)
        exact hγG p hp _ ⟨by linarith, by linarith⟩
  · have : ring G c r r₁ = ⋃ p : P, A p := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun p => inter_subset_left)
      obtain ⟨p, hp, hzA, -⟩ := hcover z hz
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hzA⟩
    rw [this]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun p => hAc p) fun p => ?_
    exact continuousOn_const.congr fun z hz => hρeq p p.2 z hz
  · obtain ⟨p, hp, hzA, -⟩ := hcover z hz
    rw [hρeq p hp z hzA]
    exact ⟨(hPmem p).1 hp, (harc p hp).1.subset_connectedComponentIn hzA inter_subset_left
      (hAp p hp)⟩
  · have hp' := (hPmem p).2 hp
    refine ⟨hρeq p hp' p (hAp p hp'), ?_⟩
    obtain ⟨hpre, -, s, hs, hsr⟩ := harc p hp'
    have hA' : γ p s ∈ A p := ⟨⟨hγG p hp' s ⟨hs.1.le, hs.2.le⟩, mem_closedBall.2 hsr.le,
      fun h => (hr₁.trans_eq hsr.symm).not_gt (mem_ball.1 h)⟩,
      mem_closedBall.2 ((hγd p s hs.1.le).le.trans hs.2.le)⟩
    exact ⟨γ p s, ⟨hA'.1.1, mem_sphere.2 hsr⟩, hρeq p hp' _ hA',
      hpre.subset_connectedComponentIn (hAp p hp') inter_subset_left hA'⟩
  · obtain ⟨p, hp, hzA, -⟩ := hcover z hz
    rw [hρeq p hp z hzA]
    exact (harc p hp).2.1.subset_connectedComponentIn ⟨hzA, mem_ball.2 hlt⟩
      (inter_subset_inter_left _ inter_subset_left) ⟨hAp p hp,
        mem_ball.2 ((mem_sphere.1 ((hPmem p).1 hp).2).trans_lt hr₁)⟩

/-- The facts of `exists_ring` which concern linking. -/
structure IsRingRetraction (G : Set Plane) (c : Plane) (r r₁ : ℝ) (ρ : Plane → Plane) : Prop where
  le : r ≤ r₁
  continuousOn : ContinuousOn ρ (ring G c r r₁)
  mem : ∀ z ∈ ring G c r r₁, ρ z ∈ G ∩ sphere c r ∧ ρ z ∈ connectedComponentIn (ring G c r r₁) z
  apply_rim : ∀ p ∈ G ∩ sphere c r, ρ p = p ∧
    ∃ e ∈ G ∩ sphere c r₁, ρ e = p ∧ e ∈ connectedComponentIn (ring G c r r₁) p

variable {H : Set Plane} {r₁ : ℝ} {ρ : Plane → Plane}

theorem ring_subset_of_agree (hHG : H \ ball c r = G \ ball c r) :
    ring G c r r₁ ⊆ H ∩ closedBall c r₁ := fun z hz =>
  ⟨((Set.ext_iff.1 hHG z).2 ⟨hz.1, hz.2.2⟩).1, hz.2.1⟩

/-- A point of the larger disc is linked to the larger circle. -/
theorem IsRingRetraction.exists_linked_outer (h : IsRingRetraction G c r r₁ ρ)
    (hHG : H \ ball c r = G \ ball c r)
    (hlink : ∀ x ∈ H ∩ closedBall c r,
      ∃ p ∈ H ∩ sphere c r, p ∈ connectedComponentIn (H ∩ closedBall c r) x)
    {x : Plane} (hx : x ∈ H ∩ closedBall c r₁) :
    ∃ e ∈ H ∩ sphere c r₁, e ∈ connectedComponentIn (H ∩ closedBall c r₁) x := by
  obtain ⟨p, hp, hxp⟩ : ∃ p ∈ G ∩ sphere c r, p ∈ connectedComponentIn (H ∩ closedBall c r₁) x := by
    by_cases hxr : x ∈ closedBall c r
    · obtain ⟨p, hp, hxp⟩ := hlink x ⟨hx.1, hxr⟩
      refine ⟨p, ⟨((Set.ext_iff.1 hHG p).1 ⟨hp.1, fun hb => ?_⟩).1, hp.2⟩,
        connectedComponentIn_mono x (inter_subset_inter_right _
          (closedBall_subset_closedBall h.le)) hxp⟩
      exact (mem_sphere.1 hp.2).not_lt (mem_ball.1 hb)
    · have hxball : x ∉ ball c r := fun hb => hxr (ball_subset_closedBall hb)
      have hxring : x ∈ ring G c r r₁ :=
        ⟨((Set.ext_iff.1 hHG x).1 ⟨hx.1, hxball⟩).1, hx.2, hxball⟩
      exact ⟨ρ x, (h.mem x hxring).1,
        connectedComponentIn_mono x (ring_subset_of_agree hHG) (h.mem x hxring).2⟩
  obtain ⟨-, e, he, -, hpe⟩ := h.apply_rim p hp
  refine ⟨e, ⟨(ring_subset_of_agree hHG (connectedComponentIn_subset _ _ hpe)).1, he.2⟩, ?_⟩
  rw [connectedComponentIn_eq hxp]
  exact connectedComponentIn_mono p (ring_subset_of_agree hHG) hpe

/-- Linking on the larger circle is linking of the points below on the smaller one. -/
theorem IsRingRetraction.linked_outer_iff (h : IsRingRetraction G c r r₁ ρ) (hH : IsClosed H)
    (hG : IsClosed G) (hHG : H \ ball c r = G \ ball c r) {e e' : Plane}
    (he : e ∈ G ∩ sphere c r₁) (he' : e' ∈ G ∩ sphere c r₁) :
    e' ∈ connectedComponentIn (H ∩ closedBall c r₁) e ↔
      ρ e' ∈ connectedComponentIn (H ∩ closedBall c r) (ρ e) := by
  have hering : ∀ {u}, u ∈ G ∩ sphere c r₁ → u ∈ ring G c r r₁ := fun {u} hu =>
    ⟨hu.1, sphere_subset_closedBall hu.2,
      fun hb => (h.le.trans_eq (mem_sphere.1 hu.2).symm).not_gt (mem_ball.1 hb)⟩
  have hsub := ring_subset_of_agree (r₁ := r₁) hHG
  constructor
  · intro hee'
    classical
    set F : Plane → Plane := fun z => if dist z c ≤ r then z else ρ z with hF
    have hFring : ∀ z ∈ ring G c r r₁, F z = ρ z := fun z hz => by
      by_cases hzr : dist z c ≤ r
      · rw [hF]
        simp only [if_pos hzr]
        exact (h.apply_rim z ⟨hz.1, mem_sphere.2 (hzr.antisymm
          (le_of_not_gt fun hb => hz.2.2 (mem_ball.2 hb)))⟩).1.symm
      · simp [hF, hzr]
    have hcover : H ∩ closedBall c r₁ ⊆ (H ∩ closedBall c r) ∪ ring G c r r₁ := fun z hz => by
      by_cases hzr : z ∈ closedBall c r
      · exact Or.inl ⟨hz.1, hzr⟩
      · have hzball : z ∉ ball c r := fun hb => hzr (ball_subset_closedBall hb)
        exact Or.inr ⟨((Set.ext_iff.1 hHG z).1 ⟨hz.1, hzball⟩).1, hz.2, hzball⟩
    have hFc : ContinuousOn F ((H ∩ closedBall c r) ∪ ring G c r r₁) :=
      (continuousOn_id.congr fun z hz => by simp [hF, mem_closedBall.1 hz.2]).union_of_isClosed
        (h.continuousOn.congr hFring) (hH.inter isClosed_closedBall)
        (hG.inter (isClosed_closedBall.sdiff isOpen_ball))
    have hmaps : MapsTo F (H ∩ closedBall c r₁) (H ∩ closedBall c r) := fun z hz => by
      rcases hcover hz with hz' | hz'
      · simpa [hF, mem_closedBall.1 hz'.2] using hz'
      · rw [hFring z hz']
        obtain ⟨hG', hS⟩ := (h.mem z hz').1
        exact ⟨((Set.ext_iff.1 hHG _).2 ⟨hG', fun hb =>
          (mem_sphere.1 hS).not_lt (mem_ball.1 hb)⟩).1, sphere_subset_closedBall hS⟩
    have hC := connectedComponentIn_subset (H ∩ closedBall c r₁) e
    rw [← hFring e (hering he), ← hFring e' (hering he')]
    exact (isPreconnected_connectedComponentIn.image F
      (hFc.mono (hC.trans hcover))).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn (hsub (hering he))))
      (hmaps.mono_left hC).image_subset (mem_image_of_mem F hee')
  · intro hρ
    have h1 := connectedComponentIn_mono e hsub (h.mem e (hering he)).2
    have h2 := connectedComponentIn_mono e' hsub (h.mem e' (hering he')).2
    have h3 := connectedComponentIn_mono (ρ e)
      (inter_subset_inter_right _ (closedBall_subset_closedBall h.le)) hρ
    rw [← connectedComponentIn_eq h1] at h3
    rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn (hsub (hering he'))

end DefectTQFT.FRS

end
