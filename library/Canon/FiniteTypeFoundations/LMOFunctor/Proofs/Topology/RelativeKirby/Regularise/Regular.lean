/-
Presentations with smooth immersed tubes that are straight at the ends.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Ends
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TangleMove
import Canon.Lemmas.FiniteTypeFoundations.Topology.RelativeKirby.FibreHomeomorph
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Regular presentations

After an isotopy with fixed ends a surgery presentation has tubes that are smooth immersions,
those of the circles on the closed discs of radius two, those of the arcs near the cores, and that
run straight into the cube with any small common speed.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsRegularPresentation`
* `FiniteTypeFoundations.RelativeKirby.exists_regular`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The tubes of `S` are soft tubes that give `B`; within `ρ` of the cores those of the arcs are
smooth immersions and run straight into the cube with the speed `c`, and those of the circles are
smooth immersions on the closed discs. -/
structure IsRegularPresentation (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f)
    (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (c ρ : ℝ) : Prop where
  soft : IsSoftTubes S B K J
  straight : IsStraightNear K c ρ ρ
  speed_pos : 0 < c
  radius_pos : 0 < ρ
  radius_le : ρ ≤ 1 / 2
  arc_immersed : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < ρ →
    ContDiffAt ℝ ∞ (K a) (t, w) ∧ Bijective (fderiv ℝ (K a) (t, w))
  circle_immersed : ∀ j t, ∀ w : ℂ, ‖w‖ ≤ 2 →
    ContDiffAt ℝ ∞ (J j) (t, w) ∧ Bijective (fderiv ℝ (J j) (t, w))

/-- Immersions along the cores are immersions near them, uniformly. -/
private theorem exists_radius {ι : Type*} [Finite ι] {F : ι → ℝ × ℂ → Space}
    (hF : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F i) p) ∧
      Bijective (fderiv ℝ (F i) (t, 0))) :
    ∃ r > 0, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r →
      ContDiffAt ℝ ∞ (F i) (t, w) ∧ Bijective (fderiv ℝ (F i) (t, w)) := by
  classical
  have hone : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r →
      ContDiffAt ℝ ∞ (F i) (t, w) ∧ Bijective (fderiv ℝ (F i) (t, w)) := fun i => by
    obtain ⟨U, hU, hAU, hgood⟩ := eventually_nhdsSet_iff_exists.1
      (show ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)}),
          ContDiffAt ℝ ∞ (F i) p ∧ Bijective (fderiv ℝ (F i) p) from
        eventually_nhdsSet_iff_forall.2 fun ⟨t, w⟩ ⟨ht, hw⟩ => by
          obtain rfl : w = 0 := hw
          exact (hF i t ht).1.and
            (eventually_bijective_fderiv (hF i t ht).1 (hF i t ht).2))
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hU hAU
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' t ht w hw
    exact hgood _ (huv ⟨hu ht, hrv (mem_ball_zero_iff.2 (hw.trans hr'.2))⟩)
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 hone).and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- Immersed tubes of circles are shrunk to tubes immersed on the closed discs. -/
private theorem exists_shrunk (h : IsSoftTubes S B K J)
    (hb : ∀ j t, Bijective (fderiv ℝ (J j) (t, 0))) :
    ∃ J' : Fin k → ℝ × ℂ → Space, IsSoftTubes S B K J' ∧ ∀ j t, ∀ w : ℂ, ‖w‖ ≤ 2 →
      ContDiffAt ℝ ∞ (J' j) (t, w) ∧ Bijective (fderiv ℝ (J' j) (t, w)) := by
  obtain ⟨r, hr, hgood⟩ := exists_radius (F := J) fun j t _ => ⟨(h.circle_core j t trivial).1, hb j t⟩
  set ε : ℝ := min (r / 4) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεr : ε ≤ r / 4 := min_le_left _ _
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hsmall : ∀ {w : ℂ}, ‖w‖ ≤ 2 → ‖ε • w‖ ≤ 2 ∧ ‖ε • w‖ < r ∧ ‖ε • w‖ < 2 := fun {w} hw => by
    have : ‖ε • w‖ ≤ 2 * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hw hε.le
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨φ, hφ, hφ1⟩ : ∃ φ : ℂ ≃ₜ ℂ, (∀ w, 2 ≤ ‖w‖ → φ w = w) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → φ w = ε • w := by
    have h1 : ε < 2 := by linarith
    have h0 : ∀ {ρ r : ℝ}, 0 < ρ → Jordan.radialProfile ρ r 2 0 = 0 := fun hρ => by
      rw [Jordan.radialProfile_of_le hρ.le, mul_zero]
    refine ⟨Schoenflies.radialHomeo 0 (Jordan.radialProfile 1 ε 2) (Jordan.radialProfile ε 1 2)
      (Jordan.continuous_radialProfile one_pos one_lt_two) (Jordan.continuous_radialProfile hε h1)
      (h0 one_pos) (h0 hε) (fun s hs => Jordan.radialProfile_nonneg one_pos one_lt_two hε h1 hs)
      (fun s hs => Jordan.radialProfile_nonneg hε h1 one_pos one_lt_two hs)
      (fun s _ => Jordan.radialProfile_radialProfile one_pos one_lt_two hε h1 s)
      (fun s _ => Jordan.radialProfile_radialProfile hε h1 one_pos one_lt_two s),
      fun w hw => ?_, fun w hw => ?_⟩
    · refine Schoenflies.radialFun_eq_self ?_
      rw [sub_zero]
      exact Jordan.radialProfile_of_ge one_lt_two hw
    · show Schoenflies.radialFun 0 (Jordan.radialProfile 1 ε 2) w = _
      rw [Schoenflies.radialFun, sub_zero, zero_add, Jordan.radialProfile_of_le hw, div_one]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hw0)]
  obtain ⟨H, hHJ, hHfix⟩ := exists_tubes_homeomorph h.circle_continuous
    (fun j t w hw => (h.circle_interior j t w hw).2) h.circle_injOn φ hφ
  have hH : ∀ x ∉ openCube, H x = x := fun x hx =>
    hHfix x fun j t w hw e => hx (e ▸ (h.circle_interior j t w hw).1)
  let lin : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℂ)
  let J' : Fin k → ℝ × ℂ → Space := fun j p => J j (lin p)
  have hJ' : ∀ j t w, J' j (t, w) = J j (t, ε • w) := fun j t w => rfl
  have heq : ∀ j t w, ‖w‖ ≤ 1 → H (J j (t, w)) = J' j (t, w) := fun j t w hw => by
    rw [hHJ j t w (by linarith), hφ1 w hw, hJ']
  have himm : ∀ j t, ∀ w : ℂ, ‖w‖ ≤ 2 →
      ContDiffAt ℝ ∞ (J' j) (t, w) ∧ Bijective (fderiv ℝ (J' j) (t, w)) := fun j t w hw => by
    have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨hs, hbij⟩ := hgood j _ hfr _ (hsmall hw).2.1
    have he : J j =ᶠ[𝓝 (t, ε • w)] fun p => J j (p + (-(⌊t⌋ : ℝ), 0)) := by
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        (show ((t, ε • w) : ℝ × ℂ) ∈ univ ×ˢ ball 0 2 from
          ⟨trivial, mem_ball_zero_iff.2 (hsmall hw).2.2⟩)] with p hp
      obtain ⟨p, v⟩ := p
      rw [Prod.mk_add_mk, add_zero, ← Int.cast_neg]
      exact (h.circle_periodic j p v (mem_ball_zero_iff.1 hp.2).le _).symm
    have hp : ((t, ε • w) : ℝ × ℂ) + (-(⌊t⌋ : ℝ), 0) = (Int.fract t, ε • w) := by
      simp [Int.fract, sub_eq_add_neg]
    have hs' : ContDiffAt ℝ ∞ (J j) (t, ε • w) :=
      ((hp.symm ▸ hs).comp (t, ε • w) (contDiff_id.add contDiff_const).contDiffAt
        ).congr_of_eventuallyEq he
    have hb' : Bijective (fderiv ℝ (J j) (t, ε • w)) := by
      rw [he.fderiv_eq, fderiv_comp_add_right, hp]
      exact hbij
    refine ⟨hs'.comp (t, w) lin.contDiff.contDiffAt, ?_⟩
    have h2 : HasFDerivAt (J' j) ((fderiv ℝ (J j) (t, ε • w)).comp lin) (t, w) :=
      (hs'.differentiableAt (by simp)).hasFDerivAt.comp (t, w) lin.hasFDerivAt
    rw [h2.fderiv]
    have hlin : Injective lin := fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 (smul_right_injective ℂ hε.ne' e2)
    exact hb'.comp ⟨hlin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := lin.toLinearMap) rfl).1 hlin⟩
  -- first the tubes moved, then the same solid tori with the shrunk tubes
  have hK : ∀ a, EqOn (K a) (H ∘ K a) (Icc 0 1 ×ˢ closedBall 0 2) := fun a p hp =>
    (hHfix _ fun j t w hw =>
      h.disjoint a j p.1 p.2 t w hp.1 (mem_closedBall_zero_iff.1 hp.2) hw).symm
  have hm : IsSoftTubes S B K (fun j => H ∘ J j) := by
    refine h.moved H hH h.width h.height hK (fun j => eqOn_refl _ _) h.arc_core fun j t _ => ?_
    obtain ⟨-, hcore, c, d, hc, hd⟩ := h.circle_core j t trivial
    have he : H ∘ J j =ᶠ[𝓝 (t, 0)] J' j := by
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        (show ((t, 0) : ℝ × ℂ) ∈ univ ×ˢ ball (0 : ℂ) 1 by simp)] with p hp
      exact heq j p.1 p.2 (mem_ball_zero_iff.1 hp.2).le
    refine ⟨?_, by rw [he.self_of_nhds, hJ', smul_zero, hcore], ε * c, ε * d, mul_pos hε hc, ?_⟩
    · filter_upwards [he.eventuallyEq_nhds, (isOpen_univ.prod isOpen_ball).mem_nhds
        (show ((t, 0) : ℝ × ℂ) ∈ univ ×ˢ ball (0 : ℂ) 2 by simp)] with p hp hp'
      exact (himm j p.1 p.2 (mem_ball_zero_iff.1 hp'.2).le).1.congr_of_eventuallyEq hp
    · have hd' : HasFDerivAt (J j) (fderiv ℝ (J j) (t, 0)) (lin (t, 0)) := by
        rw [show lin (t, 0) = ((t, 0) : ℝ × ℂ) by simp [lin]]
        exact ((h.circle_core j t trivial).1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (J' j) ((fderiv ℝ (J j) (t, 0)).comp lin) (t, 0) :=
        hd'.comp ((t, 0) : ℝ × ℂ) lin.hasFDerivAt
      rw [he.fderiv_eq, h2.fderiv]
      show fderiv ℝ (J j) (t, 0) (lin (0, 1)) = _
      rw [show lin ((0, 1) : ℝ × ℂ) = ε • ((0, 1) : ℝ × ℂ) by simp [lin], map_smul, hd, smul_add,
        smul_smul, smul_smul]
  have hext : cubeExterior J' = cubeExterior fun j => H ∘ J j := by
    simp only [cubeExterior]
    congr 1
    refine iUnion_congr fun j => image_congr fun p hp => ?_
    exact (heq j p.1 p.2 (le_of_lt (by simpa using hp))).symm
  have hcirc : ∀ j t, ∀ w : ℂ, ‖w‖ ≤ 2 → J' j (t, w) ∈ openCube ∧
      J' j (t + 1, w) = J' j (t, w) := fun j t w hw => by
    rw [hJ', hJ']
    exact h.circle_interior j t _ (hsmall hw).1
  refine ⟨J', ?_, himm⟩
  obtain ⟨hh, ν, h1, h2, h3, h4, h5, h6, h7⟩ := hm.filled
  let ι : C(cubeExterior J', cubeExterior fun j => H ∘ J j) :=
    ⟨fun q => ⟨q.1, hext.subset q.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hι : Function.Bijective ι := ⟨fun q q' e =>
    Subtype.ext (congrArg (fun x : cubeExterior (fun j => H ∘ J j) => (x : Space)) e),
    fun q => ⟨⟨q.1, hext.superset q.2⟩, rfl⟩⟩
  exact
    { width := h.width
      height := h.height
      arc_core := h.arc_core
      circle_core := fun j t ht => by
        obtain ⟨hs, hc, hd⟩ := hm.circle_core j t ht
        have he : J' j =ᶠ[𝓝 (t, 0)] H ∘ J j := by
          filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
            (show ((t, 0) : ℝ × ℂ) ∈ univ ×ˢ ball (0 : ℂ) 1 by simp)] with p hp
          exact (heq j p.1 p.2 (mem_ball_zero_iff.1 hp.2).le).symm
        refine ⟨?_, he.self_of_nhds.trans hc, by rw [he.fderiv_eq]; exact hd⟩
        filter_upwards [hs, he.eventuallyEq_nhds] with p hp hpe
        exact hp.congr_of_eventuallyEq hpe
      arc_continuous := h.arc_continuous
      circle_continuous := fun j => fun p hp =>
        (himm j p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)).1.continuousAt.continuousWithinAt
      arc_ends := h.arc_ends
      arc_interior := h.arc_interior
      circle_interior := hcirc
      arc_injOn := h.arc_injOn
      circle_injOn := fun p hp q hq e => by
        have := h.circle_injOn (x₁ := (p.1, p.2.1, ε • p.2.2)) (x₂ := (q.1, q.2.1, ε • q.2.2))
          ⟨hp.1, (hsmall hp.2).1⟩ ⟨hq.1, (hsmall hq.2).1⟩ e
        simp only [Prod.mk.injEq] at this
        exact Prod.ext this.1 (Prod.ext this.2.1 (smul_right_injective ℂ hε.ne' this.2.2))
      disjoint := fun a j t w t' w' ht hw hw' => h.disjoint a j t w t' _ ht hw (hsmall hw').1
      filled := ⟨hh.comp ι, ν, h1.comp hι.1, h2,
        by rw [ContinuousMap.coe_comp, range_comp, hι.2.range_eq, image_univ, h3],
        fun q j p e => h4 _ j p e, fun q q' e => h5 (ι q) q' e, fun q a p e => h6 (ι q) a p e,
        fun q j t θ e => h7 (ι q) j t θ
          (e.trans (heq j t _ (by rw [Circle.norm_coe])).symm)⟩ }

end IsSoftTubes

/-- **A surgery presentation in the box of width and height two is, after moves, regular with any
small speed.** -/
theorem exists_regular {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) (hw : S.width = 2) (hh : S.height = 2) :
    ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, ∃ (S₁ : FramedTangleB (g + f) k)
      (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (ρ : ℝ),
      Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k, S₁⟩ ∧ IsRegularPresentation S₁ B K J c ρ := by
  obtain ⟨K₀, J₀, hT, hF⟩ := hS
  obtain ⟨c₀, hc₀, hends⟩ := (IsSoftTubes.of_areTubesOf hw hh hT hF).exists_straight_ends
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨S₁, K₁, δ, hmv, h₁, hδ, hst⟩ := hends c hc
  have hst' : IsStraightNear K₁ c (min δ (1 / 4)) (min δ (1 / 4)) := fun a w t ht hw' =>
    hst a w t (ht.trans_le (min_le_left _ _)) (hw'.trans_le (min_le_left _ _))
  obtain ⟨K, J₁, h₂, hst₂, hKb, hJb⟩ := h₁.exists_immersed hst' hc.1
    (lt_min hδ (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
    (lt_min hδ (by norm_num)) ((min_le_right _ _).trans (by norm_num))
  obtain ⟨J, h₃, hJ⟩ := h₂.exists_shrunk hJb
  obtain ⟨r, hr, hK⟩ := exists_radius (F := K) fun a t ht => ⟨(h₂.arc_core a t ht).1, hKb a t ht⟩
  have hd : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  set ρ := min (min δ (1 / 4) / 2) r with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hd) hr
  exact ⟨S₁, K, J, ρ, .rel _ _ (.isotopy (fun _ => false) (by rwa [FramedTangleB.reverse_false])),
    { soft := h₃
      straight := fun a w t ht hw' => hst₂ a w t (ht.trans_le (min_le_left _ _))
        (hw'.trans_le ((min_le_left _ _).trans (by linarith)))
      speed_pos := hc.1
      radius_pos := hρ0
      radius_le := (min_le_left _ _).trans (by linarith [min_le_right δ (1 / 4)])
      arc_immersed := fun a t ht w hw' => hK a t ht w (hw'.trans_le (min_le_right _ _))
      circle_immersed := hJ }⟩

end FiniteTypeFoundations.RelativeKirby

end
