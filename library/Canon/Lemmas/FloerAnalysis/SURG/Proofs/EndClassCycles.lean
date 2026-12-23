/-
The first two pairs of a step are joined to waves.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassWindows
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.JoinedWaves

/-!
# The cycles of a step

The middle family of a step meets the winding family with one turn less on the left, and each of
its small waves, twice in every band: twice in the step along the wound longitude and at two
angles elsewhere.  Both are joined off the basepoint to the winding family with the middle family's
turns, over which the middle family is a wave.  So the differentials of both pairs vanish and the
tops are cycles.

## Main results

* `FloerAnalysis.Surgery.deriv_dipHeight_ne_zero`: the zeros of the dip are simple.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.paired_of_meet`: meeting twice.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_isJoinedToWaves`: the two pairs.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Surgery

open Isotopy (IsBandFamily bandCurve wave contDiff_wave periodic_wave)

/-- **The zeros of the dip are simple.** -/
theorem deriv_dipHeight_ne_zero {e θ : ℝ} (h : dipHeight e θ = 0) :
    deriv (dipHeight e) θ ≠ 0 := by
  obtain ⟨hψ, -, -⟩ := dipAngle_spec
  obtain ⟨s, hs⟩ := surjective_dipAngle (θ + 3 / 8 + e)
  have hθ : dipAngle s - 3 / 8 - e = θ := by rw [hs]; ring
  have hcos : Real.cos s = 0 := by
    have h' := dipHeight_dipAngle e s
    rw [hθ, h] at h'
    exact neg_eq_zero.1 ((mul_eq_zero.1 h'.symm).resolve_left (dipScale_pos _).ne')
  intro hd
  have hA : HasDerivAt (fun t => dipAngle t - 3 / 8 - e) (deriv dipAngle s) s :=
    (((hψ.differentiable (by simp)) s).hasDerivAt.sub_const _).sub_const _
  have h1 : HasDerivAt (fun t => dipHeight e (dipAngle t - 3 / 8 - e))
      (deriv (dipHeight e) θ * deriv dipAngle s) s :=
    (((contDiff_dipHeight e).differentiable (by simp)) θ).hasDerivAt.comp_of_eq s hA hθ.symm
  have hS : HasDerivAt (fun t => dipScale (dipAngle t))
      (deriv (fun t => dipScale (dipAngle t)) s) s :=
    (((dipScale_spec.2.comp hψ).differentiable (by simp)) s).hasDerivAt
  have he := h1.unique ((hS.mul (Real.hasDerivAt_cos s).neg).congr_of_eventuallyEq
    (Eventually.of_forall fun t => dipHeight_dipAngle e t))
  simp only [hd, zero_mul, Pi.neg_apply, hcos] at he
  have hsin : Real.sin s ≠ 0 := fun h0 => by simpa [h0, hcos] using Real.sin_sq_add_cos_sq s
  exact mul_ne_zero (dipScale_pos _).ne' hsin (by simpa using he.symm)

/-- The zeros of a non-zero wave are two angles on the circle. -/
theorem exists_two_zeros_wave {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ φ : ℝ, Circle.exp φ ≠ Circle.exp (φ + π) ∧
      ∀ t, wave v t = 0 ↔ Circle.exp t = Circle.exp φ ∨ Circle.exp t = Circle.exp (φ + π) := by
  obtain ⟨φ, hφ⟩ := Isotopy.exists_phase hv
  refine ⟨φ, fun h => ?_, fun t => (hφ t).trans ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have h2 : ((1 + 2 * k : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    have := (mul_eq_zero.1 h2).resolve_right Real.pi_ne_zero
    norm_cast at this
    omega
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact Or.inl (Circle.exp_eq_exp.2 ⟨l, by push_cast; ring⟩)
    · exact Or.inr (Circle.exp_eq_exp.2 ⟨l, by push_cast; ring⟩)
  · rintro (h | h) <;> obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    · exact ⟨2 * m, by push_cast; linarith⟩
    · exact ⟨2 * m + 1, by push_cast; linarith⟩

namespace WindingFrame.IsLongitudeBand

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S} (hL : F.IsLongitudeBand κ L) {a b a' b' : ℕ}
  {f f' : Fin d → ℝ → ℝ}

include hL

/-- **Meeting twice.**  Graphs over two winding families that agree, for every index, at exactly
two angles meet only there. -/
theorem paired_of_meet (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Periodic (f j) (2 * π))
    (hper' : ∀ j, Periodic (f' j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)
    (hsmall' : ∀ j s, |f' j s| < 1)
    (h : ∀ i, ∃ x y : Circle, x ≠ y ∧ ∀ z,
      F.graphFamily L a b f i z = F.graphFamily L a' b' f' i z ↔ z = x ∨ z = y) :
    (∀ i j, i ≠ j → Disjoint (range (F.graphFamily L a b f i))
      (range (F.graphFamily L a' b' f' j))) ∧
      ∀ i, (range (F.graphFamily L a b f i) ∩ range (F.graphFamily L a' b' f' i)).ncard = 2 := by
  refine ⟨fun i j hij => disjoint_left.2 fun p hi hj => ?_, fun i => ?_⟩
  · obtain ⟨u, rfl⟩ := hi
    obtain ⟨v, hv⟩ := hj
    exact hij (hL.eq_of_graphFamily_eq hper hper' hsmall hsmall' hv.symm).1
  obtain ⟨x, y, hxy, hz⟩ := h i
  have hinj : Injective (F.graphFamily L a b f i) :=
    (hL.isSmoothEmbedding_graphFamily hf hper hsmall i).isEmbedding.injective
  have hset : range (F.graphFamily L a b f i) ∩ range (F.graphFamily L a' b' f' i) =
      F.graphFamily L a b f i '' {x, y} := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, rfl⟩, v, hv⟩
      obtain ⟨-, rfl⟩ := hL.eq_of_graphFamily_eq hper hper' hsmall hsmall' hv.symm
      exact ⟨u, (hz u).1 hv.symm, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, rfl⟩, u, ((hz u).2 hu).symm⟩
  rw [hset, ncard_image_of_injective _ hinj, ncard_pair hxy]

/-- The dipped bands of small heights avoid `w`. -/
theorem exists_isBandFamily_dippedBand_wPoint :
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∀ (a b : ℕ) (e ψ : ℝ) {c : ℝ}, 0 < c → c ≤ c₀ →
      IsBandFamily {F.wPoint} (F.dippedBand L a b e ψ c) := by
  obtain ⟨c₀, hc₀, hband⟩ := hL.exists_isBandFamily_dippedBand
  obtain ⟨ζ, hζ, hw⟩ := hL.exists_pos_notMem_graphFamily
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    dipScale_spec.2.continuous.continuousOn
  have hscale : ∀ x, dipScale x ≤ C := fun x => by
    obtain ⟨y, hy, he⟩ := dipScale_spec.1.exists_mem_Ico₀ Real.two_pi_pos x
    rw [he]
    exact hC (mem_image_of_mem _ (Ico_subset_Icc_self hy))
  have hC0 : 0 < C := (dipScale_pos 0).trans_le (hscale 0)
  set m := min ζ 1 / C
  have hm : 0 < m := div_pos (lt_min hζ one_pos) hC0
  refine ⟨min c₀ m, ⟨lt_min hc₀.1 hm, (min_le_left _ _).trans hc₀.2⟩, fun a b e ψ c hc hcc => ?_⟩
  have hG := hband a b e ψ hc (hcc.trans (min_le_left _ _)) ∅ fun _ _ _ => notMem_empty _
  refine ⟨hG.isBand, hG.eq_of_apply_eq, fun j p hp hpw => ?_⟩
  have hw14 : |((F.s₀, -(1 / 4)) : ℝ × ℝ).2| < 1 := by norm_num
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [dippedBand, update_self, dipBand, mem_singleton_iff] at hpw
    set r := c * dipScale (dipAngle p.1) * p.2
    have hr : |r| < min ζ 1 := by
      have h1 : c * dipScale (dipAngle p.1) ≤ min ζ 1 :=
        (mul_le_mul (hcc.trans (min_le_right _ _)) (hscale _) (dipScale_pos _).le hm.le).trans
          (div_mul_cancel₀ _ hC0.ne').le
      rw [abs_mul, abs_of_pos (mul_pos hc (dipScale_pos _))]
      exact (mul_lt_of_lt_one_right (mul_pos hc (dipScale_pos _)) hp).trans_le h1
    refine hw a b (fun _ _ => r) (fun _ _ => rfl) (fun _ _ => hr.trans_le (min_le_right _ _))
      (-(1 / 4)) (by norm_num) (hr.trans_le (min_le_left _ _)) ?_
    rw [show F.band F.μ (F.s₀, -(1 / 4)) = F.wPoint from rfl, ← hpw]
    exact mem_iUnion.2 ⟨F.μ, Circle.exp (dipAngle p.1 - 3 / 8 - e),
      hL.graphFamily_exp (fun _ _ => rfl) _ _⟩
  · simp only [dippedBand, update_of_ne hj, mem_singleton_iff, F.windingBand_of_ne L a b hj]
      at hpw
    exact hj (F.band_disjoint j F.μ _ (F.s₀, -(1 / 4))
      ((abs_translate_add_le _ hp).trans_lt (by norm_num)) hw14 hpw)

/-- The middle family crosses the winding family that it translates. -/
theorem crosses_winding_middle {e ψ c η : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1) :
    CurveFamily.Crosses (F.graphFamily L a b 0)
      (F.graphFamily L a b (F.middleHeight e ψ c η)) := by
  have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; exact hη.2
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) hc1 hη1
  refine hL.crosses_graphFamily (fun _ _ => rfl) hmp (fun _ _ => by simp) (fun j s => (hmb j s).2)
    (fun _ => contDiff_const) hms (fun j hj s h => ?_) fun θ _ k hk => ?_
  · simp only [middleHeight, update_of_ne hj, Pi.zero_apply] at h
    have hd : deriv (F.middleHeight e ψ c η j) s = η * Real.sin (s - ψ) := by
      rw [middleHeight, update_of_ne hj]
      exact ((((hasDerivAt_id' s).sub_const ψ).cos.const_mul η).neg).deriv.trans (by ring)
    have hcos : Real.cos (s - ψ) = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left hη.1.ne'
    rw [hd, show deriv ((0 : Fin d → ℝ → ℝ) j) s = 0 from deriv_const s (0 : ℝ)]
    refine (mul_ne_zero hη.1.ne' fun h0 => ?_).symm
    simpa [h0, hcos] using Real.sin_sq_add_cos_sq (s - ψ)
  · have hκ := hL.pos
    set g := F.middleHeight e ψ c η F.μ with hg
    have hdiff : graphLevel F.s₀ κ a b ((0 : Fin d → ℝ → ℝ) F.μ) θ -
        graphLevel F.s₀ κ a b g θ = κ * g θ := by
      simp [graphLevel]
    have hk0 : k = 0 := by
      rw [hdiff] at hk
      have h1 : |κ * g θ| < 1 := by
        rw [abs_mul, abs_of_pos hκ]
        exact (mul_le_of_le_one_left (abs_nonneg _) hL.le_one).trans_lt (hmb F.μ θ).2
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.pi_gt_three]
    rw [hdiff, hk0, Int.cast_zero, zero_mul] at hk
    have hge : g = fun t => c * η * dipHeight e t := by rw [hg, middleHeight, update_self]
    have hg0 : dipHeight e θ = 0 := by
      rw [hge] at hk
      simpa [hκ.ne', hc.1.ne', hη.1.ne'] using hk
    intro heq
    have hW : DifferentiableAt ℝ (windingShift (1 / 2) (1 / 4) a b) θ :=
      ((isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b).contDiff.differentiable (by simp)) θ
    have hgd : DifferentiableAt ℝ g θ := ((hms F.μ).differentiable (by simp)) θ
    have e1 : deriv (graphLevel F.s₀ κ a b g) θ =
        -(κ * deriv g θ) + deriv (windingShift (1 / 2) (1 / 4) a b) θ :=
      (((hgd.hasDerivAt.const_mul κ).const_sub F.s₀).add hW.hasDerivAt).deriv
    have e0 : deriv (graphLevel F.s₀ κ a b ((0 : Fin d → ℝ → ℝ) F.μ)) θ =
        deriv (windingShift (1 / 2) (1 / 4) a b) θ :=
      ((((hasDerivAt_const θ (0 : ℝ)).const_mul κ).const_sub F.s₀).add hW.hasDerivAt).deriv.trans
        (by simp)
    rw [e1, e0, right_eq_add, neg_eq_zero, hge,
      ((((contDiff_dipHeight e).differentiable (by simp)) θ).hasDerivAt.const_mul (c * η)).deriv]
      at heq
    simp [hκ.ne', hc.1.ne', hη.1.ne', deriv_dipHeight_ne_zero hg0] at heq

/-- **The first two pairs of a step are joined to waves**: the middle family with the winding
family that has one turn less on the left, and with all small waves over that family. -/
theorem exists_isJoinedToWaves {e : ℝ} (he : |e| ≤ 1 / 128) :
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ η₀ ∈ Ioc (0 : ℝ) 1, ∀ c ∈ Ioc 0 c₀, ∀ η ∈ Ioo 0 η₀, ∃ ξ > 0,
      ∀ (a b : ℕ) (ψ : ℝ) (v : ℝ × ℝ), |v.1| + |v.2| < ξ →
        IsJoinedToWaves {F.wPoint} (F.winding a (b + 1))
          (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)) ∧
        IsJoinedToWaves {F.wPoint} (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
          (F.graphFamily L a (b + 1) fun _ => wave v) := by
  obtain ⟨c₀, hc₀, hband⟩ := hL.exists_isBandFamily_dippedBand_wPoint
  obtain ⟨ζ, hζ, -, hsys⟩ := hL.exists_pos_isSystem_graphFamily
  obtain ⟨ζ', hζ', hjoin⟩ := hL.exists_pos_systemsJoined_graphFamily
  obtain ⟨ζ₀, hζ₀, hcross⟩ := exists_step_crossings he
  refine ⟨c₀, hc₀, min (min ζ ζ₀) 1, ⟨by positivity, min_le_right _ _⟩, fun c hc η hη => ?_⟩
  have hηlt : η < ζ ∧ η < ζ₀ ∧ η < 1 :=
    ⟨hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hη.2.trans_le (min_le_right _ _)⟩
  have hc1 : c ∈ Ioc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans hc₀.2⟩
  have hκ := hL.pos
  have hsmallζ : κ * c * η < ζ₀ := lt_of_le_of_lt
    (mul_le_of_le_one_left hη.1.le (mul_le_one₀ hL.le_one hc.1.le hc1.2)) hηlt.2.1
  obtain ⟨ξ, hξ, hr⟩ := hcross (κ * c * η) (by positivity [hc.1, hη.1]) hsmallζ
  refine ⟨min (min ξ η) ζ', by positivity [hη.1], fun a b ψ v hv => ?_⟩
  obtain ⟨⟨hvξ, hvη⟩, hvζ'⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).1 hv
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ)
    (show |c| ≤ 1 by rw [abs_of_pos hc.1]; exact hc1.2)
    (show |η| < 1 by rw [abs_of_pos hη.1]; exact hηlt.2.2)
  set B := F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)
  have hwb : ∀ w : ℝ × ℝ, |w.1| + |w.2| < η → ∀ (_ : Fin d) s, |wave w s| < 1 := fun w hw _ s =>
    (Isotopy.abs_wave_le w s).trans_lt (hw.trans hηlt.2.2)
  -- meeting twice
  have hmeet : ∀ w : ℝ × ℝ, |w.1| + |w.2| < η → |w.1| + |w.2| < ξ → ∀ i, ∃ x y : Circle, x ≠ y ∧
      ∀ z, F.graphFamily L a (b + 1) (fun _ => wave w) i z = B i z ↔ z = x ∨ z = y := by
    intro w hwη hwξ i
    rcases eq_or_ne i F.μ with rfl | hi
    · have hd : ∀ θ, deriv (fun t => -(κ * wave w t)) θ = -(κ * wave (-w.2, w.1) θ) :=
        fun θ => ((Isotopy.hasDerivAt_wave w θ).const_mul κ).neg.deriv
      have hb : ∀ (w' : ℝ × ℝ) θ, |w'.1| + |w'.2| < ξ → |-(κ * wave w' θ)| < ξ := fun w' θ h => by
        rw [abs_neg, abs_mul, abs_of_pos hκ]
        exact ((mul_le_of_le_one_left (abs_nonneg _) hL.le_one).trans
          (Isotopy.abs_wave_le w' θ)).trans_lt h
      obtain ⟨u, hu, v', hv', hiff, -⟩ := hr (fun t => -(κ * wave w t))
        ((((contDiff_wave w).differentiable (by simp)).const_mul κ).neg) (fun θ => hb w θ hwξ)
        fun θ => by rw [hd]; exact hb _ θ (by simpa [add_comm] using hwξ)
      have hu0 : |u| ≤ π := abs_le.2 ⟨by linarith [hu.1, Real.pi_gt_three],
        by linarith [hu.2, Real.pi_gt_three]⟩
      refine ⟨Circle.exp u, Circle.exp v', fun h => ?_, fun z => ?_⟩
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        refine ne_int_mul_two_pi (x := v' - u) ?_ ?_ (-k) (by push_cast; linarith)
        · linarith [hu.2, hv'.1]
        · linarith [hu.1, hv'.2, Real.pi_gt_three]
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = z :=
        ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg z⟩
      have hlev : graphLevel F.s₀ κ a (b + 1) (wave w) θ -
          graphLevel F.s₀ κ (a + 1) b (F.middleHeight e ψ c η F.μ) θ =
          2 * π * stepTurns θ + κ * c * η * dipHeight e θ + -(κ * wave w θ) := by
        simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift, middleHeight, update_self]
        ring
      rw [graphFamily_self, show B F.μ = _ from F.graphFamily_self L (a + 1) b _,
        hL.windingGraph_eq_iff (F.isBand _) (periodic_wave w) (hmp _) (hwb w hwη F.μ)
          (fun s => (hmb _ s).2) hθ, hlev, hiff θ (abs_le.1 hθ)]
      refine ⟨Or.imp (congrArg _) (congrArg _), ?_⟩
      have hmem : ∀ t, t ∈ Ioo (-1 : ℝ) 1 → Circle.exp θ = Circle.exp t → θ = t := fun t ht h => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        obtain ⟨h1, h2⟩ := abs_le.1 hθ
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using hk
        · have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
          rcases abs_cases (k : ℝ) with ⟨hh, -⟩ | ⟨hh, -⟩ <;> rw [hh] at h3 <;>
            nlinarith [Real.pi_gt_three, ht.1, ht.2]
      exact Or.imp (hmem u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (hmem v' ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)
    · set w' : ℝ × ℝ := (-(η * Real.sin ψ), -(η * Real.cos ψ))
      have hmid : F.middleHeight e ψ c η i = wave w' := funext fun s => by
        rw [middleHeight, update_of_ne hi]
        simp only [wave, w', Real.cos_sub]
        ring
      have hne : w - w' ≠ 0 := sub_ne_zero.2 fun h => by
        rw [h] at hwη
        simp only [w', abs_neg, abs_mul, abs_of_pos hη.1] at hwη
        have h1 : 1 ≤ |Real.sin ψ| + |Real.cos ψ| := by
          nlinarith [Real.abs_sin_le_one ψ, Real.abs_cos_le_one ψ, abs_nonneg (Real.sin ψ),
            abs_nonneg (Real.cos ψ), Real.sin_sq_add_cos_sq ψ, sq_abs (Real.sin ψ),
            sq_abs (Real.cos ψ)]
        nlinarith [hη.1]
      obtain ⟨φ, hφ, hφz⟩ := exists_two_zeros_wave hne
      refine ⟨_, _, hφ, fun z => ?_⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [hL.graphFamily_eq_iff_of_ne (f := fun _ => wave w) (f' := F.middleHeight e ψ c η)
        (fun _ => periodic_wave w) hmp (hwb w hwη) (fun j s => (hmb j s).2) hi s, hmid, ← hφz,
        Isotopy.wave_sub, sub_eq_zero]
  -- the waves
  have h0η : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < η := by simpa using hη.1
  have h0ξ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < ξ := by simpa using hξ
  have hzero : F.winding a (b + 1) = F.graphFamily L a (b + 1) fun _ => wave (0 : ℝ × ℝ) := by
    rw [← hL.graphFamily_zero]
    congr 1
    funext _ s
    simp [wave]
  have hpair := fun w (h1 : |(w : ℝ × ℝ).1| + |w.2| < η) h2 =>
    hL.paired_of_meet (f := fun _ => wave w) (fun _ => contDiff_wave w) (fun _ => periodic_wave w)
      hmp (hwb w h1) (fun j s => (hmb j s).2) (hmeet w h1 h2)
  set G := F.dippedBand L (a + 1) b e ψ c
  have hG : IsBandFamily {F.wPoint} G := hband (a + 1) b e ψ hc.1 hc.2
  have h1 : |((0 : ℝ), -η).1| + |((0 : ℝ), -η).2| < 1 := by
    simp [abs_of_pos hη.1, hηlt.2.2]
  have hne : ((0 : ℝ), -η) ≠ (0 : ℝ × ℝ) := fun h => hη.1.ne' (by simpa using congrArg Prod.snd h)
  have hrB : ∀ i, range (B i) = range (bandCurve G (0, -η) i) := fun i => by
    rw [hG.range_bandCurve]
    exact hL.range_middle (by rw [abs_of_pos hc.1]; exact hc1.2)
      (by rw [abs_of_pos hη.1]; exact hηlt.2.2) i
  have hrC : ∀ i, range (F.winding (a + 1) b i) = range (bandCurve G 0 i) := fun i => by
    rw [hG.range_bandCurve, ← hL.range_dippedBand_core (a := a + 1) (b := b) e ψ c i]
    exact congrArg range (funext fun s => by simp [wave, G])
  have hsB : MOV.IsSystem {F.wPoint} B := hsys (a + 1) b _ hms hmp fun j s =>
    ((hmb j s).1.trans_eq (abs_of_pos hη.1)).trans_lt hηlt.1
  have hz : ∀ j s, |(0 : Fin d → ℝ → ℝ) j s| < ζ := fun j s => by simpa using hζ
  have hz' : ∀ j s, |(0 : Fin d → ℝ → ℝ) j s| < ζ' := fun j s => by simpa using hζ'
  have hsC : MOV.IsSystem {F.wPoint} (F.winding (a + 1) b) :=
    hL.graphFamily_zero (a := a + 1) (b := b) ▸
      hsys (a + 1) b 0 (fun _ => contDiff_const) (fun _ _ => rfl) hz
  have hx : CurveFamily.Crosses (F.winding (a + 1) b) B :=
    hL.graphFamily_zero (a := a + 1) (b := b) ▸
      hL.crosses_winding_middle hc1 ⟨hη.1, hηlt.2.2⟩
  have hstep : ∀ w : ℝ × ℝ, |w.1| + |w.2| < ζ' → MOV.SystemsJoined {F.wPoint}
      (F.graphFamily L a (b + 1) fun _ => wave w) (F.winding (a + 1) b) := fun w hw =>
    hL.graphFamily_zero (a := a + 1) (b := b) ▸ (hjoin a b (fun _ => wave w) 0
      (fun _ => contDiff_wave w) (fun _ => periodic_wave w)
      (fun _ s => (Isotopy.abs_wave_le w s).trans_lt hw) (fun _ => contDiff_const) (fun _ _ => rfl)
      hz').2
  obtain ⟨hp0, ht0⟩ := hpair 0 h0η h0ξ
  obtain ⟨hp, ht⟩ := hpair v hvη hvξ
  refine ⟨⟨?_, ?_, G, 0, (0, -η), _, _, hG, by simp, h1, hne.symm, hsC, hsB, hx, hrC, hrB, ?_,
      MOV.SystemsJoined.refl _ _⟩,
    ⟨fun i j hij => (hp j i hij.symm).symm, fun i => by rw [inter_comm]; exact ht i, G, (0, -η), 0,
      _, _, hG, h1, by simp, hne, hsB, hsC, MOV.crosses_symm hx, hrB, hrC,
      MOV.SystemsJoined.refl _ _, hstep v hvζ'⟩⟩
  · rw [hzero]; exact hp0
  · rw [hzero]; exact ht0
  · rw [hzero]; exact hstep 0 (by simpa using hζ')

end WindingFrame.IsLongitudeBand

end FloerAnalysis.Surgery

end
