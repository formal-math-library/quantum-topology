/-
The push that carries the band sum to its finger.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.BandCoord
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.CylinderPush
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Kirby.SlideHandlebody.Shear

/-!
# The push from the band sum to the finger

A shear that lowers by twice the height above the shadow carries the band sum to its finger and
moves nothing near the points of the band sum that are away from the side `x = 1`.

## Main definitions

* `Kirby.SlideHandlebody.sideCut`: a weight of the coordinate `x`, one near the side.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.exists_sumShear`: the shear.
* `Kirby.SlideHandlebody.SlideWindow.spacePush_sum`, `spacePush_near_sum`: its effect.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology ComplexConjugate

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Zero up to `1 - 3 η / 4` and one from `1 - 5 η / 8` on. -/
def sideCut (η x : ℝ) : ℝ := smoothTransition ((x - (1 - 3 * η / 4)) / (η / 8))

/-- The weight is smooth. -/
theorem contDiff_sideCut (η : ℝ) : ContDiff ℝ ∞ (sideCut η) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The values of the weight. -/
theorem sideCut_props {η : ℝ} (hη : 0 < η) (x : ℝ) :
    sideCut η x ∈ Icc (0 : ℝ) 1 ∧ (x ≤ 1 - 3 * η / 4 → sideCut η x = 0) ∧
      (1 - 5 * η / 8 ≤ x → sideCut η x = 1) :=
  ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun h => smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))⟩

/-- The coordinate `u` rises strictly on the slab. -/
theorem bandHeight_lt {η x y : ℝ} (hη : 0 < η) (hx : |x - 1| < η) (hy : |y - 1| < η)
    (h : x < y) : bandHeight η x < bandHeight η y := by
  by_contra hc
  have hm : Monotone (slabHeight η) := fun a b hab => mul_le_mul_of_nonneg_left
    (arctan_mono hab) (by positivity)
  have := hm (mul_le_mul_of_nonneg_left (not_lt.1 hc) zero_le_two)
  rw [slabHeight_bandHeight hη hx, slabHeight_bandHeight hη hy] at this
  linarith

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- **The shear of the band sum.** -/
theorem exists_sumShear : ∃ (F : ℝ × ℝ → ℝ) (I : DiscIsotopy), ContDiff ℝ ∞ F ∧
    (∀ t, 1 - C.η < windowX C.eps t → F (C.shadow t) = C.rise t) ∧
    (∀ t, 1 - C.η < windowX C.eps t → windowX C.eps t < 1 - C.η / 2 →
      ∀ᶠ p in 𝓝 (C.shadow t), F p = 0) ∧
    (∀ t Z u, (I.toFun t (Z, u)).1.re = Z.re ∧ (I.toFun t (Z, u)).2 = u) ∧
    (∀ t Z u, F (Z.re, u) = 0 → I.toFun t (Z, u) = (Z, u)) ∧
    ∀ Z u, |Z.im| ≤ 3 → I.toFun 1 (Z, u) = (⟨Z.re, Z.im - 2 * F (Z.re, u)⟩, u) := by
  have hη := C.η_pos
  set x : ℝ → ℝ := windowX C.eps
  have hx : ContDiff ℝ ∞ x := contDiff_windowX _
  -- the shadow, continued smoothly
  set c₀ : ℝ → ℝ × ℝ := fun t => sideCut C.η (x t) • C.shadow t with hc₀def
  have hc₀ : ContDiff ℝ ∞ c₀ := contDiff_iff_contDiffAt.2 fun t => by
    by_cases h : 1 - C.η < x t
    · exact ((contDiff_sideCut _).comp hx).contDiffAt.smul (C.contDiffAt_shadow h).1
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hx.continuous.continuousAt.eventually
        (eventually_lt_nhds (show x t < 1 - 3 * C.η / 4 by linarith [not_lt.1 h]))] with s hs
      simp only [hc₀def, (sideCut_props hη (x s)).2.1 hs.le, zero_smul]
  set K : Set ℝ := Icc (231 / 480 : ℝ) (473 / 480) ∩ {t | 1 - C.η / 2 ≤ x t} with hKdef
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hx.continuous)
  have hev : ∀ t ∈ K, c₀ =ᶠ[𝓝 t] C.shadow := fun t ht => by
    filter_upwards [hx.continuous.continuousAt.eventually
      (eventually_gt_nhds (show 1 - 5 * C.η / 8 < x t by linarith [ht.2.out]))] with s hs
    simp only [hc₀def, (sideCut_props hη (x s)).2.2 hs.le, one_smul]
  have hKn : ∀ t ∈ K, 1 - C.η < x t := fun t ht => by linarith [ht.2.out]
  have hrise : ContDiff ℝ ∞ C.rise :=
    (C.contDiffAt_shadow (t := 352 / 480) (by
      linarith [C.near_of_mem (t := 352 / 480) ⟨by norm_num, by norm_num⟩])).2
  set c : ℝ → ℝ → ℝ × ℝ := fun s t => c₀ t + s • (C.rise t, (0 : ℝ))
  have hc0 : c 0 = c₀ := funext fun t => by simp only [c, zero_smul, add_zero]
  have hinj : ∀ t₁ ∈ K, ∀ t₂ ∈ K, c₀ t₁ = c₀ t₂ → t₁ = t₂ := fun t₁ h₁ t₂ h₂ e => by
    rw [(hev t₁ h₁).eq_of_nhds, (hev t₂ h₂).eq_of_nhds] at e
    exact C.shadow_injOn (hKn t₁ h₁) (hKn t₂ h₂) e
  obtain ⟨g, hg, -, -, hgc, Rg, hRg⟩ := IsotopyExtension.exists_displacement_field (I := Unit)
    (∅ : Set (ℝ × ℝ)) (fun _ => K) (fun _ => c) 0
    (fun _ => (hc₀.comp contDiff_snd).add
      (contDiff_fst.smul ((hrise.comp contDiff_snd).prodMk contDiff_const)))
    (by rw [Set.iUnion_const, hc0]; exact hK.image hc₀.continuous)
    (fun _ t₁ h₁ ε hε => by
      have hcl : IsClosed (c₀ '' (K \ Metric.ball t₁ ε)) :=
        ((hK.diff Metric.isOpen_ball).image hc₀.continuous).isClosed
      refine ⟨(c₀ '' (K \ Metric.ball t₁ ε))ᶜ, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
      · rintro ⟨t', ⟨ht', hne⟩, e⟩
        rw [hc0] at e
        exact hne (hinj t' ht' t₁ h₁ e ▸ Metric.mem_ball_self hε)
      · intro _ t' ht' hU
        refine ⟨t', ?_, fun s => rfl⟩
        by_contra hfar
        exact hU ⟨t', ⟨ht', fun hb => hfar (by rwa [Metric.mem_ball, Real.dist_eq] at hb)⟩,
          by rw [hc0]⟩)
    (fun _ t₁ h₁ => .inl ⟨by
      rw [hc0, (hev t₁ h₁).deriv_eq]
      exact (C.deriv_shadow (hKn t₁ h₁)).1, by simp⟩)
  -- cut off below the level of `x = 1 - η / 2`
  have habs : ∀ {r : ℝ}, 0 < r → r < 1 → |(1 - r * C.η) - 1| < C.η := fun {r} h0 h1 => by
    rw [show (1 - r * C.η) - 1 = -(r * C.η) by ring, abs_neg,
      abs_of_pos (mul_pos h0 hη)]
    nlinarith
  set u₁ := bandHeight C.η (1 - 1 / 2 * C.η)
  set u₂ := bandHeight C.η (1 - 1 / 4 * C.η)
  have h12 : u₁ < u₂ := bandHeight_lt hη (habs (by norm_num) (by norm_num))
    (habs (by norm_num) (by norm_num)) (by linarith)
  set β : ℝ → ℝ := fun u => smoothTransition ((u - u₁) / (u₂ - u₁))
  have hβ : ContDiff ℝ ∞ β :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  set F : ℝ × ℝ → ℝ := fun p => (g (1, p)).1 * β p.2
  have hF : ContDiff ℝ ∞ F :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).fst.mul (hβ.comp contDiff_snd)
  have hFs : HasCompactSupport F := HasCompactSupport.intro
    (isCompact_closedBall (0 : ℝ × ℝ) (max Rg 0)) fun p hp => by
      have : Rg ≤ ‖p‖ := (le_max_left _ _).trans
        (le_of_not_ge fun h => hp (mem_closedBall_zero_iff.2 h))
      simp [F, hRg 1 p this]
  obtain ⟨I, hI1, hI2, hI3, -⟩ := exists_shearIsotopy hF hFs
  have hlow : ∀ t, 1 - C.η < x t → x t ≤ 1 - C.η / 2 → β (C.shadow t).2 = 0 := fun t h h' => by
    refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_)
      (by linarith))
    rcases h'.eq_or_lt with e | e
    · show bandHeight C.η (x t) ≤ u₁
      rw [e]
      exact le_of_eq (congrArg _ (by ring))
    · exact (bandHeight_lt hη (C.abs_windowX_sub_one h) (habs (by norm_num) (by norm_num))
        (show x t < 1 - 1 / 2 * C.η by linarith)).le
  refine ⟨F, I, hF, fun t ht => ?_, fun t ht ht' => ?_, hI1, hI2, hI3⟩
  · have hmem := C.mem_of_near ht
    rcases le_or_gt (x t) (1 - C.η / 2) with h | h
    · have hout : 480 * t ≤ 233 ∨ 471 ≤ 480 * t := by
        by_contra hc
        push Not at hc
        linarith [C.near_of_mem ⟨hc.1.le, hc.2.le⟩]
      simp only [F, hlow t ht h, mul_zero, (C.rise_props t).2.2 hout]
    · have htK : t ∈ K := ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, h.le⟩
      have hgt := congrArg Prod.fst (hgc 1 () t htK)
      rw [hc0, (hev t htK).eq_of_nhds] at hgt
      simp only [c, one_smul, (hev t htK).eq_of_nhds, add_sub_cancel_left] at hgt
      simp only [F, hgt]
      rcases le_or_gt (x t) (1 - 1 / 4 * C.η) with h4 | h4
      · have hout : 480 * t ≤ 233 ∨ 471 ≤ 480 * t := by
          by_contra hc
          push Not at hc
          linarith [C.near_of_mem ⟨hc.1.le, hc.2.le⟩]
        rw [(C.rise_props t).2.2 hout, zero_mul]
      · have : β (C.shadow t).2 = 1 := smoothTransition.one_of_one_le
          ((one_le_div (by linarith)).2 (sub_le_sub_right (bandHeight_lt hη
            (habs (by norm_num) (by norm_num)) (C.abs_windowX_sub_one ht) h4).le _))
        rw [this, mul_one]
  · have h1 : bandHeight C.η (x t) < u₁ :=
      bandHeight_lt hη (C.abs_windowX_sub_one ht) (habs (by norm_num) (by norm_num))
        (show x t < 1 - 1 / 2 * C.η by linarith)
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_nhds (show (C.shadow t).2 < u₁ from h1))] with p hp
    simp [F, β, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hp.le) (sub_nonneg.2 h12.le))]

variable {F : ℝ × ℝ → ℝ} {I : DiscIsotopy}
  (hF : ∀ t, 1 - C.η < windowX C.eps t → F (C.shadow t) = C.rise t)
  (hshear : ∀ Z u, |Z.im| ≤ 3 → I.toFun 1 (Z, u) = (⟨Z.re, Z.im - 2 * F (Z.re, u)⟩, u))
  {R : ℝ} (hR : ∀ q ∈ I.support, coordRadius q < R)

/-- The band sum far from the side lies off the compact piece of the tube. -/
theorem far_notMem_piece {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : windowX C.eps t ≤ 1 - C.η) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t ∉
      C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨e, hne⟩ := C.sum_of_far ht h
  rintro ⟨p, -, hp⟩
  exact hne p (hp.trans e)

include hF hshear

/-- The shear conjugates the coordinates of the band sum, at radius at least `2`. -/
theorem shear_coord {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    I.toFun 1 (C.coord t) = (conj (C.coord t).1, (C.coord t).2) ∧
      C.coord t ∈ goodCoords I := by
  obtain ⟨-, hb, -⟩ := C.rise_props t
  have he : I.toFun 1 (C.coord t) = (conj (C.coord t).1, (C.coord t).2) := by
    rw [C.coord_eq, hshear _ _ (show |C.rise t| ≤ 3 by linarith)]
    refine Prod.ext (Complex.ext rfl ?_) rfl
    show C.rise t - 2 * F ((C.shadow t).1, (C.shadow t).2) = -C.rise t
    rw [Prod.mk.eta, hF t h]
    ring
  have hn : ‖(C.coord t).1‖ = 2 := by
    rw [coord, norm_smul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h1 : (1 : ℝ) ≤ √(1 + (C.coord t).2 ^ 2) := one_le_sqrt.2 (by nlinarith)
  refine ⟨he, ?_, ?_⟩
  · show 9 / 5 < ‖(C.coord t).1‖ * √(1 + (C.coord t).2 ^ 2)
    rw [hn]; linarith
  · rw [he]
    show 9 / 5 < ‖conj (C.coord t).1‖ * √(1 + (C.coord t).2 ^ 2)
    rw [Complex.norm_conj, hn]; linarith

include hR

/-- **The push carries the band sum to the finger.** -/
theorem spacePush_sum {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t ∈ C.goodSet I R ∧
      C.spacePush I (D.sumCurve (windowCap C.eps) (windowCap C.eps) t) = C.fingerCurve t := by
  rcases le_or_gt (windowX C.eps t) (1 - C.η) with h | h
  · have hn := C.far_notMem_piece (R := R) ht h
    exact ⟨.inl hn, (C.spacePush_of_notMem_image hR hn).trans (C.sum_of_far ht h).1⟩
  · obtain ⟨e, hg⟩ := C.shear_coord hF hshear h
    rw [(C.sum_of_near ht h).1]
    refine ⟨.inr (mem_image_of_mem _ hg), ?_⟩
    rw [C.spacePush_cyl (goodCoords_ne_zero hg).1, e, C.finger_of_near ht h]

/-- **Away from the side the push moves nothing near the band sum.** -/
theorem spacePush_near_sum
    (hzero : ∀ t, 1 - C.η < windowX C.eps t → windowX C.eps t < 1 - C.η / 2 →
      ∀ᶠ p in 𝓝 (C.shadow t), F p = 0)
    (hfix : ∀ t Z u, F (Z.re, u) = 0 → I.toFun t (Z, u) = (Z, u))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : windowX C.eps t < 1 - C.η / 2) :
    C.spacePush I =ᶠ[𝓝 (D.sumCurve (windowCap C.eps) (windowCap C.eps) t)] id := by
  rcases le_or_gt (windowX C.eps t) (1 - C.η) with hf | hn
  · filter_upwards [C.isCompact_piece.isClosed.isOpen_compl.mem_nhds
      (C.far_notMem_piece (R := R) ht hf)] with x hx
    exact C.spacePush_of_notMem_image hR hx
  · obtain ⟨-, hg⟩ := C.shear_coord hF hshear hn
    rw [(C.sum_of_near ht hn).1]
    obtain ⟨-, Q, hQ, hQq, hQr, -⟩ := C.exists_inverse hg
    have hc : Tendsto (fun x => ((Q x).1.re, (Q x).2)) (𝓝 (C.cyl (C.coord t)))
        (𝓝 (C.shadow t)) := by
      have := (((Complex.continuous_re.comp continuous_fst).prodMk
        continuous_snd).continuousAt.comp hQ.continuousAt).tendsto
      rw [show C.shadow t = ((C.coord t).1.re, (C.coord t).2) by rw [C.coord_eq]]
      conv_rhs => rw [← hQq]
      exact this
    filter_upwards [hQr, hc.eventually (hzero t hn h),
      (continuous_fst.continuousAt.comp hQ.continuousAt).eventually
        (isOpen_ne.mem_nhds (show (Prod.fst ∘ Q) (C.cyl (C.coord t)) ≠ (0 : ℂ) by
          simpa [hQq] using (goodCoords_ne_zero hg).1))] with x hx hx0 hxne
    calc C.spacePush I x = C.spacePush I (C.cyl (Q x)) := by rw [hx]
      _ = C.cyl (Q x) := by rw [C.spacePush_cyl hxne, hfix 1 (Q x).1 (Q x).2 hx0]
      _ = id x := hx

end SlideWindow

end Kirby.SlideHandlebody

end
