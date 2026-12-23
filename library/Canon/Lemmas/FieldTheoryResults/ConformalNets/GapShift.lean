/-
Two collapses of a gap that differ by a commutator of diffeomorphisms.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.MoveCut

/-!
# A gap shift that is a commutator

The flip and the swap need a chosen implementation of the diffeomorphism between a right collapse
and a left one. A commutator of diffeomorphisms has a distinguished implementation, so the two
collapses are chosen for the diffeomorphism to be one. They are also mirror images of each other.

The shift `θ` is the commutator of a diffeomorphism of an interval and of its mirror image, so that
`θ (-θ x) = -x`. In the coordinate of the fusion the right collapse is a function `h` for which
`θ (h s) = -h (-s)`, and this says that `(h s + θ (h s)) / 2` is an odd function of `s`. Such an odd
function with the germs that are asked for is glued from a linear one by a step function.

## Main definitions

* `FieldTheoryResults.ConformalNets.GapShift`: collapses and diffeomorphisms of this kind.

## Main results

* `FieldTheoryResults.ConformalNets.nonempty_gapShift`: they exist.
-/

open Set Filter ConformalNet
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- A right and a left collapse that differ, in the coordinate of a fusion, by the commutator of
two diffeomorphisms of an interval across the junction, fixed near its ends. -/
structure GapShift where
  /-- The right collapse. -/
  right : ℝ → ℝ
  /-- The left collapse. -/
  left : ℝ → ℝ
  /-- The diffeomorphism between the two. -/
  shift : ℝ → ℝ
  /-- The margin at the colour changes. -/
  margin : ℝ
  /-- It is positive. -/
  margin_pos : 0 < margin
  /-- It is small. -/
  margin_lt : margin < 1 / 12
  /-- The first collapse is one. -/
  isRightCollapse : Sector.IsRightCollapse right
  /-- The second collapse is one. -/
  isLeftCollapse : Sector.IsLeftCollapse left
  /-- The one is the mirror image of the other. -/
  mirror : ∀ s, left s = -right (-s)
  /-- The right collapse on the white side. -/
  right_lo : ∀ s, s ≤ -(1 / 3) + 2 * margin → right s = s + 1 / 3
  /-- The right collapse on the black side. -/
  right_hi : ∀ s, 2 / 3 - 2 * margin ≤ s → right s = s - 1 / 3
  /-- The left collapse on the white side. -/
  left_lo : ∀ s, s ≤ -(2 / 3) + 2 * margin → left s = s + 1 / 3
  /-- The left collapse on the black side. -/
  left_hi : ∀ s, 1 / 3 - 2 * margin ≤ s → left s = s - 1 / 3
  /-- The old colour change lies inside the black part. -/
  margin_lt_right : margin < right 0
  /-- The old colour change lies inside the white part. -/
  left_lt_margin : left 0 < -margin
  /-- The shift is smooth. -/
  shift_contDiff : ContDiff ℝ ∞ shift
  /-- It is increasing. -/
  shift_deriv : ∀ s, 0 < deriv shift s
  /-- It carries the one collapse to the other. -/
  shift_collapse : ∀ t, shift (right t - 1 / 3) = left (t - 2 / 3) + 1 / 3
  /-- It is fixed near and beyond the colour changes. -/
  shift_fixed : ∀ s, s ≤ -(1 / 3) + 2 * margin ∨ 1 / 3 - 2 * margin ≤ s → shift s = s
  /-- The interval across the junction. -/
  gap : Interval
  /-- Its left end. -/
  gap_lo : gap.lo = -(1 / 3) + margin
  /-- Its right end. -/
  gap_hi : gap.hi = 1 / 3 - margin
  /-- The first diffeomorphism. -/
  first : Interval.Emb gap gap
  /-- The second diffeomorphism. -/
  second : Interval.Emb gap gap
  /-- The inverse of the first. -/
  firstInv : Interval.Emb gap gap
  /-- The inverse of the second. -/
  secondInv : Interval.Emb gap gap
  /-- The first is onto. -/
  range_first : first.range = gap.carrier
  /-- The second is onto. -/
  range_second : second.range = gap.carrier
  /-- The first preserves the orientation. -/
  isPreserving_first : first.IsPreserving
  /-- The second preserves the orientation. -/
  isPreserving_second : second.IsPreserving
  /-- The first is fixed near the ends. -/
  fixed_first : ∃ ε > (0 : ℝ), ∀ x : gap.carrier,
    (x : ℝ) < gap.lo + ε ∨ gap.hi - ε < (x : ℝ) → first x = x
  /-- The second is fixed near the ends. -/
  fixed_second : ∃ ε > (0 : ℝ), ∀ x : gap.carrier,
    (x : ℝ) < gap.lo + ε ∨ gap.hi - ε < (x : ℝ) → second x = x
  /-- The first has its inverse. -/
  first_comp : first.comp firstInv = Interval.Emb.id gap
  /-- The second has its inverse. -/
  second_comp : second.comp secondInv = Interval.Emb.id gap
  /-- Their commutator is the shift. -/
  commutator_eq : ∀ x : gap.carrier,
    ((((first.comp second).comp firstInv).comp secondInv).toFun x : ℝ) = shift x

/-- The reflection of the left collapse is the right one. -/
theorem GapShift.reflection_left (G : GapShift) : (fun s => -G.left (-s)) = G.right :=
  funext fun s => by rw [G.mirror, neg_neg, neg_neg]

/-- A smooth function of positive derivative that is the identity outside a bounded set has a
smooth inverse of positive derivative. -/
theorem exists_inverse_fun {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hd : ∀ x, 0 < deriv F x) {R : ℝ}
    (hR : ∀ x, R ≤ |x| → F x = x) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧ (∀ x, k (F x) = x) ∧
      (∀ x, F (k x) = x) ∧ ∀ x, R ≤ |x| → k x = x := by
  have hm : StrictMono F := strictMono_of_deriv_pos hd
  have hsurj : Function.Surjective F := fun y => by
    set M := max |y| R
    have hM : 0 ≤ M := (abs_nonneg y).trans (le_max_left _ _)
    have hy := abs_le.1 (le_max_left |y| R)
    have e₁ : F (-M) = -M := hR _ (by rw [abs_neg, abs_of_nonneg hM]; exact le_max_right _ _)
    have e₂ : F M = M := hR _ (by rw [abs_of_nonneg hM]; exact le_max_right _ _)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      hF.continuous.continuousOn (show y ∈ Icc (F (-M)) (F M) by rw [e₁, e₂]; exact hy)
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective F hsurj).toHomeomorph
  have hr : ∀ t, F (e.symm t) = t := fun t => e.apply_symm_apply t
  have hd' : ∀ t, HasDerivAt F (deriv F t) t := fun t =>
    (hF.differentiable (by simp) t).hasDerivAt
  have hs : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun t => (hd t).ne') hd' hF
  refine ⟨e.symm, hs, fun t => ?_, fun t => e.symm_apply_apply t, hr, fun x hx => ?_⟩
  · have h := (hd' (e.symm t)).comp t (hs.differentiable (by simp) t).hasDerivAt
    rw [show F ∘ e.symm = id from funext hr] at h
    have := h.unique (hasDerivAt_id t)
    nlinarith [hd (e.symm t)]
  · exact hm.injective ((hr x).trans (hR x hx).symm)

/-- A smooth function of positive derivative that is positive at `0` has, near `1 / 3`, the same
translates as an odd smooth function of positive derivative. -/
theorem exists_odd_fun {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hd : ∀ x, 0 < deriv F x)
    (h0 : 0 < F 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ (∀ x, g (-x) = -g x) ∧
      ∃ η > (0 : ℝ), η ≤ 1 / 96 ∧ ∀ x, 1 / 3 - η ≤ x → g x = F (x - 1 / 3) := by
  obtain ⟨η, hη, hη', hFη⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 96 ∧ 0 < F (-(2 * η)) := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
      (hF.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h0))
    refine ⟨min (ε / 4) (1 / 96), lt_min (by linarith) (by norm_num), min_le_right _ _, h ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg (by positivity)]
    linarith [min_le_left (ε / 4) (1 / 96)]
  set a := F (-(2 * η)) with ha
  let c : ℝ → ℝ := fun x => Real.smoothTransition ((x - (1 / 3 - 2 * η)) / η)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)
  have hc0 : ∀ x, x ≤ 1 / 3 - 2 * η → c x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hc1 : ∀ x, 1 / 3 - η ≤ x → c x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))
  have hcm : Monotone c := fun x y h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hη.le)
  let E : ℝ → ℝ := fun x => c x * (F (x - 1 / 3) - a * x)
  have hE : ContDiff ℝ ∞ E :=
    hc.mul ((hF.comp (contDiff_id.sub contDiff_const)).sub (contDiff_const.mul contDiff_id))
  have hE0 : ∀ x, x ≤ 1 / 3 - 2 * η → E x = 0 := fun x hx => by simp only [E, hc0 x hx, zero_mul]
  let g : ℝ → ℝ := fun x => a * x + E x - E (-x)
  have hg : ContDiff ℝ ∞ g := ((contDiff_const.mul contDiff_id).add hE).sub (hE.comp contDiff_neg)
  have hodd : ∀ x, g (-x) = -g x := fun x => by simp only [g, neg_neg]; ring
  have hpos : ∀ x, 0 ≤ x → 0 < deriv g x := fun x hx => by
    have hev : g =ᶠ[𝓝 x] fun x => a * x + E x := by
      filter_upwards [Ioi_mem_nhds (show -(1 / 4 : ℝ) < x by linarith)] with y hy
      have hy : -(1 / 4 : ℝ) < y := hy
      simp only [g, hE0 (-y) (by linarith), sub_zero]
    have hF' : HasDerivAt (fun x => F (x - 1 / 3)) (deriv F (x - 1 / 3)) x := by
      have h := ((hF.differentiable (by simp)) (x - 1 / 3)).hasDerivAt.comp x
        ((hasDerivAt_id' x).sub_const (1 / 3))
      rwa [mul_one] at h
    have ha' : HasDerivAt (fun x => a * x) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hc' : HasDerivAt c (deriv c x) x := ((hc.differentiable (by simp)) x).hasDerivAt
    have hg' : HasDerivAt (fun x => a * x + E x)
        (a + (deriv c x * (F (x - 1 / 3) - a * x) + c x * (deriv F (x - 1 / 3) - a))) x :=
      ha'.fun_add (hc'.fun_mul (hF'.fun_sub ha'))
    rw [hev.deriv_eq, hg'.deriv]
    have h1 : 0 ≤ deriv c x * (F (x - 1 / 3) - a * x) := by
      rcases lt_or_ge x (1 / 3 - 2 * η) with h | h
      · have : c =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy using hc0 y (le_of_lt hy)
        rw [this.deriv_eq, deriv_const, zero_mul]
      rcases lt_or_ge 1 x with h' | h'
      · have : c =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h'] with y hy
          exact hc1 y (by linarith [show (1 : ℝ) < y from hy])
        rw [this.deriv_eq, deriv_const, zero_mul]
      · have h2 : a ≤ F (x - 1 / 3) := (strictMono_of_deriv_pos hd).monotone (by linarith)
        exact mul_nonneg hcm.deriv_nonneg (by nlinarith)
    have h2 : 0 ≤ c x := Real.smoothTransition.nonneg _
    have h3 : c x ≤ 1 := Real.smoothTransition.le_one _
    rcases h2.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (hd (x - 1 / 3)), mul_nonneg (sub_nonneg.2 h3) hFη.le]
  refine ⟨g, hg, fun x => ?_, hodd, η, hη, hη', fun x hx => ?_⟩
  · rcases le_total 0 x with h | h
    · exact hpos x h
    · have h' := hpos (-x) (by linarith)
      have : (fun x => g (-x)) = fun x => -g x := funext hodd
      have h2 : deriv (fun x => g (-x)) x = deriv (fun x => -g x) x := by rw [this]
      rw [deriv_comp_neg, deriv.fun_neg] at h2
      linarith
  · simp only [g, hE0 (-x) (by linarith), E, hc1 x hx]
    ring

/-- A composite of smooth functions of positive derivative has a positive derivative. -/
theorem deriv_comp_pos {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hF' : ∀ x, 0 < deriv F x) (hG' : ∀ x, 0 < deriv G x) (x : ℝ) :
    0 < deriv (fun x => F (G x)) x := by
  have h : HasDerivAt (fun x => F (G x)) (deriv F (G x) * deriv G x) x :=
    ((hF.differentiable (by simp)) (G x)).hasDerivAt.comp x
      ((hG.differentiable (by simp)) x).hasDerivAt
  rw [h.deriv]
  exact mul_pos (hF' _) (hG' _)

/-- The reflection of a smooth function of positive derivative is one too. -/
theorem contDiff_reflect_fun {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hd : ∀ x, 0 < deriv F x) :
    ContDiff ℝ ∞ (fun x => -F (-x)) ∧ ∀ x, 0 < deriv (fun x => -F (-x)) x := by
  refine ⟨(hF.comp contDiff_neg).neg, fun x => ?_⟩
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  exact hd _

/-- **A gap shift exists.** -/
theorem nonempty_gapShift : Nonempty GapShift := by
  obtain ⟨A, hAs, hAd, hA0, εA, hεA, hAfix₀⟩ :=
    Interval.Emb.exists_moving_fun (a := -(1 / 4 : ℝ)) (b := 1 / 16) (p := 0) (q := -(1 / 8 : ℝ))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hAfix : ∀ x, 1 / 4 ≤ |x| → A x = x := fun x hx => hAfix₀ x <| by
    rcases le_abs.1 hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hA1 : A (1 / 16) = 1 / 16 := hAfix₀ _ (Or.inr (by linarith))
  have hAm : StrictMono A := strictMono_of_deriv_pos hAd
  obtain ⟨A', hA's, hA'd, hA'A, hAA', hA'fix⟩ := exists_inverse_fun hAs hAd hAfix
  let B : ℝ → ℝ := fun x => -A (-x)
  let B' : ℝ → ℝ := fun x => -A' (-x)
  have hBs : ContDiff ℝ ∞ B := (contDiff_reflect_fun hAs hAd).1
  have hBd : ∀ x, 0 < deriv B x := (contDiff_reflect_fun hAs hAd).2
  have hB's : ContDiff ℝ ∞ B' := (contDiff_reflect_fun hA's hA'd).1
  have hB'd : ∀ x, 0 < deriv B' x := (contDiff_reflect_fun hA's hA'd).2
  have hBfix : ∀ x, 1 / 4 ≤ |x| → B x = x := fun x hx => by
    simp only [B, hAfix (-x) (by rwa [abs_neg]), neg_neg]
  have hB'fix : ∀ x, 1 / 4 ≤ |x| → B' x = x := fun x hx => by
    simp only [B', hA'fix (-x) (by rwa [abs_neg]), neg_neg]
  have hBB' : ∀ x, B (B' x) = x := fun x => by simp only [B, B', neg_neg, hAA']
  have hB'B : ∀ x, B' (B x) = x := fun x => by simp only [B, B', neg_neg, hA'A]
  let θ : ℝ → ℝ := fun x => A (B (A' (B' x)))
  have hθs : ContDiff ℝ ∞ θ := hAs.comp (hBs.comp (hA's.comp hB's))
  have hθd : ∀ x, 0 < deriv θ x :=
    deriv_comp_pos hAs (hBs.comp (hA's.comp hB's)) hAd
      (deriv_comp_pos hBs (hA's.comp hB's) hBd (deriv_comp_pos hA's hB's hA'd hB'd))
  have hθfix : ∀ x, 1 / 4 ≤ |x| → θ x = x := fun x hx => by
    show A (B (A' (B' x))) = x
    rw [hB'fix x hx, hA'fix x hx, hBfix x hx, hAfix x hx]
  -- the reflection carries the commutator to its inverse
  have hθneg : ∀ x, θ (-θ x) = -x := fun x => by
    simp only [θ, B, B', neg_neg, hAA', hA'A]
  have hθ0 : 0 < θ 0 := by
    have ha : A' 0 < 1 / 16 := hAm.lt_iff_lt.1 (by rw [hAA', hA1]; norm_num)
    have hq : 0 < A' (-A' 0) := hAm.lt_iff_lt.1 (by rw [hAA', hA0]; linarith)
    have h : A (-A' (-A' 0)) < -A' 0 := by
      have := hAm (show -A' (-A' 0) < A' (-A' 0) by linarith)
      rwa [hAA'] at this
    have := hAm (show A' 0 < -A (-A' (-A' 0)) by linarith)
    rw [hAA'] at this
    simpa only [θ, B, B', neg_zero] using this
  have hθ1 : θ 0 < 1 / 4 := by
    have := strictMono_of_deriv_pos hθd (show (0 : ℝ) < 1 / 4 by norm_num)
    rwa [hθfix (1 / 4) (le_abs_self _)] at this
  -- the mean of the identity and the commutator
  let ψ : ℝ → ℝ := fun x => (x + θ x) / 2
  have hψs : ContDiff ℝ ∞ ψ := (contDiff_id.add hθs).div_const 2
  have hψd : ∀ x, 0 < deriv ψ x := fun x => by
    have h : HasDerivAt ψ ((1 + deriv θ x) / 2) x :=
      ((hasDerivAt_id' x).fun_add ((hθs.differentiable (by simp)) x).hasDerivAt).div_const 2
    rw [h.deriv]
    linarith [hθd x]
  have hψfix : ∀ x, 1 / 4 ≤ |x| → ψ x = x := fun x hx => by
    show (x + θ x) / 2 = x
    rw [hθfix x hx]
    ring
  have hψneg : ∀ x, ψ (-θ x) = -ψ x := fun x => by
    show (-θ x + θ (-θ x)) / 2 = -((x + θ x) / 2)
    rw [hθneg]
    ring
  obtain ⟨k, hks, hkd, hkψ, hψk, hkfix⟩ := exists_inverse_fun hψs hψd hψfix
  obtain ⟨g, hgs, hgd, hgneg, η, hη0, hη', hg⟩ := exists_odd_fun hψs hψd
    (show 0 < (0 + θ 0) / 2 by linarith)
  let Φ : ℝ → ℝ := fun t => k (g (t - 1 / 3)) + 1 / 3
  have hΦs : ContDiff ℝ ∞ Φ :=
    (hks.comp (hgs.comp (contDiff_id.sub contDiff_const))).add contDiff_const
  have hΦd : ∀ t, 0 < deriv Φ t := fun t => by
    have h := deriv_comp_pos hks hgs hkd hgd (t - 1 / 3)
    rw [← deriv_comp_sub_const] at h
    simpa only [Φ, deriv_add_const] using h
  have hcollapse : ∀ t, θ (Φ t - 1 / 3) = -Φ (-(t - 2 / 3)) + 1 / 3 := fun t => by
    have h : k (g (-(t - 1 / 3))) = -θ (k (g (t - 1 / 3))) := by
      rw [hgneg, ← hkψ (-θ (k (g (t - 1 / 3)))), hψneg, hψk]
    simp only [Φ, add_sub_cancel_right]
    rw [show -(t - 2 / 3) - 1 / 3 = -(t - 1 / 3) by ring, h]
    ring
  have right_hi : ∀ s, 2 / 3 - η ≤ s → Φ s = s - 1 / 3 := fun s hs => by
    simp only [Φ]
    rw [hg _ (by linarith), hkψ]
    ring
  have right_lo : ∀ s, s ≤ -(1 / 3) + 1 / 12 → Φ s = s + 1 / 3 := fun s hs => by
    have h := hgneg (s - 1 / 3)
    rw [hg _ (by linarith), hψfix _ (le_trans (by linarith) (le_abs_self _))] at h
    simp only [Φ]
    rw [show g (s - 1 / 3) = s by linarith, hkfix s (le_trans (by linarith) (neg_le_abs _))]
  let Ψ : ℝ → ℝ := fun s => -Φ (-s)
  have left_lo : ∀ s, s ≤ -(2 / 3) + η → Ψ s = s + 1 / 3 := fun s hs => by
    show -Φ (-s) = _
    rw [right_hi _ (by linarith)]
    ring
  have left_hi : ∀ s, 1 / 3 - 1 / 12 ≤ s → Ψ s = s - 1 / 3 := fun s hs => by
    show -Φ (-s) = _
    rw [right_lo _ (by linarith)]
    ring
  have hΦ0 : Φ 0 = 1 / 3 - θ 0 := by
    have h := hcollapse (2 / 3)
    rw [right_hi _ (by linarith), sub_self, neg_zero,
      show (2 / 3 - 1 / 3 - 1 / 3 : ℝ) = 0 by norm_num] at h
    linarith
  let δ : ℝ := η / 3
  let K : Interval := ⟨-(1 / 3) + δ, 1 / 3 - δ, by simp only [δ]; linarith⟩
  have hKlo : K.lo ≤ -(1 / 4) := by show -(1 / 3) + η / 3 ≤ _; linarith
  have hKhi : 1 / 4 ≤ K.hi := by show _ ≤ 1 / 3 - η / 3; linarith
  have hmem : ∀ F : ℝ → ℝ, (∀ x, 0 < deriv F x) → (∀ x, 1 / 4 ≤ |x| → F x = x) →
      ∀ x ∈ K.carrier, F x ∈ K.carrier := fun F hd hf x hx => by
    have h₁ := (strictMono_of_deriv_pos hd).monotone hx.1
    have h₂ := (strictMono_of_deriv_pos hd).monotone hx.2
    rw [hf _ (le_trans (by linarith) (neg_le_abs _))] at h₁
    rw [hf _ (le_trans hKhi (le_abs_self _))] at h₂
    exact ⟨h₁, h₂⟩
  let emb : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → (∀ x, 0 < deriv F x) →
      (∀ x, 1 / 4 ≤ |x| → F x = x) → Interval.Emb K K := fun F hs hd hf =>
    Interval.Emb.ofFun F hs (fun x _ => (hd x).ne') (hmem F hd hf)
  have hrange : ∀ F G : ℝ → ℝ, ∀ hs hd hf, (∀ x, 1 / 4 ≤ |x| → G x = x) →
      (∀ x, 0 < deriv G x) → (∀ x, F (G x) = x) → (emb F hs hd hf).range = K.carrier :=
    fun F G hs hd hf hGf hGd hFG => Subset.antisymm
      (by rintro _ ⟨x, rfl⟩; exact hmem F hd hf x x.2)
      fun y hy => ⟨⟨G y, hmem G hGd hGf y hy⟩, hFG y⟩
  have hfixed : ∀ F : ℝ → ℝ, ∀ hs hd hf, ∃ ε > (0 : ℝ), ∀ x : K.carrier,
      (x : ℝ) < K.lo + ε ∨ K.hi - ε < (x : ℝ) → (emb F hs hd hf) x = x :=
    fun F hs hd hf => ⟨1 / 24, by norm_num, fun x hx => Subtype.ext (hf x (hx.elim
      (fun h => le_trans (by linarith [show K.lo = -(1 / 3) + η / 3 from rfl]) (neg_le_abs _))
      fun h => le_trans (by linarith [show K.hi = 1 / 3 - η / 3 from rfl]) (le_abs_self _)))⟩
  have hL : Sector.IsLeftCollapse Ψ :=
    ⟨(contDiff_reflect_fun hΦs hΦd).1, (contDiff_reflect_fun hΦs hΦd).2, η, hη0,
      fun s hs => left_lo s hs.le, fun s hs => left_hi s (by linarith)⟩
  exact ⟨{
    right := Φ
    left := Ψ
    shift := θ
    margin := δ
    margin_pos := by show 0 < η / 3; linarith
    margin_lt := by show η / 3 < 1 / 12; linarith
    isRightCollapse := hL
    isLeftCollapse := hL
    mirror := fun _ => rfl
    right_lo := fun s hs => right_lo s (by linarith [show δ = η / 3 from rfl])
    right_hi := fun s hs => right_hi s (by linarith [show δ = η / 3 from rfl])
    left_lo := fun s hs => left_lo s (by linarith [show δ = η / 3 from rfl])
    left_hi := fun s hs => left_hi s (by linarith [show δ = η / 3 from rfl])
    margin_lt_right := by
      show η / 3 < _
      linarith
    left_lt_margin := by
      show -Φ (-0) < -(η / 3)
      rw [neg_zero]
      linarith
    shift_contDiff := hθs
    shift_deriv := hθd
    shift_collapse := hcollapse
    shift_fixed := fun s hs => hθfix s (hs.elim
      (fun h => le_trans (by linarith [show δ = η / 3 from rfl]) (neg_le_abs _))
      fun h => le_trans (by linarith [show δ = η / 3 from rfl]) (le_abs_self _))
    gap := K
    gap_lo := rfl
    gap_hi := rfl
    first := emb A hAs hAd hAfix
    second := emb B hBs hBd hBfix
    firstInv := emb A' hA's hA'd hA'fix
    secondInv := emb B' hB's hB'd hB'fix
    range_first := hrange A A' hAs hAd hAfix hA'fix hA'd hAA'
    range_second := hrange B B' hBs hBd hBfix hB'fix hB'd hBB'
    isPreserving_first := fun x y h => hAm h
    isPreserving_second := fun x y h => (strictMono_of_deriv_pos hBd) h
    fixed_first := hfixed A hAs hAd hAfix
    fixed_second := hfixed B hBs hBd hBfix
    first_comp := Interval.Emb.ext (funext fun x => Subtype.ext (hAA' x))
    second_comp := Interval.Emb.ext (funext fun x => Subtype.ext (hBB' x))
    commutator_eq := fun _ => rfl }⟩

end FieldTheoryResults.ConformalNets
