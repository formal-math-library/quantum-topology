/-
The sides of a chart on which the two ends of a translated line lie.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.DiscCharts
import Canon.Lemmas.BorderedFloer.CurvePosition.Finiteness
import Canon.Lemmas.BorderedFloer.CurvePosition.Turning

/-!
# Linked ends

In a chart of `W` the height is invariant under `W`, so bands of bounded height are compact up to
`W`.  If no power of `W'` other than one carries a translate by `g` to a translate along `W`, an
equivariant curve of `W'` translated by `g` leaves every band at both ends.  Whether it leaves on
opposite sides depends neither on the chart, nor on the curve, nor on the choice of `g` in its
double coset, and is kept under conjugation and reversal.

## Main definitions

* `BorderedFloer.CurveFloer.Separates`: the two ends lie on opposite sides.
* `BorderedFloer.CurveFloer.LinkedEnds`: the invariant of two periods and a translation.

## Main results

* `BorderedFloer.CurveFloer.linkedEnds_iff_separates`: any chart and any curve show it.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition

variable {W W' g : FreeGroup (Fin 2)} {L L' : ℝ → ℝ × ℝ}

/-- No power of `W'` but the first carries the translation `g` to one along `W`. -/
def HasNoCommonPeriod (W W' g : FreeGroup (Fin 2)) : Prop :=
  ∀ m n : ℤ, W ^ m * g = g * W' ^ n → n = 0

/-- The translates by `g` of the two ends of `L` lie on opposite sides in the chart. -/
def Separates (Φ : DiscChart W) (g : FreeGroup (Fin 2)) (L : ℝ → ℝ × ℝ) : Prop :=
  ∃ T : ℝ, ∀ s ≥ T, ∀ t ≤ -T, (Φ.toFun (act g (L s))).2 * (Φ.toFun (act g (L t))).2 < 0

/-- The ends of the lines of `W` and of `W'` translated by `g` are linked: in some chart of `W`
they separate. -/
def LinkedEnds (W W' g : FreeGroup (Fin 2)) : Prop :=
  ∃ (Φ : DiscChart W) (L : ℝ → ℝ × ℝ), IsEquivariantCurve W' L ∧ Separates Φ g L

/-- An equivariant curve over whole periods. -/
theorem act_zpow_apply (hL : IsEquivariantCurve W L) (t : ℝ) (n : ℤ) :
    L (t + n) = act (W ^ n) (L t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hL.2.2, ih, ← act_mul _ _ (hL.2.1 t), zpow_add_one,
      (Commute.self_zpow W _).eq]
  | pred n ih =>
    push_cast at ih ⊢
    have h := hL.2.2 (t + (-(n : ℝ) - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at h
    have e := congrArg (act W⁻¹) h
    rw [← act_mul _ _ (hL.2.1 t), ← act_mul _ _ (hL.2.1 _), inv_mul_cancel, act_one] at e
    rw [← e]
    congr 1
    rw [zpow_sub_one, ← (Commute.self_zpow W (-(n : ℤ))).inv_left.eq]

namespace DiscChart

variable (Φ : DiscChart W)

/-- The height is invariant under the powers of `W`. -/
theorem height_act_zpow (m : ℤ) {z : ℝ × ℝ} (hz : z ∈ disc) :
    (Φ.toFun (act (W ^ m) z)).2 = (Φ.toFun z).2 := by
  rw [Φ.shift_zpow m hz]
  simp

/-- The part of a band over one period. -/
def bandPiece (B : ℝ) : Set (ℝ × ℝ) :=
  Φ.invFun '' (Icc 0 1 ×ˢ Icc (-B) B)

/-- The part of a band over one period is compact. -/
theorem isCompact_bandPiece (B : ℝ) : IsCompact (Φ.bandPiece B) :=
  (isCompact_Icc.prod isCompact_Icc).image Φ.contDiff_invFun.continuous

/-- The part of a band lies in the disc. -/
theorem bandPiece_subset (B : ℝ) : Φ.bandPiece B ⊆ disc :=
  image_subset_iff.2 fun p _ => Φ.invFun_mem p

/-- A point of a band is a translate along `W` of one of its part over one period. -/
theorem exists_zpow_mem_bandPiece {B : ℝ} {z : ℝ × ℝ} (hz : z ∈ disc)
    (hB : |(Φ.toFun z).2| ≤ B) : ∃ m : ℤ, ∃ w ∈ Φ.bandPiece B, z = act (W ^ m) w := by
  set x := (Φ.toFun z).1
  set p : ℝ × ℝ := (Int.fract x, (Φ.toFun z).2) with hp
  refine ⟨⌊x⌋, Φ.invFun p, ⟨p, ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
    abs_le.1 hB⟩, rfl⟩, Φ.injOn_toFun hz (act_mem_disc _ (Φ.invFun_mem p)) ?_⟩
  rw [Φ.shift_zpow _ (Φ.invFun_mem p), Φ.right_inv, hp]
  ext <;> simp [x]

/-- The height is bounded on a compact piece of the disc. -/
theorem exists_height_le {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hd : K ⊆ disc) :
    ∃ B, ∀ z ∈ K, |(Φ.toFun z).2| ≤ B := by
  have hc : ContinuousOn (fun z => |(Φ.toFun z).2|) K := fun z hz =>
    ((Φ.contDiffAt_toFun z (hd hz)).continuousAt.snd.abs).continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).bddAbove
  exact ⟨B, fun z hz => hB (mem_image_of_mem _ hz)⟩

/-- Outside a band the heights in two charts have signs that agree up to one common sign. -/
theorem exists_sign_eq (Ψ : DiscChart W) : ∃ B, ∃ ε : ℝ, ∀ z ∈ disc, B < |(Φ.toFun z).2| →
    0 < ε * (Φ.toFun z).2 * (Ψ.toFun z).2 := by
  -- the band `|y| ≤ 1` of `Ψ` lies in a band of `Φ`, and this in one of `Ψ`
  obtain ⟨B, hB⟩ := Φ.exists_height_le (Ψ.isCompact_bandPiece 1) (Ψ.bandPiece_subset 1)
  obtain ⟨C, hC⟩ := Ψ.exists_height_le (Φ.isCompact_bandPiece (max B 1)) (Φ.bandPiece_subset _)
  set f : ℝ × ℝ → ℝ := fun p => (Ψ.toFun (Φ.invFun p)).2
  have hf : Continuous f := continuous_iff_continuousAt.2 fun p =>
    ((Ψ.contDiffAt_toFun _ (Φ.invFun_mem p)).continuousAt.comp
      Φ.contDiff_invFun.continuous.continuousAt).snd
  have hout : ∀ p : ℝ × ℝ, max B 1 < |p.2| → f p ≠ 0 := by
    intro p hp h0
    obtain ⟨m, w, hw, e⟩ := Ψ.exists_zpow_mem_bandPiece (B := 1) (Φ.invFun_mem p)
      (by rw [show (Ψ.toFun (Φ.invFun p)).2 = 0 from h0]; simp)
    have h := Φ.height_act_zpow m (Ψ.bandPiece_subset 1 hw)
    rw [← e, Φ.right_inv] at h
    rw [h] at hp
    linarith [hB w hw, le_max_left B 1]
  have half : ∀ s : Set ℝ, Convex ℝ s → (∀ y ∈ s, max B 1 < |y|) → ∀ p q : ℝ × ℝ,
      p.2 ∈ s → q.2 ∈ s → 0 < f p * f q := by
    intro s hs hsB p q hp hq
    have hconn : IsPreconnected (f '' (univ ×ˢ s)) :=
      ((convex_univ.prod hs).isPreconnected).image f hf.continuousOn
    have h0 : (0 : ℝ) ∉ f '' (univ ×ˢ s) := fun ⟨r, hr, e⟩ => hout r (hsB _ hr.2) e
    have hp' : f p ∈ f '' (univ ×ˢ s) := mem_image_of_mem f ⟨mem_univ _, hp⟩
    have hq' : f q ∈ f '' (univ ×ˢ s) := mem_image_of_mem f ⟨mem_univ _, hq⟩
    rcases lt_trichotomy (f p) 0 with a | a | a <;> rcases lt_trichotomy (f q) 0 with b | b | b
    · exact mul_pos_of_neg_of_neg a b
    · exact absurd (b ▸ hq') h0
    · exact absurd (hconn.Icc_subset hp' hq' ⟨a.le, b.le⟩) h0
    · exact absurd (a ▸ hp') h0
    · exact absurd (a ▸ hp') h0
    · exact absurd (a ▸ hp') h0
    · exact absurd (hconn.Icc_subset hq' hp' ⟨b.le, a.le⟩) h0
    · exact absurd (b ▸ hq') h0
    · exact mul_pos a b
  set b := max B 1 + 1
  have hb : max B 1 < |b| := by
    rw [abs_of_pos (by linarith [le_max_right B 1])]
    linarith
  have up := half (Ioi (max B 1)) (convex_Ioi _) fun y hy => lt_of_lt_of_le hy (le_abs_self y)
  have down := half (Iio (-max B 1)) (convex_Iio _) fun y hy => by
    rw [mem_Iio] at hy
    linarith [neg_le_abs y]
  have hbI : b ∈ Ioi (max B 1) := by simp [b]
  have hbI' : -b ∈ Iio (-max B 1) := by simp [b]
  have hopp : f (0, b) * f (0, -b) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hout (0, b) hb) (hout (0, -b) (by simpa using hb)))
      with h | h
    · exact h
    -- a point below both half planes would have to lie in the band
    exfalso
    set t : ℝ := if 0 < f (0, b) then -(C + 1) else C + 1
    set p := Φ.toFun (Ψ.invFun (0, t))
    have hfp : f p = t := by
      simp only [f, p]
      rw [Φ.left_inv _ (Ψ.invFun_mem _), Ψ.right_inv]
    have hsign : f (0, b) * t ≤ -|f (0, b)| * (C + 1) := by
      simp only [t]
      split_ifs with g
      · rw [abs_of_pos g]; linarith
      · rw [abs_of_nonpos (not_lt.1 g)]; linarith
    by_cases hband : |p.2| ≤ max B 1
    · obtain ⟨m, w, hw, e⟩ := Φ.exists_zpow_mem_bandPiece (Ψ.invFun_mem (0, t)) hband
      have hw' := Ψ.height_act_zpow m (Φ.bandPiece_subset _ hw)
      rw [← e, Ψ.right_inv] at hw'
      have := hC w hw
      rw [← hw'] at this
      simp only [t] at this
      split_ifs at this
      · rw [abs_neg] at this
        linarith [le_abs_self (C + 1)]
      · linarith [le_abs_self (C + 1)]
    · have hC0 : 0 ≤ C := le_trans (abs_nonneg _)
        (hC _ ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩,
          by simp, by simp⟩, rfl⟩)
      rcases lt_abs.1 (not_le.1 hband) with h' | h'
      · have := up (0, b) p hbI h'
        rw [hfp] at this
        nlinarith [abs_nonneg (f (0, b))]
      · have := down (0, -b) p hbI' (by simp only [mem_Iio]; linarith)
        rw [hfp] at this
        have hneg : f (0, b) * t < 0 := by
          nlinarith [abs_pos.2 (hout (0, b) hb)]
        nlinarith [mul_neg_of_neg_of_pos hneg this, mul_nonneg (mul_self_nonneg t) h.le]
  refine ⟨max B 1, f (0, b), fun z hz hzB => ?_⟩
  have hfz : f (Φ.toFun z) = (Ψ.toFun z).2 := by simp only [f]; rw [Φ.left_inv z hz]
  rcases lt_abs.1 hzB with h | h
  · have h1 := up (0, b) (Φ.toFun z) hbI h
    rw [hfz] at h1
    nlinarith [le_max_right B 1]
  · have h1 := down (0, -b) (Φ.toFun z) hbI' (by simp only [mem_Iio]; linarith)
    rw [hfz] at h1
    nlinarith [le_max_right B 1, mul_pos_of_neg_of_neg hopp (show (Φ.toFun z).2 < 0 by
      linarith [le_max_right B 1]), sq_nonneg (f (0, -b))]

end DiscChart

/-- Translates of a compact piece leave a band for almost all powers of the second period. -/
theorem HasNoCommonPeriod.exists_avoid (hg : HasNoCommonPeriod W W' g) (Φ : DiscChart W)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hd : K ⊆ disc) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ |n| → ∀ w ∈ K,
      B < |(Φ.toFun (act (g * W' ^ n) w)).2| := by
  have hfin := finite_translates_of_isCompact (Φ.isCompact_bandPiece B) (Φ.bandPiece_subset B) hK hd
  set G := {h | ∃ z ∈ Φ.bandPiece B, ∃ w ∈ K, z = act h w}
  have hS : (⋃ h ∈ G, {n : ℤ | ∃ m : ℤ, g * W' ^ n = W ^ m * h}).Finite := by
    refine hfin.biUnion fun h _ => Set.Subsingleton.finite ?_
    rintro n ⟨m, e⟩ n' ⟨m', e'⟩
    refine (sub_eq_zero.1 (hg (m - m') (n - n') ?_)).symm ▸ rfl
    have e₁ : h = W ^ (-m') * (g * W' ^ n') := by rw [e', zpow_neg, inv_mul_cancel_left]
    rw [e₁, ← mul_assoc, ← mul_assoc, ← zpow_add, ← sub_eq_add_neg] at e
    rw [zpow_sub W' n n', ← mul_assoc, e, mul_inv_cancel_right]
  obtain ⟨N, hN⟩ := (hS.image Int.natAbs).bddAbove
  refine ⟨N + 1, fun n hn w hw => ?_⟩
  by_contra hle
  obtain ⟨m, z, hz, e⟩ := Φ.exists_zpow_mem_bandPiece (act_mem_disc _ (hd hw)) (not_lt.1 hle)
  have hmem : W ^ (-m) * (g * W' ^ n) ∈ G := by
    refine ⟨z, hz, w, hw, ?_⟩
    rw [act_mul _ _ (hd hw), e, ← act_mul _ _ (Φ.bandPiece_subset B hz), zpow_neg, inv_mul_cancel,
      act_one]
  have hbd : n.natAbs ≤ N := hN (mem_image_of_mem _
    (mem_biUnion hmem ⟨m, by rw [zpow_neg, mul_inv_cancel_left]⟩))
  rw [Int.abs_eq_natAbs] at hn
  omega

/-- Both ends of a translated line leave every band, together with the segments to another
line of the same period. -/
theorem HasNoCommonPeriod.exists_lt_height (hg : HasNoCommonPeriod W W' g) (Φ : DiscChart W)
    (hL : IsEquivariantCurve W' L) (hL' : IsEquivariantCurve W' L') (B : ℝ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → ∀ u ∈ Icc (0 : ℝ) 1,
      B < |(Φ.toFun (act (g * W' ^ ⌊t⌋)
        ((1 - u) • L (Int.fract t) + u • L' (Int.fract t)))).2| := by
  set K := (fun p : ℝ × ℝ => (1 - p.1) • L p.2 + p.1 • L' p.2) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by
    have := hL.1; have := hL'.1
    fun_prop)
  have hd : K ⊆ disc := image_subset_iff.2 fun p hp =>
    convex_disc (hL.2.1 _) (hL'.2.1 _) (by linarith [hp.1.2]) hp.1.1 (by ring)
  obtain ⟨N, hN⟩ := hg.exists_avoid Φ hK hd B
  refine ⟨N + 1, fun t ht u hu => hN _ ?_ _ ⟨(u, Int.fract t),
    ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩⟩
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have : ((N : ℤ) : ℝ) ≤ |(⌊t⌋ : ℝ)| := by
    push_cast
    rcases le_abs.1 ht with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  exact_mod_cast this

/-- The translate of a curve, from the piece over one period. -/
theorem act_floor_fract (hL : IsEquivariantCurve W' L) (t : ℝ) :
    act (g * W' ^ ⌊t⌋) (L (Int.fract t)) = act g (L t) := by
  rw [act_mul _ _ (hL.2.1 _), ← act_zpow_apply hL, Int.fract_add_floor]

/-- Two curves with one period have their ends on the same sides. -/
theorem Separates.of_curve {Φ : DiscChart W} (hs : Separates Φ g L)
    (hg : HasNoCommonPeriod W W' g) (hL : IsEquivariantCurve W' L)
    (hL' : IsEquivariantCurve W' L') : Separates Φ g L' := by
  obtain ⟨T, hT⟩ := hs
  obtain ⟨T', hT'⟩ := hg.exists_lt_height Φ hL hL' 0
  have key : ∀ t, T' ≤ |t| → 0 < (Φ.toFun (act g (L t))).2 * (Φ.toFun (act g (L' t))).2 := by
    intro t ht
    set h : ℝ → ℝ := fun u => (Φ.toFun (act (g * W' ^ ⌊t⌋)
      ((1 - u) • L (Int.fract t) + u • L' (Int.fract t)))).2
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • L (Int.fract t) + u • L' (Int.fract t) ∈ disc :=
      fun u hu => convex_disc (hL.2.1 _) (hL'.2.1 _) (by linarith [hu.2]) hu.1 (by ring)
    have hc : ContinuousOn h (Icc 0 1) := fun u hu => by
      have h₁ : ContinuousAt (fun z => (Φ.toFun (act (g * W' ^ ⌊t⌋) z)).2)
          ((1 - u) • L (Int.fract t) + u • L' (Int.fract t)) :=
        ((Φ.contDiffAt_toFun _ (act_mem_disc _ (hm u hu))).continuousAt.comp
          ((exists_hasFDerivAt_act _ (hm u hu)).1.continuousAt)).snd
      exact ContinuousAt.comp_continuousWithinAt (g := fun z => (Φ.toFun (act (g * W' ^ ⌊t⌋) z)).2)
        (f := fun u : ℝ => (1 - u) • L (Int.fract t) + u • L' (Int.fract t)) h₁
        (Continuous.continuousWithinAt (by fun_prop))
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, h u ≠ 0 := fun u hu e => by
      have := hT' t ht u hu
      simp only [h] at e
      rw [e, abs_zero] at this
      exact lt_irrefl _ this
    have e₀ : h 0 = (Φ.toFun (act g (L t))).2 := by simp [h, act_floor_fract hL]
    have e₁ : h 1 = (Φ.toFun (act g (L' t))).2 := by simp [h, act_floor_fract hL']
    rw [← e₀, ← e₁]
    by_contra hle
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨u, hu, e⟩ := intermediate_value_Icc' zero_le_one hc ⟨b, a⟩
      exact hne u hu e
    · obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hc ⟨a, b⟩
      exact hne u hu e
  refine ⟨max (max T T') 0, fun s hs t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  have ht' : T ≤ -t ∧ T' ≤ -t := by
    have := le_max_left (max T T') 0
    exact ⟨by linarith [le_max_left T T'], by linarith [le_max_right T T']⟩
  have h := hT s hs.1.1 t (by linarith)
  have k₁ := key s (le_trans hs.1.2 (le_abs_self s))
  have k₂ := key t (le_trans ht'.2 (neg_le_abs t))
  nlinarith [mul_pos k₁ k₂]

/-- Two charts see the ends on opposite sides together. -/
theorem Separates.of_chart {Φ : DiscChart W} (hs : Separates Φ g L) (Ψ : DiscChart W)
    (hg : HasNoCommonPeriod W W' g) (hL : IsEquivariantCurve W' L) : Separates Ψ g L := by
  obtain ⟨T, hT⟩ := hs
  obtain ⟨B, ε, hB⟩ := Φ.exists_sign_eq Ψ
  obtain ⟨T', hT'⟩ := hg.exists_lt_height Φ hL hL B
  have key : ∀ t, T' ≤ |t| → 0 < ε * (Φ.toFun (act g (L t))).2 * (Ψ.toFun (act g (L t))).2 := by
    intro t ht
    have := hT' t ht 0 ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero, act_floor_fract hL] at this
    exact hB _ (act_mem_disc g (hL.2.1 t)) this
  refine ⟨max (max T T') 0, fun s hs t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  have ht' : T ≤ -t ∧ T' ≤ -t := by
    have := le_max_left (max T T') 0
    exact ⟨by linarith [le_max_left T T'], by linarith [le_max_right T T']⟩
  have h := hT s hs.1.1 t (by linarith)
  have k₁ := key s (le_trans hs.1.2 (le_abs_self s))
  have k₂ := key t (le_trans ht'.2 (neg_le_abs t))
  by_contra hle
  nlinarith [mul_pos k₁ k₂, mul_nonneg (mul_nonneg (sq_nonneg ε) (neg_nonneg.2 h.le)) (not_lt.1 hle)]

/-- Any chart and any curve show whether ends are linked. -/
theorem linkedEnds_iff_separates (hg : HasNoCommonPeriod W W' g) (Φ : DiscChart W)
    (hL : IsEquivariantCurve W' L) : LinkedEnds W W' g ↔ Separates Φ g L :=
  ⟨fun ⟨_, _, hM, h⟩ => (h.of_chart Φ hg hM).of_curve hg hM hL, fun h => ⟨Φ, L, hL, h⟩⟩

end BorderedFloer.CurveFloer
