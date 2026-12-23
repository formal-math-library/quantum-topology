/-
Coordinates of the slopes and times of a box at two neighbouring strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Tracks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCoordinates

/-!
# Coordinates of a box at two strands

For two neighbouring strands of one point the slopes are read through the arc of the point, turned
round and scaled, so that the arc is affine in them, and squashed to the slopes of a row with legs.
The times are squashed to stay below the holes, except in a window of slopes about the two strands,
free of other legs, where they rise to the time of the seam.

## Main definitions

* `Canon.BHMVPlanar.capLow`, `Canon.BHMVPlanar.capHigh`: the window of slopes.
* `Canon.BHMVPlanar.LegCoordinates`: what the coordinates satisfy.

## Main results

* `Canon.BHMVPlanar.legSlope_notMem_capWindow`
* `Canon.BHMVPlanar.exists_legCoordinates`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize bundleSize)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {c : Fin n → ℕ} {ε : ℝ} {i : Fin n} {k k' : Fin (c i)}

/-- The lower end of the window of two neighbouring strands. -/
def capLow (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) (i : Fin n) (k' : Fin (c i)) : ℝ :=
  strandSlope g c i k' - 2 * ε

/-- The upper end of the window of two neighbouring strands. -/
def capHigh (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) (i : Fin n) (k : Fin (c i)) : ℝ :=
  strandSlope g c i k + 2 * ε

/-- The window is a step and four half widths long. -/
theorem strandSlope_sub (hk : (k : ℕ) + 1 = k') :
    strandSlope g c i k' = strandSlope g c i k - slotStep g c i := by
  have : ((k : ℕ) : ℝ) + 1 = (k' : ℕ) := by exact_mod_cast hk
  simp only [strandSlope, ← this]
  ring

/-- The window with a margin keeps inside the slot. -/
theorem capWindow_mem (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k') :
    slopeBase g ≤ capLow g c ε i k' - ε ∧ capLow g c ε i k' < capHigh g c ε i k ∧
      capHigh g c ε i k + ε ≤ slopeBase g + slopeSpan g := by
  have h1 := strandSlope_mem (g := g) c i k
  have h2 := strandSlope_mem (g := g) c i k'
  obtain ⟨h3, h4, -⟩ := slotStart_mem (g := g) i
  have hs := hε.2 i
  have he := strandSlope_sub (g := g) hk
  have h0 := hε.1
  simp only [capLow, capHigh, mem_Icc] at *
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Other legs miss the window** with its margin. -/
theorem legSlope_notMem_capWindow (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k')
    {q : Fin (bundleSize c)} (h₁ : q ≠ legPlace c i k) (h₂ : q ≠ legPlace c i k') :
    legSlope g c q ∉ Icc (capLow g c ε i k' - ε) (capHigh g c ε i k + ε) := by
  obtain ⟨j, l, rfl⟩ := exists_legPlace c q
  rw [legSlope_legPlace]
  have h0 := hε.1
  have hs := hε.2 i
  have hk' : ((k : ℕ) : ℝ) + 1 = (k' : ℕ) := by exact_mod_cast hk
  have hl := strandSlope_mem (g := g) c j l
  have hm := strandSlope_mem (g := g) c i k
  have hm' := strandSlope_mem (g := g) c i k'
  have hstep := slotStep_pos (g := g) c j
  simp only [capLow, capHigh, mem_Icc] at *
  rintro ⟨hlo, hhi⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := (slotStart_mem (g := g) i).2.2 j hij
    linarith
  · have h3 : (l : ℕ) + 1 ≤ k ∨ (k' : ℕ) + 1 ≤ l := by
      rcases lt_trichotomy (l : ℕ) k with h | h | h
      · exact .inl h
      · exact absurd (congrArg (legPlace c i) (Fin.ext h)) h₁
      · rcases lt_trichotomy (l : ℕ) k' with h' | h' | h'
        · omega
        · exact absurd (congrArg (legPlace c i) (Fin.ext h')) h₂
        · exact .inr h'
    simp only [strandSlope] at hlo hhi
    rcases h3 with h3 | h3
    · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h3
      nlinarith
    · have : ((k' : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h3
      nlinarith
  · have := (slotStart_mem (g := g) j).2.2 i hij
    linarith

/-- The slope of an arc lies between two lines of one negative slope. -/
theorem rimSlope_bounds (hε : IsThin g c ε) (hc : c i ≠ 0) (t : ℝ) :
    slotStart g i - 2 * c i * ε * (t + 1) ≤ rimSlope g c ε i t ∧
      rimSlope g c ε i t ≤ slotStart g i + slopeSpan g / n - 2 * c i * ε * (t - 1) := by
  have hcp : (1 : ℝ) ≤ c i := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hc)
  have h0 := hε.1
  have hs := hε.2 i
  have hmul := slotStep_mul (g := g) c i
  have hsum : ∀ s : Finset ℕ, ∀ u : ℕ → ℝ,
      0 ≤ ∑ l ∈ s, smoothTransition (u l) ∧ ∑ l ∈ s, smoothTransition (u l) ≤ s.card := fun s u =>
    ⟨Finset.sum_nonneg fun l _ => smoothTransition.nonneg _,
      (Finset.sum_le_sum fun l _ => smoothTransition.le_one _).trans (by simp)⟩
  obtain ⟨h1, h2⟩ := hsum (Finset.range (c i - 1))
    fun l => c i * (t - (-1 + (2 * l + 1) / c i) - 1 / (2 * c i))
  rw [Finset.card_range, Nat.cast_sub (Nat.pos_of_ne_zero hc), Nat.cast_one] at h2
  rw [rimSlope, if_neg hc]
  have e : 2 * (c i : ℝ) * ε * (t - (-1 + 1 / c i)) = 2 * c i * ε * (t + 1) - 2 * ε := by
    field_simp
    ring
  have h3 := mul_nonneg (show (0 : ℝ) ≤ slotStep g c i - 4 * ε by linarith) h1
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ slotStep g c i - 4 * ε by linarith)
  rw [e]
  constructor <;> nlinarith

/-- What the coordinates of a box at two strands satisfy: the slopes `slope X`, which along the
arc of the point are the arc turned round and scaled by `scale`, their inverse `place` on the row,
and the times `time X Y`. -/
structure LegCoordinates (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) (i : Fin n) (k k' : Fin (c i)) where
  /-- The scale along the arc. -/
  scale : ℝ
  /-- The slopes. -/
  slope : ℝ → ℝ
  /-- The coordinates of the places of the row. -/
  place : ℝ → ℝ
  /-- The times. -/
  time : ℝ → ℝ → ℝ
  /-- The scale is at least one. -/
  one_le_scale : 1 ≤ scale
  /-- The slopes are smooth. -/
  contDiff_slope : ContDiff ℝ ∞ slope
  /-- They increase. -/
  deriv_slope_pos : ∀ X, 0 < deriv slope X
  /-- They are slopes of the row with a margin. -/
  slope_mem : ∀ X, slope X * crossHeight g ∈ Icc (-(1 / 100) : ℝ) (3 * g + 63 / 50)
  /-- Along the arc they are the arc. -/
  slope_eq : ∀ r ∈ Icc (-1 : ℝ) 1, slope (-(r / scale)) = rimSlope g c ε i r
  /-- The places are continuous and increase. -/
  strictMono_place : StrictMono place
  /-- The places are continuous. -/
  continuous_place : Continuous place
  /-- The slope at a place of the row is its slope. -/
  slope_place : ∀ x ∈ Icc 0 ((slopeBase g + slopeSpan g) * crossHeight g),
    slope (place x) = x / crossHeight g ∧ |place x| < 1
  /-- The times are smooth. -/
  contDiff_time : ContDiff ℝ ∞ (uncurry time)
  /-- They increase. -/
  deriv_time_pos : ∀ X Y, 0 < deriv (time X) Y
  /-- They start above the lowest level and end below the second one. -/
  time_mem : ∀ X Y, time X Y ∈ Ioo (-(99 / 50) : ℝ) 1
  /-- In the lower strip they are the height less two. -/
  time_of_le : ∀ X, ∀ Y ∈ Icc (1 / 25 : ℝ) 1, time X Y = Y - 2
  /-- In the window they are so up to above the seam. -/
  time_of_window : ∀ X, slope X ∈ Icc (capLow g c ε i k') (capHigh g c ε i k) →
    ∀ Y ∈ Icc (1 / 25 : ℝ) (5 / 2), time X Y = Y - 2
  /-- Outside the window with its margin they stay below the holes. -/
  time_lt : ∀ X, slope X ∉ Ioo (capLow g c ε i k' - ε) (capHigh g c ε i k + ε) →
    ∀ Y, time X Y < -(49 / 50)
  /-- Below the seam they are negative. -/
  time_neg : ∀ X, ∀ Y < 2, time X Y < 0

/-- **Coordinates of a box at two strands** exist. -/
theorem exists_legCoordinates (hε : IsThin g c ε) (hk : (k : ℕ) + 1 = k') :
    Nonempty (LegCoordinates g c ε i k k') := by
  have hc : c i ≠ 0 := k.pos.ne'
  have hcp : (1 : ℝ) ≤ c i := Nat.one_le_cast.2 k.pos
  have h0 := hε.1
  have hy := crossHeight_pos g
  have hX := slopeBase_mul_crossHeight g
  have hd0 := slopeSpan_mem g
  obtain ⟨hst, hst', -⟩ := slotStart_mem (g := g) i
  obtain ⟨hl, hlh, hh⟩ := capWindow_mem hε hk
  set b := slopeBase g + slopeSpan g
  have hb0 : 0 < b := add_pos (slopeBase_pos g) hd0.1
  have hcε : 0 < 2 * (c i : ℝ) * ε := by positivity
  -- the arc turned round and scaled
  set R := b / (2 * c i * ε) + 2 with hR
  have hR2 : 2 ≤ R := le_add_of_nonneg_left (div_pos hb0 hcε).le
  have hRm : 2 * (c i : ℝ) * ε * (R - 2) = b := by
    rw [hR, add_sub_cancel_right, mul_div_cancel₀ _ hcε.ne']
  set F := fun X => rimSlope g c ε i (-(R * X)) with hF
  have hFm : StrictMono F := fun X X' h => strictAnti_rimSlope hε i (by nlinarith)
  have hFc : ContDiff ℝ ∞ F :=
    (contDiff_rimSlope c ε i).comp (contDiff_const.mul contDiff_id).neg
  have hF' : ∀ X, 0 < deriv F X := fun X => by
    have h := ((((contDiff_rimSlope (g := g) c ε i).differentiable (by simp))
      (-(R * X))).hasDerivAt.comp X (((hasDerivAt_id X).const_mul R).neg))
    rw [show F = rimSlope g c ε i ∘ (-fun y => R * id y) from rfl, h.deriv]
    nlinarith [deriv_rimSlope_neg (g := g) hε i (-(R * X))]
  have hFhi : b < F 1 := by
    have := (rimSlope_bounds hε hc (-(R * 1))).1
    have e : 2 * (c i : ℝ) * ε * (-(R * 1) + 1) = -b - 2 * c i * ε := by
      linear_combination -hRm
    simp only [hF]
    linarith [slopeBase_pos g]
  have hFlo : F (-1) < 0 := by
    have := (rimSlope_bounds hε hc (-(R * -1))).2
    have e : 2 * (c i : ℝ) * ε * (-(R * -1) - 1) = b + 2 * c i * ε := by
      linear_combination hRm
    simp only [hF]
    linarith
  have hsurj : Surjective F := fun s => by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |s| + |slotStart g i| + slopeSpan g / n + 1 := ⟨_, rfl⟩
    set Y := M / (2 * c i * ε * R) + 1 with hY
    have hM0 : 0 ≤ M := by rw [hM]; positivity [hd0.1]
    have hY' : 1 ≤ Y := le_add_of_nonneg_left (by positivity)
    have e : 2 * (c i : ℝ) * ε * R * Y = M + 2 * c i * ε * R := by
      rw [hY]; field_simp
    refine mem_range_of_exists_le_of_exists_ge hFc.continuous ⟨-Y, ?_⟩ ⟨Y, ?_⟩
    · have := (rimSlope_bounds hε hc (-(R * -Y))).2
      simp only [hF]
      nlinarith [neg_abs_le s, le_abs_self (slotStart g i), mul_le_mul_of_nonneg_left hR2 hcε.le]
    · have := (rimSlope_bounds hε hc (-(R * Y))).1
      simp only [hF]
      nlinarith [le_abs_self s, neg_abs_le (slotStart g i), mul_le_mul_of_nonneg_left hR2 hcε.le,
        show 0 ≤ slopeSpan g / n from div_nonneg hd0.1.le (Nat.cast_nonneg n)]
  let G : ℝ ≃o ℝ := hFm.orderIsoOfSurjective F hsurj
  obtain ⟨ρ, hρ, hρ', hρid, hρmem⟩ := GilmerMasbaum.exists_squash
    (show -(1 / 100) / crossHeight g < 0 from div_neg_of_neg_of_pos (by norm_num) hy) hb0.le
    (show b < (3 * (g : ℝ) + 63 / 50) / crossHeight g by
      rw [lt_div_iff₀ hy]
      have : slopeSpan g * crossHeight g < 1 / 100 := by
        have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
        rw [slopeSpan, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [(crossWindow_mem g).1, (crossWindow_mem g).2, (crossHeight_mem g).2]
      simp only [b, crossPosition] at hX ⊢
      rw [add_mul, hX]
      linarith)
  obtain ⟨A, hA, hA', hAid, hAmem⟩ := GilmerMasbaum.exists_squash
    (show (1 / 50 : ℝ) < 1 / 25 by norm_num) (show (1 / 25 : ℝ) ≤ 1 by norm_num)
    (show (1 : ℝ) < 51 / 50 by norm_num)
  obtain ⟨B, hB, hB', hBid, hBmem⟩ := GilmerMasbaum.exists_squash
    (show (1 / 50 : ℝ) < 1 / 25 by norm_num) (show (1 / 25 : ℝ) ≤ 5 / 2 by norm_num)
    (show (5 / 2 : ℝ) < 3 by norm_num)
  -- the window
  set lo := capLow g c ε i k'
  set hi := capHigh g c ε i k
  let μ : ℝ → ℝ := fun s =>
    smoothTransition ((s - (lo - ε)) / ε) * smoothTransition ((hi + ε - s) / ε)
  have hμ : ContDiff ℝ ∞ μ := (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))
  have hμ01 : ∀ s, 0 ≤ μ s ∧ μ s ≤ 1 := fun s =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  set sl := ρ ∘ F
  refine ⟨⟨R, sl, fun x => G.symm (x / crossHeight g),
    fun X Y => (1 - μ (sl X)) * A Y + μ (sl X) * B Y - 2,
    by linarith, hρ.comp hFc, fun X => ?_, fun X => ?_, fun r hr => ?_, fun x x' h => ?_,
    G.symm.continuous.comp (continuous_id.div_const _), fun x hx => ?_, ?_, fun X Y => ?_,
    fun X Y => ?_, fun X Y hY => ?_, fun X hX Y hY => ?_, fun X hX Y => ?_, fun X Y hY => ?_⟩⟩
  · rw [deriv_comp X (hρ.differentiable (by simp) _) (hFc.differentiable (by simp) X)]
    exact mul_pos (hρ' _) (hF' X)
  · obtain ⟨h1, h2⟩ := hρmem (F X)
    rw [lt_div_iff₀ hy] at h2
    rw [div_lt_iff₀ hy] at h1
    exact ⟨h1.le, h2.le⟩
  · have e : -(R * -(r / R)) = r := by
      field_simp
    have := rimSlope_mem hε i hr
    simp only [sl, comp_apply, hF, e]
    exact hρid _ ⟨by linarith [slopeBase_pos g, this.1], by simp only [b]; linarith [this.2]⟩
  · exact G.symm.strictMono (div_lt_div_of_pos_right h hy)
  · have hxs : x / crossHeight g ∈ Icc 0 b := by
      rw [mem_Icc, le_div_iff₀ hy, zero_mul, div_le_iff₀ hy]
      exact hx
    have eF : F (G.symm (x / crossHeight g)) = x / crossHeight g := G.apply_symm_apply _
    refine ⟨by simp only [sl, comp_apply, eF]; exact hρid _ hxs, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      refine hFm.lt_iff_lt.1 ?_ <;> rw [eF]
    · linarith [hxs.1]
    · linarith [hxs.2]
  · exact (((contDiff_const.sub ((hμ.comp (hρ.comp hFc)).comp contDiff_fst)).mul
      (hA.comp contDiff_snd)).add (((hμ.comp (hρ.comp hFc)).comp contDiff_fst).mul
        (hB.comp contDiff_snd))).sub contDiff_const
  · have h := (((hA.differentiable (by simp) Y).hasDerivAt.const_mul (1 - μ (sl X))).add
      ((hB.differentiable (by simp) Y).hasDerivAt.const_mul (μ (sl X)))).sub_const 2
    refine lt_of_lt_of_eq ?_ (h.congr_of_eventuallyEq (.of_forall fun _ => rfl)).deriv.symm
    obtain ⟨h1, h2⟩ := hμ01 (sl X)
    rcases h1.eq_or_lt with e | e
    · rw [← e]; simpa using hA' Y
    · nlinarith [mul_pos e (hB' Y), hA' Y]
  · obtain ⟨h1, h2⟩ := hμ01 (sl X)
    obtain ⟨a0, a1⟩ := hAmem Y
    obtain ⟨b0, b1⟩ := hBmem Y
    rcases h1.eq_or_lt with e | e
    · simp only [← e]
      constructor <;> linarith
    · have l1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 a0.le)
      have l2 := mul_pos e (sub_pos.2 b0)
      have u1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 a1.le)
      have u2 := mul_pos e (sub_pos.2 b1)
      constructor <;> linarith
  · rw [hAid Y hY, hBid Y ⟨hY.1, by linarith [hY.2]⟩]
    ring
  · have e : μ (sl X) = 1 := by
      simp only [μ]
      rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ h0]; linarith [hX.1]),
        smoothTransition.one_of_one_le (by rw [le_div_iff₀ h0]; linarith [hX.2]), one_mul]
    rw [e, hBid Y hY]
    ring
  · have e : μ (sl X) = 0 := by
      simp only [μ]
      rcases not_and_or.1 hX with h | h
      · rw [smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) h0.le), zero_mul]
      · rw [smoothTransition.zero_of_nonpos (x := (hi + ε - sl X) / ε)
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) h0.le), mul_zero]
    rw [e]
    linarith [(hAmem Y).2]
  · obtain ⟨h1, h2⟩ := hμ01 (sl X)
    have hB2 : B Y < 2 := by
      have := strictMono_of_deriv_pos hB' hY
      rwa [hBid 2 ⟨by norm_num, by norm_num⟩] at this
    have hA2 : A Y ≤ 2 := by linarith [(hAmem Y).2]
    have u1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hA2)
    rcases h1.eq_or_lt with e | e
    · simp only [← e]
      linarith [(hAmem Y).2]
    · linarith [mul_pos e (sub_pos.2 hB2)]

end Canon.BHMVPlanar

end
