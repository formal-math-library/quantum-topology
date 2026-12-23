/-
The level between the two edges increases where it is small.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow

/-!
# The level increases where it is small

Between the edge of a side and that of a cut of small width the level `u = s + h m` increases
along the field wherever it is small, if the slab is narrow.  Deep inside, the barrier is small
there, so it grows at a rate of order `1/r²`; next to the edge either `s` is small, and increases,
or `h m²` is large.

## Main definitions

* `Canon.Sutured.BetweenData.between`

## Main results

* `Canon.Sutured.BetweenData.exists_level_increasing`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured.BetweenData

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

/-- The points between the edge of the side and that of the cut of width `ε`. -/
def between (_B : BetweenData h s φ) (ε : ℝ) : Set N :=
  {x | 0 ≤ h x ∧ Complex.normSq (φ x - 1) * h x ≤ ε}

include B in
theorem continuous_turnRate {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    Continuous (turnRate X φ) := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp B.contMDiff_map
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp B.contMDiff_map
  exact (hre.continuous.mul (contMDiff_rateAlong him hX).continuous).sub
    (him.continuous.mul (contMDiff_rateAlong hre hX).continuous)

include B in
theorem abs_re_le {x : N} (hx : 0 ≤ h x) : |(φ x).re| ≤ 1 ∧ |(φ x).im| ≤ 1 := by
  have := (B.norm_eq_one x hx).self_of_nhds
  exact ⟨(Complex.abs_re_le_norm _).trans this.le, (Complex.abs_im_le_norm _).trans this.le⟩

/-- A bound for all the rates of the data on the side. -/
theorem exists_rate_bound (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ C > 0, ∀ x, 0 ≤ h x → |s x| ≤ C ∧ |turnRate B.base φ x| ≤ C ∧
      ∀ r ∈ Ioc (0 : ℝ) 1,
        |rateAlong (B.field r) h x| ≤ C ∧ |rateAlong (B.field r) s x| ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => |s x| + |turnRate B.base φ x| +
    (|rateAlong B.base h x| + 2 * |rateAlong B.across h x|) +
    (|rateAlong B.base s x| + 2 * |rateAlong B.across s x|))
    ((((B.contMDiff_sign.continuous.abs.add (B.continuous_turnRate B.contMDiff_base).abs).add
      ((contMDiff_rateAlong B.contMDiff_height B.contMDiff_base).continuous.abs.add
        ((contMDiff_rateAlong B.contMDiff_height B.contMDiff_across).continuous.abs.const_mul
          2))).add
      ((contMDiff_rateAlong B.contMDiff_sign B.contMDiff_base).continuous.abs.add
        ((contMDiff_rateAlong B.contMDiff_sign B.contMDiff_across).continuous.abs.const_mul
          2))).continuousOn)
  refine ⟨max C 1, by positivity, fun x hx => ?_⟩
  have hb := hC (mem_image_of_mem _ (show x ∈ {x | 0 ≤ h x} from hx))
  have hm := le_max_left C 1
  have n1 := abs_nonneg (s x)
  have n2 := abs_nonneg (turnRate B.base φ x)
  have n3 := abs_nonneg (rateAlong B.base h x)
  have n4 := abs_nonneg (rateAlong B.across h x)
  have n5 := abs_nonneg (rateAlong B.base s x)
  have n6 := abs_nonneg (rateAlong B.across s x)
  refine ⟨by linarith, by linarith, fun r hr => ?_⟩
  have hsh := SlabAngle.abs_speedShift_le hr.1 hr.2 (B.abs_re_le hx).1
  have hbd : ∀ b v : ℝ, |b + SlabAngle.speedShift r (φ x) * v| ≤ |b| + 2 * |v| := fun b v =>
    (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
  rw [B.rate_field, B.rate_field]
  exact ⟨(hbd _ _).trans (by linarith), (hbd _ _).trans (by linarith)⟩

/-- Where the height and the sign are small the sign increases along the base field. -/
theorem exists_sign_rate (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ δ > 0, ∀ x, 0 ≤ h x → h x < δ → |s x| < δ → δ ≤ rateAlong B.base s x := by
  rcases {x | 0 ≤ h x}.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => absurd hx ?_⟩
    exact fun hx => (he.symm ▸ (show x ∈ {x | 0 ≤ h x} from hx) : x ∈ (∅ : Set N))
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
    ((B.contMDiff_height.continuous.max B.contMDiff_sign.continuous.abs).max
      (contMDiff_rateAlong B.contMDiff_sign B.contMDiff_base).continuous).continuousOn
  refine ⟨max (max (h x₀) |s x₀|) (rateAlong B.base s x₀), ?_, fun x hx h1 h2 => ?_⟩
  · by_cases hz : h x₀ = 0 ∧ s x₀ = 0
    · exact lt_max_of_lt_right (B.sign_base x₀ hz.1 hz.2)
    · refine lt_max_of_lt_left ?_
      rcases not_and_or.1 hz with hz | hz
      · exact lt_max_of_lt_left (lt_of_le_of_ne hx₀ (Ne.symm hz))
      · exact lt_max_of_lt_right (abs_pos.2 hz)
  · have hm : max (max (h x₀) |s x₀|) (rateAlong B.base s x₀) ≤
        max (max (h x) |s x|) (rateAlong B.base s x) := hmin (show x ∈ {x | 0 ≤ h x} from hx)
    rcases le_max_iff.1 hm with hm | hm
    · exact absurd hm (not_le.2 (max_lt h1 h2))
    · exact hm

theorem rate_level {r : ℝ} (hr : r ≠ 0) (x : N) : rateAlong (B.field r) (B.level r) x =
    rateAlong (B.field r) s x + (h x * rateAlong (B.field r)
      (fun y => SlabAngle.edgeFactor r (φ y)) x +
      SlabAngle.edgeFactor r (φ x) * rateAlong (B.field r) h x) := by
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => SlabAngle.edgeFactor r (φ y)) x :=
    MDifferentiableAt.comp x
      ((SlabAngle.contDiff_edgeFactor hr).differentiable (by simp) _).mdifferentiableAt
      (B.contMDiff_map.mdifferentiable (by simp) x)
  have hh := B.contMDiff_height.mdifferentiable (by simp) x
  rw [show B.level r = fun y => s y + h y * SlabAngle.edgeFactor r (φ y) from rfl,
    rateAlong_add _ (v := fun y => h y * SlabAngle.edgeFactor r (φ y))
      (B.contMDiff_sign.mdifferentiable (by simp) x) (hh.mul hm), rateAlong_mul _ hh hm]

/-- Next to the sheet the edge factor does not decrease along the field. -/
theorem rate_edgeFactor_nonneg {r : ℝ} (hr : 0 < r) {x : N} (hx : 0 ≤ h x)
    (hz : B.zone ≤ (φ x).re) :
    0 ≤ rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x := by
  have hh := B.zone_mem.1
  rw [B.rateAlong_edgeFactor_inner _ hr.ne' hx (by linarith), B.turn_field, B.turn_base x hx hz,
    B.turn_across x hx hz, mul_one]
  have h0 := SlabAngle.deriv_inner_nonneg hr (w := φ x) (by linarith)
  have h1 : 0 < 1 + (φ x).re := by linarith
  have e : deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
      (2 * (1 / 2 + SlabAngle.speedShift r (φ x)) / (r * (1 + (φ x).re))) / r =
      deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
        (1 / 2 + SlabAngle.speedShift r (φ x)) * (2 / (r ^ 2 * (1 + (φ x).re))) := by
    field_simp
  rw [e]
  exact mul_nonneg h0 (by positivity)

/-- Next to the edge and to the sheet either `s` is small, and increases, or `h m²` is large. -/
theorem rate_level_pos_near {C δ η w r : ℝ} (hr : 0 < r) {x : N} (hx : 0 ≤ h x) (hh : h x < η)
    (hηd : η ≤ B.depth) (hηC : η * (4 * (C + δ)) ≤ δ ^ 2) (hz : B.zone ≤ (φ x).re)
    (hC : |rateAlong (B.field r) s x| ≤ C) (hδ : 0 < δ)
    (hsign : |s x| < δ → δ ≤ rateAlong B.base s x) (hu : |B.level r x| ≤ w) (hwδ : w ≤ δ / 4)
    (hwm : w * |SlabAngle.edgeFactor r (φ x)| ≤ δ / 4) :
    0 < rateAlong (B.field r) (B.level r) x := by
  have hhd : h x < B.depth := hh.trans_le hηd
  obtain ⟨e1, e2⟩ := B.rate_field_edge (r := r) (fun hc => absurd hz (not_le.2 hc)) hx hhd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hdm := mul_nonneg hx (B.rate_edgeFactor_nonneg hr hx hz)
  rw [B.rate_level hr.ne', e1, e2, B.edge_base x hx hhd hz]
  rw [e2] at hC
  set m := SlabAngle.edgeFactor r (φ x)
  set u := B.level r x with hudef
  have hue : u = s x + h x * m := rfl
  have hum : |u * m| ≤ δ / 4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg m)).trans hwm
  have hsm : m * -s x = h x * m ^ 2 - u * m := by rw [hue]; ring
  rw [hsm]
  have hum' := (abs_le.1 hum).2
  rcases lt_or_ge |s x| δ with hsδ | hsδ
  · linarith [hsign hsδ, mul_nonneg hx (sq_nonneg m)]
  · have hhm : δ / 2 ≤ |h x * m| := by
      have := abs_sub_abs_le_abs_sub (s x) u
      rw [show s x - u = -(h x * m) by rw [hue]; ring, abs_neg] at this
      linarith
    have hsq : (δ / 2) ^ 2 ≤ h x * (h x * m ^ 2) :=
      calc (δ / 2) ^ 2 ≤ |h x * m| ^ 2 := pow_le_pow_left₀ (by positivity) hhm 2
        _ = h x * (h x * m ^ 2) := by rw [sq_abs]; ring
    have hbig : C + δ ≤ h x * m ^ 2 := by
      by_contra hlt
      have h1 : h x * (h x * m ^ 2) ≤ h x * (C + δ) :=
        mul_le_mul_of_nonneg_left (not_le.1 hlt).le hx
      have h2 : h x * (C + δ) < η * (C + δ) := mul_lt_mul_of_pos_right hh (by positivity)
      linarith
    linarith [(abs_le.1 hC).1]

/-- Next to the edge and away from the sheet the height is small, so `s` is small. -/
theorem rate_level_pos_away {C δ k ε w r : ℝ} (hr : 0 < r) (hrz : (10 * r) ^ 2 ≤ 1 - B.zone ^ 2)
    {x : N} (hx : 0 ≤ h x) (hhd : h x < B.depth) (hz : (φ x).re < B.zone)
    (hk : k * (2 * (1 - B.zone)) = 1) (hxε : (2 - 2 * (φ x).re) * h x ≤ ε)
    (hC : |turnRate B.base φ x| ≤ C) (hsign : |s x| < δ → δ ≤ rateAlong B.base s x)
    (hu : |B.level r x| ≤ w) (h1 : w + ε * k * k < δ)
    (h2 : ε * k * (C * k) + k * (w + ε * k * k + ε * k * k * (1 + 2 * C)) < δ) :
    0 < rateAlong (B.field r) (B.level r) x := by
  have hz2 := B.zone_mem.2
  have hk0 : 0 < k := by
    by_contra hn
    nlinarith [not_lt.1 hn]
  have hcirc := (B.re_sq_add_im_sq hx).self_of_nhds
  have him := (B.abs_re_le hx).2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hslope : (φ x).re ≤ 1 / 4 ∨ 5 ≤ |SlabAngle.slope r (φ x)| :=
    (le_or_gt (φ x).re (1 / 4)).imp_right fun h4 =>
      SlabAngle.five_le_abs_slope hcirc hr hz.le (by linarith) hrz
  have hout : (φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 4 < |SlabAngle.slope r (φ x)| :=
    (lt_or_ge (φ x).re (1 / 4)).imp_right fun h4 => ⟨by linarith, lt_of_lt_of_le (by norm_num)
      (SlabAngle.five_le_abs_slope hcirc hr hz.le (by linarith) hrz)⟩
  have hsh := SlabAngle.speedShift_outer hslope
  obtain ⟨e1, e2⟩ := B.rate_field_edge (r := r) (fun _ => hsh) hx hhd
  rw [B.rate_level hr.ne', e1, e2, B.rateAlong_edgeFactor_outer _ hr.ne' hx hout, B.turn_field,
    hsh, zero_mul, add_zero]
  set m := SlabAngle.edgeFactor r (φ x) with hm
  have hg : 0 < 2 * (1 - (φ x).re) := by linarith
  have hgk : 1 / (2 * (1 - (φ x).re)) ≤ k := by
    rw [div_le_iff₀ hg, ← hk]
    exact mul_le_mul_of_nonneg_left (by linarith) hk0.le
  have hmk : |m| ≤ k := by
    rw [hm, SlabAngle.edgeFactor_outer hcirc hr.ne' (hout.imp le_of_lt fun h => h.2.le), abs_div,
      abs_neg, abs_of_pos hg]
    exact (div_le_div_of_nonneg_right him hg.le).trans hgk
  have hdmk : |turnRate B.base φ x / (2 * (1 - (φ x).re))| ≤ C * k := by
    rw [abs_div, abs_of_pos hg, div_eq_mul_one_div]
    exact mul_le_mul hC hgk (by positivity) hC0
  have hhk : h x ≤ ε * k := by
    calc h x = h x * (k * (2 * (1 - B.zone))) := by rw [hk, mul_one]
      _ = (2 - 2 * B.zone) * h x * k := by ring
      _ ≤ (2 - 2 * (φ x).re) * h x * k := by gcongr
      _ ≤ ε * k := by gcongr
  have hhkk : h x * k ≤ ε * k * k := mul_le_mul_of_nonneg_right hhk hk0.le
  have hue : B.level r x = s x + h x * m := rfl
  have hsk : |s x| ≤ w + ε * k * k := by
    rw [show s x = B.level r x - h x * m by rw [hue]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx]
    linarith [mul_le_mul_of_nonneg_left hmk hx]
  have hdh : |rateAlong B.base h x| ≤ w + ε * k * k + ε * k * k * (1 + 2 * C) := by
    have e := B.edge_base_mul x hx hhd
    have e' : rateAlong B.base h x = -s x + h x * (1 / (2 * (1 - (φ x).re))) *
        ((φ x).im * (1 - 2 * turnRate B.base φ x)) := by
      have : 1 - (φ x).re ≠ 0 := by linarith
      field_simp
      linear_combination e
    rw [e']
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hx,
      abs_of_pos (show 0 < 1 / (2 * (1 - (φ x).re)) by positivity), abs_mul]
    have h3 : |1 - 2 * turnRate B.base φ x| ≤ 1 + 2 * C := by
      obtain ⟨a, b⟩ := abs_le.1 hC
      rw [abs_le]; constructor <;> linarith
    have h4 : |(φ x).im| * |1 - 2 * turnRate B.base φ x| ≤ 1 + 2 * C :=
      (mul_le_of_le_one_left (abs_nonneg _) him).trans h3
    exact add_le_add hsk (mul_le_mul ((mul_le_mul_of_nonneg_left hgk hx).trans hhkk) h4
      (by positivity) ((mul_nonneg hx hk0.le).trans hhkk))
  have a1 : |h x * (turnRate B.base φ x / (2 * (1 - (φ x).re)))| ≤ ε * k * (C * k) := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_mul hhk hdmk (abs_nonneg _) (hx.trans hhk)
  have a2 : |m * rateAlong B.base h x| ≤ k * (w + ε * k * k + ε * k * k * (1 + 2 * C)) := by
    rw [abs_mul]
    exact mul_le_mul hmk hdh (abs_nonneg _) hk0.le
  linarith [hsign (hsk.trans_lt h1), (abs_le.1 a1).1, (abs_le.1 a2).1]

/-- Deep inside, the barrier is small where the level is, so it grows at a rate of order `1/r²`. -/
theorem rate_level_pos_deep {C M η b ε w r : ℝ} (hr : 0 < r) {x : N} (hx : 0 ≤ h x) (hh : η ≤ h x)
    (hη : 0 < η) (hε : ε * (2 * M ^ 2 + 1) ≤ η) (hεz : ε ≤ η * (1 - B.zone))
    (hxε : (2 - 2 * (φ x).re) * h x ≤ ε) (hs : |s x| ≤ C)
    (hdh : |rateAlong (B.field r) h x| ≤ C) (hds : |rateAlong (B.field r) s x| ≤ C)
    (hbar : ∀ τ ∈ Icc (-4 : ℝ) 4, |SlabProfile.barrier τ| < b →
      b ≤ deriv SlabProfile.barrier τ * (SlabProfile.speed τ * SlabProfile.slowing r τ))
    (hb : 0 < b) (hM : C + w ≤ M * η) (hu : |B.level r x| ≤ w) (hrb : r * M < b)
    (hrC : C * (1 + M) * (2 * r ^ 2) < η * b) :
    0 < rateAlong (B.field r) (B.level r) x := by
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  have hcirc := (B.re_sq_add_im_sq hx).self_of_nhds
  obtain ⟨hre, -⟩ := B.abs_re_le hx
  have hgε : (2 - 2 * (φ x).re) * η ≤ ε :=
    (mul_le_mul_of_nonneg_left hh (by linarith [(abs_le.1 hre).2])).trans hxε
  have hz : B.zone ≤ (φ x).re := by
    by_contra hlt
    have := mul_pos hη (sub_pos.2 (not_le.1 hlt))
    nlinarith
  rw [B.rate_level hr.ne']
  set m := SlabAngle.edgeFactor r (φ x) with hm
  have hhm : |h x * m| ≤ C + w := by
    rw [show h x * m = B.level r x - s x by simp [level, hm]]
    exact (abs_sub _ _).trans (by linarith)
  have hmM : |m| ≤ M := by
    refine le_of_mul_le_mul_right ?_ hη
    calc |m| * η ≤ |m| * h x := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = |h x * m| := by rw [abs_mul, abs_of_nonneg hx, mul_comm]
      _ ≤ M * η := hhm.trans hM
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hmM
  rcases le_or_gt |SlabAngle.slope r (φ x)| 4 with hτ | hτ
  · have hbm : |SlabProfile.barrier (SlabAngle.slope r (φ x))| < b := by
      have e := SlabAngle.edgeFactor_eq_barrier (r := r) (w := φ x) (by linarith)
      rw [show SlabProfile.barrier (SlabAngle.slope r (φ x)) = r * m by
        rw [hm, e]; field_simp, abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hmM hr.le).trans_lt hrb
    have hrate := hbar _ (abs_le.1 hτ) hbm
    have hdm : b / (2 * r ^ 2) ≤
        rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x := by
      rw [B.rateAlong_edgeFactor_inner _ hr.ne' hx (by linarith), B.turn_field,
        B.turn_base x hx hz, B.turn_across x hx hz, SlabAngle.speedShift_inner (by linarith) hτ]
      have h1 : (1 : ℝ) + (φ x).re ≠ 0 := by linarith
      calc b / (2 * r ^ 2) ≤ deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
            (SlabProfile.speed (SlabAngle.slope r (φ x)) *
              SlabProfile.slowing r (SlabAngle.slope r (φ x))) / (2 * r ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    have h3 : C * (1 + M) < η * (b / (2 * r ^ 2)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
      exact hrC
    have h4 : η * (b / (2 * r ^ 2)) ≤
        h x * rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x :=
      mul_le_mul hh hdm (by positivity) hx
    have h5 : |m * rateAlong (B.field r) h x| ≤ M * C := by
      rw [abs_mul]; exact mul_le_mul hmM hdh (abs_nonneg _) hM0
    linarith [(abs_le.1 h5).1, (abs_le.1 hds).1]
  · exfalso
    have him0 : (φ x).im ≠ 0 := fun e => by rw [SlabAngle.slope, e] at hτ; norm_num at hτ
    have hne : 0 < 1 - (φ x).re := by
      rcases lt_or_eq_of_le (abs_le.1 hre).2 with h1 | h1
      · linarith
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h1] at hcirc; linarith)) him0
    have e : 4 * (1 - (φ x).re) * m ^ 2 = 1 + (φ x).re := by
      rw [hm, SlabAngle.edgeFactor_outer hcirc hr.ne' (Or.inr hτ.le)]
      field_simp
      linear_combination 4 * hcirc
    have h2 : m ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hmM).1 (abs_le.1 hmM).2
    have h3 : 4 * (1 - (φ x).re) * m ^ 2 * η ≤ 2 * ((2 - 2 * (φ x).re) * η) * M ^ 2 := by
      calc 4 * (1 - (φ x).re) * m ^ 2 * η ≤ 4 * (1 - (φ x).re) * M ^ 2 * η := by gcongr
        _ = 2 * ((2 - 2 * (φ x).re) * η) * M ^ 2 := by ring
    rw [e] at h3
    have h4 : 2 * ((2 - 2 * (φ x).re) * η) * M ^ 2 ≤ 2 * ε * M ^ 2 := by gcongr
    have h5 : 0 < η * (φ x).re := mul_pos hη (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hne.le hη.le) zero_le_two]

/-- Between the edges of a thin cut, with a narrow slab, the level increases where it is small. -/
theorem exists_level_increasing (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ ε₀ > 0, ∃ r₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r ∈ Ioc 0 r₀, ∃ w > 0,
      ∀ x ∈ B.between ε, |B.level r x| ≤ w → 0 < rateAlong (B.field r) (B.level r) x := by
  obtain ⟨C, hC0, hC⟩ := B.exists_rate_bound hK
  obtain ⟨δ, hδ, hsign⟩ := B.exists_sign_rate hK
  obtain ⟨b, hb, hbar⟩ := SlabProfile.exists_slowed_rate_of_abs_barrier_le
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  have hz3 : 0 < 1 - B.zone ^ 2 := sub_pos.2 (pow_lt_one₀ (by linarith) hz2 two_ne_zero)
  -- the depth up to which the estimates at the edge hold
  set η := min (min B.depth δ) (δ ^ 2 / (4 * (C + δ))) with hη
  have hη0 : 0 < η := lt_min (lt_min B.depth_pos hδ) (by positivity)
  set k := 1 / (2 * (1 - B.zone)) with hk
  have hk0 : 0 < k := by rw [hk]; exact div_pos one_pos (by linarith)
  set M := (C + 1) / η with hM
  have hM0 : 0 < M := by positivity
  -- the width of the cut
  set ε₀ := min (min (η * (1 - B.zone)) (η / (2 * M ^ 2 + 1)))
    (δ / (8 * ((k + 1) ^ 3 * (C + 1)))) with hε₀
  have hε0 : 0 < ε₀ := lt_min (lt_min (mul_pos hη0 (by linarith)) (by positivity)) (by positivity)
  -- the width of the slab
  set r₀ := min (min (1 / 2) (b / (2 * M))) (min (Real.sqrt (1 - B.zone ^ 2) / 10)
    (η * b / (4 * ((C + 1) * (1 + M))))) with hr₀
  have hr0 : 0 < r₀ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by have := Real.sqrt_pos.2 hz3; positivity) (by positivity))
  refine ⟨ε₀, hε0, r₀, hr0, fun ε hε r hr => ?_⟩
  obtain ⟨m₀, hm₀⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image (f := fun z =>
    |SlabAngle.edgeFactor r z|)
    (SlabAngle.contDiff_edgeFactor hr.1.ne').continuous.abs.continuousOn
  set w := min (min 1 (δ / 4)) (min (δ / (4 * max m₀ 1)) (δ / (4 * (k + 1)))) with hw
  have hw0 : 0 < w := lt_min (lt_min one_pos (by positivity))
    (lt_min (by positivity) (by positivity))
  refine ⟨w, hw0, fun x hx hu => ?_⟩
  obtain ⟨hx0, hxε⟩ := hx
  rw [B.gauge_eq hx0] at hxε
  obtain ⟨hs, hturn, hfield⟩ := hC x hx0
  have hrI : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨hr.1, hr.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num)))⟩
  have hw1 : w ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hwδ : w ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hrz : (10 * r) ^ 2 ≤ 1 - B.zone ^ 2 := by
    have h1 : r ≤ Real.sqrt (1 - B.zone ^ 2) / 10 :=
      hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [← Real.sq_sqrt hz3.le]
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith) 2
  rcases lt_or_ge (h x) η with hh | hh
  · have hηd : η ≤ B.depth := (min_le_left _ _).trans (min_le_left _ _)
    have hsign' := hsign x hx0 (hh.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rcases le_or_gt B.zone (φ x).re with hzx | hzx
    · refine B.rate_level_pos_near hr.1 hx0 hh hηd
        ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)) hzx (hfield r hrI).2 hδ hsign' hu hwδ ?_
      calc w * |SlabAngle.edgeFactor r (φ x)| ≤ δ / (4 * max m₀ 1) * max m₀ 1 := by
            refine mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) (le_max_of_le_left
              (hm₀ (mem_image_of_mem _ ?_))) (abs_nonneg _) (by positivity)
            exact mem_sphere_zero_iff_norm.2 (B.norm_eq_one x hx0).self_of_nhds
        _ = δ / 4 := by field_simp
    · have hK2 : ε * (8 * ((k + 1) ^ 3 * (C + 1))) ≤ δ :=
        (le_div_iff₀ (by positivity)).1 (hε.2.trans (min_le_right _ _))
      have hwk : w * (4 * (k + 1)) ≤ δ :=
        (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
      have hP : ε * k * (C * k) + k * (ε * k * k + ε * k * k * (1 + 2 * C)) + ε * k * k ≤
          4 * (ε * ((k + 1) ^ 3 * (C + 1))) := by
        have hk3 : k * k * k ≤ (k + 1) ^ 3 := by nlinarith [mul_pos hk0 hk0]
        have hk2 : k * k ≤ (k + 1) ^ 3 := by
          nlinarith [mul_pos hk0 hk0, mul_pos hk0 (mul_pos hk0 hk0)]
        have a : ε * (k * k) * C ≤ ε * (k + 1) ^ 3 * C := by gcongr; exact hε.1.le
        have b : ε * (k * k * k) * (2 + 2 * C) ≤ ε * (k + 1) ^ 3 * (2 + 2 * C) := by
          gcongr; exact hε.1.le
        have c : ε * (k * k) ≤ ε * (k + 1) ^ 3 := by gcongr; exact hε.1.le
        linarith [mul_pos hε.1 (show 0 < (k + 1) ^ 3 * (C + 1) by positivity)]
      have hkw : k * w + w ≤ δ / 4 := by linarith
      have hz0 : 0 ≤ ε * k * (C * k) + k * (ε * k * k + ε * k * k * (1 + 2 * C)) := by
        have := hε.1; positivity
      have hz4 : 0 ≤ k * w := by positivity
      have hz5 : 0 ≤ ε * k * k := by have := hε.1; positivity
      refine B.rate_level_pos_away (k := k) hr.1 hrz hx0 (hh.trans_le hηd) hzx ?_ hxε hturn hsign'
        hu (by linarith) (by linarith)
      rw [hk, one_div_mul_cancel (by linarith)]
  · have hMη : M * η = C + 1 := div_mul_cancel₀ _ hη0.ne'
    have hrb : r * (2 * M) ≤ b :=
      (le_div_iff₀ (by positivity)).1 (hr.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hrC : r * (4 * ((C + 1) * (1 + M))) ≤ η * b :=
      (le_div_iff₀ (by positivity)).1 (hr.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hr1 : r ≤ 1 / 2 := hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    refine B.rate_level_pos_deep hr.1 hx0 hh hη0 ((le_div_iff₀ (by positivity)).1
      (hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))))
      (hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))) hxε hs (hfield r hrI).1 (hfield r hrI).2
      (hbar r) hb (by linarith) hu (by nlinarith [mul_pos hr.1 hM0]) ?_
    calc C * (1 + M) * (2 * r ^ 2) ≤ (C + 1) * (1 + M) * (2 * (r * (1 / 2))) := by
          have hrpos := hr.1
          rw [sq]
          gcongr
          linarith
      _ = r * ((C + 1) * (1 + M)) := by ring
      _ < r * (4 * ((C + 1) * (1 + M))) := by
          have : 0 < r * ((C + 1) * (1 + M)) := mul_pos hr.1 (by positivity)
          linarith
      _ ≤ η * b := hrC

end Canon.Sutured.BetweenData
