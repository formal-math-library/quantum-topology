/-
The two holes of the pants of a slide and the circles of the last three families round them.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RoundTriangle
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# The holes of a slide

Round the kept and the old circle of a base the core, the slid circle and a translate are round
circles; the translate crosses the core over a point of the axis left of the centre by the offset,
the slid circle is outside the core a little right of that point, and the upper crossing of core
and translate is their top crossing.  In the band round one hole the last three families have
only these three circles.

## Main results

* `FloerAnalysis.HS.SlideBase.exists_isHole`: the data of both holes.
* `FloerAnalysis.HS.SlideBase.IsHole.roundPosition`: the circles are in position for the triangle.
* `FloerAnalysis.HS.SlideBase.IsHole.eq_of_shell_mem_slid`: one slid circle in the band.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The core of the circle `l` on the pants is the circle of `[a, b]`, the translates cross it
over the point `o` left of the centre and the slid circle is the circle of `[p, q]`. -/
structure IsHole (l : Fin D.d) (a b o p q : ℝ) : Prop where
  eq_or : l = B.kept ∨ l = B.slid
  lt_radius : 8 * B.δ < (b - a) / 2
  offset_nonneg : 0 ≤ o
  offset_lt : o < (b - a) / 2
  shell_eq : B.shell l = roundBand B.chart ((a + b) / 2) ((b - a) / 2) B.δ
  window : ∀ θ y, |y| ≤ 2 → roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (θ, y) ∈ B.window
  range_core : range (B.coreCurve l) = B.chart '' roundCircle a b
  range_slid : range (B.slidFamily l) = B.chart '' roundCircle p q
  range_translate : ∀ η : ℝ, |η| ≤ 1 → range (B.translateCurve η l) = B.chart '' roundCircle
    ((a + b) / 2 + η * B.δ - √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2))
    ((a + b) / 2 + η * B.δ + √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2))
  slid_left : p = a + B.δ / 8
  slid_right : b + B.δ / 8 ≤ q
  slid_outside : ∀ z : ℂ, z.re ≤ (a + b) / 2 - o + B.δ / 32 → 0 ≤ roundForm a b z →
    0 < roundForm p q z
  topPoint_eq : ∀ η : ℝ, 0 < η → topPoint B.band 0 (0, η) l =
    B.chart ⟨(a + b) / 2 - o, √(((b - a) / 2) ^ 2 - o ^ 2)⟩
  model_one : ∀ η, B.modelLeft η 1 l = a ∧ B.modelRight η 1 l = b
  model_two : ∀ η, B.modelLeft η 2 l = p ∧ B.modelRight η 2 l = q
  model_three : ∀ η,
    B.modelLeft η 3 l =
      (a + b) / 2 + η * B.δ - √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2) ∧
    B.modelRight η 3 l =
      (a + b) / 2 + η * B.δ + √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2)

/-- The phase from the cores to a translate. -/
theorem waveArg_translate {η : ℝ} (hη : 0 < η) : waveArg 0 (0, η) = -(π / 2) := by
  rw [waveArg, Complex.arg_eq_neg_pi_div_two_iff]
  simpa using hη

/-- **The two holes.** -/
theorem exists_isHole {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) :
    ∃ a b o p q, B.IsHole l a b o p q := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hnear : ∀ {R : ℝ}, 0 < R → ∀ (k θ : ℝ) {y : ℝ}, |y| ≤ 2 →
      |‖roundPoint k R B.δ (θ, y) - (k : ℂ)‖ - R| ≤ 4 * B.δ := fun hR k θ y hy => by
    rw [norm_roundPoint_sub hR]
    exact abs_roundRadius_sub_le hR hδ hy
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  rcases hl with rfl | rfl
  · have hR : 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 := by linarith
    refine ⟨B.shape.keptLeft, B.shape.keptRight, 0, B.shape.keptLeft + B.δ / 8,
      B.shape.keptRight + B.δ / 8,
      { eq_or := Or.inl rfl
        lt_radius := by linarith
        offset_nonneg := le_rfl
        offset_lt := hR
        shell_eq := B.shell_kept
        window := fun θ y hy => B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) (hnear hR _ θ hy)
        range_core := by
          rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]
        range_slid := by
          rw [B.slidFamily_eq (Or.inl rfl)]
          simp [movingLeft, movingRight, h1T]
        range_translate := fun η hη => by simpa using B.range_translateCurve_kept hη
        slid_left := rfl
        slid_right := le_rfl
        slid_outside := fun z hz hz' => ?_
        topPoint_eq := fun η hη => ?_
        model_one := fun η => by simp [modelLeft, modelRight]
        model_two := fun η => by simp [modelLeft, modelRight]
        model_three := fun η => by simp [modelLeft, modelRight] }⟩
    · rw [roundForm_eq] at hz' ⊢
      nlinarith [mul_le_mul_of_nonneg_left hz hδ.le]
    · have hneg : ¬IsPositiveAt (B.band B.kept) 0 := by
        rw [← (B.isBandFamily.isBand B.kept).isPositive_flipBand, B.band_kept]
        exact isPositive_flip_roundBand B.isDisc hR hδ fun θ y hy =>
          B.window_subset (B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) (hnear hR _ θ hy))
      rw [topPoint, topAngle, waveArg_translate hη, if_neg hneg, B.band_kept,
        show -(π / 2) + π = π / 2 by ring]
      simp [wave, roundBand, heightClamp_of_abs_le, roundPoint, roundRadius,
        Real.sqrt_sq hR.le]
      congr 1
      apply Complex.ext <;> simp
  · have hR : 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 := by linarith
    refine ⟨B.shape.oldLeft, B.shape.oldRight, B.offset, B.shape.oldLeft + B.δ / 8,
      B.shape.outRight - B.δ / 8,
      { eq_or := Or.inr rfl
        lt_radius := by linarith
        offset_nonneg := B.offset_nonneg
        offset_lt := (le_abs_self _).trans_lt B.abs_offset_lt
        shell_eq := B.shell_slid
        window := fun θ y hy => B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩) (hnear hR _ θ hy)
        range_core := by
          rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
        range_slid := by
          rw [B.slidFamily_eq (Or.inr rfl)]
          simp [movingLeft, movingRight, h1T, B.kept_ne.symm]
        range_translate := fun η hη => B.range_translateCurve_slid hη
        slid_left := rfl
        slid_right := by linarith
        slid_outside := fun z hz _ => ?_
        topPoint_eq := fun η hη => ?_
        model_one := fun η => by simp [modelLeft, modelRight, B.kept_ne.symm]
        model_two := fun η => by simp [modelLeft, modelRight, B.kept_ne.symm]
        model_three := fun η => by simp [modelLeft, modelRight, B.kept_ne.symm] }⟩
    · rw [offset] at hz
      rw [roundForm_eq]
      nlinarith [sq_nonneg z.im]
    · have hneg : ¬IsPositiveAt (B.band B.slid) 0 := by
        rw [← (B.isBandFamily.isBand B.slid).isPositive_flipBand, B.band_slid]
        refine isPositive_flip_roundPoint_add B.isDisc (sqrt_sq_sub_sq_pos B.abs_offset_lt) hδ
          (g := fun θ => B.offset / B.δ * Real.cos θ) (contDiff_const.mul Real.contDiff_cos)
          (fun θ => by simp) ?_ fun θ y hy =>
            B.window_subset (B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩)
              (B.abs_norm_band_slid_sub_le θ hy))
        simpa using (Real.hasDerivAt_cos 0).const_mul (B.offset / B.δ)
      rw [topPoint, topAngle, waveArg_translate hη, if_neg hneg, B.band_slid,
        show -(π / 2) + π = π / 2 by ring]
      simp [wave, offsetBand, heightClamp_of_abs_le, roundPoint, roundRadius,
        Real.sqrt_sq (sqrt_sq_sub_sq_pos B.abs_offset_lt).le]
      congr 1
      apply Complex.ext <;> simp

/-- A translate in the band of a circle is that of the circle. -/
theorem eq_of_shell_mem_translate {η : ℝ} (hη : |η| < 1) {l m : Fin D.d} {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : B.shell l z ∈ range (B.translateCurve η m)) : m = l := by
  rw [translateCurve, B.isBandFamily.range_bandCurve] at hmem
  obtain ⟨θ, hθ⟩ := hmem
  have hy : |wave (0, η) θ| < 1 := (abs_wave_le _ θ).trans_lt (by simpa using hη)
  by_cases hm : m = B.slid
  · by_cases hl : l = B.slid
    · exact hm.trans hl.symm
    · exact B.isBandFamily.eq_of_apply_eq m l (θ, wave (0, η) θ) z hy hz
        (hθ.trans (by rw [B.band_of_ne hl]))
  · rw [B.band_of_ne hm] at hθ
    exact B.isBandFamily_shell.eq_of_apply_eq m l (θ, wave (0, η) θ) z hy hz hθ

namespace IsHole

variable {B} {l : Fin D.d} {a b o p q η : ℝ} (H : B.IsHole l a b o p q)
include H

/-- The radius is positive. -/
theorem radius_pos : 0 < (b - a) / 2 := (mul_pos (by norm_num) B.δ_pos).trans H.lt_radius

/-- A slid circle in the band of the hole is that of the hole. -/
theorem eq_of_shell_mem_slid {m : Fin D.d} {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : B.shell l z ∈ range (B.slidFamily m)) : m = l := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  by_cases hm : m = B.kept ∨ m = B.slid
  swap
  · rw [B.range_slidFamily_of_ne (not_or.1 hm).1 (not_or.1 hm).2,
      B.band_of_ne (not_or.1 hm).2] at hmem
    obtain ⟨θ, hθ⟩ := hmem
    exact B.isBandFamily_shell.eq_of_apply_eq m l _ z
      ((abs_wave_le _ θ).trans_lt (by norm_num)) hz hθ
  by_contra hne
  set w := roundPoint ((a + b) / 2) ((b - a) / 2) B.δ z with hwdef
  have hwW : w ∈ B.window := H.window z.1 z.2 (hz.le.trans one_le_two)
  rw [B.slidFamily_eq hm, H.shell_eq, roundBand, heightClamp_of_abs_le hz.le] at hmem
  obtain ⟨v, hv, hev⟩ := hmem
  have hsub := B.range_moving_subset 1 m
  rw [range_roundCurve (B.movingLeft_spec 1 m).1] at hsub
  obtain rfl : v = w := B.isDisc.injOn (B.window_subset (hsub hv)) (B.window_subset hwW) hev
  set ρ := roundRadius ((b - a) / 2) B.δ z.2
  have hρ : |ρ - (b - a) / 2| ≤ 4 * B.δ :=
    abs_roundRadius_sub_le H.radius_pos hδ (hz.le.trans one_le_two)
  obtain ⟨r1, r2⟩ := abs_le.1 hρ
  have hρ0 : 0 < ρ := roundRadius_pos H.radius_pos z.2
  have hw0 : roundForm ((a + b) / 2 - ρ) ((a + b) / 2 + ρ) w = 0 := by
    rw [roundForm_eq_norm, show ((a + b) / 2 - ρ + ((a + b) / 2 + ρ)) / 2 = (a + b) / 2 by ring,
      hwdef, norm_roundPoint_sub H.radius_pos]
    ring
  have hu := roundForm_mem_uIcc (p := B.movingLeft 1 m) (q := B.movingRight 1 m)
    (show (a + b) / 2 - ρ ≤ (a + b) / 2 + ρ from le_add_of_le_of_nonneg (sub_le_self _ hρ0.le)
        hρ0.le) hw0
  rw [show roundForm (B.movingLeft 1 m) (B.movingRight 1 m) w = 0 from hv] at hu
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  obtain ⟨c1, c2⟩ := H.model_one 0
  rcases hm with rfl | rfl
  · obtain rfl : l = B.slid := H.eq_or.resolve_left (Ne.symm hne)
    simp [modelLeft, modelRight, B.kept_ne.symm] at c1 c2
    subst c1; subst c2
    simp only [movingLeft, movingRight, h1T, roundForm_eq, Complex.ofReal_re,
      Complex.ofReal_im, mem_uIcc] at hu
    simp at hu
    rcases hu with ⟨u1, -⟩ | ⟨u1, -⟩ <;> nlinarith
  · obtain rfl : l = B.kept := H.eq_or.resolve_right (Ne.symm hne)
    simp [modelLeft, modelRight] at c1 c2
    subst c1; subst c2
    simp only [movingLeft, movingRight, h1T, roundForm_eq, Complex.ofReal_re,
      Complex.ofReal_im, mem_uIcc] at hu
    simp [B.kept_ne.symm] at hu
    rcases hu with ⟨-, u1⟩ | ⟨-, u1⟩ <;> nlinarith

/-- A point of the band on a slid circle is on that of the hole. -/
theorem shell_mem_slid {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : B.shell l z ∈ ⋃ m, range (B.slidFamily m)) :
    B.shell l z ∈ B.chart '' roundCircle p q := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
  obtain rfl := H.eq_of_shell_mem_slid hz hm
  exact H.range_slid ▸ hm

/-- A point of the band on a translate is on that of the hole. -/
theorem shell_mem_translate (hη : |η| < 1) {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : B.shell l z ∈ ⋃ m, range (B.translateCurve η m)) :
    B.shell l z ∈ range (B.translateCurve η l) := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
  obtain rfl := B.eq_of_shell_mem_translate hη hz hm
  exact hm

/-- A point of the band is on a core exactly at height zero. -/
theorem snd_eq_zero_of_mem_core {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : B.shell l z ∈ ⋃ m, range (B.coreCurve m)) : z.2 = 0 := by
  rw [B.coreCurve_eq_translateCurve] at hmem
  have h := H.shell_mem_translate (by norm_num) hz hmem
  rw [← B.coreCurve_eq_translateCurve, B.range_coreCurve] at h
  obtain ⟨θ, hθ⟩ := h
  exact ((B.isBandFamily_shell.isBand l).injective (θ, 0) z (by simp) hz hθ).1.symm

/-- **The position of the three circles.** -/
theorem roundPosition (hη : η ∈ Ioc 0 (1 / 16)) :
    RoundPosition ((a + b) / 2) ((b - a) / 2) B.δ p q
      ((a + b) / 2 + η * B.δ - √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2))
      ((a + b) / 2 + η * B.δ + √(((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2)) := by
  have hδ := B.δ_pos
  have hR := H.radius_pos
  have hx := mul_pos hη.1 hδ
  have hxle := mul_le_mul_of_nonneg_right hη.2 hδ.le
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ :=
    translate_ends_offset (show a < b by linarith) H.offset_nonneg H.offset_lt hx
  have := H.lt_radius
  have := H.slid_left
  have := H.slid_right
  refine ⟨hδ, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, fun c hc hcR => ?_⟩
  set k := (a + b) / 2 with hk
  set R := (b - a) / 2 with hRdef
  set x := η * B.δ
  set s := √(R ^ 2 + 2 * o * x + x ^ 2)
  have hs2 : s ^ 2 = R ^ 2 + 2 * o * x + x ^ 2 :=
    Real.sq_sqrt (by nlinarith [H.offset_nonneg, mul_nonneg H.offset_nonneg hx.le])
  have hspec := rayRadius_spec (p := k + x - s) (q := k + x + s) (k := k) (by linarith)
    (by linarith) c
  rw [hcR] at hspec
  have hco : R * c = -o := by
    have : 2 * x * (R * c + o) = 0 := by linear_combination -hspec - hs2
    nlinarith [mul_eq_zero.1 this]
  set w : ℂ := ⟨k + R * c, R * √(1 - c ^ 2)⟩
  have hw2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hw0 : roundForm a b w = 0 := by
    rw [roundForm_eq]
    simp only [w, hk, hRdef]
    linear_combination ((b - a) / 2) ^ 2 * hw2
  have hout := H.slid_outside w (by simp only [w]; linarith) hw0.ge
  rw [roundForm_eq] at hout
  simp only [w] at hout
  have hpk : p < k := by linarith
  have hkq : k < q := by linarith
  have hf := rayRadius_spec hpk.le hkq.le c
  have hρ := rayRadius_pos hpk hkq c
  set ρ := rayRadius k p q c
  by_contra hge
  rw [not_lt] at hge
  have hfR : 0 < R ^ 2 + (2 * k - p - q) * c * R - (k - p) * (q - k) := by
    refine lt_of_lt_of_eq hout ?_
    linear_combination R ^ 2 * hw2
  have hpos : 0 < ρ + (2 * k - p - q) * c := by
    have := mul_pos (sub_pos.2 hpk) (sub_pos.2 hkq)
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ.le (not_lt.1 h)]
  nlinarith [mul_nonneg (sub_nonneg.2 hge)
    (show 0 ≤ R + ρ + (2 * k - p - q) * c by linarith)]

end IsHole

end FloerAnalysis.HS.SlideBase

end
