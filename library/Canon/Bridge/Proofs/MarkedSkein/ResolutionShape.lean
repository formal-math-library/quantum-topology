/-
The resolution window of smooth diagrams as a resolution chart of topological diagrams.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Other.Proofs.Skein.Marked.Relations

/-!
# Smooth and angular smoothings of a crossing

In the square window the first construction smooths the cross by two hyperbola-like curves cut out
with the bump `Skein.bend`, and the second, `MarkedSurface.smoothing`, smooths it by the sides of
a square. In each quadrant the coordinate `|x| - |y|` parametrises both curves, and a
homeomorphism of the plane that keeps this coordinate and rescales `2 * min |x| |y|` carries the
one onto the other.

## Main results

* `Canon.MarkedSurface.exists_resolutionShape_homeomorph`: a homeomorphism of the plane that
  carries the crossing and its two smooth smoothings onto the cross and its two smoothings, and
  the square window onto a neighbourhood of the closed square of the latter.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.MarkedSurface.ResolutionShape

/-- Twice the smaller of the absolute values of the coordinates. -/
def excess (z : ℂ) : ℝ := 2 * min |z.re| |z.im|

/-- The difference of the absolute values of the coordinates. -/
def offset (z : ℂ) : ℝ := |z.re| - |z.im|

/-- The amount added to the excess of `z` when the height `σ` is moved to the height `κ`. -/
def delta (σ κ : ℝ → ℝ) (z : ℂ) : ℝ :=
  (κ (offset z) - σ (offset z)) * min 1 (excess z / σ (offset z))

/-- The map that keeps the quadrants and the offset and moves the height `σ` to the height
`κ`. -/
def adjust (σ κ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨if 0 ≤ z.re then z.re + delta σ κ z / 2 else z.re - delta σ κ z / 2,
    if 0 ≤ z.im then z.im + delta σ κ z / 2 else z.im - delta σ κ z / 2⟩

lemma excess_nonneg (z : ℂ) : 0 ≤ excess z :=
  mul_nonneg (by norm_num) (le_min (abs_nonneg _) (abs_nonneg _))

lemma continuous_excess : Continuous excess := by unfold excess; fun_prop

lemma continuous_offset : Continuous offset := by unfold offset; fun_prop

lemma excess_eq_zero {z : ℂ} : excess z = 0 ↔ z ∈ _root_.MarkedSurface.cross := by
  show 2 * min |z.re| |z.im| = 0 ↔ z.re = 0 ∨ z.im = 0
  rcases le_total |z.re| |z.im| with h | h
  · rw [min_eq_left h]
    refine ⟨fun h0 => .inl (abs_eq_zero.1 (by linarith)), ?_⟩
    rintro (h0 | h0)
    · simp [h0]
    · rw [h0, abs_zero] at h; linarith [abs_nonneg z.re]
  · rw [min_eq_right h]
    refine ⟨fun h0 => .inr (abs_eq_zero.1 (by linarith)), ?_⟩
    rintro (h0 | h0)
    · rw [h0, abs_zero] at h; linarith [abs_nonneg z.im]
    · simp [h0]

lemma delta_eq_zero_of_excess (σ κ : ℝ → ℝ) {z : ℂ} (hz : excess z = 0) : delta σ κ z = 0 := by
  simp [delta, hz]

/-- Two heights on the offset that are continuous, non-negative and have the same zeros. -/
structure Heights (σ κ : ℝ → ℝ) : Prop where
  /-- The first height is continuous. -/
  cont_left : Continuous σ
  /-- The second height is continuous. -/
  cont_right : Continuous κ
  /-- The first height is not negative. -/
  nonneg_left : ∀ t, 0 ≤ σ t
  /-- The second height is not negative. -/
  nonneg_right : ∀ t, 0 ≤ κ t
  /-- The heights vanish together. -/
  zero_iff : ∀ t, σ t = 0 ↔ κ t = 0

namespace Heights

variable {σ κ : ℝ → ℝ} (h : Heights σ κ)

lemma symm (h : Heights σ κ) : Heights κ σ :=
  ⟨h.cont_right, h.cont_left, h.nonneg_right, h.nonneg_left, fun t => (h.zero_iff t).symm⟩

include h

lemma abs_delta_le (z : ℂ) : |delta σ κ z| ≤ |κ (offset z) - σ (offset z)| := by
  rw [delta, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, min_le_left _ _⟩)
  linarith [le_min zero_le_one (div_nonneg (excess_nonneg z) (h.nonneg_left (offset z)))]

lemma continuous_delta : Continuous (delta σ κ) := continuous_iff_continuousAt.2 fun z => by
  have hσ := (h.cont_left.comp continuous_offset).continuousAt (x := z)
  have hκ := (h.cont_right.comp continuous_offset).continuousAt (x := z)
  by_cases h0 : σ (offset z) = 0
  · have hd : delta σ κ z = 0 := by simp [delta, h0, (h.zero_iff _).1 h0]
    have ht : Tendsto (fun w => |κ (offset w) - σ (offset w)|) (𝓝 z) (𝓝 0) := by
      simpa [Function.comp_def, h0, (h.zero_iff _).1 h0] using ((hκ.sub hσ).abs).tendsto
    rw [ContinuousAt, hd]
    exact squeeze_zero_norm (fun w => h.abs_delta_le w) ht
  · exact (hκ.sub hσ).mul (continuousAt_const.min
      (continuous_excess.continuousAt.div hσ h0))

/-- The new excess is piecewise linear in the old one. -/
lemma excess_add_delta (z : ℂ) :
    excess z + delta σ κ z = if excess z ≤ σ (offset z) then κ (offset z) *
      (excess z / σ (offset z)) else excess z + (κ (offset z) - σ (offset z)) := by
  have he := excess_nonneg z
  rcases (h.nonneg_left (offset z)).eq_or_lt with h0 | h0
  · have hk : κ (offset z) = 0 := (h.zero_iff _).1 h0.symm
    simp only [delta, ← h0, hk, sub_self, zero_mul, add_zero, zero_mul]
    split_ifs with hle
    · linarith
    · rfl
  · split_ifs with hle
    · rw [delta, min_eq_right ((div_le_one h0).2 hle)]
      field_simp
      ring
    · rw [delta, min_eq_left ((one_le_div h0).2 (le_of_not_ge hle)), mul_one]

lemma excess_add_delta_nonneg (z : ℂ) : 0 ≤ excess z + delta σ κ z := by
  rw [h.excess_add_delta]
  split_ifs with hle
  · exact mul_nonneg (h.nonneg_right _) (div_nonneg (excess_nonneg z) (h.nonneg_left _))
  · linarith [not_le.1 hle, h.nonneg_right (offset z)]

lemma excess_add_delta_eq_zero {z : ℂ} : excess z + delta σ κ z = 0 ↔ excess z = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, delta_eq_zero_of_excess σ κ h0, add_zero]⟩
  rw [h.excess_add_delta] at h0
  split_ifs at h0 with hle
  · rcases mul_eq_zero.1 h0 with hk | hd
    · linarith [(h.zero_iff _).2 hk, excess_nonneg z]
    · rcases div_eq_zero_iff.1 hd with he | hs
      · exact he
      · linarith [excess_nonneg z]
  · linarith [not_le.1 hle, h.nonneg_right (offset z)]

lemma abs_adjust (z : ℂ) :
    |(adjust σ κ z).re| = |z.re| + delta σ κ z / 2 ∧
      |(adjust σ κ z).im| = |z.im| + delta σ κ z / 2 := by
  have hn := h.excess_add_delta_nonneg z
  have hx : excess z ≤ 2 * |z.re| := by unfold excess; linarith [min_le_left |z.re| |z.im|]
  have hy : excess z ≤ 2 * |z.im| := by unfold excess; linarith [min_le_right |z.re| |z.im|]
  constructor <;> simp only [adjust] <;> split_ifs with hz
  · rw [abs_of_nonneg hz] at hx ⊢; exact abs_of_nonneg (by linarith)
  · rw [abs_of_neg (not_le.1 hz)] at hx ⊢; rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg hz] at hy ⊢; exact abs_of_nonneg (by linarith)
  · rw [abs_of_neg (not_le.1 hz)] at hy ⊢; rw [abs_of_nonpos (by linarith)]; ring

lemma offset_adjust (z : ℂ) : offset (adjust σ κ z) = offset z := by
  simp only [offset, (h.abs_adjust z).1, (h.abs_adjust z).2]; ring

lemma excess_adjust (z : ℂ) : excess (adjust σ κ z) = excess z + delta σ κ z := by
  simp only [excess, (h.abs_adjust z).1, (h.abs_adjust z).2, min_add_add_right]; ring

lemma mem_cross_adjust {z : ℂ} :
    adjust σ κ z ∈ _root_.MarkedSurface.cross ↔ z ∈ _root_.MarkedSurface.cross := by
  rw [← excess_eq_zero, ← excess_eq_zero, h.excess_adjust, h.excess_add_delta_eq_zero]

lemma excess_adjust_eq_iff {z : ℂ} :
    excess (adjust σ κ z) = κ (offset z) ↔ excess z = σ (offset z) := by
  rw [h.excess_adjust, h.excess_add_delta]
  rcases (h.nonneg_left (offset z)).eq_or_lt with h0 | h0
  · have hk : κ (offset z) = 0 := (h.zero_iff _).1 h0.symm
    rw [hk, ← h0]
    split_ifs with hle
    · simp [le_antisymm hle (excess_nonneg z)]
    · simp
  · have hk : κ (offset z) ≠ 0 := fun hk => h0.ne' ((h.zero_iff _).2 hk)
    split_ifs with hle
    · rw [mul_eq_left₀ hk, div_eq_one_iff_eq h0.ne']
    · exact ⟨fun e => by linarith, fun e => absurd e.le hle⟩

/-- The signs of the coordinates are kept. -/
lemma sign_adjust (z : ℂ) :
    (0 ≤ (adjust σ κ z).re ∧ 0 ≤ z.re ∨ (adjust σ κ z).re ≤ 0 ∧ z.re < 0) ∧
      (0 ≤ (adjust σ κ z).im ∧ 0 ≤ z.im ∨ (adjust σ κ z).im ≤ 0 ∧ z.im < 0) := by
  have hn := h.excess_add_delta_nonneg z
  have hx : excess z ≤ 2 * |z.re| := by unfold excess; linarith [min_le_left |z.re| |z.im|]
  have hy : excess z ≤ 2 * |z.im| := by unfold excess; linarith [min_le_right |z.re| |z.im|]
  constructor <;> simp only [adjust] <;> split_ifs with hz
  · rw [abs_of_nonneg hz] at hx; exact .inl ⟨by linarith, hz⟩
  · rw [abs_of_neg (not_le.1 hz)] at hx; exact .inr ⟨by linarith, not_le.1 hz⟩
  · rw [abs_of_nonneg hz] at hy; exact .inl ⟨by linarith, hz⟩
  · rw [abs_of_neg (not_le.1 hz)] at hy; exact .inr ⟨by linarith, not_le.1 hz⟩

lemma adjust_adjust (z : ℂ) : adjust κ σ (adjust σ κ z) = z := by
  by_cases hc : z ∈ _root_.MarkedSurface.cross
  · have hid : ∀ α β : ℝ → ℝ, adjust α β z = z := fun α β => by
      have hd := delta_eq_zero_of_excess α β (excess_eq_zero.2 hc)
      exact Complex.ext (by simp [adjust, hd]) (by simp [adjust, hd])
    rw [hid, hid]
  have hc' : adjust σ κ z ∉ _root_.MarkedSurface.cross := fun e => hc (h.mem_cross_adjust.1 e)
  have key : excess (adjust σ κ z) + delta κ σ (adjust σ κ z) = excess z := by
    rw [h.symm.excess_add_delta, h.offset_adjust, h.excess_adjust, h.excess_add_delta]
    rcases (h.nonneg_left (offset z)).eq_or_lt with h0 | h0
    · have hk : κ (offset z) = 0 := (h.zero_iff _).1 h0.symm
      have hpos : 0 < excess z :=
        (excess_nonneg z).lt_of_ne fun e => hc (excess_eq_zero.1 e.symm)
      simp [hk, ← h0, not_le.2 hpos]
    · have hk : 0 < κ (offset z) :=
        (h.nonneg_right _).lt_of_ne fun e => h0.ne' ((h.zero_iff _).2 e.symm)
      split_ifs with h1 h2 h2 <;> try linarith
      · field_simp
      · exact absurd (mul_le_of_le_one_right hk.le ((div_le_one h0).2 h1)) h2
  have hd : delta κ σ (adjust σ κ z) = -delta σ κ z := by
    rw [h.excess_adjust] at key; linarith
  obtain ⟨hre, him⟩ := h.sign_adjust z
  obtain ⟨hr0, hi0⟩ : (adjust σ κ z).re ≠ 0 ∧ (adjust σ κ z).im ≠ 0 :=
    ⟨fun e => hc' (.inl e), fun e => hc' (.inr e)⟩
  apply Complex.ext
  · show (if 0 ≤ (adjust σ κ z).re then (adjust σ κ z).re + delta κ σ (adjust σ κ z) / 2
      else (adjust σ κ z).re - delta κ σ (adjust σ κ z) / 2) = z.re
    rw [hd]
    rcases hre with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [if_pos ha]; simp only [adjust, hb, if_true]; ring
    · rw [if_neg (not_le.2 (ha.lt_of_ne hr0))]; simp only [adjust, not_le.2 hb, if_false]; ring
  · show (if 0 ≤ (adjust σ κ z).im then (adjust σ κ z).im + delta κ σ (adjust σ κ z) / 2
      else (adjust σ κ z).im - delta κ σ (adjust σ κ z) / 2) = z.im
    rw [hd]
    rcases him with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [if_pos ha]; simp only [adjust, hb, if_true]; ring
    · rw [if_neg (not_le.2 (ha.lt_of_ne hi0))]; simp only [adjust, not_le.2 hb, if_false]; ring

lemma continuous_adjust : Continuous (adjust σ κ) := by
  have hd := h.continuous_delta
  have hz : ∀ z : ℂ, z.re = 0 ∨ z.im = 0 → delta σ κ z = 0 := fun z hz =>
    delta_eq_zero_of_excess σ κ (excess_eq_zero.2 hz)
  have h1 : Continuous fun z : ℂ =>
      if 0 ≤ z.re then z.re + delta σ κ z / 2 else z.re - delta σ κ z / 2 :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const Complex.continuous_re
      fun z e => by simp [hz z (.inl e.symm)]
  have h2 : Continuous fun z : ℂ =>
      if 0 ≤ z.im then z.im + delta σ κ z / 2 else z.im - delta σ κ z / 2 :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const Complex.continuous_im
      fun z e => by simp [hz z (.inr e.symm)]
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The adjustment as a homeomorphism of the plane. -/
def homeomorph : ℂ ≃ₜ ℂ where
  toFun := adjust σ κ
  invFun := adjust κ σ
  left_inv := h.adjust_adjust
  right_inv := h.symm.adjust_adjust
  continuous_toFun := h.continuous_adjust
  continuous_invFun := h.symm.continuous_adjust

end Heights

/-- The height of the smooth smoothing over the offset. -/
def smoothHeight (t : ℝ) : ℝ := √(t ^ 2 + 4 * Skein.bend (t ^ 2)) - |t|

/-- The height of the side of the half square over the offset. -/
def sideHeight (t : ℝ) : ℝ := max 0 (1 / 2 - |t|)

lemma heights : Heights smoothHeight sideHeight := by
  refine ⟨?_, by unfold sideHeight; fun_prop, fun t => ?_, fun t => le_max_left _ _, fun t => ?_⟩
  · have := Skein.continuous_bend
    unfold smoothHeight; fun_prop
  · refine sub_nonneg.2 ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [Skein.bend_nonneg (t ^ 2)])
  · rw [smoothHeight, sideHeight, sub_eq_zero, Real.sqrt_eq_iff_eq_sq
      (by linarith [Skein.bend_nonneg (t ^ 2), sq_nonneg t]) (abs_nonneg t), sq_abs,
          max_eq_left_iff]
    constructor
    · intro h0
      by_contra hlt
      have hb := Skein.bend_pos (s := t ^ 2) (by nlinarith [abs_nonneg t, sq_abs t])
      linarith
    · intro hle
      rw [Skein.bend_eq_zero (by nlinarith [abs_nonneg t, sq_abs t])]
      ring

lemma mul_nonneg_adjust {σ κ : ℝ → ℝ} (h : Heights σ κ) (ε : ℝ) (z : ℂ) :
    0 ≤ ε * ((adjust σ κ z).re * (adjust σ κ z).im) ↔ 0 ≤ ε * (z.re * z.im) := by
  by_cases hc : z ∈ _root_.MarkedSurface.cross
  · have h1 : (adjust σ κ z).re * (adjust σ κ z).im = 0 := mul_eq_zero.2 (h.mem_cross_adjust.2 hc)
    have h2 : z.re * z.im = 0 := mul_eq_zero.2 hc
    rw [h1, h2]
  · have hc' : adjust σ κ z ∉ _root_.MarkedSurface.cross := fun e => hc (h.mem_cross_adjust.1 e)
    obtain ⟨hr, hi⟩ : z.re ≠ 0 ∧ z.im ≠ 0 := ⟨fun e => hc (.inl e), fun e => hc (.inr e)⟩
    obtain ⟨hr', hi'⟩ : (adjust σ κ z).re ≠ 0 ∧ (adjust σ κ z).im ≠ 0 :=
      ⟨fun e => hc' (.inl e), fun e => hc' (.inr e)⟩
    obtain ⟨h1, h2⟩ := h.sign_adjust z
    have hp : 0 < z.re * z.im ↔ 0 < (adjust σ κ z).re * (adjust σ κ z).im := by
      rcases h1 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases h2 with ⟨b, b'⟩ | ⟨b, b'⟩
      · exact iff_of_true (mul_pos (a'.lt_of_ne' hr) (b'.lt_of_ne' hi))
          (mul_pos (a.lt_of_ne' hr') (b.lt_of_ne' hi'))
      · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos a' b'.le))
          (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos a b))
      · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg a'.le b'))
          (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg a b))
      · exact iff_of_true (mul_pos_of_neg_of_neg a' b')
          (mul_pos_of_neg_of_neg (a.lt_of_ne hr') (b.lt_of_ne hi'))
    rcases lt_trichotomy ε 0 with hε | rfl | hε
    · have hiff : ∀ a : ℝ, 0 ≤ ε * a ↔ ¬ 0 < a := fun a =>
        ⟨fun e ha => absurd e (not_le.2 (mul_neg_of_neg_of_pos hε ha)),
          fun e => mul_nonneg_of_nonpos_of_nonpos hε.le (not_lt.1 e)⟩
      rw [hiff, hiff, hp]
    · simp
    · rw [mul_nonneg_iff_of_pos_left hε, mul_nonneg_iff_of_pos_left hε]
      have hn : z.re * z.im ≠ 0 := mul_ne_zero hr hi
      have hn' : (adjust σ κ z).re * (adjust σ κ z).im ≠ 0 := mul_ne_zero hr' hi'
      exact ⟨fun e => (hp.2 (e.lt_of_ne' hn')).le, fun e => (hp.1 (e.lt_of_ne' hn)).le⟩

/-- The smooth smoothing in the quadrants of sign `ε`, by offset and excess. -/
lemma mul_eq_bend_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : ℝ) :
    x * y = ε * Skein.bend ((x - ε * y) ^ 2) ↔
      0 ≤ ε * (x * y) ∧ excess ⟨x, y⟩ = smoothHeight (offset ⟨x, y⟩) := by
  have hee : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsum : excess ⟨x, y⟩ + |(|x| - |y|)| = |x| + |y| := by
    simp only [excess]
    rcases le_total |x| |y| with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (show |x| - |y| ≤ 0 by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (show 0 ≤ |x| - |y| by linarith)]; ring
  set b := Skein.bend ((x - ε * y) ^ 2)
  have hsq : 0 ≤ ε * (x * y) → (x - ε * y) ^ 2 = (|x| - |y|) ^ 2 ∧ |x| * |y| = ε * (x * y) := by
    intro hp
    have hm : |x| * |y| = ε * (x * y) := by
      rw [← abs_mul, ← abs_of_nonneg hp, abs_mul ε]
      rcases hε with rfl | rfl <;> simp
    refine ⟨?_, hm⟩
    linear_combination (norm := (simp only [sub_sq, sq_abs]; ring_nf))
      2 * hm + (y ^ 2) * hee
  constructor
  · intro heq
    have hp : 0 ≤ ε * (x * y) := by rw [heq, ← mul_assoc, hee, one_mul]; exact Skein.bend_nonneg _
    obtain ⟨h1, h2⟩ := hsq hp
    refine ⟨hp, ?_⟩
    have hb : |x| * |y| = b := by rw [h2, heq, ← mul_assoc, hee, one_mul]
    have : √((|x| - |y|) ^ 2 + 4 * Skein.bend ((|x| - |y|) ^ 2)) = |x| + |y| := by
      rw [← h1, Real.sqrt_eq_iff_eq_sq
          (by linarith [Skein.bend_nonneg ((x - ε * y) ^ 2), sq_nonneg (x - ε * y)])
        (by positivity), h1, show Skein.bend ((|x| - |y|) ^ 2) = b by rw [← h1], ← hb]
      ring
    simp only [offset, smoothHeight, this]
    linarith
  · rintro ⟨hp, he⟩
    obtain ⟨h1, h2⟩ := hsq hp
    simp only [offset, smoothHeight] at he
    have hb' : Skein.bend ((|x| - |y|) ^ 2) = b := by rw [← h1]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ (|x| - |y|) ^ 2 + 4 * Skein.bend ((|x| - |y|) ^ 2) by
      linarith [Skein.bend_nonneg ((|x| - |y|) ^ 2), sq_nonneg (|x| - |y|)])
    rw [show √((|x| - |y|) ^ 2 + 4 * Skein.bend ((|x| - |y|) ^ 2)) = |x| + |y| by linarith, hb']
      at this
    have hb : ε * (x * y) = b := by rw [← h2]; nlinarith
    rw [← hb, ← mul_assoc, hee, one_mul]

/-- The sides of the half square in the quadrants of sign `ε`, by offset and excess. -/
lemma two_mul_mem_smoothing_iff (ε : ℝ) (z : ℂ) :
    (2 : ℂ) * z ∈ _root_.MarkedSurface.smoothing ε ↔
      0 ≤ ε * (z.re * z.im) ∧ excess z = sideHeight (offset z) := by
  have hsum : excess z + |offset z| = |z.re| + |z.im| := by
    simp only [excess, offset]
    rcases le_total |z.re| |z.im| with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (show |z.re| - |z.im| ≤ 0 by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (show 0 ≤ |z.re| - |z.im| by linarith)]; ring
  have hre : ((2 : ℂ) * z).re = 2 * z.re := by simp
  have him : ((2 : ℂ) * z).im = 2 * z.im := by simp
  have hcr : (2 : ℂ) * z ∈ _root_.MarkedSurface.cross ↔ excess z = 0 := by
    rw [excess_eq_zero]
    show _ ∨ _ ↔ _ ∨ _
    rw [hre, him]; simp
  simp only [_root_.MarkedSurface.smoothing, mem_ofPred_eq, hre, him, hcr, abs_mul, abs_two,
    sideHeight]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨?_, ?_⟩
      · rw [show z.re * z.im = 0 from mul_eq_zero.2 (excess_eq_zero.1 h2), mul_zero]
      · rw [h2, max_eq_left (by linarith)]
    · refine ⟨by nlinarith, ?_⟩
      rw [max_eq_right (by linarith [excess_nonneg z])]; linarith
  · rintro ⟨h1, h2⟩
    rcases le_total (1 / 2 - |offset z|) 0 with h | h
    · rw [max_eq_left h] at h2; exact .inl ⟨by linarith, h2⟩
    · rw [max_eq_right h] at h2; exact .inr ⟨by linarith, by nlinarith⟩

end ResolutionShape

open ResolutionShape in
/-- A homeomorphism of the plane carries the crossing of a window and its two smoothings onto the
cross and its two smoothings by sides of the square, fixes the origin and carries the open
square window onto a neighbourhood of the closed square. -/
theorem exists_resolutionShape_homeomorph :
    ∃ G : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ, G 0 = 0 ∧
      (∀ p, G p ∈ _root_.MarkedSurface.cross ↔ p ∈ crossingShape) ∧
      (∀ p, G p ∈ _root_.MarkedSurface.smoothing 1 ↔ p ∈ smoothingShapeB) ∧
      (∀ p, G p ∈ _root_.MarkedSurface.smoothing (-1) ↔ p ∈ smoothingShapeA) ∧
      {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ G '' modelSquare := by
  let c : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hc : ∀ p, c p = ⟨p 0, p 1⟩ := fun p => by
    show Complex.orthonormalBasisOneI.repr.symm p = _
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i; fin_cases i <;> simp
  refine ⟨c.trans (heights.homeomorph.trans (Homeomorph.mulLeft₀ 2 two_ne_zero)),
    ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun w hw => ?_⟩
  · show (2 : ℂ) * adjust smoothHeight sideHeight (c 0) = 0
    rw [hc, adjust]
    simp [delta, excess]
    rfl
  · show (2 : ℂ) * adjust smoothHeight sideHeight (c p) ∈ _ ↔ p 0 * p 1 = 0
    rw [mul_eq_zero, hc]
    show _ ∨ _ ↔ _
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, add_zero, mul_eq_zero, two_ne_zero, false_or]
    exact heights.mem_cross_adjust (z := ⟨p 0, p 1⟩)
  · show (2 : ℂ) * adjust smoothHeight sideHeight (c p) ∈ _ ↔
      p 0 * p 1 = Skein.bend ((p 0 - p 1) ^ 2)
    rw [two_mul_mem_smoothing_iff, heights.offset_adjust, mul_nonneg_adjust heights,
      heights.excess_adjust_eq_iff, hc]
    simpa using (mul_eq_bend_iff (ε := 1) (.inl rfl) (p 0) (p 1)).symm
  · show (2 : ℂ) * adjust smoothHeight sideHeight (c p) ∈ _ ↔
      p 0 * p 1 = -Skein.bend ((p 0 + p 1) ^ 2)
    rw [two_mul_mem_smoothing_iff, heights.offset_adjust, mul_nonneg_adjust heights,
      heights.excess_adjust_eq_iff, hc]
    simpa [sub_neg_eq_add] using (mul_eq_bend_iff (ε := -1) (.inr rfl) (p 0) (p 1)).symm
  · have hw' : |w.re| + |w.im| ≤ 1 := hw
    set z := adjust sideHeight smoothHeight (w / 2)
    refine ⟨c.symm z, fun i => ?_, ?_⟩
    · have hz : |z.re| + |z.im| < 1 := by
        obtain ⟨h1, h2⟩ := heights.symm.abs_adjust (w / 2)
        have hs := heights.symm.excess_add_delta (w / 2)
        have hsum : excess (w / 2) + |offset (w / 2)| = |(w / 2).re| + |(w / 2).im| := by
          simp only [excess, offset]
          rcases le_total |(w / 2).re| |(w / 2).im| with hle | hle
          · rw [min_eq_left hle, abs_of_nonpos (show |(w / 2).re| - |(w / 2).im| ≤ 0
              by linarith)]; ring
          · rw [min_eq_right hle, abs_of_nonneg (show 0 ≤ |(w / 2).re| - |(w / 2).im|
              by linarith)]; ring
        have hd : |(w / 2).re| + |(w / 2).im| ≤ 1 / 2 := by simp [abs_div]; linarith
        set t := offset (w / 2)
        have ht : |t| ≤ 1 / 2 := by linarith [excess_nonneg (w / 2)]
        have hk : sideHeight t = 1 / 2 - |t| := max_eq_right (by linarith)
        have he : excess (w / 2) ≤ sideHeight t := by linarith
        rw [if_pos he] at hs
        have hle : smoothHeight t * (excess (w / 2) / sideHeight t) ≤ smoothHeight t :=
          mul_le_of_le_one_right (heights.nonneg_left t)
            (div_le_one_of_le₀ he (heights.nonneg_right t))
        have hsq : √(t ^ 2 + 4 * Skein.bend (t ^ 2)) < 1 := by
          rw [Real.sqrt_lt' one_pos]
          nlinarith [Skein.bend_le (t ^ 2), sq_abs t, abs_nonneg t]
        rw [h1, h2]
        simp only [smoothHeight] at hle hs ⊢
        linarith
      have hzc : z = ⟨(c.symm z) 0, (c.symm z) 1⟩ := by rw [← hc, c.apply_symm_apply]
      rw [hzc] at hz
      fin_cases i
      · exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hz
      · exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hz
    · show (2 : ℂ) * adjust smoothHeight sideHeight (c (c.symm z)) = w
      rw [c.apply_symm_apply, heights.symm.adjust_adjust]
      ring

end Canon.MarkedSurface
