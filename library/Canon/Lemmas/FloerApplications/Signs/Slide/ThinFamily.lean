/-
The circles of a handleslide moved thin along the circles before it.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinProfile
import Canon.Lemmas.FloerApplications.Signs.Slide.Frame
import Canon.Lemmas.FloerAnalysis.HS.SlideFamilies
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The thin slid family of a base

On the pants of a slide the new circle is moved onto the old and the kept circle, joined by a
band over the segment between them: it follows the old circle displaced by `η` at the left and
`ν η` at the right, crossing it next to the band, and the kept one enlarged by `η`.  The kept
circle is displaced by `η / 2`, so it crosses its core twice and stays inside the copy.  The other
circles go to sines of height `η` in their bands.

## Main results

* `FarFloer.Signs.IsThinParam`: the bounds on the two parameters.
* `FarFloer.Signs.thinFamilyAt`, `thinFamily`: the moving and the thin family.
* `FarFloer.Signs.thinFamilyAt_spec`: they are disjoint embedded circles off the avoided set.
* `FarFloer.Signs.isSmoothCircleIsotopy_thinFamily`: so the thin family is isotopic to the circles
  after the slide.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-! ### Convex bounds on the thin profile -/

variable {l₁ r₁ l₂ r₂ σ h x g : ℝ}

/-- The thin profile is above what its three parts are above where they enter. -/
theorem IsThinShape.lt_mul_thinProfile (H : IsThinShape l₁ r₁ l₂ r₂ σ) (hx : x ∈ Ioo l₁ r₂)
    (h₁ : x < r₁ - σ → g < (x - l₁) * (r₁ - x)) (h₂ : l₂ + σ < x → g < (x - l₂) * (r₂ - x))
    (h₃ : r₁ - 2 * σ < x → x < l₂ + 2 * σ → g < h ^ 2) :
    g < (x - l₁) * (r₂ - x) * thinProfile l₁ r₁ l₂ r₂ σ h x := by
  rw [mul_thinProfile hx]
  obtain ⟨n₁, n₂, n₃⟩ := H.weights_nonneg (x := x)
  have hσ := H.pos; have hg := H.gap
  rcases lt_or_ge x (r₁ - σ) with a | a
  · rw [H.rightWeight_eq_zero (by linarith)] at n₃ ⊢
    rcases le_or_gt x (r₁ - 2 * σ) with b | b
    · rw [H.leftWeight_eq_one b]; linarith [h₁ a]
    · have e₁ := h₁ a
      have e₃ := h₃ b (by linarith)
      rcases n₁.eq_or_lt with e | e
      · simpa [← e] using e₃
      · nlinarith [mul_pos e (sub_pos.2 e₁), mul_nonneg n₃ (sub_pos.2 e₃).le]
  · rw [H.leftWeight_eq_zero a] at n₃ ⊢
    rcases le_or_gt x (l₂ + σ) with b | b
    · rw [H.rightWeight_eq_zero b]; linarith [h₃ (by linarith) (by linarith)]
    rcases le_or_gt (l₂ + 2 * σ) x with c | c
    · rw [H.rightWeight_eq_one c]; linarith [h₂ b]
    · have e₂ := h₂ b
      have e₃ := h₃ (by linarith) c
      rcases n₂.eq_or_lt with e | e
      · simpa [← e] using e₃
      · nlinarith [mul_pos e (sub_pos.2 e₂), mul_nonneg n₃ (sub_pos.2 e₃).le]

/-- The thin profile is below what its three parts are below where they enter. -/
theorem IsThinShape.mul_thinProfile_le (H : IsThinShape l₁ r₁ l₂ r₂ σ) (hx : x ∈ Ioo l₁ r₂)
    (h₁ : x < r₁ - σ → (x - l₁) * (r₁ - x) ≤ g) (h₂ : l₂ + σ < x → (x - l₂) * (r₂ - x) ≤ g)
    (h₃ : r₁ - 2 * σ < x → x < l₂ + 2 * σ → h ^ 2 ≤ g) :
    (x - l₁) * (r₂ - x) * thinProfile l₁ r₁ l₂ r₂ σ h x ≤ g := by
  rw [mul_thinProfile hx]
  obtain ⟨n₁, n₂, n₃⟩ := H.weights_nonneg (x := x)
  have hσ := H.pos; have hg := H.gap
  rcases lt_or_ge x (r₁ - σ) with a | a
  · rw [H.rightWeight_eq_zero (by linarith)] at n₃ ⊢
    rcases le_or_gt x (r₁ - 2 * σ) with b | b
    · rw [H.leftWeight_eq_one b]; linarith [h₁ a]
    · nlinarith [h₁ a, h₃ b (by linarith)]
  · rw [H.leftWeight_eq_zero a] at n₃ ⊢
    rcases le_or_gt x (l₂ + σ) with b | b
    · rw [H.rightWeight_eq_zero b]; linarith [h₃ (by linarith) (by linarith)]
    rcases le_or_gt (l₂ + 2 * σ) x with c | c
    · rw [H.rightWeight_eq_one c]; linarith [h₂ b]
    · nlinarith [h₂ b, h₃ (by linarith) c]

/-- Over a diameter inside another the smaller circle is lower. -/
theorem mul_sub_lt_of_nested {l p q r : ℝ} (hl : l < p) (hr : q < r) (hx : x ∈ Icc p q) :
    (x - p) * (q - x) < (x - l) * (r - x) := by
  nlinarith [hx.1, hx.2]

/-! ### The family -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The diameter of the old circle. -/
def oldWidth : ℝ := B.shape.oldRight - B.shape.oldLeft

/-- The diameter of the kept circle. -/
def keptWidth : ℝ := B.shape.keptRight - B.shape.keptLeft

/-- The diameter of the new circle. -/
def outWidth : ℝ := B.shape.outRight - B.shape.outLeft

/-- The parameters are small: `ν` against the shape of the pants, `η` against its unit. -/
structure IsThinParam (ν η : ℝ) : Prop where
  /-- The slope is positive. -/
  ν_pos : 0 < ν
  /-- It is at most a half. -/
  ν_le : ν ≤ 1 / 2
  /-- The junctions are within the unit. -/
  ν_unit : ν * oldWidth B ≤ B.δ
  /-- The band is lower than the pants. -/
  ν_height : 16 * ν * outWidth B ^ 2 ≤ oldWidth B * keptWidth B
  /-- The displacement is positive. -/
  η_pos : 0 < η
  /-- It is within the unit. -/
  η_le : η ≤ B.δ
  /-- It fits into the bands. -/
  η_lt : η < 1

/-- The width of the junctions. -/
def thinSigma (ν : ℝ) : ℝ := oldWidth B * ν / 8

/-- The thin profile of the slid circle. -/
def slidProfile (ν η : ℝ) : ℝ → ℝ :=
  thinProfile (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) (B.shape.keptLeft - η)
    (B.shape.keptRight + η) (thinSigma B ν) (√ν * outWidth B)

/-- The profile of the slid circle at the stage `s`. -/
def movingProfile (ν η s : ℝ) (x : ℝ) : ℝ := (1 - s) + s * slidProfile B ν η x

/-- The moving family at the stage `s` of the way to the thin family. -/
def thinFamilyAt (ν η s : ℝ) (l : Fin d) : Circle → S :=
  if l = B.slid then B.chart ∘ profileMap (movingProfile B ν η s) ∘
    roundCurve ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η))
      ((1 - s) * B.shape.outRight + s * (B.shape.keptRight + η))
  else if l = B.kept then
    B.chart ∘ roundCurve (B.shape.keptLeft + s * (η / 2)) (B.shape.keptRight + s * (η / 2))
  else bandCurve B.shell (s * η, 0) l

/-- The thin slid family. -/
def thinFamily (ν η : ℝ) : Fin d → Circle → S :=
  thinFamilyAt B ν η 1

/-- The inequalities between the ends, the unit and the widths. -/
theorem widthBounds : 0 < B.δ ∧ 16 * B.δ < oldWidth B ∧ 16 * B.δ < keptWidth B ∧
    B.shape.outLeft + 16 * B.δ < B.shape.oldLeft ∧
    B.shape.oldRight + 16 * B.δ < B.shape.keptLeft ∧
    B.shape.keptRight + 16 * B.δ < B.shape.outRight := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  unfold oldWidth keptWidth
  exact ⟨B.δ_pos, by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {B} {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- The ends make a thin shape. -/
theorem IsThinParam.isThinShape : IsThinShape (B.shape.oldLeft + η) (B.shape.oldRight + ν * η)
    (B.shape.keptLeft - η) (B.shape.keptRight + η) (thinSigma B ν) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.ν_unit; have := P.η_le; have := P.η_pos; have := P.ν_pos
  have hνη : 0 < ν * η := mul_pos P.ν_pos P.η_pos
  have hνη' : ν * η ≤ η := by nlinarith [P.ν_le]
  have hσ : 0 < thinSigma B ν := by
    have := mul_pos (show 0 < oldWidth B by linarith) P.ν_pos
    unfold thinSigma; linarith
  have hσ' : 8 * thinSigma B ν ≤ B.δ := by unfold thinSigma; linarith
  simp only [oldWidth, keptWidth] at b1 b2
  exact ⟨hσ, by linarith, by linarith, by linarith⟩

/-- The slid profile is smooth. -/
theorem IsThinParam.contDiff_slidProfile : ContDiff ℝ ∞ (slidProfile B ν η) :=
  P.isThinShape.contDiff_thinProfile _

/-- The slid profile is positive. -/
theorem IsThinParam.slidProfile_pos (x : ℝ) : 0 < slidProfile B ν η x := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  refine P.isThinShape.thinProfile_pos (mul_pos (Real.sqrt_pos.2 P.ν_pos) ?_).ne' x
  unfold oldWidth at b1
  unfold outWidth
  linarith [B.shape.kept_lt]

/-- The moving profile is positive during the move. -/
theorem IsThinParam.movingProfile_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 < movingProfile B ν η s x := by
  have := P.slidProfile_pos x
  unfold movingProfile
  rcases hs.1.eq_or_lt with rfl | h
  · simp
  · nlinarith [hs.2]

/-- The band is lower than the circle with diameter from the old to the kept circle, so the
profile is at most one over it. -/
theorem IsThinParam.mul_slidProfile_le {x : ℝ}
    (hx : x ∈ Icc (B.shape.oldLeft + η) (B.shape.keptRight + η)) :
    (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x ≤
      (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) := by
  rcases hx.1.eq_or_lt with e | e₁
  · simp [← e]
  rcases hx.2.eq_or_lt with e | e₂
  · simp [e]
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos; have hν := P.ν_pos
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have hσ : 8 * thinSigma B ν ≤ B.δ := by have := P.ν_unit; unfold thinSigma; linarith
  have hνη' : 0 < ν * η := mul_pos hν P.η_pos
  refine P.isThinShape.mul_thinProfile_le ⟨e₁, e₂⟩ (fun a => ?_) (fun a => ?_) fun a c => ?_
  · have := P.isThinShape.gap; have := P.isThinShape.right; have := P.isThinShape.pos
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have := P.isThinShape.gap; have := P.isThinShape.left; have := P.isThinShape.pos
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [mul_pow, Real.sq_sqrt hν.le]
    simp only [oldWidth, keptWidth] at b1 b2
    have hl : oldWidth B / 4 ≤ x - (B.shape.oldLeft + η) := by unfold oldWidth; linarith
    have hr : keptWidth B / 4 ≤ B.shape.keptRight + η - x := by unfold keptWidth; linarith
    calc ν * outWidth B ^ 2 ≤ oldWidth B / 4 * (keptWidth B / 4) := by linarith [P.ν_height]
      _ ≤ _ := mul_le_mul hl hr (by unfold keptWidth; linarith) (by unfold oldWidth at hl; linarith)

/-- **The circles inside stay inside.**  A circle that the thin circle is above stays below the
slid circle all the way. -/
theorem IsThinParam.lt_moving {s p q x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hp : B.shape.oldLeft + η < p) (hq : q < B.shape.keptRight + η) (hx : x ∈ Icc p q)
    (hthin : (x - p) * (q - x) <
      (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x) :
    (x - p) * (q - x) < (x - ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η))) *
      ((1 - s) * B.shape.outRight + s * (B.shape.keptRight + η) - x) *
        movingProfile B ν η s x := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos
  have hround := mul_sub_lt_of_nested hp hq hx
  have hk := P.movingProfile_pos hs x
  have hl : x - (B.shape.oldLeft + η) ≤
      x - ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η)) := by nlinarith [hs.2]
  have hr : B.shape.keptRight + η - x ≤
      (1 - s) * B.shape.outRight + s * (B.shape.keptRight + η) - x := by nlinarith [hs.2]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hr (by linarith [hx.2]) (by linarith [hx.1])) hk.le)
  set a := (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) with ha
  have e : a * movingProfile B ν η s x = (1 - s) * a + s * (a * slidProfile B ν η x) := by
    unfold movingProfile; ring
  rw [e]
  rcases hs.1.eq_or_lt with rfl | h
  · simpa using hround
  · nlinarith [hs.2]

/-- The thin circle is above a circle inside the old circle or inside the copy of the kept one,
and above one at the kept circle as far as the band is high. -/
theorem IsThinParam.lt_slid_of_kept {p q x : ℝ} (hp : B.shape.keptLeft - η < p)
    (hp' : B.shape.keptLeft ≤ p) (hq : q < B.shape.keptRight + η) (hx : x ∈ Icc p q) :
    (x - p) * (q - x) <
      (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos; have hν := P.ν_pos
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have H := P.isThinShape
  simp only [oldWidth, keptWidth] at b1 b2
  refine H.lt_mul_thinProfile ⟨by linarith [hx.1], by linarith [hx.2]⟩ (fun a => ?_) (fun _ => ?_)
    fun _ c => ?_
  · linarith [hx.1, H.pos]
  · exact mul_sub_lt_of_nested hp hq hx
  · rw [mul_pow, Real.sq_sqrt hν.le]
    have e : 2 * thinSigma B ν = oldWidth B * ν / 4 := by unfold thinSigma; ring
    have h1 : x - p ≤ oldWidth B * ν / 4 := by linarith
    have h2 : q - x ≤ outWidth B := by unfold outWidth; linarith [hx.1]
    have ho : oldWidth B ≤ outWidth B := by
      unfold oldWidth outWidth; linarith [B.shape.keptRight_lt, B.shape.kept_lt]
    have hpos : 0 < outWidth B := by unfold outWidth; linarith
    calc (x - p) * (q - x) ≤ oldWidth B * ν / 4 * outWidth B :=
          mul_le_mul h1 h2 (by linarith [hx.2]) (le_trans (by linarith [hx.1]) h1)
      _ < ν * outWidth B ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left ho (mul_nonneg hν.le hpos.le),
            mul_pos hν (pow_pos hpos 2)]

omit P in
/-- Where a form of two real ends is not positive the abscissa lies between the ends. -/
theorem mem_Icc_of_form_nonpos {p q x y : ℝ} (hpq : p ≤ q) (h : (x - p) * (x - q) + y ^ 2 ≤ 0) :
    x ∈ Icc p q := by
  have := sq_nonneg y
  constructor <;> nlinarith

/-- The moving profile is at most one. -/
theorem IsThinParam.movingProfile_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    movingProfile B ν η s x ≤ 1 := by
  suffices h : slidProfile B ν η x ≤ 1 by unfold movingProfile; nlinarith [hs.1]
  by_cases hm : x ∈ Ioo (B.shape.oldLeft + η) (B.shape.keptRight + η)
  · have := P.mul_slidProfile_le (Ioo_subset_Icc_self hm)
    exact le_of_mul_le_mul_left (by linarith) (mul_pos (sub_pos.2 hm.1) (sub_pos.2 hm.2))
  -- outside the thin interval the weights are one
  obtain ⟨hσ, hl, hg, hr⟩ := P.isThinShape
  have H := P.isThinShape
  rcases not_and_or.1 hm with h | h <;> rw [not_lt] at h <;> unfold slidProfile thinProfile
  · rw [H.leftWeight_eq_one (by linarith), H.rightWeight_eq_zero (by linarith)]
    have : (B.shape.oldRight + ν * η - x) / (B.shape.keptRight + η - x) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    linarith
  · rw [H.rightWeight_eq_one (by linarith), H.leftWeight_eq_zero (by linarith)]
    have : (x - (B.shape.keptLeft - η)) / (x - (B.shape.oldLeft + η)) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    linarith

/-- Well inside the old circle the thin circle is above it. -/
theorem IsThinParam.lt_slid_of_old {x : ℝ}
    (hx : x ∈ Icc (B.shape.oldLeft + 8 * B.δ) (B.shape.oldRight - 8 * B.δ)) :
    (x - (B.shape.oldLeft + 8 * B.δ)) * (B.shape.oldRight - 8 * B.δ - x) <
      (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos; have := B.shape.oldRight_lt; have := B.shape.kept_lt
  have hσ : 8 * thinSigma B ν ≤ B.δ := by have := P.ν_unit; unfold thinSigma; linarith
  have hνη : 0 ≤ ν * η := mul_nonneg P.ν_pos.le P.η_pos.le
  have H := P.isThinShape
  exact H.lt_mul_thinProfile ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (fun _ => mul_sub_lt_of_nested (by linarith) (by linarith) hx)
    (fun a => by linarith [hx.2, H.pos]) fun a _ => by linarith [hx.2]

/-- The moving circles on the pants lie in the enlarged pants. -/
theorem IsThinParam.range_thinCurve_subset_pants {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    range (profileMap (movingProfile B ν η s) ∘
      roundCurve ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η))
        ((1 - s) * B.shape.outRight + s * (B.shape.keptRight + η))) ⊆
        (B.shape.enlarge B.small).pants := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos
  simp only [oldWidth, keptWidth] at b1 b2
  set a := (1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η) with hdefa
  set b := (1 - s) * B.shape.outRight + s * (B.shape.keptRight + η) with hdefb
  have ha : B.shape.outLeft ≤ a ∧ a ≤ B.shape.oldLeft + η := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hb : B.shape.keptRight + η ≤ b ∧ b ≤ B.shape.outRight := by
    constructor <;> nlinarith [hs.1, hs.2]
  intro z hz
  rw [mem_range_profileCurve_iff (by linarith) fun x _ => P.movingProfile_pos hs x] at hz
  obtain ⟨hzI, him⟩ := hz
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PantsShape.enlarge, roundForm_eq]
  · have hround : 0 ≤ (z.re - a) * (b - z.re) :=
      mul_nonneg (by linarith [hzI.1]) (by linarith [hzI.2])
    have h3 : z.im ^ 2 ≤ (z.re - a) * (b - z.re) :=
      him.trans_le (mul_le_of_le_one_right hround (P.movingProfile_le_one hs _))
    have h4 := mul_le_mul (show z.re - a ≤ z.re - (B.shape.outLeft - 8 * B.δ) by linarith)
      (show b - z.re ≤ B.shape.outRight + 8 * B.δ - z.re by linarith) (by linarith [hzI.2])
      (by linarith [hzI.1])
    linarith
  all_goals
    by_contra! hneg
  · have hI := mem_Icc_of_form_nonpos (by linarith) hneg.le
    have key := P.lt_moving hs (by linarith) (by linarith [B.shape.oldRight_lt]) hI
      (P.lt_slid_of_old hI)
    rw [← him] at key
    linarith
  · have hI := mem_Icc_of_form_nonpos (by linarith) hneg.le
    have key := P.lt_moving hs (by linarith) (by linarith) hI
      (P.lt_slid_of_kept (by linarith) (by linarith) (by linarith) hI)
    rw [← him] at key
    linarith

/-- The moving circles on the pants lie in the window. -/
theorem IsThinParam.range_thinCurve_subset {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    range (profileMap (movingProfile B ν η s) ∘
      roundCurve ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η))
        ((1 - s) * B.shape.outRight + s * (B.shape.keptRight + η))) ⊆ B.window :=
  (P.range_thinCurve_subset_pants hs).trans B.enlarge_subset

/-- **The moving family consists of disjoint circles off the avoided set.** -/
theorem thinFamilyAt_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (thinFamilyAt B ν η s l) ∧
      Disjoint (range (thinFamilyAt B ν η s l)) K) ∧
    Pairwise fun l m =>
      Disjoint (range (thinFamilyAt B ν η s l)) (range (thinFamilyAt B ν η s m)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have hη := P.η_pos
  simp only [oldWidth, keptWidth] at b1 b2
  have hsη : 0 ≤ s * η ∧ s * η ≤ η :=
    ⟨mul_nonneg hs.1 hη.le, mul_le_of_le_one_left hη.le hs.2⟩
  have hkl : B.shape.keptLeft + s * (η / 2) < B.shape.keptRight + s * (η / 2) := by
    linarith
  have hkwin : range (roundCurve (B.shape.keptLeft + s * (η / 2))
      (B.shape.keptRight + s * (η / 2))) ⊆ B.window :=
    B.range_roundCurve_subset_window hkl (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)
  have hw : |(s * η, (0 : ℝ)).1| + |(s * η, (0 : ℝ)).2| < 1 := by
    rw [abs_zero, add_zero, abs_of_nonneg hsη.1]
    linarith [P.η_lt]
  have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph hw
  have hpin : ∀ l, (l = B.kept ∨ l = B.slid) →
      range (thinFamilyAt B ν η s l) ⊆ B.chart '' B.window := fun l hl => by
    rcases hl with rfl | rfl
    · rw [thinFamilyAt, if_neg B.kept_ne, if_pos rfl, range_comp]
      exact image_mono hkwin
    · rw [thinFamilyAt, if_pos rfl, range_comp]
      exact image_mono (P.range_thinCurve_subset hs)
  refine ⟨fun l => ?_, fun l m hlm => ?_⟩
  · by_cases hl : l = B.slid
    · subst hl
      refine ⟨?_, B.disjoint_avoid.mono_left (hpin _ (Or.inr rfl))⟩
      rw [thinFamilyAt, if_pos rfl]
      have hlr : (1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + η) <
          (1 - s) * B.shape.outRight + s * (B.shape.keptRight + η) := by nlinarith [hs.1, hs.2]
      have hk : ContDiff ℝ ∞ (movingProfile B ν η s) :=
        contDiff_const.add (contDiff_const.mul P.contDiff_slidProfile)
      exact isSmoothEmbedding_comp_roundCurve (isDisc_comp_profileMap B.isDisc hk) hlr
        (range_roundCurve_subset_of_profile hlr (fun x _ => P.movingProfile_pos hs x)
          ((P.range_thinCurve_subset hs).trans B.window_subset))
    by_cases hk : l = B.kept
    · subst hk
      refine ⟨?_, B.disjoint_avoid.mono_left (hpin _ (Or.inl rfl))⟩
      rw [thinFamilyAt, if_neg B.kept_ne, if_pos rfl]
      exact isSmoothEmbedding_comp_roundCurve B.isDisc hkl (hkwin.trans B.window_subset)
    · rw [thinFamilyAt, if_neg hl, if_neg hk]
      refine ⟨hsys.isSmoothEmbedding_circleDescent l, ?_⟩
      rw [B.isBandFamily_shell.range_bandCurve, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hsys.notMem l θ
  · have hmix : ∀ l m, (l = B.kept ∨ l = B.slid) → ¬(m = B.kept ∨ m = B.slid) →
        Disjoint (range (thinFamilyAt B ν η s l)) (range (thinFamilyAt B ν η s m)) :=
      fun l m hl hm => by
        refine Disjoint.mono_left (hpin l hl) ?_
        rw [thinFamilyAt, if_neg (not_or.1 hm).2, if_neg (not_or.1 hm).1]
        exact (B.disjoint_bandCurve_window hw (not_or.1 hm).1 (not_or.1 hm).2).symm
    show Disjoint (range (thinFamilyAt B ν η s l)) (range (thinFamilyAt B ν η s m))
    by_cases hl : l = B.kept ∨ l = B.slid <;> by_cases hm : m = B.kept ∨ m = B.slid
    · have hnest : Disjoint (range (thinFamilyAt B ν η s B.kept))
          (range (thinFamilyAt B ν η s B.slid)) := by
        rw [thinFamilyAt, thinFamilyAt, if_neg B.kept_ne, if_pos rfl, if_pos rfl, range_comp,
          range_comp]
        refine disjoint_image_image fun z hz w hw' he => ?_
        obtain rfl := B.isDisc.injOn (B.window_subset (hkwin hz))
          (B.window_subset (P.range_thinCurve_subset hs hw')) he
        rw [range_roundCurve hkl] at hz
        have hz' : (z.re - (B.shape.keptLeft + s * (η / 2))) *
            (z.re - (B.shape.keptRight + s * (η / 2))) + z.im ^ 2 = 0 := by
          rw [← roundForm_eq]; exact hz
        have hI := mem_Icc_of_form_nonpos hkl.le hz'.le
        have key := P.lt_moving hs (by linarith) (by linarith) hI
          (P.lt_slid_of_kept (by linarith) (by linarith) (by linarith) hI)
        rw [← ((mem_range_profileCurve_iff (by nlinarith [hs.1, hs.2])
          fun x _ => P.movingProfile_pos hs x) z).1 hw' |>.2] at key
        linarith
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      exacts [absurd rfl hlm, hnest, hnest.symm, absurd rfl hlm]
    · exact hmix l m hl hm
    · exact (hmix m l hm hl).symm
    · rw [thinFamilyAt, thinFamilyAt, if_neg (not_or.1 hl).2, if_neg (not_or.1 hl).1,
        if_neg (not_or.1 hm).2, if_neg (not_or.1 hm).1, B.isBandFamily_shell.range_bandCurve,
        B.isBandFamily_shell.range_bandCurve]
      exact hsys.disjoint hlm

/-- The slid circle moves smoothly. -/
theorem IsThinParam.contMDiff_slid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle =>
    thinFamilyAt B ν η (Real.smoothTransition p.1) B.slid p.2 := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hmem : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  simp only [thinFamilyAt, ↓reduceIte, comp_apply]
  exact contMDiff_comp_profileCurve_family
    (a := fun τ => (1 - Real.smoothTransition τ) * B.shape.outLeft +
      Real.smoothTransition τ * (B.shape.oldLeft + η))
    (b := fun τ => (1 - Real.smoothTransition τ) * B.shape.outRight +
      Real.smoothTransition τ * (B.shape.keptRight + η))
    (k := fun τ => movingProfile B ν η (Real.smoothTransition τ)) B.isDisc
    (((contDiff_const.sub hT).mul contDiff_const).add (hT.mul contDiff_const))
    (((contDiff_const.sub hT).mul contDiff_const).add (hT.mul contDiff_const))
    ((contDiff_const.sub (hT.comp contDiff_fst)).add
      ((hT.comp contDiff_fst).mul (P.contDiff_slidProfile.comp contDiff_snd)))
    (fun τ u => P.movingProfile_pos (hmem τ) _)
    fun τ => (P.range_thinCurve_subset (hmem τ)).trans B.window_subset

/-- Every other circle moves smoothly. -/
theorem IsThinParam.contMDiff_other {l : Fin d} (hl : l ≠ B.slid) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle =>
      thinFamilyAt B ν η (Real.smoothTransition p.1) l p.2 := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  by_cases hk : l = B.kept
  · simp only [thinFamilyAt, if_neg hl, if_pos hk, comp_apply]
    refine contMDiff_comp_roundCurve_family B.isDisc (contDiff_const.add (hT.mul contDiff_const))
      (contDiff_const.add (hT.mul contDiff_const)) fun τ => ?_
    obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
    have := P.η_le
    simp only [keptWidth] at b2
    have h0 : 0 ≤ Real.smoothTransition τ * η := mul_nonneg (Real.smoothTransition.nonneg τ)
      P.η_pos.le
    have h1 : Real.smoothTransition τ * η ≤ η :=
      mul_le_of_le_one_left P.η_pos.le (Real.smoothTransition.le_one τ)
    exact (B.range_roundCurve_subset_window (by linarith)
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)).trans B.window_subset
  · simp only [thinFamilyAt, if_neg hl, if_neg hk]
    refine contMDiff_circleDescent_family
      (c := fun q : ℝ × ℝ => B.shell l (q.2, wave (Real.smoothTransition q.1 * η, 0) q.2))
      ((B.isBandFamily_shell.isBand l).contMDiff.comp (contDiff_snd.prodMk ?_).contMDiff)
      fun τ θ => by simp only [periodic_wave _ θ, (B.isBandFamily_shell.isBand l).periodic]
    simp only [wave]
    exact (((hT.comp contDiff_fst).mul contDiff_const).mul
      (Real.contDiff_sin.comp contDiff_snd)).add (contDiff_const.mul
        (Real.contDiff_cos.comp contDiff_snd))

omit P in
/-- At the start the family consists of the circles after the slide. -/
theorem range_thinFamilyAt_zero {upper : Fin d → Circle → S}
    (hslid : range (upper B.slid) = B.chart '' roundCircle B.shape.outLeft B.shape.outRight)
    (hupper : ∀ l, l ≠ B.slid → range (upper l) = range fun θ => B.shell l (θ, 0)) (l : Fin d) :
    range (thinFamilyAt B ν η 0 l) = range (upper l) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  by_cases hs : l = B.slid
  · subst hs
    have h1 : profileMap (movingProfile B ν η 0) = id := funext fun z =>
      profileMap_of_eq_one (by simp [movingProfile])
    rw [hslid, thinFamilyAt, if_pos rfl, h1, Function.id_comp, range_comp]
    simp [range_roundCurve (show B.shape.outLeft < B.shape.outRight by linarith)]
  by_cases hk : l = B.kept
  · subst hk
    rw [hupper _ B.kept_ne, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos,
      thinFamilyAt, if_neg B.kept_ne, if_pos rfl, range_comp]
    simp [range_roundCurve B.shape.kept_lt]
  · rw [thinFamilyAt, if_neg hs, if_neg hk, hupper _ hs, B.isBandFamily_shell.range_bandCurve]
    simp [wave]

/-- **The thin family is isotopic to the circles after the slide**, off the avoided set. -/
theorem isSmoothCircleIsotopy_thinFamily {upper : Fin d → Circle → S}
    (hslid : range (upper B.slid) = B.chart '' roundCircle B.shape.outLeft B.shape.outRight)
    (hupper : ∀ l, l ≠ B.slid → range (upper l) = range fun θ => B.shell l (θ, 0)) :
    IsSmoothCircleIsotopy K upper (thinFamily B ν η) := by
  refine ⟨fun l p => thinFamilyAt B ν η (Real.smoothTransition p.1) l p.2, fun l => ?_, ?_, ?_,
    fun τ _ => ?_⟩
  · by_cases hl : l = B.slid
    · subst hl
      exact P.contMDiff_slid
    · exact P.contMDiff_other hl
  · refine congrArg range (funext fun l => ?_)
    show range (thinFamilyAt B ν η (Real.smoothTransition 0) l) = range (upper l)
    rw [Real.smoothTransition.zero_of_nonpos le_rfl]
    exact range_thinFamilyAt_zero hslid hupper l
  · refine congrArg range (funext fun l => ?_)
    show range (thinFamilyAt B ν η (Real.smoothTransition 1) l) = range (thinFamily B ν η l)
    rw [Real.smoothTransition.one_of_one_le le_rfl, thinFamily]
  · have h := thinFamilyAt_spec P (s := Real.smoothTransition τ)
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    simp only
    exact h

end FarFloer.Signs
