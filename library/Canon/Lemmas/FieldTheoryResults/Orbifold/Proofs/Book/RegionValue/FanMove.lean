/-
The fan coordinate of the straight page as a path of the plane.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.WordLanes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Recentring
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The fan coordinate

The straight lines through the top and through the bottom of the page become upright when the
place across is divided by the distance to that vertex; next to the line of the slots this is
smoothed, and a small tilt puts what is below to the left of what is above at the gaps and to the
right at the slots, the order of the sweep.  This is the end of a path of the plane over the
upright copy of the page.

## Main definitions

* `FieldTheoryResults.Orbifold.fanAcross`: the coordinate.
* `FieldTheoryResults.Orbifold.fanMove`: the path in the square.
* `FieldTheoryResults.Orbifold.fanDomain`: where it is defined.

## Main results

* `FieldTheoryResults.Orbifold.fanMove_pagePlace`: on the page it moves to the coordinate linearly.
* `FieldTheoryResults.Orbifold.pagePlace_mem_fanDomain`: the page lies in the domain.
* `FieldTheoryResults.Orbifold.isPlanePath_fanMove`: it is a path.
-/

open Set Filter Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- How much of the way to the vertex counts, next to the middle depth none. -/
def fanCut (δ x : ℝ) : ℝ :=
  8 * |x - 1 / 2| * smoothTransition (2 * ((x - 1 / 2) / δ) ^ 2 - 1)

/-- The tilt. -/
def fanTilt (n : ℕ) : ℝ :=
  4 / 3 / (70 * peak n)

/-- The weight of the tilt: positive about the gaps, negative about the slots. -/
def sweepWeight (n : ℕ) (u : ℝ) : ℝ :=
  -cos (2 * π * u) + 2 * sigmoid (8 * (u - n + 1 / 2)) + 2 * sigmoid (8 * (-(1 / 2) - u))

/-- The path to the fan coordinate. -/
def fanMove (n : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 / 2 + (p.2 - 1 / 2) * (1 - t + t / (1 - fanCut (straightScale n / 100) p.1)) +
    t * fanTilt n * (1 / 2 - p.1) * sweepWeight n
      (mid n + 3 / 4 * (p.2 - 1 / 2) / (1 - fanCut (straightScale n / 100) p.1) / straightScale n))

/-- The diamond in which the upright copy of the page lies. -/
def fanDomain : Set (ℝ × ℝ) :=
  {p | |p.1 - 1 / 2| < 1 / 8 ∧ |p.2 - 1 / 2| < (1 - 8 * |p.1 - 1 / 2|) / 20}

/-- The place across of a straight point seen from the vertex. -/
def fanPoint (n : ℕ) (z : ℂ) : ℝ :=
  mid n + (z.re - mid n) / (1 - |z.im| / peak n * smoothTransition (2 * (100 * z.im) ^ 2 - 1))

/-- The fan coordinate of a straight point. -/
def fanAcross (n : ℕ) (z : ℂ) : ℝ :=
  fanPoint n z + z.im / (70 * peak n) * sweepWeight n (fanPoint n z)

/-- The place in the square of a place across. -/
def fanHeight (n : ℕ) (u : ℝ) : ℝ :=
  4 / 3 * (straightScale n * (u - mid n)) + 1 / 2

theorem strictMono_fanHeight : StrictMono (fanHeight n) := fun u v h => by
  have := mul_lt_mul_of_pos_left (sub_lt_sub_right h (mid n)) (straightScale_pos n)
  simp only [fanHeight]
  linarith

/-- **On the page the path moves linearly to the fan coordinate.** -/
theorem fanMove_pagePlace (t : ℝ) (z : ℂ) :
    fanMove n t (pagePlace n z) =
      ((pagePlace n z).1, fanHeight n ((1 - t) * z.re + t * fanAcross n z)) := by
  have hp : 0 < peak n := by linarith [one_lt_peak n]
  have hs := straightScale_pos n
  have hcut : fanCut (straightScale n / 100) (pagePlace n z).1 =
      |z.im| / peak n * smoothTransition (2 * (100 * z.im) ^ 2 - 1) := by
    have e₁ : (pagePlace n z).1 - 1 / 2 = -(straightScale n * z.im) := by simp [pagePlace]
    rw [fanCut, e₁, abs_neg, abs_mul, abs_of_pos hs]
    congr 1
    · rw [straightScale]
      field_simp
    · congr 1
      field_simp
  have harg : mid n + 3 / 4 * ((pagePlace n z).2 - 1 / 2) /
      (1 - fanCut (straightScale n / 100) (pagePlace n z).1) / straightScale n = fanPoint n z := by
    rw [hcut, fanPoint]
    simp only [pagePlace]
    field_simp
    ring
  refine Prod.ext rfl ?_
  simp only [fanMove, harg]
  simp only [hcut]
  simp only [pagePlace, fanHeight, fanAcross, fanPoint, fanTilt]
  field_simp
  ring

/-- The upright copy of the page lies in the diamond. -/
theorem pagePlace_mem_fanDomain {z : ℂ} (hz : z ∈ openHexagon n) :
    pagePlace n z ∈ fanDomain := by
  have hp := one_lt_peak n
  have hw := halfWide_pos n
  have hwn : halfWide n ≤ 2 * ((n : ℝ) + 1) := by
    simp only [halfWide]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (show hexSize n (z - mid n) < 1 from hz)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    at h₁ h₂
  rw [show |z.im| / peak n + |z.re - mid n| * ((1 - 1 / peak n) / halfWide n) =
    (halfWide n * |z.im| + (peak n - 1) * |z.re - mid n|) / (peak n * halfWide n) by field_simp,
    div_lt_one (by positivity)] at h₂
  have hv : |z.im| < peak n := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp.le) (abs_nonneg (z.re - mid n))]
  have hu : |z.re - mid n| * 2 * ((n : ℝ) + 1) ≤ 8 * (((n : ℝ) + 1) * ((n : ℝ) + 1)) *
      (1 - |z.im| / peak n) := by
    have h3 : |z.re - mid n| * (peak n / 2) ≤ halfWide n * (peak n - |z.im|) := by
      have : peak n / 2 ≤ peak n - 1 := by
        simp only [peak]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith [abs_nonneg (z.re - mid n)]
    rw [show (1 - |z.im| / peak n) = (peak n - |z.im|) / peak n by field_simp, mul_div_assoc',
      le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hwn (sub_nonneg.2 hv.le)]
  constructor
  · rw [show (pagePlace n z).1 - 1 / 2 = -(straightScale n * z.im) by simp [pagePlace], abs_neg,
      abs_mul, abs_of_pos (straightScale_pos n), straightScale, div_mul_eq_mul_div, one_mul,
      div_lt_iff₀ (by positivity)]
    linarith
  · rw [show (pagePlace n z).2 - 1 / 2 = 4 / 3 * (straightScale n * (z.re - mid n)) by
      simp [pagePlace], show (pagePlace n z).1 - 1 / 2 = -(straightScale n * z.im) by
      simp [pagePlace], abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (straightScale_pos n),
      abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
    have e : 8 * (straightScale n * |z.im|) = |z.im| / peak n := by
      rw [straightScale]; field_simp
    rw [e]
    have hlt : 0 < 1 - |z.im| / peak n := sub_pos.2 ((div_lt_one (by linarith)).2 hv)
    have hk : straightScale n * (8000 * ((n : ℝ) + 1)) = 1 := by
      rw [straightScale, peak]; field_simp; ring
    have hn : (0 : ℝ) < n + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hu (straightScale_pos n).le
    nlinarith [mul_pos hn hlt]

/-- The cut is smooth. -/
theorem contDiff_fanCut {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (fanCut δ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne (x - 1 / 2) 0 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_eq_zero.1 h] at hy
    have hy' : |(y - 1 / 2) / δ| < 1 / 2 := by
      rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]; linarith
    rw [fanCut, smoothTransition.zero_of_nonpos, mul_zero]
    nlinarith [abs_lt.1 hy', sq_abs ((y - 1 / 2) / δ)]
  · exact (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ h)).mul
      (smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const.mul
        (((contDiffAt_id.sub contDiffAt_const).div_const _).pow 2)).sub contDiffAt_const))

/-- In the diamond the cut leaves a positive part. -/
theorem fanCut_le {δ : ℝ} (p : ℝ × ℝ) :
    fanCut δ p.1 ≤ 8 * |p.1 - 1 / 2| ∧ 0 ≤ fanCut δ p.1 :=
  ⟨mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _),
    mul_nonneg (by positivity) (smoothTransition.nonneg _)⟩

theorem isOpen_fanDomain : IsOpen fanDomain :=
  (isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (g := fun _ => 1 / 8) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun p : ℝ × ℝ => |p.2 - 1 / 2|)
    (g := fun p => (1 - 8 * |p.1 - 1 / 2|) / 20) (by fun_prop) (by fun_prop))

/-- The tilt is small. -/
theorem fanTilt_mem (n : ℕ) : fanTilt n ∈ Icc (0 : ℝ) (1 / 50000) := by
  have hp : 1000 ≤ peak n := by
    simp only [peak]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine ⟨div_nonneg (by norm_num) (by linarith), ?_⟩
  rw [fanTilt, div_le_iff₀ (by linarith)]
  linarith

/-- The weight is bounded. -/
theorem abs_sweepWeight_le (n : ℕ) (u : ℝ) : |sweepWeight n u| ≤ 5 := by
  have h₁ := cos_le_one (2 * π * u)
  have h₂ := neg_one_le_cos (2 * π * u)
  have := sigmoid_nonneg (8 * (u - n + 1 / 2))
  have := sigmoid_nonneg (8 * (-(1 / 2) - u))
  have := sigmoid_le_one (8 * (u - n + 1 / 2))
  have := sigmoid_le_one (8 * (-(1 / 2) - u))
  rw [sweepWeight, abs_le]
  constructor <;> linarith

/-- The weight varies slowly. -/
theorem abs_sweepWeight_sub_le (n : ℕ) (u v : ℝ) :
    |sweepWeight n u - sweepWeight n v| ≤ 15 * |u - v| := by
  have hd : ∀ x, HasDerivAt (sweepWeight n) (2 * π * sin (2 * π * x) +
      16 * (sigmoid (8 * (x - n + 1 / 2)) * (1 - sigmoid (8 * (x - n + 1 / 2)))) -
      16 * (sigmoid (8 * (-(1 / 2) - x)) * (1 - sigmoid (8 * (-(1 / 2) - x))))) x := fun x => by
    have h₁ := ((hasDerivAt_id x).const_mul (2 * π)).cos.neg
    have h₂ := ((hasDerivAt_sigmoid (8 * (x - n + 1 / 2))).comp x
      ((((hasDerivAt_id x).sub_const (n : ℝ)).add_const (1 / 2 : ℝ)).const_mul 8)).const_mul 2
    have h₃ := ((hasDerivAt_sigmoid (8 * (-(1 / 2) - x))).comp x
      (((hasDerivAt_id x).const_sub (-(1 / 2) : ℝ)).const_mul 8)).const_mul 2
    refine ((h₁.add h₂).add h₃).congr_deriv ?_
    simp only [id_eq]
    ring
  have hq : ∀ y : ℝ, 0 ≤ sigmoid y * (1 - sigmoid y) ∧ sigmoid y * (1 - sigmoid y) ≤ 1 / 4 :=
    fun y => ⟨mul_nonneg (sigmoid_nonneg y) (sub_nonneg.2 (sigmoid_le_one y)),
      by nlinarith [sq_nonneg (sigmoid y - 1 / 2)]⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 15)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => ?_) convex_univ (mem_univ v) (mem_univ u)
  · simpa [Real.norm_eq_abs] using this
  · rw [Real.norm_eq_abs, abs_le]
    obtain ⟨a₁, a₂⟩ := hq (8 * (x - n + 1 / 2))
    obtain ⟨b₁, b₂⟩ := hq (8 * (-(1 / 2) - x))
    have := sin_le_one (2 * π * x)
    have := neg_one_le_sin (2 * π * x)
    have hπ := pi_pos
    have := pi_lt_d2
    constructor <;> nlinarith

/-- At the end the diamond is carried into the strip of recentring. -/
theorem mapsTo_fanMove {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (fanMove n t) fanDomain centredStrip := fun p hp => by
  obtain ⟨hx, hy⟩ := hp
  obtain ⟨hc₁, hc₀⟩ := fanCut_le (δ := straightScale n / 100) p
  set a := 1 - fanCut (straightScale n / 100) p.1
  have ha : 0 < a := by show 0 < 1 - _; linarith
  have hmul : |(p.2 - 1 / 2) * (1 - t + t / a)| ≤ 1 / 20 := by
    have h₁ : 0 ≤ 1 - t + t / a := by
      have := div_nonneg ht.1 ha.le; linarith [ht.2]
    have h₂ : 1 - t + t / a ≤ 1 / a := by
      rw [show 1 - t + t / a = ((1 - t) * a + t) / a by field_simp]
      gcongr
      nlinarith [ht.2]
    rw [abs_mul, abs_of_nonneg h₁]
    calc |p.2 - 1 / 2| * (1 - t + t / a) ≤ a / 20 * (1 / a) :=
          mul_le_mul (by show _ ≤ (1 - _) / 20; linarith) h₂ h₁ (by positivity)
      _ = 1 / 20 := by field_simp
  obtain ⟨he₀, he₁⟩ := fanTilt_mem n
  set w := sweepWeight n
    (mid n + 3 / 4 * (p.2 - 1 / 2) / (1 - fanCut (straightScale n / 100) p.1) / straightScale n)
  have htilt : |t * fanTilt n * (1 / 2 - p.1) * w| ≤ 1 / 10000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ht.1 he₀)]
    calc t * fanTilt n * |1 / 2 - p.1| * |w| ≤ 1 * (1 / 50000) * 1 * 5 :=
          mul_le_mul (mul_le_mul (mul_le_mul ht.2 he₁ he₀ zero_le_one)
            (by rw [abs_sub_comm]; linarith) (abs_nonneg _) (by norm_num))
            (abs_sweepWeight_le n _) (abs_nonneg _) (by norm_num)
      _ = 1 / 10000 := by ring
  obtain ⟨x₁, x₂⟩ := abs_lt.1 hx
  obtain ⟨m₁, m₂⟩ := abs_le.1 hmul
  obtain ⟨k₁, k₂⟩ := abs_le.1 htilt
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [fanMove] <;> linarith

/-- The factor of the path, positive in the diamond. -/
theorem fanFactor_pos {p : ℝ × ℝ} (hp : p ∈ fanDomain) (δ : ℝ) : 0 < 1 - fanCut δ p.1 := by
  linarith [(fanCut_le (δ := δ) p).1, hp.1]

/-- The place across grows along the path. -/
theorem fanMove_snd_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ fanDomain)
    {y y' : ℝ} (h : y < y') :
    (fanMove n t (p.1, y)).2 + (y' - y) * (1 / 2) * (1 - t + t / (1 - fanCut
      (straightScale n / 100) p.1)) ≤ (fanMove n t (p.1, y')).2 := by
  have hs := straightScale_pos n
  have hp0 : 0 < peak n := by linarith [one_lt_peak n]
  have hps : straightScale n * peak n = 1 / 8 := by rw [straightScale]; field_simp
  set a := 1 - fanCut (straightScale n / 100) p.1
  have ha : 0 < a := fanFactor_pos hp _
  have hyy : 0 < y' - y := sub_pos.2 h
  set c := fanTilt n * (1 / 2 - p.1) with hc
  have hcw : |c * (sweepWeight n (mid n + 3 / 4 * (y' - 1 / 2) / a / straightScale n) -
      sweepWeight n (mid n + 3 / 4 * (y - 1 / 2) / a / straightScale n))| ≤
      (y' - y) / a * (1 / 2) := by
    rw [abs_mul, hc, abs_mul, abs_of_nonneg (fanTilt_mem n).1]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (show |1 / 2 - p.1| ≤ 1 / 8 by rw [abs_sub_comm]; exact hp.1.le) (fanTilt_mem n).1)
      (abs_sweepWeight_sub_le n _ _) (abs_nonneg _)
      (mul_nonneg (fanTilt_mem n).1 (by norm_num))).trans ?_
    rw [show mid n + 3 / 4 * (y' - 1 / 2) / a / straightScale n -
      (mid n + 3 / 4 * (y - 1 / 2) / a / straightScale n) =
      3 / 4 * ((y' - y) / a) / straightScale n by field_simp; ring, abs_div, abs_of_pos hs,
      abs_of_nonneg (show 0 ≤ 3 / 4 * ((y' - y) / a) by positivity), fanTilt]
    have hk : 4 / 3 / (70 * peak n) * (1 / 8) * (15 * (3 / 4 * ((y' - y) / a) / straightScale n)) =
        15 / 70 * ((y' - y) / a) * ((1 / 8) / (straightScale n * peak n)) := by
      field_simp
    rw [hk, hps]
    norm_num
    linarith [div_pos hyy ha]
  obtain ⟨h₁, -⟩ := abs_le.1 hcw
  have h1 := mul_le_mul_of_nonneg_left h₁ ht.1
  have h2 := mul_le_mul_of_nonneg_left hyy.le (sub_nonneg.2 ht.2)
  simp only [fanMove]
  rw [hc] at h1
  have e : t * ((y' - y) / a * (1 / 2)) = (y' - y) * (t / a) * (1 / 2) := by ring
  rw [mul_neg, e] at h1
  linarith

/-- The weight is smooth. -/
theorem contDiff_sweepWeight (n : ℕ) : ContDiff ℝ ∞ (sweepWeight n) :=
  ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.add (contDiff_const.mul
    ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).add contDiff_const))))).add (contDiff_const.mul
    ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul
      (contDiff_const.sub contDiff_id))))

/-- **The fan coordinate is reached by a path.** -/
theorem isPlanePath_fanMove (n : ℕ) : IsPlanePath fanDomain (fanMove n) := by
  have hδ : 0 < straightScale n / 100 := div_pos (straightScale_pos n) (by norm_num)
  set g := fun p : ℝ × ℝ => fanCut (straightScale n / 100) p.1
  have hg : ContDiff ℝ ∞ g := (contDiff_fanCut hδ).comp contDiff_fst
  have hne : ∀ p ∈ fanDomain, 1 - g p ≠ 0 := fun p hp => (fanFactor_pos hp _).ne'
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ fanDomain, 0 < 1 - t + t / (1 - g p) := fun t ht p hp => by
    have h₂ : 0 < 1 - g p := fanFactor_pos hp _
    rw [show 1 - t + t / (1 - g p) = ((1 - t) * (1 - g p) + t) / (1 - g p) by field_simp]
    refine div_pos ?_ h₂
    rcases ht.1.eq_or_lt with e | e
    · subst e; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h₂.le]
  have hω := contDiff_sweepWeight n
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => fanMove n z.1 z.2) (univ ×ˢ fanDomain) := by
    have hx := (contDiffOn_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).comp contDiffOn_snd
      (fun (z : ℝ × (ℝ × ℝ)) (_ : z ∈ univ ×ˢ fanDomain) => mem_univ z.2)
    have hy := (contDiffOn_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).comp contDiffOn_snd
      (fun (z : ℝ × (ℝ × ℝ)) (_ : z ∈ univ ×ˢ fanDomain) => mem_univ z.2)
    have hd : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => 1 - g z.2) (univ ×ˢ fanDomain) :=
      contDiffOn_const.sub ((hg.comp contDiff_snd).contDiffOn)
    refine hx.prodMk ((contDiffOn_const.add ((hy.sub contDiffOn_const).mul
      ((contDiffOn_const.sub contDiffOn_fst).add (contDiffOn_fst.div hd
        fun z hz => hne z.2 hz.2)))).add (((contDiffOn_fst.mul contDiffOn_const).mul
      (contDiffOn_const.sub hx)).mul (hω.comp_contDiffOn ((contDiffOn_const.add
        (((contDiffOn_const.mul (hy.sub contDiffOn_const)).div hd
          fun z hz => hne z.2 hz.2).div_const _))))))
  refine ⟨isOpen_fanDomain, hsm, fun p _ => by simp [fanMove], fun t ht p hp => ?_,
    fun t ht p hp q hq e => ?_, fun t ht p hp => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mapsTo_fanMove (n := n) ht hp
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have e₁ : p.1 = q.1 := by
      have h := congrArg Prod.fst e
      exact h
    refine Prod.ext e₁ ?_
    by_contra hne'
    have hp' := hpos t ht p hp
    rcases lt_or_gt_of_ne hne' with h | h
    · have := fanMove_snd_lt (n := n) ht hp h
      rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl, show ((p.1, q.2) : ℝ × ℝ) = q by rw [e₁],
        e] at this
      nlinarith [mul_pos (sub_pos.2 h) hp']
    · have := fanMove_snd_lt (n := n) ht hp h
      rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl, show ((p.1, q.2) : ℝ × ℝ) = q by rw [e₁],
        e] at this
      nlinarith [mul_pos (sub_pos.2 h) hp']
  · have hh : DifferentiableAt ℝ (fun r : ℝ × ℝ => (fanMove n t r).2) p :=
      (((hsm.contDiffAt ((isOpen_univ.prod isOpen_fanDomain).mem_nhds ⟨mem_univ t, hp⟩)).comp p
        (contDiff_const.prodMk contDiff_id).contDiffAt).snd).differentiableAt (by simp)
    obtain ⟨a, ha⟩ : ∃ a, HasDerivAt (fun y => (fanMove n t (p.1, y)).2) a p.2 :=
      ⟨_, HasFDerivAt.comp_hasDerivAt (f := fun y => (p.1, y))
        (l := fun r : ℝ × ℝ => (fanMove n t r).2) p.2 hh.hasFDerivAt
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))⟩
    rw [show fanMove n t = fun r => (r.1, (fanMove n t r).2) from rfl,
      det_fderiv_keep_fst hh ha]
    set c := (1 / 2 : ℝ) * (1 - t + t / (1 - g p))
    have hm : Monotone fun y => (fanMove n t (p.1, y)).2 - c * y := fun y y' hy => by
      rcases hy.eq_or_lt with e | e
      · simp [e]
      · have := fanMove_snd_lt (n := n) ht hp e
        simp only [c, g]
        linarith
    have hc := (ha.sub ((hasDerivAt_id p.2).const_mul c)).deriv
    have h0 := hm.deriv_nonneg (x := p.2)
    simp only [id_eq, mul_one] at hc
    rw [show (fun y => (fanMove n t (p.1, y)).2 - c * y) =
      ((fun y => (fanMove n t (p.1, y)).2) - fun y => c * y) from rfl, hc] at h0
    have : 0 < c := mul_pos (by norm_num) (hpos t ht p hp)
    linarith

end FieldTheoryResults.Orbifold

end
