/-
Changing the parameters of a circle of the plane without moving a sector at its lowest point.
-/
import Canon.Lemmas.Topology.PlanarSignFamily
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Changing the parameters of a circle

An increasing lift `G` of a homeomorphism of a circle about `a`, in turns from the lowest point,
which fixes the lowest point, is extended over the plane: off a band about the circle the
extension is the identity, it keeps every distance to `a`, and it fixes pointwise the sector of
the points `w` with `|w - a| B |w - a| ≤ -Im (w - a)`, for a function `B` which is `1` on the
circle.  Seams leaving the lowest point inside such a sector therefore stay.

## Main result

* `BordismPresentation.GenusZero.exists_circle_reparam`.
-/

open Set Metric Function

noncomputable section

namespace BordismPresentation.GenusZero

/-- An increasing lift, in turns, of a homeomorphism of the circle which fixes the base point. -/
structure CircleLift where
  /-- The map of the line. -/
  toFun : ℝ → ℝ
  /-- It is continuous. -/
  continuous : Continuous toFun
  /-- It is increasing. -/
  strictMono : StrictMono toFun
  /-- It commutes with one turn. -/
  map_add_one : ∀ x, toFun (x + 1) = toFun x + 1
  /-- It fixes the base point. -/
  map_zero : toFun 0 = 0

namespace CircleLift

/-- A lift fixes one turn. -/
theorem map_one (G : CircleLift) : G.toFun 1 = 1 := by
  simpa [G.map_zero] using G.map_add_one 0

/-- A lift commutes with whole turns. -/
theorem map_add_int (G : CircleLift) (x : ℝ) (k : ℤ) : G.toFun (x + k) = G.toFun x + k := by
  have h : Periodic (fun y => G.toFun y - y) 1 := fun y => by
    simp only [G.map_add_one]
    ring
  have := h.int_mul k x
  simp only [mul_one] at this
  linarith

end CircleLift

/-- The weight of a band of half width `ε` about the radius `r`. -/
def bandWeight (r ε ρ : ℝ) : ℝ :=
  max 0 (1 - |ρ - r| / ε)

/-- Half the length, in turns, of the sector which stays at radius `ρ`. -/
def sectorWidth (B : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.arccos (max 0 (min 1 (B ρ))) / (2 * Real.pi)

/-- The displacement on `[0, 1]`: nothing up to `d`, and `t` times that of `G`, squeezed into
`[d, 1]`, after `d`. -/
def squeeze (G : CircleLift) (t d y : ℝ) : ℝ :=
  (1 - d) * t * (G.toFun (max 0 ((y - d) / (1 - d))) - max 0 ((y - d) / (1 - d)))

theorem squeeze_of_le (G : CircleLift) (t : ℝ) {d y : ℝ} (hd : d < 1) (hy : y ≤ d) :
    squeeze G t d y = 0 := by
  have : (y - d) / (1 - d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [squeeze, max_eq_left this, G.map_zero]
  ring

theorem squeeze_one (G : CircleLift) (t : ℝ) {d : ℝ} (hd : d < 1) : squeeze G t d 1 = 0 := by
  rw [squeeze, div_self (sub_ne_zero.2 hd.ne'), max_eq_right zero_le_one, G.map_one]
  ring

/-- Adding the displacement is increasing. -/
theorem strictMono_add_squeeze (G : CircleLift) {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : d < 1) :
    StrictMono fun y => y + squeeze G t d y := by
  have hL : 0 < 1 - d := by linarith
  have hg : StrictMono fun u => (1 - t) * u + t * G.toFun u := fun u v huv => by
    have h1 := G.strictMono huv
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · simp [← h0, huv]
    · simp only
      nlinarith [mul_le_mul_of_nonneg_left huv.le (sub_nonneg.2 ht.2)]
  intro y z hyz
  have hu : max 0 ((y - d) / (1 - d)) ≤ max 0 ((z - d) / (1 - d)) :=
    max_le_max le_rfl (by gcongr)
  simp only [squeeze]
  rcases le_or_gt z d with hz | hz
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), G.map_zero]
    linarith
  · have hz' : 0 < (z - d) / (1 - d) := div_pos (by linarith) hL
    rw [max_eq_right hz'.le] at hu ⊢
    rcases le_or_gt y d with hy | hy
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), G.map_zero]
      have := mul_lt_mul_of_pos_left (hg hz') hL
      simp only [G.map_zero, mul_zero, add_zero] at this
      have e : (1 - d) * ((z - d) / (1 - d)) = z - d := mul_div_cancel₀ _ hL.ne'
      nlinarith
    · have hy' : (y - d) / (1 - d) < (z - d) / (1 - d) := by gcongr
      rw [max_eq_right (div_pos (by linarith) hL).le]
      have := mul_lt_mul_of_pos_left (hg hy') hL
      have e : (1 - d) * ((z - d) / (1 - d)) = z - d := mul_div_cancel₀ _ hL.ne'
      have e' : (1 - d) * ((y - d) / (1 - d)) = y - d := mul_div_cancel₀ _ hL.ne'
      nlinarith

/-- The displacement in turns at radius `ρ` and angle `x` from the lowest point. -/
def displacement (G : CircleLift) (B : ℝ → ℝ) (r ε ρ x : ℝ) : ℝ :=
  squeeze G (bandWeight r ε ρ) (2 * sectorWidth B ρ) (Int.fract (x + sectorWidth B ρ))

theorem bandWeight_mem {r ε ρ : ℝ} (hε : 0 < ε) : bandWeight r ε ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (ρ - r)) hε.le])⟩

theorem sectorWidth_mem (B : ℝ → ℝ) (ρ : ℝ) :
    0 ≤ sectorWidth B ρ ∧ 2 * sectorWidth B ρ < 1 := by
  have hπ := Real.pi_pos
  have h1 : Real.arccos (max 0 (min 1 (B ρ))) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.2 (le_max_left _ _)
  refine ⟨div_nonneg (Real.arccos_nonneg _) (by positivity), ?_⟩
  rw [sectorWidth, ← mul_div_assoc, div_lt_one (by positivity)]
  linarith

/-- Adding a fixed fraction of the displacement is increasing. -/
theorem strictMono_add_displacement (G : CircleLift) (B : ℝ → ℝ) {r ε : ℝ} (hε : 0 < ε) (ρ : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun x => x + s * displacement G B r ε ρ x := by
  obtain ⟨-, hd⟩ := sectorWidth_mem B ρ
  have hm := strictMono_add_squeeze G (bandWeight_mem (r := r) (ρ := ρ) hε) hd
  have h : StrictMono fun x => x + displacement G B r ε ρ x := by
    intro x x' hxx
    simp only [displacement]
    set α := sectorWidth B ρ
    have e := Int.floor_add_fract (x + α)
    have e' := Int.floor_add_fract (x' + α)
    rcases eq_or_lt_of_le (Int.floor_mono (by linarith : x + α ≤ x' + α)) with hk | hk
    · have hk' : (⌊x + α⌋ : ℝ) = ⌊x' + α⌋ := by rw [hk]
      have := hm (show Int.fract (x + α) < Int.fract (x' + α) by linarith)
      simp only at this
      linarith
    · have hk' : (⌊x + α⌋ : ℝ) + 1 ≤ ⌊x' + α⌋ := by exact_mod_cast hk
      have h1 := hm (Int.fract_lt_one (x + α))
      have h2 := hm.monotone (Int.fract_nonneg (x' + α))
      simp only [squeeze_one G _ hd,
        squeeze_of_le G _ hd (show (0 : ℝ) ≤ 2 * α by linarith [(sectorWidth_mem B ρ).1])] at h1 h2
      linarith
  intro x x' hxx
  have h1 := h hxx
  simp only at h1 ⊢
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · simp [← h0, hxx]
  · nlinarith [mul_le_mul_of_nonneg_left hxx.le (sub_nonneg.2 hs.2)]

theorem displacement_add_int (G : CircleLift) (B : ℝ → ℝ) (r ε ρ x : ℝ) (k : ℤ) :
    displacement G B r ε ρ (x + k) = displacement G B r ε ρ x := by
  simp only [displacement, add_right_comm x (k : ℝ), Int.fract_add_intCast]

theorem continuous_displacement (G : CircleLift) {B : ℝ → ℝ} (hB : Continuous B) (r ε : ℝ) :
    Continuous fun q : ℝ × ℝ => displacement G B r ε q.1 q.2 := by
  have hα : Continuous fun ρ => sectorWidth B ρ :=
    (Real.continuous_arccos.comp (by fun_prop)).div_const _
  have hne : ∀ ρ, 1 - 2 * sectorWidth B ρ ≠ 0 := fun ρ => by linarith [(sectorWidth_mem B ρ).2]
  have ht : Continuous (bandWeight r ε) := by unfold bandWeight; fun_prop
  have hc : Continuous fun q : ℝ × ℝ =>
      squeeze G (bandWeight r ε q.1) (2 * sectorWidth B q.1) q.2 := by
    have hu : Continuous fun q : ℝ × ℝ =>
        max 0 ((q.2 - 2 * sectorWidth B q.1) / (1 - 2 * sectorWidth B q.1)) :=
      continuous_const.max ((continuous_snd.sub (continuous_const.mul (hα.comp continuous_fst))).div
        (continuous_const.sub (continuous_const.mul (hα.comp continuous_fst))) fun q => hne q.1)
    exact ((continuous_const.sub (continuous_const.mul (hα.comp continuous_fst))).mul
      (ht.comp continuous_fst)).mul ((G.continuous.comp hu).sub hu)
  have hfr := ContinuousOn.comp_fract'
    (f := fun ρ y => squeeze G (bandWeight r ε ρ) (2 * sectorWidth B ρ) y) hc.continuousOn
    fun ρ => by
      rw [squeeze_one G _ (sectorWidth_mem B ρ).2,
        squeeze_of_le G _ (sectorWidth_mem B ρ).2 (by linarith [(sectorWidth_mem B ρ).1])]
  exact hfr.comp (continuous_fst.prodMk (continuous_snd.add (hα.comp continuous_fst)))

/-- The angle in turns from the lowest point. -/
def turnAngle (z : ℂ) : ℝ :=
  z.arg / (2 * Real.pi) + 1 / 4

theorem exp_turnAngle (z : ℂ) :
    Complex.exp ((2 * Real.pi * turnAngle z - Real.pi / 2 : ℝ) * Complex.I) * (‖z‖ : ℂ) = z := by
  have h : 2 * Real.pi * turnAngle z - Real.pi / 2 = z.arg := by
    rw [turnAngle]
    field_simp
    ring
  rw [h, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The map of the plane which turns the point `w` by `s` times the displacement. -/
def reparamMap (a : ℂ) (G : CircleLift) (B : ℝ → ℝ) (r ε s : ℝ) (w : ℂ) : ℂ :=
  a + (w - a) * Complex.exp
    ((2 * Real.pi * (s * displacement G B r ε ‖w - a‖ (turnAngle (w - a))) : ℝ) * Complex.I)

theorem norm_reparamMap_sub (a : ℂ) (G : CircleLift) (B : ℝ → ℝ) (r ε s : ℝ) (w : ℂ) :
    ‖reparamMap a G B r ε s w - a‖ = ‖w - a‖ := by
  rw [reparamMap, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Periodic functions of the angle in turns do not see the choice of the branch. -/
theorem displacement_turnAngle (G : CircleLift) (B : ℝ → ℝ) (r ε ρ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    displacement G B r ε ρ (turnAngle z) =
      displacement G B r ε ρ (turnAngle (-z) + 1 / 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z.arg = (-z).arg + Real.pi + k * (2 * Real.pi) := by
    have h : ((z.arg : ℝ) : Real.Angle) = (((-z).arg + Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle hz, add_assoc,
        Real.Angle.coe_pi_add_coe_pi, add_zero]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨k, by linarith⟩
  have : turnAngle z = turnAngle (-z) + 1 / 2 + k := by
    rw [turnAngle, turnAngle, hk]
    field_simp
    ring
  rw [this, displacement_add_int]

theorem continuous_reparamMap (a : ℂ) (G : CircleLift) {B : ℝ → ℝ} (hB : Continuous B) (r ε : ℝ) :
    Continuous fun q : ℝ × ℂ => reparamMap a G B r ε q.1 q.2 := by
  have hD := continuous_displacement G hB r ε
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, w₀⟩
  by_cases hw : w₀ = a
  · subst hw
    rw [ContinuousAt, show reparamMap w₀ G B r ε s₀ w₀ = w₀ by simp [reparamMap],
      tendsto_iff_norm_sub_tendsto_zero]
    simp only [norm_reparamMap_sub]
    have : Continuous fun q : ℝ × ℂ => ‖q.2 - w₀‖ := by fun_prop
    simpa using this.tendsto (s₀, w₀)
  have hz : w₀ - a ≠ 0 := sub_ne_zero.2 hw
  have key : ContinuousAt (fun w => displacement G B r ε ‖w - a‖ (turnAngle (w - a))) w₀ := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
    · refine hD.continuousAt.comp (f := fun w : ℂ => (‖w - a‖, turnAngle (w - a)))
        ((by fun_prop : Continuous fun w : ℂ => ‖w - a‖).continuousAt.prodMk ?_)
      exact (((Complex.continuousAt_arg h).comp (f := fun w : ℂ => w - a)
        (by fun_prop : Continuous fun w : ℂ => w - a).continuousAt).div_const _).add
        continuousAt_const
    · have h1 : ContinuousAt
          (fun w => displacement G B r ε ‖w - a‖ (turnAngle (-(w - a)) + 1 / 2)) w₀ := by
        refine hD.continuousAt.comp (f := fun w : ℂ => (‖w - a‖, turnAngle (-(w - a)) + 1 / 2))
          ((by fun_prop : Continuous fun w : ℂ => ‖w - a‖).continuousAt.prodMk ?_)
        exact ((((Complex.continuousAt_arg h).comp (f := fun w : ℂ => -(w - a))
          (by fun_prop : Continuous fun w : ℂ => -(w - a)).continuousAt).div_const _).add
          continuousAt_const).add continuousAt_const
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with w hw'
      exact (displacement_turnAngle G B r ε _ (sub_ne_zero.2 hw')).symm
  have h2 : ContinuousAt (fun q : ℝ × ℂ =>
      displacement G B r ε ‖q.2 - a‖ (turnAngle (q.2 - a))) (s₀, w₀) :=
    ContinuousAt.comp (g := fun w => displacement G B r ε ‖w - a‖ (turnAngle (w - a)))
      (f := fun q : ℝ × ℂ => q.2) (x := (s₀, w₀)) key continuous_snd.continuousAt
  unfold reparamMap
  exact continuousAt_const.add ((continuous_snd.sub continuous_const).continuousAt.mul
    (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (continuous_fst.continuousAt.mul h2))).mul continuousAt_const)))

theorem bijective_reparamMap (a : ℂ) (G : CircleLift) {B : ℝ → ℝ} (hB : Continuous B) (r : ℝ)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective (reparamMap a G B r ε s) := by
  have hπ := Real.pi_pos
  let F : ℝ → ℝ → ℝ := fun ρ x => x + s * displacement G B r ε ρ x
  have hF : ∀ ρ x (k : ℤ), F ρ (x + k) = F ρ x + k := fun ρ x k => by
    simp only [F, displacement_add_int]
    ring
  have hmap : ∀ z : ℂ, reparamMap a G B r ε s (a + z) = a +
      Complex.exp ((2 * Real.pi * F ‖z‖ (turnAngle z) - Real.pi / 2 : ℝ) * Complex.I) *
        (‖z‖ : ℂ) := fun z => by
    rw [reparamMap, add_sub_cancel_left]
    conv_lhs => arg 2; arg 1; rw [← exp_turnAngle z]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 3
    simp only [F]
    push_cast
    ring
  refine ⟨fun w w' hww => ?_, fun y => ?_⟩
  · have hn : ‖w - a‖ = ‖w' - a‖ := by
      rw [← norm_reparamMap_sub a G B r ε s w, hww, norm_reparamMap_sub]
    rw [← add_sub_cancel a w, ← add_sub_cancel a w', hmap, hmap, hn, add_right_inj] at hww
    rcases eq_or_ne ‖w' - a‖ 0 with h0 | h0
    · rw [norm_eq_zero, sub_eq_zero] at h0
      subst h0
      simpa [sub_eq_zero] using hn
    rw [mul_left_inj' (by exact_mod_cast h0), Complex.exp_eq_exp_iff_exists_int] at hww
    obtain ⟨k, hk⟩ := hww
    have hk' := congrArg Complex.im hk
    simp at hk'
    have e : F ‖w' - a‖ (turnAngle (w - a)) = F ‖w' - a‖ (turnAngle (w' - a) + k) := by
      rw [hF]
      refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
      linarith
    have e' : turnAngle (w - a) = turnAngle (w' - a) + k :=
      (strictMono_add_displacement G B hε _ hs).injective e
    have := exp_turnAngle (w - a)
    rw [hn, e'] at this
    rw [← add_sub_cancel a w, ← add_sub_cancel a w', ← this]
    conv_rhs => rw [← exp_turnAngle (w' - a)]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  · set ρ := ‖y - a‖
    have hd : Continuous fun x => displacement G B r ε ρ x :=
      Continuous.comp (g := fun q : ℝ × ℝ => displacement G B r ε q.1 q.2)
        (f := fun x : ℝ => (ρ, x)) (continuous_displacement G hB r ε)
        (Continuous.prodMk_right ρ)
    have hc : Continuous (F ρ) := by
      change Continuous fun x => x + s * displacement G B r ε ρ x
      exact continuous_id.add (continuous_const.mul hd)
    have hsurj : ∀ b, ∃ x, F ρ x = b := fun b => by
      have h0 := hF ρ 0 ⌊b - F ρ 0⌋
      have h1 := hF ρ 0 (⌊b - F ρ 0⌋ + 1)
      have h2 := Int.floor_le (b - F ρ 0)
      have h3 := Int.lt_floor_add_one (b - F ρ 0)
      push_cast at h1
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc
        (show (0 : ℝ) + ⌊b - F ρ 0⌋ ≤ 0 + (⌊b - F ρ 0⌋ + 1) by linarith) hc.continuousOn
        (show b ∈ Icc _ _ from ⟨by rw [h0]; linarith, by rw [h1]; linarith⟩)
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hsurj (turnAngle (y - a))
    set z : ℂ := Complex.exp ((2 * Real.pi * x - Real.pi / 2 : ℝ) * Complex.I) * (ρ : ℂ)
    have hzn : ‖z‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    refine ⟨a + z, ?_⟩
    rcases eq_or_ne ρ 0 with h0 | h0
    · have : y = a := sub_eq_zero.1 (norm_eq_zero.1 h0)
      rw [hmap, hzn, h0, this]
      simp
    have hzt := exp_turnAngle z
    rw [hzn] at hzt
    rw [show z = _ from rfl, mul_left_inj' (by exact_mod_cast h0),
      Complex.exp_eq_exp_iff_exists_int] at hzt
    obtain ⟨k, hk⟩ := hzt
    have hk' := congrArg Complex.im hk
    simp at hk'
    have e : turnAngle z = x + k := by
      refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
      linarith
    conv_rhs => rw [← add_sub_cancel a y, ← exp_turnAngle (y - a)]
    rw [hmap, hzn, e, hF, hx]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

/-- **Changing the parameters of a circle.**  For an increasing lift `G`, a band of half width
`ε` about the circle of radius `r` about `a` and a function `B` which is `1` at `r`, some
orientation-preserving homeomorphism of the plane keeps the distance to `a`, is the identity off
the band and on the sector given by `B`, and acts on the circle through `G`. -/
theorem exists_circle_reparam (a : ℂ) (G : CircleLift) {B : ℝ → ℝ} (hB : Continuous B) {r ε : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBr : 1 ≤ B r) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ w, IsOrientationPreservingAt R w) ∧ (∀ w, ‖R w - a‖ = ‖w - a‖) ∧
      (∀ w, ε ≤ |‖w - a‖ - r| → R w = w) ∧
      (∀ w, ‖w - a‖ * max 0 (min 1 (B ‖w - a‖)) ≤ -(w - a).im → R w = w) ∧
      ∀ x : ℝ, R (a + Complex.exp ((2 * Real.pi * x - Real.pi / 2 : ℝ) * Complex.I) * (r : ℂ)) =
        a + Complex.exp ((2 * Real.pi * G.toFun x - Real.pi / 2 : ℝ) * Complex.I) * (r : ℂ) := by
  have hπ := Real.pi_pos
  have hc := continuous_reparamMap a G hB r ε
  have hc1 : Continuous (reparamMap a G B r ε 1) := hc.comp (by fun_prop : Continuous fun w : ℂ =>
    ((1 : ℝ), w))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hproper : IsProperMap (reparamMap a G B r ε 1) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hc1, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := (isBounded_iff_subset_closedBall a).1 hC.isBounded
    refine (isCompact_closedBall a M).of_isClosed_subset (hC.isClosed.preimage hc1) fun w hw => ?_
    rw [mem_closedBall, dist_eq_norm, ← norm_reparamMap_sub a G B r ε 1, ← dist_eq_norm]
    exact hM hw
  let R := (Equiv.ofBijective _ (bijective_reparamMap a G hB r hε h1)
    ).toHomeomorphOfContinuousClosed hc1 hproper.isClosedMap
  have hR : ∀ w, R w = reparamMap a G B r ε 1 w := fun w => rfl
  have hzero : ∀ w, displacement G B r ε ‖w - a‖ (turnAngle (w - a)) = 0 → R w = w := fun w h => by
    rw [hR, reparamMap, h]
    simp
  refine ⟨R, fun w => ?_, fun w => by rw [hR, norm_reparamMap_sub], fun w hw => hzero w ?_,
    fun w hw => ?_, fun x => ?_⟩
  · rw [show ⇑R = fun z => reparamMap a G B r ε 1 z from funext hR]
    exact Complex.isOrientationPreservingAt_of_family
      (H := fun q => reparamMap a G B r ε q.1 q.2) one_pos hc.continuousOn
      (fun t ht => (bijective_reparamMap a G hB r hε ht).1.injOn)
      ((isOrientationPreservingAt_id w).congr (Filter.Eventually.of_forall fun z => by
        simp [reparamMap]))
  · have : bandWeight r ε ‖w - a‖ = 0 :=
      max_eq_left (by linarith [(one_le_div hε).2 hw])
    simp [displacement, squeeze, this]
  · obtain ⟨hα, hd⟩ := sectorWidth_mem B ‖w - a‖
    set m := max 0 (min 1 (B ‖w - a‖)) with hm
    rcases eq_or_ne (w - a) 0 with h0 | h0
    · simp [hR, reparamMap, sub_eq_zero.1 h0]
    refine hzero w ?_
    set y := 2 * Real.pi * turnAngle (w - a) with hy
    have hcos : m ≤ Real.cos y := by
      have e : y = (w - a).arg + Real.pi / 2 := by rw [hy, turnAngle]; field_simp; ring
      rw [e, Real.cos_add_pi_div_two]
      have := Complex.norm_mul_sin_arg (w - a)
      nlinarith [norm_pos_iff.2 h0]
    refine squeeze_of_le G _ hd ?_
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |turnAngle (w - a) - k| ≤ sectorWidth B ‖w - a‖ := by
      refine ⟨round (turnAngle (w - a)), ?_⟩
      set u := turnAngle (w - a) - round (turnAngle (w - a))
      have hu : |u| ≤ 1 / 2 := abs_sub_round _
      have he : Real.cos (2 * Real.pi * |u|) = Real.cos y := by
        rw [show 2 * Real.pi * |u| = |2 * Real.pi * u| by
            rw [abs_mul (2 * Real.pi) u, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)],
          Real.cos_abs,
          show 2 * Real.pi * u = y - round (turnAngle (w - a)) * (2 * Real.pi) by
            simp only [u, hy]; ring, Real.cos_sub_int_mul_two_pi]
      rw [sectorWidth, ← hm, le_div_iff₀ (by positivity), mul_comm,
        ← Real.arccos_cos (x := 2 * Real.pi * |u|) (by positivity) (by nlinarith), he]
      exact Real.antitone_arccos hcos
    rw [abs_le] at hk
    have e : Int.fract (turnAngle (w - a) + sectorWidth B ‖w - a‖) =
        turnAngle (w - a) + sectorWidth B ‖w - a‖ - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
    rw [e]
    linarith
  · set z : ℂ := Complex.exp ((2 * Real.pi * x - Real.pi / 2 : ℝ) * Complex.I) * (r : ℂ) with hz
    have hzn : ‖z‖ = r := by
      rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    have h := exp_turnAngle z
    rw [hzn] at h
    conv_rhs at h => rw [hz]
    rw [mul_left_inj' (by exact_mod_cast hr.ne'),
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    have hk' := congrArg Complex.im hk
    simp at hk'
    have e : turnAngle z = x + k := by
      refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
      linarith
    have hα : sectorWidth B r = 0 := by
      rw [sectorWidth, min_eq_left hBr, max_eq_right zero_le_one, Real.arccos_one, zero_div]
    have ht : bandWeight r ε r = 1 := by simp [bandWeight]
    have hd : displacement G B r ε r (x + k) = G.toFun x - x := by
      rw [displacement_add_int, displacement, squeeze, ht, hα, mul_zero, sub_zero, sub_zero,
        add_zero, one_mul, one_mul, div_one, max_eq_right (Int.fract_nonneg x)]
      have := G.map_add_int (Int.fract x) ⌊x⌋
      rw [Int.fract_add_floor] at this
      linarith [Int.fract_add_floor x]
    rw [hR, reparamMap, add_sub_cancel_left, hzn, e, hd, hz, mul_right_comm, ← Complex.exp_add]
    congr 3
    push_cast
    ring

end BordismPresentation.GenusZero
