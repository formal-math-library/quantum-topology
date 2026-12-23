/-
A graphic with one cusp flip.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FlagChart
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FlipForm
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.MorseForm
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSurface
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# A graphic with one cusp flip

The surface of this graphic is `r ↦ (r², 3tr² - 2r³)` at the time `t`.  It has a cusp at `r = 0` and
a 2D Morse point at `r = t`, which pass through each other at the time `t = 0`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspFlip

open GenericMap

/-- The time since the flip. -/
def time (y : Fin 3 → ℝ) : ℝ := y 2 - 1 / 2

/-- The function that is `2r³` at the point of the surface with the parameter `r`. -/
def cube (y : Fin 3 → ℝ) : ℝ := 3 * time y * y 0 - y 1

/-- The surface of the singular values. -/
def surface : Set (Fin 3 → ℝ) := {y | cube y ^ 2 = 4 * y 0 ^ 3}

/-- The part of the surface on which `r - t` has the sign `c.1` and `r` the sign `c.2`. -/
def face (c : ℤˣ × ℤˣ) : Set (Fin 3 → ℝ) :=
  {y ∈ surface | 0 < ((c.1 : ℤ) : ℝ) * (cube y - 2 * time y ^ 3) ∧ 0 < ((c.2 : ℤ) : ℝ) * cube y}

/-- The fold index of a part of the surface. -/
def index (c : ℤˣ × ℤˣ) : ℤˣ := c.1 * c.2

/-- The point of the surface with the parameter `r` at the time `t`. -/
def point (r t : ℝ) : Fin 3 → ℝ := ![r ^ 2, 3 * t * r ^ 2 - 2 * r ^ 3, t + 1 / 2]

@[simp] theorem time_point (r t : ℝ) : time (point r t) = t := add_sub_cancel_right t _

@[simp] theorem cube_point (r t : ℝ) : cube (point r t) = 2 * r ^ 3 := by
  rw [cube, time_point]
  show 3 * t * r ^ 2 - (3 * t * r ^ 2 - 2 * r ^ 3) = 2 * r ^ 3
  ring

theorem mem_surface_iff {y : Fin 3 → ℝ} : y ∈ surface ↔ ∃ r, point r (time y) = y := by
  have h : cube y ^ 2 = 4 * y 0 ^ 3 ↔ (-cube y / 2) ^ 2 = y 0 ^ 3 :=
    ⟨fun h => by linear_combination h / 4, fun h => by linear_combination 4 * h⟩
  refine h.trans ?_
  rw [← CuspForm.exists_cube_iff]
  refine exists_congr fun r => ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · fin_cases i
    · exact h.2.symm
    · show 3 * time y * r ^ 2 - 2 * r ^ 3 = y 1
      have := h.1
      rw [cube, h.2] at this
      linarith
    · exact sub_add_cancel _ _
  · have h3 : cube y = 2 * r ^ 3 := by rw [← h, cube_point]
    exact ⟨by rw [h3]; ring, (congrFun h 0).symm⟩

theorem point_mem_surface (r t : ℝ) : point r t ∈ surface :=
  mem_surface_iff.2 ⟨r, by rw [time_point]⟩

/-- The difference of two cubes has the sign of the difference. -/
theorem mul_cube_sub_pos_iff (ε : ℤˣ) (r t : ℝ) :
    0 < ((ε : ℤ) : ℝ) * (2 * r ^ 3 - 2 * t ^ 3) ↔ 0 < ((ε : ℤ) : ℝ) * (r - t) := by
  have h (a b : ℝ) : a ^ 3 < b ^ 3 ↔ a < b := (show Odd 3 by decide).pow_lt_pow
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have := h t r
    push_cast
    constructor <;> intro h' <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;>
      linarith
  · have := h r t
    push_cast
    constructor <;> intro h' <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;>
      linarith

theorem point_mem_face_iff {c : ℤˣ × ℤˣ} {r t : ℝ} :
    point r t ∈ face c ↔ 0 < ((c.1 : ℤ) : ℝ) * (r - t) ∧ 0 < ((c.2 : ℤ) : ℝ) * r := by
  have h := mul_cube_sub_pos_iff c.2 r 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
  rw [← h, ← mul_cube_sub_pos_iff]
  show point r t ∈ surface ∧ _ ∧ _ ↔ _
  rw [cube_point, time_point]
  exact and_iff_right (point_mem_surface r t)

/-- Near a point off the cusps and the 2D Morse points the surface is the graph of a smooth
function. -/
theorem exists_graph {r t : ℝ} (hr : r ≠ 0) (ht : r ≠ t) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g (point r t 1, point r t 2) ∧
      ∀ᶠ y in 𝓝 (point r t), y ∈ surface ↔ y 0 = g (y 1, y 2) := by
  set u : (ℝ × ℝ) × ℝ := ((point r t 1, point r t 2), point r t 0)
  set f : (ℝ × ℝ) × ℝ → ℝ := fun v =>
    (3 * (v.1.2 - 1 / 2) * v.2 - v.1.1) ^ 2 - 4 * v.2 ^ 3
  have hf : ContDiffAt ℝ ∞ f u := ContDiff.contDiffAt (by fun_prop)
  have h0 : f u = 0 := sub_eq_zero.2 (point_mem_surface r t)
  have hd : HasDerivAt (fun x => f (u.1, x)) (12 * r ^ 3 * (t - r)) u.2 := by
    have h1 := (((hasDerivAt_id u.2).const_mul (3 * (u.1.2 - 1 / 2))).sub_const u.1.1).fun_pow 2
    refine (h1.sub (((hasDerivAt_id u.2).fun_pow 3).const_mul 4)).congr_deriv ?_
    have e : u.1.1 = 3 * t * r ^ 2 - 2 * r ^ 3 := rfl
    have e' : u.1.2 - 1 / 2 = t := time_point r t
    have e'' : u.2 = r ^ 2 := rfl
    simp only [id, e, e', e'']
    push_cast
    ring
  have hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h1 : HasDerivAt (fun x => f (u.1, x)) (fderiv ℝ f u (0, 1)) u.2 :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u.2
        ((hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2))
    have hne : 12 * r ^ 3 * (t - r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr)) (sub_ne_zero.2 ht.symm)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne),
      ContinuousLinearMap.ext_ring ?_⟩
    simp [← h1.unique hd]
  refine ⟨hf.implicitFunction (by simp) hinv, hf.contDiffAt_implicitFunction (by simp) hinv, ?_⟩
  have hc : Tendsto (fun y : Fin 3 → ℝ => ((y 1, y 2), y 0)) (𝓝 (point r t)) (𝓝 u) :=
    (((continuous_apply 1).prodMk (continuous_apply 2)).prodMk (continuous_apply 0)).tendsto _
  filter_upwards [hc.eventually (hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv)]
    with y hy
  rw [h0] at hy
  exact sub_eq_zero.symm.trans (hy.trans eq_comm)

theorem exists_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ c : ℤˣ, 0 < ((c : ℤ) : ℝ) * x := by
  rcases hx.lt_or_gt with h | h
  exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]

theorem eq_of_mul_pos {c c' : ℤˣ} {x : ℝ} (h : 0 < ((c : ℤ) : ℝ) * x)
    (h' : 0 < ((c' : ℤ) : ℝ) * x) : c = c' := by
  rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or c' with rfl | rfl <;>
    first | rfl | (push_cast at h h'; linarith)

/-- The part of the surface with the fold index `ε`. -/
def folds (ε : ℤˣ) : Set (Fin 3 → ℝ) := ⋃ (c) (_ : index c = ε), face c

theorem point_mem_folds_iff {ε : ℤˣ} {r t : ℝ} :
    point r t ∈ folds ε ↔ 0 < ((ε : ℤ) : ℝ) * ((r - t) * r) := by
  have key {c : ℤˣ × ℤˣ} (h : 0 < ((c.1 : ℤ) : ℝ) * (r - t)) (h' : 0 < ((c.2 : ℤ) : ℝ) * r) :
      0 < ((index c : ℤ) : ℝ) * ((r - t) * r) := by
    have := mul_pos h h'
    rw [index]
    push_cast
    linarith
  simp only [folds, mem_iUnion, point_mem_face_iff]
  constructor
  · rintro ⟨c, rfl, h, h'⟩
    exact key h h'
  · intro h
    obtain ⟨c₁, h₁⟩ := exists_mul_pos (x := r - t) fun e => by simp [e] at h
    obtain ⟨c₂, h₂⟩ := exists_mul_pos (x := r) fun e => by simp [e] at h
    exact ⟨(c₁, c₂), eq_of_mul_pos (key h₁ h₂) h, h₁, h₂⟩

theorem folds_subset (ε : ℤˣ) : folds ε ⊆ surface :=
  iUnion₂_subset fun _ _ _ h => h.1

theorem mem_folds_iff {ε : ℤˣ} {y : Fin 3 → ℝ} : y ∈ folds ε ↔
    ∃ r, 0 < ((ε : ℤ) : ℝ) * ((r - time y) * r) ∧ point r (time y) = y := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := mem_surface_iff.1 (folds_subset ε h)
    rw [← hr, point_mem_folds_iff] at h
    exact ⟨r, h, hr⟩
  · rintro ⟨r, h, hr⟩
    rwa [← hr, point_mem_folds_iff]

/-- In the coordinates `ψ` around `p` the surface is the graphic of `F`. -/
def IsModelAt (p : Fin 3 → ℝ) (F ψ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  IsFlagChartAt ψ p ∧ ψ p = 0 ∧ ∀ᶠ y in 𝓝 p,
    (y ∈ surface ↔ ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F) ∧
      ∀ ε, y ∈ folds ε ↔ ψ y ∈ foldGraphic F ε

/-- The coordinates in which the surface is the graphic of the cusp flip normal form. -/
def flipChart (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(y 0 - time y ^ 2) / 3, (y 1 - time y ^ 3) / 27, time y]

theorem flipChart_eq_iff {y : Fin 3 → ℝ} {s : ℝ} : (flipChart y 0 = -(-1) * (3 * s ^ 2 +
    2 * 1 * s * flipChart y 2) ∧ flipChart y 1 = -(s ^ 2 * (2 * s + 1 * flipChart y 2))) ↔
      point (3 * s + time y) (time y) = y := by
  have h0 : flipChart y 0 = (y 0 - time y ^ 2) / 3 := rfl
  have h1 : flipChart y 1 = (y 1 - time y ^ 3) / 27 := rfl
  have h2 : flipChart y 2 = time y := rfl
  rw [h0, h1, h2]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · show (3 * s + time y) ^ 2 = y 0
      linear_combination -3 * h0
    · show 3 * time y * (3 * s + time y) ^ 2 - 2 * (3 * s + time y) ^ 3 = y 1
      linear_combination -27 * h1
    · exact sub_add_cancel _ _
  · intro h
    have h0 : (3 * s + time y) ^ 2 = y 0 := congrFun h 0
    have h1 : 3 * time y * (3 * s + time y) ^ 2 - 2 * (3 * s + time y) ^ 3 = y 1 := congrFun h 1
    constructor
    · linear_combination (-1 / 3) * h0
    · linear_combination (-1 / 27) * h1

theorem flipChart_mem (y : Fin 3 → ℝ) : (y ∈ surface ↔ flipChart y ∈ Manifold.graphic
    𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cuspFlip.normalForm (-1, 1))) ∧
      ∀ ε, y ∈ folds ε ↔
        flipChart y ∈ foldGraphic (SingularityType.cuspFlip.normalForm (-1, 1)) ε := by
  have hF : SingularityType.cuspFlip.normalForm (-1, 1) = FlipForm.flipF (-1) 1 := by
    rw [FlipForm.normalForm_cuspFlip]
    simp
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hF, FlipForm.graphic_flipF hσ]
  simp only [FlipForm.foldGraphic_flipF hσ, mem_ofPred_eq, flipChart_eq_iff]
  constructor
  · rw [mem_surface_iff]
    refine ⟨fun ⟨r, h⟩ => ⟨(r - time y) / 3, ?_⟩, fun ⟨s, h⟩ => ⟨_, h⟩⟩
    rwa [mul_div_cancel₀ _ (by norm_num), sub_add_cancel]
  · intro ε
    rw [mem_folds_iff]
    have h2 : flipChart y 2 = time y := rfl
    rw [h2]
    constructor
    · rintro ⟨r, h, hr⟩
      refine ⟨(r - time y) / 3, ?_, ?_⟩
      · linarith
      · rwa [mul_div_cancel₀ _ (by norm_num), sub_add_cancel]
    · rintro ⟨s, h, hs⟩
      exact ⟨_, by linarith, hs⟩

/-- A chart of the target is a flag chart if its components grow along the axes. -/
theorem isFlagChartAt_of_hasDerivAt {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b m : Fin 3 → ℝ}
    (hψ : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ ψ y) (h2 : ∀ y y' : Fin 3 → ℝ, y 2 = y' 2 → ψ y 2 = ψ y' 2)
    (h1 : ∀ y y' : Fin 3 → ℝ, y 1 = y' 1 → y 2 = y' 2 → ψ y 1 = ψ y' 1) (hm : ∀ i, 0 < m i)
    (h : ∀ i, HasDerivAt (fun s : ℝ => ψ (b + s • Pi.single i 1) i) (m i) 0) :
    IsFlagChartAt ψ b := by
  refine FoldGraphic.isFlagChartAt_of_pos hψ h2 h1 fun i => ?_
  rw [FoldGraphic.fderiv_apply_eq (hψ.self_of_nhds.differentiableAt (by simp)) (h i)]
  exact hm i

theorem continuous_time : Continuous time :=
  (continuous_apply 2).sub continuous_const

theorem continuous_cube : Continuous cube :=
  ((continuous_const.mul continuous_time).mul (continuous_apply 0)).sub (continuous_apply 1)

theorem contDiff_time : ContDiff ℝ ∞ time :=
  (contDiff_apply ℝ ℝ 2).sub contDiff_const

theorem contDiff_flipChart : ContDiff ℝ ∞ flipChart := contDiff_pi.2 fun i => by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y i := contDiff_apply ℝ ℝ i
  fin_cases i
  exacts [((hc 0).sub (contDiff_time.pow 2)).div_const 3,
    ((hc 1).sub (contDiff_time.pow 3)).div_const 27, contDiff_time]

theorem isFlagChartAt_flipChart (p : Fin 3 → ℝ) : IsFlagChartAt flipChart p := by
  refine isFlagChartAt_of_hasDerivAt (m := ![1 / 3, 1 / 27, 1])
    (Eventually.of_forall fun y => contDiff_flipChart.contDiffAt) (fun y y' e => ?_)
    (fun y y' e e' => ?_) (fun i => by fin_cases i <;> norm_num) fun i => ?_
  · show time y = time y'
    rw [time, e, time]
  · show (y 1 - time y ^ 3) / 27 = (y' 1 - time y' ^ 3) / 27
    rw [time, e, e', time]
  · have hid := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · refine (((hid.const_add (p 0)).sub_const (time p ^ 2)).div_const 3).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp [flipChart, time]
    · refine (((hid.const_add (p 1)).sub_const (time p ^ 3)).div_const 27).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp [flipChart, time]
    · refine ((hid.const_add (p 2)).sub_const (1 / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp [flipChart, time]

/-- The coordinates around a 2D Morse point at a time of the sign `σ`. -/
def morseChart (σ : ℤˣ) (t₀ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(√(y 0) - ((σ : ℤ) : ℝ) * time y) * √(2 * √(y 0) + ((σ : ℤ) : ℝ) * time y),
    y 1 - time y ^ 3, time y - t₀]

theorem sqrt_sq_eq {σ : ℤˣ} {r : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * r) :
    √(r ^ 2) = ((σ : ℤ) : ℝ) * r := by
  rw [← Real.sqrt_sq h.le, mul_pow, CuspForm.units_sq, one_mul]

theorem isFlagChartAt_morseChart {σ : ℤˣ} {t₀ : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t₀) :
    IsFlagChartAt (morseChart σ t₀) (point t₀ t₀) := by
  have hr : √(point t₀ t₀ 0) = ((σ : ℤ) : ℝ) * t₀ := sqrt_sq_eq h
  have h0 : 0 < point t₀ t₀ 0 := by
    have := right_ne_zero_of_mul h.ne'
    show 0 < t₀ ^ 2
    positivity
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y i := contDiff_apply ℝ ℝ i
  have hT : ContDiff ℝ ∞ fun y => ((σ : ℤ) : ℝ) * time y := contDiff_const.mul contDiff_time
  have h1 : ∀ᶠ y in 𝓝 (point t₀ t₀), 0 < y 0 :=
    (continuous_apply 0).continuousAt.eventually (eventually_gt_nhds h0)
  have h2 : ∀ᶠ y in 𝓝 (point t₀ t₀), 0 < ((σ : ℤ) : ℝ) * time y :=
    hT.continuous.continuousAt.eventually (eventually_gt_nhds (by simpa using h))
  refine isFlagChartAt_of_hasDerivAt (m := ![1 / (2 * (((σ : ℤ) : ℝ) * t₀)) *
    √(3 * (((σ : ℤ) : ℝ) * t₀)), 1, 1]) ?_ (fun y y' e => ?_) (fun y y' e e' => ?_) (fun i => ?_)
    fun i => ?_
  · filter_upwards [h1, h2] with y h1 h2
    have hs : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ => √(y 0)) y := (hc 0).contDiffAt.sqrt h1.ne'
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hs.sub hT.contDiffAt).mul (((contDiffAt_const.mul hs).add hT.contDiffAt).sqrt
        (by positivity))
    · exact ((hc 1).sub (contDiff_time.pow 3)).contDiffAt
    · exact (contDiff_time.sub contDiff_const).contDiffAt
  · show time y - t₀ = time y' - t₀
    rw [time, e, time]
  · show y 1 - time y ^ 3 = y' 1 - time y' ^ 3
    rw [time, e, e', time]
  · fin_cases i
    · show 0 < 1 / (2 * (((σ : ℤ) : ℝ) * t₀)) * √(3 * (((σ : ℤ) : ℝ) * t₀))
      positivity
    · exact one_pos
    · exact one_pos
  · have hid := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · have hs := (hid.const_add (point t₀ t₀ 0)).sqrt (by simpa using h0.ne')
      have hs' := (((hs.const_mul 2).add_const (((σ : ℤ) : ℝ) * t₀)).sqrt (by
        simp only [id, add_zero, hr]
        positivity))
      refine (((hs.sub_const (((σ : ℤ) : ℝ) * t₀)).mul hs').congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      · simp only [id, add_zero, hr, sub_self, zero_mul]
        congr 2
        ring
      · have e : time (point t₀ t₀ + s • Pi.single 0 1) = t₀ := by simp [time, point]
        simp [morseChart, e]
    · refine ((hid.const_add (point t₀ t₀ 1)).sub_const (t₀ ^ 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      have e : time (point t₀ t₀ + s • Pi.single 1 1) = t₀ := by simp [time, point]
      simp [morseChart, e]
    · refine hid.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have e : time (point t₀ t₀ + s • Pi.single 2 1) = t₀ + s := by
        simp [time, point]
        ring
      simp [morseChart, e]

theorem mul_cube_pos_iff (ε : ℤˣ) (r : ℝ) :
    0 < ((ε : ℤ) : ℝ) * (2 * r ^ 3) ↔ 0 < ((ε : ℤ) : ℝ) * r := by
  simpa using mul_cube_sub_pos_iff ε r 0

theorem isModelAt_morse {σ : ℤˣ} {t₀ : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t₀) :
    IsModelAt (point t₀ t₀) (SingularityType.morse2D.normalForm (-σ, σ)) (morseChart σ t₀) := by
  have hs := CuspForm.units_sq σ
  have hs0 : ((σ : ℤ) : ℝ) ≠ 0 := by
    intro h
    simp [h] at hs
  have hF : SingularityType.morse2D.normalForm (-σ, σ) =
      MorseForm.morseF (-((σ : ℤ) : ℝ)) ((σ : ℤ) : ℝ) := by
    rw [MorseForm.normalForm_morse2D]
    push_cast
    rfl
  rw [hF]
  refine ⟨isFlagChartAt_morseChart h, funext fun i => ?_, ?_⟩
  · fin_cases i
    · show (√(t₀ ^ 2) - ((σ : ℤ) : ℝ) * time (point t₀ t₀)) * _ = 0
      rw [time_point, sqrt_sq_eq h, sub_self, zero_mul]
    · show 3 * t₀ * t₀ ^ 2 - 2 * t₀ ^ 3 - time (point t₀ t₀) ^ 3 = 0
      rw [time_point]
      ring
    · show time (point t₀ t₀) - t₀ = 0
      rw [time_point, sub_self]
  have h1 : ∀ᶠ y in 𝓝 (point t₀ t₀), 0 < ((σ : ℤ) : ℝ) * time y :=
    (continuous_const.mul continuous_time).continuousAt.eventually
      (eventually_gt_nhds (by simpa using h))
  have h2 : ∀ᶠ y in 𝓝 (point t₀ t₀), 0 < ((σ : ℤ) : ℝ) * cube y :=
    (continuous_const.mul continuous_cube).continuousAt.eventually
      (eventually_gt_nhds (by simpa using (mul_cube_pos_iff σ t₀).2 h))
  have h0 : ∀ᶠ y in 𝓝 (point t₀ t₀), 0 < y 0 := by
    refine (continuous_apply 0).continuousAt.eventually (eventually_gt_nhds ?_)
    have := right_ne_zero_of_mul h.ne'
    show 0 < t₀ ^ 2
    positivity
  filter_upwards [h0, h1, h2] with y h0 h1 h2
  have hρ : √(y 0) ^ 2 = y 0 := Real.sq_sqrt h0.le
  have hρ0 : 0 < √(y 0) := Real.sqrt_pos.2 h0
  have hK : 0 < 2 * √(y 0) + ((σ : ℤ) : ℝ) * time y := by positivity
  have hψ : morseChart σ t₀ y 0 ^ 2 = (√(y 0) - ((σ : ℤ) : ℝ) * time y) ^ 2 *
      (2 * √(y 0) + ((σ : ℤ) : ℝ) * time y) := by
    show (_ * √(_ : ℝ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hK.le]
  have h6 : (2 * √(y 0) ^ 3) ^ 2 = 4 * y 0 ^ 3 := by
    linear_combination 4 * (√(y 0) ^ 4 + √(y 0) ^ 2 * y 0 + y 0 ^ 2) * hρ
  have key : y ∈ surface ↔ morseChart σ t₀ y 1 = -((σ : ℤ) : ℝ) * morseChart σ t₀ y 0 ^ 2 := by
    have e : y ∈ surface ↔ ((σ : ℤ) : ℝ) * cube y = 2 * √(y 0) ^ 3 := by
      rw [← sq_eq_sq₀ h2.le (by positivity), h6, mul_pow, hs, one_mul]
      rfl
    rw [e, hψ, cube]
    show _ ↔ y 1 - time y ^ 3 = _
    generalize √(y 0) = ρ at hρ
    generalize time y = t
    generalize ((σ : ℤ) : ℝ) = s at hs
    constructor <;> intro h
    · linear_combination (-s) * h - 3 * s ^ 2 * t * hρ + (t ^ 3 * (s ^ 2 + 1) - y 1) * hs
    · linear_combination (-s) * h - 3 * s * t * hρ +
        (2 * ρ ^ 3 - 3 * s * t * ρ ^ 2 + s * t ^ 3 * (s ^ 2 + 1)) * hs
  rw [MorseForm.graphic_morseF hs0]
  simp only [MorseForm.foldGraphic_morseF (neg_ne_zero.2 hs0) hs0, mem_ofPred_eq]
  refine ⟨key, fun ε => ?_⟩
  rw [← key]
  have hε : -(((ε : ℤ) : ℝ) * -((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) * morseChart σ t₀ y 0) =
      ((ε : ℤ) : ℝ) * (√(y 0) - ((σ : ℤ) : ℝ) * time y) *
        √(2 * √(y 0) + ((σ : ℤ) : ℝ) * time y) := by
    show -(_ * _ * _ * (_ * _)) = _
    linear_combination (((ε : ℤ) : ℝ) * (√(y 0) - ((σ : ℤ) : ℝ) * time y) *
        √(2 * √(y 0) + ((σ : ℤ) : ℝ) * time y)) * hs
  rw [hε, mul_pos_iff_of_pos_right (Real.sqrt_pos.2 hK), mem_folds_iff, mem_surface_iff]
  have hr {r : ℝ} (hr : point r (time y) = y) : 0 < ((ε : ℤ) : ℝ) * ((r - time y) * r) ↔
      0 < ((ε : ℤ) : ℝ) * (√(y 0) - ((σ : ℤ) : ℝ) * time y) := by
    have e : √(y 0) = ((σ : ℤ) : ℝ) * r := by
      rw [← hr] at h2 ⊢
      rw [cube_point, mul_cube_pos_iff] at h2
      exact sqrt_sq_eq h2
    have e' : ((ε : ℤ) : ℝ) * ((r - time y) * r) =
        ((ε : ℤ) : ℝ) * (√(y 0) - ((σ : ℤ) : ℝ) * time y) * √(y 0) := by
      rw [e]
      linear_combination (-(((ε : ℤ) : ℝ) * ((r - time y) * r))) * hs
    rw [e', mul_pos_iff_of_pos_right hρ0]
  exact ⟨fun ⟨r, h, e⟩ => ⟨⟨r, e⟩, (hr e).1 h⟩, fun ⟨⟨r, e⟩, h⟩ => ⟨r, (hr e).2 h, e⟩⟩

theorem mem_graphic_cuspF_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {z : Fin 3 → ℝ} :
    z ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (CuspForm.cuspF σ) ↔
      z 0 ^ 2 = 4 * (-σ * z 1 / 3) ^ 3 := by
  have h : z 0 ^ 2 = 4 * (-σ * z 1 / 3) ^ 3 ↔ (z 0 / 2) ^ 2 = (-σ * z 1 / 3) ^ 3 :=
    ⟨fun h => by linear_combination h / 4, fun h => by linear_combination 4 * h⟩
  rw [h, ← CuspForm.exists_cube_iff, CuspForm.graphic_cuspF σ hσ, mem_ofPred_eq]
  refine exists_congr fun s => and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination (-σ / 3) * h + s ^ 2 * hσ
  · linear_combination (-3 * σ) * h - z 1 * hσ

theorem mem_foldGraphic_cuspF_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {ε : ℤˣ} {z : Fin 3 → ℝ} :
    z ∈ foldGraphic (CuspForm.cuspF σ) ε ↔ z ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, Fin 3 → ℝ) (CuspForm.cuspF σ) ∧ 0 < ((ε : ℤ) : ℝ) * -z 0 := by
  rw [CuspForm.foldGraphic_cuspF σ hσ, CuspForm.graphic_cuspF σ hσ]
  have h {s : ℝ} (h : z 0 = -2 * s ^ 3) : 0 < ((ε : ℤ) : ℝ) * -z 0 ↔ 0 < ((ε : ℤ) : ℝ) * s := by
    rw [← mul_cube_pos_iff ε s, h, neg_mul, neg_neg]
  exact ⟨fun ⟨s, hs, h0, h1⟩ => ⟨⟨s, h0, h1⟩, (h h0).2 hs⟩,
    fun ⟨⟨s, h0, h1⟩, hs⟩ => ⟨s, (h h0).1 hs, h0, h1⟩⟩

/-- The coordinates around a cusp at a time of the sign `σ`. -/
def cuspChart (σ : ℤˣ) (t₀ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(((σ : ℤ) : ℝ) * cube y * (27 * (((σ : ℤ) : ℝ) * time y) ^ 3 - 12 * ((σ : ℤ) : ℝ) * y 1 -
    4 * ((σ : ℤ) : ℝ) * cube y) - 6 * y 1 ^ 2) /
      √(27 * (((σ : ℤ) : ℝ) * time y) ^ 3 - 3 * ((σ : ℤ) : ℝ) * y 1 - 4 * ((σ : ℤ) : ℝ) * cube y),
    3 * y 1, time y - t₀]

theorem isFlagChartAt_cuspChart {σ : ℤˣ} {t₀ : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t₀) :
    IsFlagChartAt (cuspChart σ t₀) (point 0 t₀) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y i := contDiff_apply ℝ ℝ i
  have hcube : ContDiff ℝ ∞ cube := ((contDiff_const.mul contDiff_time).mul (hc 0)).sub (hc 1)
  set T := ((σ : ℤ) : ℝ) * t₀
  set L : (Fin 3 → ℝ) → ℝ := fun y =>
    27 * (((σ : ℤ) : ℝ) * time y) ^ 3 - 3 * ((σ : ℤ) : ℝ) * y 1 - 4 * ((σ : ℤ) : ℝ) * cube y
  have hL : ContDiff ℝ ∞ L := (((contDiff_const.mul ((contDiff_const.mul contDiff_time).pow 3)).sub
    (contDiff_const.mul (hc 1))).sub (contDiff_const.mul hcube))
  have hp1 : point 0 t₀ 1 = 0 := by simp [point]
  have hL0 : L (point 0 t₀) = 27 * T ^ 3 := by simp [L, hp1, T]
  have h1 : ∀ᶠ y in 𝓝 (point 0 t₀), 0 < L y :=
    hL.continuous.continuousAt.eventually (eventually_gt_nhds (by rw [hL0]; positivity))
  refine isFlagChartAt_of_hasDerivAt (m := ![3 * T * (27 * T ^ 3) / √(27 * T ^ 3), 3, 1]) ?_
    (fun y y' e => ?_) (fun y y' e e' => ?_) (fun i => ?_) fun i => ?_
  · filter_upwards [h1] with y h1
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · refine ContDiffAt.div ?_ (hL.contDiffAt.sqrt h1.ne') (Real.sqrt_pos.2 h1).ne'
      exact (((contDiff_const.mul hcube).mul (((contDiff_const.mul
        ((contDiff_const.mul contDiff_time).pow 3)).sub (contDiff_const.mul (hc 1))).sub
          (contDiff_const.mul hcube))).sub (contDiff_const.mul ((hc 1).pow 2))).contDiffAt
    · exact (contDiff_const.mul (hc 1)).contDiffAt
    · exact (contDiff_time.sub contDiff_const).contDiffAt
  · show time y - t₀ = time y' - t₀
    rw [time, e, time]
  · show 3 * y 1 = 3 * y' 1
    rw [e]
  · fin_cases i
    · show 0 < 3 * T * (27 * T ^ 3) / √(27 * T ^ 3)
      positivity
    · exact three_pos
    · exact one_pos
  · have hid := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · set f : ℝ → ℝ := fun s => 27 * T ^ 3 - 12 * T * s
      have hf : DifferentiableAt ℝ f 0 := by fun_prop
      have hf0 : f 0 = 27 * T ^ 3 := by simp [f]
      have hg : DifferentiableAt ℝ (fun s => 3 * T * f s / √(f s)) 0 := by
        refine (hf.const_mul _).div (hf.sqrt ?_) ?_ <;> rw [hf0] <;> positivity
      refine ((hid.mul hg.hasDerivAt).congr_deriv (by simp [hf0])).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      change cuspChart σ t₀ (point 0 t₀ + s • Pi.single 0 1) 0 = s * (3 * T * f s / √(f s))
      have hy : point 0 t₀ + s • Pi.single 0 1 = ![s, 0, t₀ + 1 / 2] := by
        funext i
        fin_cases i <;> simp [point]
      rw [hy]
      have e1 : (![s, 0, t₀ + 1 / 2] : Fin 3 → ℝ) 1 = 0 := rfl
      have et : ((σ : ℤ) : ℝ) * time ![s, 0, t₀ + 1 / 2] = T := by simp [time, T]
      have e : ((σ : ℤ) : ℝ) * cube ![s, 0, t₀ + 1 / 2] = 3 * T * s := by
        simp [cube, time, T]
        ring
      show _ / √_ = _
      rw [e1, et, mul_assoc 4, e, mul_zero, sub_zero, mul_zero, sub_zero,
        show 27 * T ^ 3 - 4 * (3 * T * s) = f s by simp only [f]; ring]
      ring
    · refine (hid.const_mul 3).congr_deriv (by simp) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp [cuspChart, hp1]
    · refine hid.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have e : time (point 0 t₀ + s • Pi.single 2 1) = t₀ + s := by
        simp [time, point]
        ring
      simp [cuspChart, e]

theorem isModelAt_cusp {σ : ℤˣ} {t₀ : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t₀) :
    IsModelAt (point 0 t₀) (SingularityType.cusp.normalForm (-σ)) (cuspChart σ t₀) := by
  have hs := CuspForm.units_sq σ
  have hF : SingularityType.cusp.normalForm (-σ) = CuspForm.cuspF (-((σ : ℤ) : ℝ)) := by
    rw [CuspForm.normalForm_cusp]
    push_cast
    rfl
  have hσ : (-((σ : ℤ) : ℝ)) ^ 2 = 1 := by rw [neg_sq, hs]
  rw [hF]
  have hp1 : point 0 t₀ 1 = 0 := by simp [point]
  refine ⟨isFlagChartAt_cuspChart h, funext fun i => ?_, ?_⟩
  · fin_cases i
    · show (_ : ℝ) / _ = 0
      rw [cube_point, hp1]
      simp
    · show 3 * point 0 t₀ 1 = 0
      rw [hp1, mul_zero]
    · show time (point 0 t₀) - t₀ = 0
      rw [time_point, sub_self]
  set L : (Fin 3 → ℝ) → ℝ := fun y =>
    27 * (((σ : ℤ) : ℝ) * time y) ^ 3 - 3 * ((σ : ℤ) : ℝ) * y 1 - 4 * ((σ : ℤ) : ℝ) * cube y with hL
  set K : (Fin 3 → ℝ) → ℝ := fun y =>
    27 * (((σ : ℤ) : ℝ) * time y) ^ 3 - 12 * ((σ : ℤ) : ℝ) * y 1 -
      4 * ((σ : ℤ) : ℝ) * cube y with hK
  have hc1 : Continuous fun y : Fin 3 → ℝ => y 1 := continuous_apply 1
  have hcT := continuous_time
  have hcC := continuous_cube
  have hLc : Continuous L := by fun_prop
  have hKc : Continuous K := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 (point 0 t₀), 0 < ((σ : ℤ) : ℝ) * time y :=
    (continuous_const.mul continuous_time).continuousAt.eventually
      (eventually_gt_nhds (by simpa using h))
  have h2 : ∀ᶠ y in 𝓝 (point 0 t₀), 0 < L y :=
    hLc.continuousAt.eventually (eventually_gt_nhds (by simp [hL, hp1]; positivity))
  have h3 : ∀ᶠ y in 𝓝 (point 0 t₀), 0 < K y :=
    hKc.continuousAt.eventually (eventually_gt_nhds (by simp [hK, hp1]; positivity))
  have h4 : ∀ᶠ y in 𝓝 (point 0 t₀), 4 * y 0 < time y ^ 2 := by
    refine (continuous_const.mul (continuous_apply 0)).continuousAt.eventually_lt
      (continuous_time.pow 2).continuousAt ?_
    have := right_ne_zero_of_mul h.ne'
    show 4 * (0 : ℝ) ^ 2 < time (point 0 t₀) ^ 2
    rw [time_point]
    simp
    positivity
  filter_upwards [h1, h2, h3, h4] with y h1 h2 h3 h4
  have key : y ∈ surface ↔ cuspChart σ t₀ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (CuspForm.cuspF (-((σ : ℤ) : ℝ))) := by
    rw [mem_graphic_cuspF_iff hσ]
    show cube y ^ 2 = 4 * y 0 ^ 3 ↔
      ((((σ : ℤ) : ℝ) * cube y * K y - 6 * y 1 ^ 2) / √(L y)) ^ 2 =
        4 * (- -((σ : ℤ) : ℝ) * (3 * y 1) / 3) ^ 3
    have e : (((σ : ℤ) : ℝ) * cube y * K y - 6 * y 1 ^ 2) ^ 2 -
        4 * (- -((σ : ℤ) : ℝ) * (3 * y 1) / 3) ^ 3 * L y =
          27 * (((σ : ℤ) : ℝ) * time y) ^ 3 * K y * (cube y ^ 2 - 4 * y 0 ^ 3) := by
      simp only [hL, hK, cube]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring
    rw [div_pow, Real.sq_sqrt h2.le, div_eq_iff h2.ne', ← sub_eq_zero (b := _ * L y), e,
      mul_eq_zero_iff_left (by positivity), sub_eq_zero]
  refine ⟨key, fun ε => ?_⟩
  rw [mem_foldGraphic_cuspF_iff hσ, ← key, mem_folds_iff, mem_surface_iff]
  have hr {r : ℝ} (hr : point r (time y) = y) : 0 < ((ε : ℤ) : ℝ) * ((r - time y) * r) ↔
      0 < ((ε : ℤ) : ℝ) * -cuspChart σ t₀ y 0 := by
    show _ ↔ 0 < ((ε : ℤ) : ℝ) * -((((σ : ℤ) : ℝ) * cube y * K y - 6 * y 1 ^ 2) / √(L y))
    have e0 : y 0 = r ^ 2 := (congrFun hr 0).symm
    have e1 : y 1 = 3 * time y * r ^ 2 - 2 * r ^ 3 := (congrFun hr 1).symm
    have ec : cube y = 2 * r ^ 3 := by rw [← hr, cube_point]
    have eN : ((σ : ℤ) : ℝ) * cube y * K y - 6 * y 1 ^ 2 =
        2 * r ^ 3 * (3 * time y - 2 * r) ^ 2 * (3 * time y + r) := by
      simp only [hK, ec, e1]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring
    rw [eN]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    rw [e0] at h4
    have ht : time y - r ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at h4
      nlinarith [sq_nonneg r]
    have ht' : 3 * time y - 2 * r ≠ 0 := fun e => by
      have : r = 3 / 2 * time y := by linarith
      rw [this] at h4
      nlinarith [sq_nonneg (time y)]
    have hq : 0 < (time y - r) * (3 * time y + r) := by nlinarith [sq_nonneg (time y - r)]
    have hL0 := Real.sqrt_pos.2 h2
    have e : ((ε : ℤ) : ℝ) * -(2 * r ^ 3 * (3 * time y - 2 * r) ^ 2 * (3 * time y + r) / √(L y)) =
        ((ε : ℤ) : ℝ) * ((r - time y) * r) * (2 * r ^ 2 * (3 * time y - 2 * r) ^ 2 *
          ((time y - r) * (3 * time y + r)) / ((time y - r) ^ 2 * √(L y))) := by
      field_simp
      ring
    rw [e]
    exact (mul_pos_iff_of_pos_right (by positivity)).symm
  exact ⟨fun ⟨r, h, e⟩ => ⟨⟨r, e⟩, (hr e).1 h⟩, fun ⟨⟨r, e⟩, h⟩ => ⟨r, (hr e).2 h, e⟩⟩

end ComplementaryLemmas.CuspFlip
