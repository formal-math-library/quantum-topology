/-
The change of parameter of the coupon of the pants that moves the places of its legs.
-/
import Canon.Bridge.Proofs.CGP.State.FramedCores
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The places of the legs on the coupon

The pants of the first construction attach their legs at a quarter and at three quarters of the
bottom of the coupon, whether one or both are present; a coupon of the second construction has its
places at equal distances. A change of parameter along horizontal lines, the identity on the top,
takes the latter to the former.

## Main definitions

* `CGP.PantsMoves.portShift a b`: the shift of the bottom, with two weights.
* `CGP.PantsMoves.portChange a b`: the change of parameter.

## Main results

* `CGP.PantsMoves.isLevelChange_portChange`.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace CGP.PantsMoves

/-- A shift along the bottom that vanishes twice at both ends: `a` moves the middle, `b` the two
sides apart. -/
def portShift (a b x : ℝ) : ℝ := (x * (1 - x)) ^ 2 * (a + b * (2 * x - 1))

/-- The change of parameter that shifts the bottom and keeps the top. -/
def portChange (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + (1 - smoothTransition q.2) * portShift a b q.1, q.2)

theorem hasDerivAt_portShift (a b x : ℝ) :
    HasDerivAt (portShift a b)
      (2 * (x * (1 - x)) * (1 - 2 * x) * (a + b * (2 * x - 1)) + 2 * (x * (1 - x)) ^ 2 * b) x := by
  have h₁ : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
  have h₂ : HasDerivAt (fun y : ℝ ↦ a + b * (2 * y - 1)) (2 * b) x :=
    (((((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const 1).const_mul b).const_add a).congr_deriv
      (by ring)
  exact ((h₁.pow 2).mul h₂).congr_deriv (by simp only [Pi.pow_apply]; ring)

theorem deriv_smoothTransition_zero : deriv smoothTransition 0 = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ by
    rw [smoothTransition.zero]; exact smoothTransition.nonneg y)

theorem deriv_smoothTransition_one : deriv smoothTransition 1 = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ by
    rw [smoothTransition.one]; exact smoothTransition.le_one y)

variable {a b : ℝ}

theorem contDiff_portChange : ContDiff ℝ ∞ (portChange a b) := by
  have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ smoothTransition q.2 :=
    smoothTransition.contDiff.comp contDiff_snd
  unfold portChange portShift
  fun_prop

theorem portChange_top (x : ℝ) : portChange a b (x, 1) = (x, 1) := by
  simp [portChange]

theorem portChange_bottom (x : ℝ) : portChange a b (x, 0) = (x + portShift a b x, 0) := by
  simp [portChange]

/-- At the two levels of the places the derivative is diagonal. -/
theorem fderiv_portChange {q : ℝ × ℝ} (hq : q.2 = 0 ∨ q.2 = 1) (v : ℝ × ℝ) :
    fderiv ℝ (portChange a b) q v =
      ((1 + (1 - smoothTransition q.2) * deriv (portShift a b) q.1) * v.1, v.2) := by
  have hS : HasFDerivAt (fun p : ℝ × ℝ ↦ smoothTransition p.2)
      ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h : HasDerivAt smoothTransition 0 q.2 := by
      have hd := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) q.2).hasDerivAt
      rcases hq with e | e <;> rw [e] at hd ⊢
      · rwa [deriv_smoothTransition_zero] at hd
      · rwa [deriv_smoothTransition_one] at hd
    exact h.comp_hasFDerivAt q hasFDerivAt_snd
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ portShift a b p.1)
      (deriv (portShift a b) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasDerivAt_portShift a b q.1).differentiableAt.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
  have h : HasFDerivAt (portChange a b) _ q :=
    ((hasFDerivAt_fst (p := q)).add ((hS.const_sub 1).mul hg)).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  refine Prod.ext ?_ rfl
  simp
  ring

/-- The weights for which the change of parameter increases along horizontal lines. -/
def IsPortWeight (a b : ℝ) : Prop := b = 0 ∧ |a| ≤ 4 ∨ a = 0 ∧ b = 81 / 16

theorem deriv_portShift_gt (h : IsPortWeight a b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -1 < deriv (portShift a b) x := by
  rw [(hasDerivAt_portShift a b x).deriv]
  obtain ⟨h0, h1⟩ := hx
  set s := x * (1 - x)
  have hs0 : 0 ≤ s := mul_nonneg h0 (by linarith)
  have hs : (1 - 2 * x) ^ 2 = 1 - 4 * s := by ring
  have hs4 : s ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * x)]
  rcases h with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
  · have hsq : (s * (1 - 2 * x)) ^ 2 < (1 / 8) ^ 2 := by
      rw [mul_pow, hs]
      nlinarith [mul_nonneg (sq_nonneg (6 * s - 1)) (show (0 : ℝ) ≤ 3 * s + 1 by linarith)]
    obtain ⟨l₁, l₂⟩ := abs_lt.1 ((sq_lt_sq.1 hsq).trans_eq (abs_of_pos (by norm_num)))
    obtain ⟨a₁, a₂⟩ := abs_le.1 ha
    have hu : -(1 / 2) < a * (s * (1 - 2 * x)) := by
      have hlt : |a * (s * (1 - 2 * x))| < 1 / 2 := by
        rw [abs_mul]
        have h8 : |s * (1 - 2 * x)| < 1 / 8 := abs_lt.2 ⟨l₁, l₂⟩
        nlinarith [abs_nonneg a, abs_nonneg (s * (1 - 2 * x))]
      linarith [(abs_lt.1 hlt).1]
    linarith
  · rw [show 2 * s * (1 - 2 * x) * (0 + 81 / 16 * (2 * x - 1)) + 2 * s ^ 2 * (81 / 16) =
      81 / 16 * (2 * s ^ 2 - 2 * s * (1 - 2 * x) ^ 2) by ring, hs]
    nlinarith [sq_nonneg (10 * s - 1)]

theorem portChange_slope_pos (h : IsPortWeight a b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    0 < 1 + (1 - smoothTransition y) * deriv (portShift a b) x := by
  have := deriv_portShift_gt h hx
  have h0 := smoothTransition.nonneg y
  have h1 := smoothTransition.le_one y
  rcases le_total 0 (deriv (portShift a b) x) with e | e <;> nlinarith

/-- It is a change of parameter along horizontal lines. -/
theorem isLevelChange_portChange (h : IsPortWeight a b) : IsLevelChange (portChange a b) := by
  have hd : ∀ x y : ℝ, HasDerivAt (fun u : ℝ ↦ (portChange a b (u, y)).1)
      (1 + (1 - smoothTransition y) * deriv (portShift a b) x) x := fun x y ↦
    ((hasDerivAt_id' x).add ((hasDerivAt_portShift a b x).differentiableAt.hasDerivAt.const_mul
      (1 - smoothTransition y)) :)
  have hmono : ∀ y : ℝ, StrictMonoOn (fun u : ℝ ↦ (portChange a b (u, y)).1) (Icc 0 1) :=
    fun y ↦ strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun x _ ↦ (hd x y).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [(hd x y).deriv]
        exact portChange_slope_pos h (interior_subset hx) y
  have hside : ∀ y x : ℝ, x = 0 ∨ x = 1 → (portChange a b (x, y)).1 = x := by
    rintro y x (rfl | rfl) <;> simp [portChange, portShift]
  refine ⟨contDiff_portChange, ⟨fun q ⟨hq₀, hq₁⟩ ↦ ?_, fun p hp q hq e ↦ ?_, fun q hq ↦ ?_⟩,
    fun _ _ ↦ rfl, fun q _ hs ↦ Prod.ext (hside q.2 q.1 hs) rfl, fun q hq ↦ ?_⟩
  · have h₀ := (hmono q.2).monotoneOn (left_mem_Icc.2 zero_le_one) ⟨hq₀.1, hq₁.1⟩ hq₀.1
    have h₁ := (hmono q.2).monotoneOn ⟨hq₀.1, hq₁.1⟩ (right_mem_Icc.2 zero_le_one) hq₁.1
    simp only [hside q.2 0 (Or.inl rfl), hside q.2 1 (Or.inr rfl)] at h₀ h₁
    exact ⟨⟨h₀, hq₀.2⟩, h₁, hq₁.2⟩
  · have e2 : p.2 = q.2 := by simpa [portChange] using congrArg Prod.snd e
    refine Prod.ext ((hmono q.2).injOn ⟨hp.1.1, hp.2.1⟩ ⟨hq.1.1, hq.2.1⟩ ?_) e2
    show (portChange a b (p.1, q.2)).1 = (portChange a b (q.1, q.2)).1
    rw [← e2]
    exact (congrArg Prod.fst e).trans (by rw [show q = (q.1, q.2) from rfl, e2])
  · have hc : ContinuousOn (fun u : ℝ ↦ (portChange a b (u, q.2)).1) (Icc 0 1) :=
      fun x _ ↦ (hd x q.2).continuousAt.continuousWithinAt
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hc
      (show q.1 ∈ Icc (portChange a b (0, q.2)).1 (portChange a b (1, q.2)).1 by
        rw [hside q.2 0 (Or.inl rfl), hside q.2 1 (Or.inr rfl)]; exact ⟨hq.1.1, hq.2.1⟩)
    exact ⟨(x, q.2), ⟨⟨hx.1, hq.1.2⟩, hx.2, hq.2.2⟩, Prod.ext e rfl⟩
  · have hl : HasDerivAt (fun u : ℝ ↦ ((u, q.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have h' := (contDiff_portChange (a := a) (b := b)).differentiable (by simp) q
    have hf : HasDerivAt (fun u ↦ (portChange a b (u, q.2)).1)
        (fderiv ℝ (portChange a b) q (1, 0)).1 q.1 :=
      (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (u, q.2)) q.1 h'.hasFDerivAt hl).fst
    exact (hf.unique (hd q.1 q.2)) ▸ portChange_slope_pos h ⟨hq.1.1, hq.2.1⟩ q.2

end CGP.PantsMoves

end
