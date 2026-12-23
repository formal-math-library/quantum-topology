/-
The model of a kink of a plane curve: the data of a kink, the chain of curves to be built from
it, and the explicit functions of the construction.
-/
import Canon.Lemmas.Diagram.RegularArc
import Canon.Lemmas.SurfaceDiagram.Bigon
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.StrandLinking

/-!
# The model of a kink

A finger of a plane curve with one transversal double point, a kink, is given in coordinates by
two functions `X` and `Yc` of the parameter (`Diagram.IsKinkData`).  This file defines the
explicit functions from which the chain of curves of `Diagram.IsKinkChain` is built, and proves
their elementary properties.

## Main definitions

* `Diagram.IsKinkData`, `Diagram.IsKinkChain`: the data of a kink and the chain of curves.
* `Diagram.kinkTurn`: a smooth monotone function from `-1` to `1` which changes sign at the tip.
* `Diagram.kinkCutoff`: a smooth cut-off function of the first coordinate, `0` up to `24` and
  `1` from `29` on.
* `Diagram.kinkSnd`, `Diagram.fingerSnd`: the second coordinates of the model kink and of the
  model finger.
* `Diagram.kinkFst`: the first coordinate of the model kink, which rounds the tip.
* `Diagram.IsKinkZone`: a neighbourhood of the tip in which the turn takes place.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

/-- **The data of a kink in the coordinates of the model.**  On the window `(α, β)` the functions
`X` and `Yc` are the two coordinates of a finger with a kink: `X` decreases to its minimum `-4`
at the tip `σ` and increases afterwards, reaching `29` on both sides at `α'` and `β'`; the two
sides cross once, at the parameters `a < σ < b`, at the point `(6, 0)`; between the tip and the
crossing the second side lies on the side `τ = ±1` of the first, beyond the crossing on the other
side, the tip being run through in the direction `τ` and the two sides crossing transversally;
the part of the finger with `X ≤ 29` is flat, `|Yc| ≤ 1`.  The function `Y₅` is the second
coordinate of a capped finger with the same first coordinate: it is strictly monotone, in the
direction `-τ`. -/
structure IsKinkData (X Yc Y₅ : ℝ → ℝ) (α β α' β' σ a b τ : ℝ) : Prop where
  /-- The first coordinate is smooth on the window. -/
  contDiffOn_fst : ContDiffOn ℝ ∞ X (Set.Ioo α β)
  /-- The second coordinate is smooth on the window. -/
  contDiffOn_snd : ContDiffOn ℝ ∞ Yc (Set.Ioo α β)
  /-- The second coordinate of the capped finger is smooth on the window. -/
  contDiffOn_cap : ContDiffOn ℝ ∞ Y₅ (Set.Ioo α β)
  /-- The inner window lies on the left of the tip. -/
  mem_left : α' ∈ Set.Ioo α σ
  /-- The inner window lies on the right of the tip. -/
  mem_right : β' ∈ Set.Ioo σ β
  /-- Before the tip the first coordinate decreases. -/
  deriv_neg : ∀ s ∈ Set.Ioo α σ, deriv X s < 0
  /-- After the tip the first coordinate increases. -/
  deriv_pos : ∀ s ∈ Set.Ioo σ β, 0 < deriv X s
  /-- The tip is at `-4`. -/
  tip : X σ = -4
  /-- The first side reaches `29` in the inner window. -/
  le_left : 29 ≤ X α'
  /-- The second side reaches `29` in the inner window. -/
  le_right : 29 ≤ X β'
  /-- The first parameter of the crossing lies before the tip. -/
  mem_fst : a ∈ Set.Ioo α σ
  /-- The second parameter of the crossing lies after the tip. -/
  mem_snd : b ∈ Set.Ioo σ β
  /-- The crossing is at the point `(6, 0)`. -/
  crossing : X a = 6 ∧ X b = 6 ∧ Yc a = 0 ∧ Yc b = 0
  /-- The sign is `± 1`. -/
  sign : τ = 1 ∨ τ = -1
  /-- The tip is run through in the direction `τ`. -/
  tip_pos : 0 < τ * deriv Yc σ
  /-- The two sides cross transversally, with the sign `τ`. -/
  det_pos : 0 < τ * (deriv X a * deriv Yc b - deriv X b * deriv Yc a)
  /-- Between the tip and the crossing the second side lies on the side `τ` of the first. -/
  inside : ∀ s ∈ Set.Ioo α σ, ∀ s' ∈ Set.Ioo σ β, X s = X s' → X s < 6 → 0 < τ * (Yc s' - Yc s)
  /-- Beyond the crossing the second side lies on the side `-τ` of the first. -/
  outside : ∀ s ∈ Set.Ioo α σ, ∀ s' ∈ Set.Ioo σ β, X s = X s' → 6 < X s →
    τ * (Yc s' - Yc s) < 0
  /-- The part of the finger with first coordinate at most `29` is flat. -/
  flat : ∀ s ∈ Set.Ioo α β, X s ≤ 29 → |Yc s| ≤ 1
  /-- The second coordinate of the capped finger is strictly monotone, in the direction `-τ`. -/
  cap_neg : ∀ s ∈ Set.Ioo α β, τ * deriv Y₅ s < 0

/-- **The chain of curves at a kink, in the coordinates of the model** (the conclusion of the
package KINK-CHAIN).  For the data `X`, `Yc`, `Y₅` of a kink on the window `(α, β)`, with its
crossing at the parameters `a`, `b` and the sign `τ`, the functions `X₂`, `Y₁`, `Y₃` give four
curves `(X, Y₁)`, `(X₂, Y₁)`, `(X₂, Y₃)`, `(X, Y₃)` such that: they are the finger `(X, Yc)`
where `29 ≤ X`, and lie in the box `-5 ≤ x ≤ 29`, `|y| ≤ 24` where `X ≤ 29`; the segments from
`(X, Yc)` to `(X, Y₁)`, from `(X, Y₁)` to `(X₂, Y₁)`, from `(X₂, Y₃)` to `(X, Y₃)` and from
`(X, Y₃)` to the capped finger `(X, Y₅)` consist of regular arcs; in the window `bigonKinkWindow`
the curve `(X₂, Y₁)` is the kink of the model and `(X₂, Y₃)` its finger, the two agreeing beyond
`x = 22` and lying in the box `|y| ≤ 17` before; and `(X₂, Y₁)` passes through the crossing
`(6, 0)` of the model at `a`, along the line of slope `τ`, and at `b`, along the line of slope
`-τ`. -/
structure IsKinkChain (X Yc Y₅ : ℝ → ℝ) (α β a b τ : ℝ) (X₂ Y₁ Y₃ : ℝ → ℝ) : Prop where
  /-- The three functions are smooth on the window. -/
  contDiffOn : ContDiffOn ℝ ∞ X₂ (Set.Ioo α β) ∧ ContDiffOn ℝ ∞ Y₁ (Set.Ioo α β) ∧
    ContDiffOn ℝ ∞ Y₃ (Set.Ioo α β)
  /-- Where `29 ≤ X` nothing is changed. -/
  outer : ∀ s ∈ Set.Ioo α β, 29 ≤ X s → X₂ s = X s ∧ Y₁ s = Yc s ∧ Y₃ s = Yc s
  /-- Where `X ≤ 29` the new curves lie in a box. -/
  inner : ∀ s ∈ Set.Ioo α β, X s ≤ 29 →
    -5 ≤ X₂ s ∧ X₂ s ≤ 29 ∧ |Y₁ s| ≤ 24 ∧ |Y₃ s| ≤ 24
  /-- The segment from the finger to the first curve consists of regular arcs. -/
  regular₀₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => !₂[X s, (1 - t) * Yc s + t * Y₁ s]) (Set.Ioo α β)
  /-- The segment from the first curve to the second consists of regular arcs. -/
  regular₁₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => !₂[(1 - t) * X s + t * X₂ s, Y₁ s]) (Set.Ioo α β)
  /-- The segment from the third curve to the fourth consists of regular arcs. -/
  regular₃₄ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => !₂[(1 - t) * X₂ s + t * X s, Y₃ s]) (Set.Ioo α β)
  /-- The segment from the fourth curve to the capped finger consists of regular arcs. -/
  regular₄₅ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => !₂[X s, (1 - t) * Y₃ s + t * Y₅ s]) (Set.Ioo α β)
  /-- In the window of the model the second curve is the kink. -/
  kink : ∀ z ∈ bigonKinkWindow, (∃ s ∈ Set.Ioo α β, !₂[X₂ s, Y₁ s] = z) ↔
    (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨ (0 ≤ z 0 ∧ |z 1| = |bigonGap (z 0)|)
  /-- In the window of the model the third curve is the finger. -/
  finger : ∀ z ∈ bigonKinkWindow, (∃ s ∈ Set.Ioo α β, !₂[X₂ s, Y₃ s] = z) ↔
    (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
      (0 ≤ z 0 ∧ |z 1| = roundedAbs (bigonGap (z 0)))
  /-- Beyond `x = 22` the second and the third curve agree. -/
  eq_of_lt : ∀ s ∈ Set.Ioo α β, 22 < X₂ s → Y₃ s = Y₁ s
  /-- Up to `x = 22` the second and the third curve lie in the box `|y| ≤ 17`. -/
  mem_box : ∀ s ∈ Set.Ioo α β, X₂ s ≤ 22 → -5 ≤ X₂ s ∧ |Y₁ s| ≤ 17 ∧ |Y₃ s| ≤ 17
  /-- The second curve passes through the crossing of the model at `a` and at `b`. -/
  crossing : X₂ a = 6 ∧ Y₁ a = 0 ∧ X₂ b = 6 ∧ Y₁ b = 0
  /-- Near `a` the second curve runs on the line of slope `τ` through the crossing. -/
  line_fst : ∀ᶠ s in 𝓝 a, Y₁ s = τ * (X₂ s - 6)
  /-- Near `b` the second curve runs on the line of slope `-τ` through the crossing. -/
  line_snd : ∀ᶠ s in 𝓝 b, Y₁ s = -τ * (X₂ s - 6)

/-! ### The functions of the construction -/

/-- The turn at the tip `σ`, of half-width `d`: a smooth monotone function equal to `-1` up to
`σ - d`, to `1` from `σ + d` on and to `0` at `σ`. -/
def kinkTurn (σ d s : ℝ) : ℝ :=
  2 * Real.smoothTransition (1 / 2 + (s - σ) / (2 * d)) - 1

/-- The cut-off function of the first coordinate: `0` up to `24` and `1` from `29` on. -/
def kinkCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 24) / 5)

/-- The second coordinate of the model kink over the first coordinate `X`: the graph of
`τ * bigonGap` on the incoming side and of `-τ * bigonGap` on the outgoing side, joined by the
turn at the tip, and the given second coordinate `Yc` beyond the cut-off. -/
def kinkSnd (X Yc : ℝ → ℝ) (σ d τ s : ℝ) : ℝ :=
  (1 - kinkCutoff (X s)) * (-τ * kinkTurn σ d s * bigonGap (X s)) + kinkCutoff (X s) * Yc s

/-- The second coordinate of the model finger over the first coordinate `X`: as `kinkSnd`, with
the rounded absolute value of `bigonGap`, so that the two sides do not cross. -/
def fingerSnd (X Yc : ℝ → ℝ) (σ d τ s : ℝ) : ℝ :=
  (1 - kinkCutoff (X s)) * (-τ * kinkTurn σ d s * roundedAbs (bigonGap (X s))) +
    kinkCutoff (X s) * Yc s

/-- The first coordinate of the model kink: near the tip, where `X ≤ -2`, the point lies on the
rounded tip `x = -6 + roundedAbs y` of the model; elsewhere the first coordinate is kept. -/
def kinkFst (X Yc : ℝ → ℝ) (σ d τ s : ℝ) : ℝ :=
  if X s ≤ -2 then -6 + roundedAbs (kinkSnd X Yc σ d τ s) else X s

/-- The interval `[σ - d, σ + d]` is a zone of the turn for the first coordinate `X` on the
window `(α, β)`: it lies in the window and `X < -39 / 10` on it. -/
structure IsKinkZone (X : ℝ → ℝ) (α β σ d : ℝ) : Prop where
  /-- The half-width is positive. -/
  pos : 0 < d
  /-- The zone begins inside the window. -/
  lt_left : α < σ - d
  /-- The zone ends inside the window. -/
  lt_right : σ + d < β
  /-- On the zone the first coordinate is close to its minimum. -/
  lt : ∀ s ∈ Set.Icc (σ - d) (σ + d), X s < -39 / 10

/-! ### The turn and the cut-off -/

/-- Before the zone the turn is `-1`. -/
theorem kinkTurn_of_le {σ d s : ℝ} (hd : 0 < d) (hs : s ≤ σ - d) : kinkTurn σ d s = -1 := by
  have h1 : (s - σ) / (2 * d) ≤ -(1 / 2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold kinkTurn
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- After the zone the turn is `1`. -/
theorem kinkTurn_of_ge {σ d s : ℝ} (hd : 0 < d) (hs : σ + d ≤ s) : kinkTurn σ d s = 1 := by
  have h1 : 1 / 2 ≤ (s - σ) / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold kinkTurn
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- At the tip the turn vanishes. -/
theorem kinkTurn_self (σ d : ℝ) : kinkTurn σ d σ = 0 := by
  unfold kinkTurn
  rw [sub_self, zero_div, add_zero, GaussLinking.smoothTransition_one_half]
  norm_num

/-- The turn is smooth. -/
theorem contDiff_kinkTurn (σ d : ℝ) : ContDiff ℝ ∞ (kinkTurn σ d) := by
  unfold kinkTurn
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)))).sub contDiff_const

/-- The turn is monotone. -/
theorem monotone_kinkTurn (σ : ℝ) {d : ℝ} (hd : 0 < d) : Monotone (kinkTurn σ d) := by
  intro s s' hss'
  have h1 : (s - σ) / (2 * d) ≤ (s' - σ) / (2 * d) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hss' σ) (by positivity)
  have h2 : Real.smoothTransition (1 / 2 + (s - σ) / (2 * d)) ≤
      Real.smoothTransition (1 / 2 + (s' - σ) / (2 * d)) :=
    Real.smoothTransition.monotone (by linarith)
  unfold kinkTurn
  linarith

/-- The turn vanishes only at the tip. -/
theorem eq_of_kinkTurn_eq_zero {σ d s : ℝ} (hd : 0 < d) (h : kinkTurn σ d s = 0) : s = σ := by
  unfold kinkTurn at h
  have h2 : Real.smoothTransition (1 / 2 + (s - σ) / (2 * d)) = 1 / 2 := by linarith
  have h3 := GaussLinking.eq_one_half_of_smoothTransition_eq h2
  have h4 : (s - σ) / (2 * d) = 0 := by linarith
  rcases div_eq_zero_iff.1 h4 with h5 | h5
  · linarith
  · linarith

/-- Before the tip the turn is negative. -/
theorem kinkTurn_neg {σ d s : ℝ} (hd : 0 < d) (hs : s < σ) : kinkTurn σ d s < 0 := by
  have h1 : kinkTurn σ d s ≤ kinkTurn σ d σ := monotone_kinkTurn σ hd hs.le
  rw [kinkTurn_self] at h1
  exact lt_of_le_of_ne h1 fun h0 => hs.ne (eq_of_kinkTurn_eq_zero hd h0)

/-- After the tip the turn is positive. -/
theorem kinkTurn_pos {σ d s : ℝ} (hd : 0 < d) (hs : σ < s) : 0 < kinkTurn σ d s := by
  have h1 : kinkTurn σ d σ ≤ kinkTurn σ d s := monotone_kinkTurn σ hd hs.le
  rw [kinkTurn_self] at h1
  exact lt_of_le_of_ne h1 fun h0 => hs.ne' (eq_of_kinkTurn_eq_zero hd h0.symm)

/-- The turn takes its values between `-1` and `1`. -/
theorem abs_kinkTurn_le (σ d s : ℝ) : |kinkTurn σ d s| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (1 / 2 + (s - σ) / (2 * d))
  have h1 := Real.smoothTransition.le_one (1 / 2 + (s - σ) / (2 * d))
  unfold kinkTurn
  rw [abs_le]
  constructor <;> linarith

/-- The derivative of the turn is nonnegative. -/
theorem deriv_kinkTurn_nonneg (σ : ℝ) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    0 ≤ deriv (kinkTurn σ d) s :=
  (monotone_kinkTurn σ hd).deriv_nonneg

/-- At the tip the derivative of the turn is positive. -/
theorem deriv_kinkTurn_self_pos (σ : ℝ) {d : ℝ} (hd : 0 < d) : 0 < deriv (kinkTurn σ d) σ := by
  obtain ⟨c, hc, hder⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition (x := 1 / 2)
    (by norm_num) (by norm_num)
  have hin : HasDerivAt (fun s : ℝ => 1 / 2 + (s - σ) / (2 * d)) (1 / (2 * d)) σ :=
    (((hasDerivAt_id σ).sub_const σ).div_const (2 * d)).const_add (1 / 2)
  have hder' : HasDerivAt Real.smoothTransition c (1 / 2 + (σ - σ) / (2 * d)) := by
    rw [sub_self, zero_div, add_zero]
    exact hder
  have h2 : HasDerivAt
      (fun s : ℝ => 2 * (Real.smoothTransition ∘ fun s : ℝ => 1 / 2 + (s - σ) / (2 * d)) s - 1)
      (2 * (c * (1 / (2 * d)))) σ :=
    ((hder'.comp σ hin).const_mul 2).sub_const 1
  have h3 : HasDerivAt (kinkTurn σ d) (2 * (c * (1 / (2 * d)))) σ := h2
  rw [h3.deriv]
  positivity

/-- Up to `24` the cut-off vanishes. -/
theorem kinkCutoff_of_le {x : ℝ} (hx : x ≤ 24) : kinkCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- From `29` on the cut-off is `1`. -/
theorem kinkCutoff_of_ge {x : ℝ} (hx : 29 ≤ x) : kinkCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The cut-off is nonnegative. -/
theorem kinkCutoff_nonneg (x : ℝ) : 0 ≤ kinkCutoff x :=
  Real.smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem kinkCutoff_le_one (x : ℝ) : kinkCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off is smooth. -/
theorem contDiff_kinkCutoff : ContDiff ℝ ∞ kinkCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 5)

/-! ### The first coordinate of a kink -/

section Data

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-- The tip lies in the window. -/
theorem IsKinkData.tip_mem (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) : σ ∈ Set.Ioo α β :=
  ⟨h.mem_left.1.trans h.mem_left.2, h.mem_right.1.trans h.mem_right.2⟩

/-- Up to the tip the first coordinate is strictly decreasing. -/
theorem IsKinkData.strictAntiOn (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    StrictAntiOn X (Set.Ioc α σ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc α σ) (h.contDiffOn_fst.continuousOn.mono
    fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 h.tip_mem.2⟩) fun s hs => ?_
  rw [interior_Ioc] at hs
  exact h.deriv_neg s hs

/-- From the tip on the first coordinate is strictly increasing. -/
theorem IsKinkData.strictMonoOn (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    StrictMonoOn X (Set.Ico σ β) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico σ β) (h.contDiffOn_fst.continuousOn.mono
    fun s hs => ⟨lt_of_lt_of_le h.tip_mem.1 hs.1, hs.2⟩) fun s hs => ?_
  rw [interior_Ico] at hs
  exact h.deriv_pos s hs

/-- The first coordinate is at least `-4`, its value at the tip. -/
theorem IsKinkData.le_fst (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo α β) : -4 ≤ X s := by
  rw [← h.tip]
  rcases le_total s σ with hsσ | hsσ
  · exact h.strictAntiOn.antitoneOn ⟨hs.1, hsσ⟩ ⟨h.tip_mem.1, le_rfl⟩ hsσ
  · exact h.strictMonoOn.monotoneOn ⟨le_rfl, h.tip_mem.2⟩ ⟨hsσ, hs.2⟩ hsσ

/-- Two parameters with the same first coordinate lie on the two sides of the tip. -/
theorem IsKinkData.lt_tip_of_eq (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s s' : ℝ}
    (hs : s ∈ Set.Ioo α β) (hs' : s' ∈ Set.Ioo α β) (hss' : s < s') (hX : X s = X s') :
    s < σ ∧ σ < s' := by
  constructor
  · by_contra hcon
    have h1 := h.strictMonoOn ⟨not_lt.1 hcon, hs.2⟩ ⟨(not_lt.1 hcon).trans hss'.le, hs'.2⟩ hss'
    exact absurd hX h1.ne
  · by_contra hcon
    have h1 := h.strictAntiOn ⟨hs.1, hss'.le.trans (not_lt.1 hcon)⟩ ⟨hs'.1, not_lt.1 hcon⟩ hss'
    exact absurd hX h1.ne'

/-- Before the tip the first coordinate is `6` only at the first parameter of the crossing. -/
theorem IsKinkData.eq_fst (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo α σ) (hX : X s = 6) : s = a :=
  h.strictAntiOn.injOn ⟨hs.1, hs.2.le⟩ ⟨h.mem_fst.1, h.mem_fst.2.le⟩ (hX.trans h.crossing.1.symm)

/-- After the tip the first coordinate is `6` only at the second parameter of the crossing. -/
theorem IsKinkData.eq_snd (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo σ β) (hX : X s = 6) : s = b :=
  h.strictMonoOn.injOn ⟨hs.1.le, hs.2⟩ ⟨h.mem_snd.1.le, h.mem_snd.2⟩
    (hX.trans h.crossing.2.1.symm)

/-- Before the tip the first coordinate takes every value between `-4` and `29`. -/
theorem IsKinkData.exists_left (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {x : ℝ}
    (hx : -4 < x) (hx' : x ≤ 29) : ∃ s ∈ Set.Ioo α σ, X s = x := by
  have hc : ContinuousOn X (Set.Icc α' σ) := h.contDiffOn_fst.continuousOn.mono fun s hs =>
    ⟨h.mem_left.1.trans_le hs.1, hs.2.trans_lt h.tip_mem.2⟩
  obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc' h.mem_left.2.le hc
    (show x ∈ Set.Icc (X σ) (X α') from ⟨by rw [h.tip]; exact hx.le, hx'.trans h.le_left⟩)
  refine ⟨s, ⟨h.mem_left.1.trans_le hs.1, lt_of_le_of_ne hs.2 fun hσ => ?_⟩, hsx⟩
  rw [hσ, h.tip] at hsx
  linarith

/-- After the tip the first coordinate takes every value between `-4` and `29`. -/
theorem IsKinkData.exists_right (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {x : ℝ}
    (hx : -4 < x) (hx' : x ≤ 29) : ∃ s ∈ Set.Ioo σ β, X s = x := by
  have hc : ContinuousOn X (Set.Icc σ β') := h.contDiffOn_fst.continuousOn.mono fun s hs =>
    ⟨h.tip_mem.1.trans_le hs.1, hs.2.trans_lt h.mem_right.2⟩
  obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc h.mem_right.1.le hc
    (show x ∈ Set.Icc (X σ) (X β') from ⟨by rw [h.tip]; exact hx.le, hx'.trans h.le_right⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun hσ => ?_, hs.2.trans_lt h.mem_right.2⟩, hsx⟩
  rw [← hσ, h.tip] at hsx
  linarith

/-- The parameters of the window at which the first coordinate is at most `c` form an
interval. -/
theorem IsKinkData.ordConnected_setOf_le (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) (c : ℝ) :
    Set.OrdConnected {s | s ∈ Set.Ioo α β ∧ X s ≤ c} := by
  refine ⟨fun s hs s' hs' u hu => ?_⟩
  have huJ : u ∈ Set.Ioo α β := ⟨hs.1.1.trans_le hu.1, hu.2.trans_lt hs'.1.2⟩
  refine ⟨huJ, ?_⟩
  rcases le_total u σ with huσ | huσ
  · exact (h.strictAntiOn.antitoneOn ⟨hs.1.1, hu.1.trans huσ⟩ ⟨huJ.1, huσ⟩ hu.1).trans hs.2
  · exact (h.strictMonoOn.monotoneOn ⟨huσ, huJ.2⟩ ⟨huσ.trans hu.2, hs'.1.2⟩ hu.2).trans hs'.2

/-- The parameters of the window at which the first coordinate is at most `c < 29` form a
closed set. -/
theorem IsKinkData.isClosed_setOf_le (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {c : ℝ}
    (hc : c < 29) : IsClosed {s | s ∈ Set.Ioo α β ∧ X s ≤ c} := by
  have hsub : Set.Icc α' β' ⊆ Set.Ioo α β := fun s hs =>
    ⟨h.mem_left.1.trans_le hs.1, hs.2.trans_lt h.mem_right.2⟩
  have heq : {s | s ∈ Set.Ioo α β ∧ X s ≤ c} = Set.Icc α' β' ∩ X ⁻¹' Set.Iic c := by
    ext s
    constructor
    · rintro ⟨hs, hsc⟩
      refine ⟨⟨?_, ?_⟩, hsc⟩
      · by_contra hcon
        have hlt : s < α' := not_le.1 hcon
        have h1 := h.strictAntiOn ⟨hs.1, (hlt.trans h.mem_left.2).le⟩
          ⟨h.mem_left.1, h.mem_left.2.le⟩ hlt
        have h2 := h.le_left
        have h3 : X s ≤ c := hsc
        linarith
      · by_contra hcon
        have hlt : β' < s := not_le.1 hcon
        have h1 := h.strictMonoOn ⟨h.mem_right.1.le, h.mem_right.2⟩
          ⟨(h.mem_right.1.trans hlt).le, hs.2⟩ hlt
        have h2 := h.le_right
        have h3 : X s ≤ c := hsc
        linarith
    · rintro ⟨hs, hsc⟩
      exact ⟨hsub hs, hsc⟩
  rw [heq]
  exact (h.contDiffOn_fst.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic

/-- There is a zone of the turn. -/
theorem IsKinkData.exists_isKinkZone (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∃ d, IsKinkZone X α β σ d := by
  have hσ := h.tip_mem
  have hJ : Set.Ioo α β ∈ 𝓝 σ := isOpen_Ioo.mem_nhds hσ
  have hcont : ContinuousAt X σ := h.contDiffOn_fst.continuousOn.continuousAt hJ
  have h1 : ∀ᶠ s in 𝓝 σ, X s < -39 / 10 :=
    hcont.eventually_lt continuousAt_const (by rw [h.tip]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and hJ)
  have hd : ∀ s ∈ Set.Icc (σ - ε / 2) (σ + ε / 2), dist s σ < ε := by
    intro s hs
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨ε / 2, by positivity, ?_, ?_, fun s hs => (hball (hd s hs)).1⟩
  · exact (hball (hd (σ - ε / 2) ⟨le_rfl, by linarith⟩)).2.1
  · exact (hball (hd (σ + ε / 2) ⟨by linarith, le_rfl⟩)).2.2

/-- Before the tip and off the zone the turn is `-1`. -/
theorem IsKinkZone.kinkTurn_of_lt (hz : IsKinkZone X α β σ d) {s : ℝ} (hs : s < σ)
    (hX : -39 / 10 ≤ X s) : kinkTurn σ d s = -1 := by
  refine kinkTurn_of_le hz.pos ?_
  by_contra hcon
  have h1 := hz.lt s ⟨(not_le.1 hcon).le, by linarith [hz.pos]⟩
  linarith

/-- After the tip and off the zone the turn is `1`. -/
theorem IsKinkZone.kinkTurn_of_gt (hz : IsKinkZone X α β σ d) {s : ℝ} (hs : σ < s)
    (hX : -39 / 10 ≤ X s) : kinkTurn σ d s = 1 := by
  refine kinkTurn_of_ge hz.pos ?_
  by_contra hcon
  have h1 := hz.lt s ⟨by linarith [hz.pos], (not_le.1 hcon).le⟩
  linarith

/-! ### The model functions -/

/-- Where the cut-off vanishes the second coordinate of the model kink is the turn times the
gap function. -/
theorem kinkSnd_of_le {s : ℝ} (hX : X s ≤ 24) :
    kinkSnd X Yc σ d τ s = -τ * kinkTurn σ d s * bigonGap (X s) := by
  unfold kinkSnd
  rw [kinkCutoff_of_le hX]
  ring

/-- Where the cut-off vanishes the second coordinate of the model finger is the turn times the
rounded absolute value of the gap function. -/
theorem fingerSnd_of_le {s : ℝ} (hX : X s ≤ 24) :
    fingerSnd X Yc σ d τ s = -τ * kinkTurn σ d s * roundedAbs (bigonGap (X s)) := by
  unfold fingerSnd
  rw [kinkCutoff_of_le hX]
  ring

/-- Near the tip the second coordinate of the model kink is the turn times `X + 6`. -/
theorem kinkSnd_of_le_neg_two {s : ℝ} (hX : X s ≤ -2) :
    kinkSnd X Yc σ d τ s = τ * kinkTurn σ d s * (X s + 6) := by
  rw [kinkSnd_of_le (by linarith), bigonGap_of_le hX]
  ring

/-- Near the tip the second coordinate of the model finger is the opposite of that of the model
kink. -/
theorem fingerSnd_of_le_neg_two {s : ℝ} (h4 : -4 ≤ X s) (hX : X s ≤ -2) :
    fingerSnd X Yc σ d τ s = -(τ * kinkTurn σ d s * (X s + 6)) := by
  rw [fingerSnd_of_le (by linarith), bigonGap_of_le hX, roundedAbs_eq_abs (by nlinarith),
    abs_of_nonpos (by linarith)]
  ring

/-- Away from the tip the first coordinate is kept. -/
theorem kinkFst_of_gt {s : ℝ} (hX : -2 < X s) : kinkFst X Yc σ d τ s = X s := by
  unfold kinkFst
  rw [if_neg (not_le.2 hX)]

/-- Near the tip the model kink lies on the rounded tip of the model. -/
theorem kinkFst_of_le {s : ℝ} (hX : X s ≤ -2) :
    kinkFst X Yc σ d τ s = -6 + roundedAbs (kinkSnd X Yc σ d τ s) := by
  unfold kinkFst
  rw [if_pos hX]

/-- Off the zone the first coordinate is kept. -/
theorem IsKinkZone.kinkFst_eq (hz : IsKinkZone X α β σ d) (hτ : τ = 1 ∨ τ = -1) {s : ℝ}
    (hX : -39 / 10 ≤ X s) : kinkFst X Yc σ d τ s = X s := by
  by_cases h2 : X s ≤ -2
  · have hne : s ≠ σ := fun hσ => by
      have h1 := hz.lt σ ⟨by linarith [hz.pos], by linarith [hz.pos]⟩
      rw [hσ] at hX
      linarith
    have hθ : |kinkTurn σ d s| = 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hz.kinkTurn_of_lt hlt hX, abs_neg, abs_one]
      · rw [hz.kinkTurn_of_gt hgt hX, abs_one]
    have hτ' : |τ| = 1 := by
      rcases hτ with rfl | rfl
      · exact abs_one
      · rw [abs_neg, abs_one]
    have habs : |kinkSnd X Yc σ d τ s| = X s + 6 := by
      rw [kinkSnd_of_le_neg_two h2, abs_mul, abs_mul, hτ', hθ, one_mul, one_mul,
        abs_of_nonneg (by linarith)]
    have hsq : 2 ≤ kinkSnd X Yc σ d τ s * kinkSnd X Yc σ d τ s := by
      rw [← abs_mul_abs_self, habs]
      nlinarith
    rw [kinkFst_of_le h2, roundedAbs_eq_abs hsq, habs]
    ring
  · exact kinkFst_of_gt (not_le.1 h2)

/-- The second coordinate of the model kink is smooth where `X` and `Yc` are. -/
theorem contDiffOn_kinkSnd {J : Set ℝ} (hX : ContDiffOn ℝ ∞ X J) (hY : ContDiffOn ℝ ∞ Yc J)
    (σ d τ : ℝ) : ContDiffOn ℝ ∞ (kinkSnd X Yc σ d τ) J := by
  have hχ : ContDiffOn ℝ ∞ (fun s => kinkCutoff (X s)) J :=
    contDiff_kinkCutoff.comp_contDiffOn hX
  have hθ : ContDiffOn ℝ ∞ (kinkTurn σ d) J := (contDiff_kinkTurn σ d).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun s => bigonGap (X s)) J := contDiff_bigonGap.comp_contDiffOn hX
  exact ((contDiffOn_const.sub hχ).mul ((contDiffOn_const.mul hθ).mul hg)).add (hχ.mul hY)

/-- The second coordinate of the model finger is smooth where `X` and `Yc` are. -/
theorem contDiffOn_fingerSnd {J : Set ℝ} (hX : ContDiffOn ℝ ∞ X J) (hY : ContDiffOn ℝ ∞ Yc J)
    (σ d τ : ℝ) : ContDiffOn ℝ ∞ (fingerSnd X Yc σ d τ) J := by
  have hχ : ContDiffOn ℝ ∞ (fun s => kinkCutoff (X s)) J :=
    contDiff_kinkCutoff.comp_contDiffOn hX
  have hθ : ContDiffOn ℝ ∞ (kinkTurn σ d) J := (contDiff_kinkTurn σ d).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun s => roundedAbs (bigonGap (X s))) J :=
    contDiff_roundedAbs.comp_contDiffOn (contDiff_bigonGap.comp_contDiffOn hX)
  exact ((contDiffOn_const.sub hχ).mul ((contDiffOn_const.mul hθ).mul hg)).add (hχ.mul hY)

/-- The first coordinate of the model kink is smooth on the window. -/
theorem IsKinkZone.contDiffOn_kinkFst (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ContDiffOn ℝ ∞ (kinkFst X Yc σ d τ) (Set.Ioo α β) := by
  intro s hs
  have hJ : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hXc : ContinuousAt X s := h.contDiffOn_fst.continuousOn.continuousAt hJ
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h2 : X s < -2
  · have hg : ContDiffAt ℝ ∞ (fun s => -6 + roundedAbs (kinkSnd X Yc σ d τ s)) s :=
      (contDiffOn_const.add (contDiff_roundedAbs.comp_contDiffOn
        (contDiffOn_kinkSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ))).contDiffAt hJ
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hXc.eventually_lt continuousAt_const h2] with u hu
    exact kinkFst_of_le hu.le
  · have hX : ContDiffAt ℝ ∞ X s := h.contDiffOn_fst.contDiffAt hJ
    refine hX.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hXc
      (show (-39 / 10 : ℝ) < X s by linarith)] with u hu
    exact hz.kinkFst_eq h.sign hu.le

/-- Near the first parameter of the crossing the model kink runs on the line of slope `τ`. -/
theorem IsKinkZone.eventually_kinkSnd_fst (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ᶠ s in 𝓝 a, kinkSnd X Yc σ d τ s = τ * (X s - 6) := by
  have ha := h.mem_fst
  have hXc : ContinuousAt X a := h.contDiffOn_fst.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨ha.1, ha.2.trans h.tip_mem.2⟩)
  have h6 : X a = 6 := h.crossing.1
  filter_upwards [continuousAt_const.eventually_lt hXc (show (2 : ℝ) < X a by rw [h6]; norm_num),
    hXc.eventually_lt continuousAt_const (show X a < (24 : ℝ) by rw [h6]; norm_num),
    eventually_lt_nhds ha.2] with u hu2 hu24 huσ
  rw [kinkSnd_of_le hu24.le, hz.kinkTurn_of_lt huσ (by linarith), bigonGap_of_ge hu2.le]
  ring

/-- Near the second parameter of the crossing the model kink runs on the line of slope `-τ`. -/
theorem IsKinkZone.eventually_kinkSnd_snd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ᶠ s in 𝓝 b, kinkSnd X Yc σ d τ s = -τ * (X s - 6) := by
  have hb := h.mem_snd
  have hXc : ContinuousAt X b := h.contDiffOn_fst.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨h.tip_mem.1.trans hb.1, hb.2⟩)
  have h6 : X b = 6 := h.crossing.2.1
  filter_upwards [continuousAt_const.eventually_lt hXc (show (2 : ℝ) < X b by rw [h6]; norm_num),
    hXc.eventually_lt continuousAt_const (show X b < (24 : ℝ) by rw [h6]; norm_num),
    eventually_gt_nhds hb.1] with u hu2 hu24 huσ
  rw [kinkSnd_of_le hu24.le, hz.kinkTurn_of_gt huσ (by linarith), bigonGap_of_ge hu2.le]
  ring

/-- The velocity of the second coordinate of the model kink near the tip. -/
theorem IsKinkData.deriv_kinkSnd (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo α β) (hX : X s < -2) :
    deriv (kinkSnd X Yc σ d τ) s =
      τ * (deriv (kinkTurn σ d) s * (X s + 6) + kinkTurn σ d s * deriv X s) := by
  have hJ : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hXd : HasDerivAt X (deriv X s) s :=
    ((h.contDiffOn_fst.differentiableOn (by simp)).differentiableAt hJ).hasDerivAt
  have hθd : HasDerivAt (kinkTurn σ d) (deriv (kinkTurn σ d) s) s :=
    ((contDiff_kinkTurn σ d).differentiable (by simp)).differentiableAt.hasDerivAt
  have hev : kinkSnd X Yc σ d τ =ᶠ[𝓝 s] fun u => τ * kinkTurn σ d u * (X u + 6) := by
    filter_upwards [hXd.continuousAt.eventually_lt continuousAt_const hX] with u hu
    exact kinkSnd_of_le_neg_two hu.le
  have hd : HasDerivAt (fun u => τ * kinkTurn σ d u * (X u + 6))
      (τ * deriv (kinkTurn σ d) s * (X s + 6) + τ * kinkTurn σ d s * deriv X s) s :=
    (hθd.const_mul τ).mul (hXd.add_const 6)
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- The velocity of the second coordinate of the model finger near the tip. -/
theorem IsKinkData.deriv_fingerSnd (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo α β) (hX : X s < -2) :
    deriv (fingerSnd X Yc σ d τ) s =
      -(τ * (deriv (kinkTurn σ d) s * (X s + 6) + kinkTurn σ d s * deriv X s)) := by
  have hJ : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hXd : HasDerivAt X (deriv X s) s :=
    ((h.contDiffOn_fst.differentiableOn (by simp)).differentiableAt hJ).hasDerivAt
  have hθd : HasDerivAt (kinkTurn σ d) (deriv (kinkTurn σ d) s) s :=
    ((contDiff_kinkTurn σ d).differentiable (by simp)).differentiableAt.hasDerivAt
  have hev : fingerSnd X Yc σ d τ =ᶠ[𝓝 s] fun u => -(τ * kinkTurn σ d u * (X u + 6)) := by
    filter_upwards [hXd.continuousAt.eventually_lt continuousAt_const hX, hJ] with u hu huJ
    exact fingerSnd_of_le_neg_two (h.le_fst huJ) hu.le
  have hd : HasDerivAt (fun u => -(τ * kinkTurn σ d u * (X u + 6)))
      (-(τ * deriv (kinkTurn σ d) s * (X s + 6) + τ * kinkTurn σ d s * deriv X s)) s :=
    ((hθd.const_mul τ).mul (hXd.add_const 6)).neg
  rw [hev.deriv_eq, hd.deriv]
  ring

end Data

end Diagram
