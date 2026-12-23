/-
The correction factor of the strand product of a closed braid in the boxes of the crossings.
-/
import Canon.Lemmas.Braid.ClosedBraid.StrandProduct

/-!
# The correction factor in the boxes of the crossings

In the middle of a letter `σᵢ^{±1}` of a braid word the two strands of the letter cross between
the slots `i` and `i + 1`, and the other strands rest at their slots.  On the part of the page
between the two slots the factors of the resting strands in the strand product have a total
phase that depends on the point.  A *correction* for the word is a function `E` on `ℝ³` that
turns this phase, in the middle of every letter, into a half turn: there the product of `E` and
the resting factors is a negative real number (`Braid.ClosedBraid.IsCorrection`).

## Main results

* `Braid.ClosedBraid.exists_contDiff_isCorrection`: every word has a smooth correction of
  modulus one which is `1` far away.  It is `exp (-i ∑ⱼ χⱼ (φⱼ - π))`, the sum over the letters
  of the word, with `φⱼ` the total phase of the resting factors of the letter `j`
  (`Braid.ClosedBraid.boxPhase`) and `χⱼ` a cut-off (`Braid.ClosedBraid.corrTerm`) around the
  box of the letter: in the angle around the middle of the letter, and in the coordinate of the
  page around the part between the two slots.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-- A function that is smooth on an open set and vanishes off a closed subset of it is smooth. -/
theorem contDiff_of_contDiffOn_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U K : Set E} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x, x ∉ K → f x = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ K
  · exact hf.contDiffAt (hU.mem_nhds (hKU hx))
  · have h : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
    exact contDiffAt_const.congr_of_eventuallyEq h

/-- A smooth cut-off on the line: one on `[a + 1/4, d - 1/4]` and zero off `(a, d)`. -/
def stripCut (a d t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - a)) * Real.smoothTransition (4 * (d - t))

/-- The cut-off on the line is smooth. -/
theorem contDiff_stripCut (a d : ℝ) : ContDiff ℝ ∞ (stripCut a d) := by
  unfold stripCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cut-off on the line is one on the inner interval. -/
theorem stripCut_eq_one {a d t : ℝ} (h₁ : a + 1 / 4 ≤ t) (h₂ : t ≤ d - 1 / 4) :
    stripCut a d t = 1 := by
  unfold stripCut
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The cut-off on the line vanishes to the left of the outer interval. -/
theorem stripCut_eq_zero_of_le {a d t : ℝ} (h : t ≤ a) : stripCut a d t = 0 := by
  unfold stripCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The cut-off on the line vanishes to the right of the outer interval. -/
theorem stripCut_eq_zero_of_ge {a d t : ℝ} (h : d ≤ t) : stripCut a d t = 0 := by
  unfold stripCut
  rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (d - t)) (by linarith), mul_zero]

/-- The smooth step has values in `[1/4, 3/4]` only at a definite distance from `0` and `1`. -/
theorem exists_margin_smoothTransition :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ s : ℝ, Real.smoothTransition s ∈ Icc (1 / 4 : ℝ) (3 / 4) → δ ≤ s ∧ s ≤ 1 - δ := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), Real.smoothTransition s < 1 / 4 := by
    have := hc.continuousAt (x := (0 : ℝ))
    refine this.eventually_lt continuousAt_const ?_
    rw [Real.smoothTransition.zero]
    norm_num
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), 3 / 4 < Real.smoothTransition s := by
    have := hc.continuousAt (x := (1 : ℝ))
    refine continuousAt_const.eventually_lt this ?_
    rw [Real.smoothTransition.one]
    norm_num
  obtain ⟨δ₀, hδ₀, h0'⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min δ₀ (min δ₁ (1 / 4)), by positivity, ?_, ?_⟩
  · have := min_le_right δ₀ (min δ₁ (1 / 4))
    have := min_le_right δ₁ (1 / 4 : ℝ)
    linarith
  · intro s hs
    have e0 := min_le_left δ₀ (min δ₁ (1 / 4))
    have e1 := (min_le_right δ₀ (min δ₁ (1 / 4))).trans (min_le_left δ₁ (1 / 4 : ℝ))
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rcases le_or_gt s 0 with h | h
      · have := Real.smoothTransition.zero_of_nonpos h
        rw [this] at hs
        have := hs.1
        norm_num at this
      · have := h0' (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith)
        linarith [hs.1]
    · by_contra hlt
      rw [not_le] at hlt
      rcases le_or_gt 1 s with h | h
      · have := Real.smoothTransition.one_of_one_le h
        rw [this] at hs
        have := hs.2
        norm_num at this
      · have := h1' (y := s)
          (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
        linarith [hs.2]

/-- The cosine of an angle at distance at least `a` from the full turns is at most `cos a`. -/
theorem cos_le_cos_of_le_abs {a φ : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ |φ|) (h₂ : |φ| ≤ 2 * Real.pi - a) :
    Real.cos φ ≤ Real.cos a := by
  rw [← Real.cos_abs φ]
  rcases le_or_gt |φ| Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha h h₁
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)


/-- The argument is a smooth real function off the closed negative real axis. -/
theorem contDiffAt_arg_of_mem_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg u := by
  have h1 : ContDiffAt ℝ ∞ Complex.log u :=
    (Complex.contDiffAt_log hu (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun z => (Complex.log z).im) u :=
    Complex.imCLM.contDiff.contDiffAt.comp u h1
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (Complex.log_im z).symm)

/-- The phase of the factor of the resting strand in the slot `q` at the point `z` of the
`V`-plane, for a letter that moves the slots `i` and `i + 1`: the argument of `z - a_q` when
the strand stands to the left of `z`, and the argument of `a_q - z` plus a half turn when it
stands to the right. -/
def factorPhase (n i : ℕ) (q : Fin n) (z : ℂ) : ℝ :=
  if q.val < i then Complex.arg (((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) - z) + Real.pi
  else Complex.arg (z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ))

/-- On the strip of the slots `i` and `i + 1` a strand in an earlier slot stands to the right. -/
theorem re_sub_pos_of_lt {i : ℕ} {q : Fin n} (hq : q.val < i) {z : ℂ}
    (hz : z.re < ((n : ℝ) - i) ^ 2 - 1 / 2) (hi : i + 2 ≤ n) :
    0 < (((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) - z).re := by
  have h1 : (q.val : ℝ) + 1 ≤ i := by exact_mod_cast hq
  have h2 : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  rw [Complex.sub_re, Complex.ofReal_re]
  nlinarith

/-- On the strip of the slots `i` and `i + 1` a strand in a later slot stands to the left. -/
theorem re_sub_pos_of_gt {i : ℕ} {q : Fin n} (hq : i + 1 < q.val) {z : ℂ}
    (hz : ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < z.re) :
    0 < (z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)).re := by
  have h1 : (i : ℝ) + 2 ≤ q.val := by exact_mod_cast hq
  have h2 : (q.val : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
  rw [Complex.sub_re, Complex.ofReal_re]
  nlinarith

/-- Every factor of a resting strand is its modulus times the exponential of its phase. -/
theorem sub_eq_norm_mul_exp_factorPhase (i : ℕ) (q : Fin n) (z : ℂ) :
    z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) =
      (‖z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)‖ : ℂ) *
        Complex.exp ((factorPhase n i q z : ℝ) * Complex.I) := by
  unfold factorPhase
  split_ifs with h
  · have e := Complex.norm_mul_exp_arg_mul_I (((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) - z)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← norm_neg,
      neg_sub, mul_neg_one, mul_neg, e]
    ring
  · exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- On the strip no factor of a resting strand vanishes. -/
theorem sub_ne_zero_of_mem_strip {i : ℕ} {q : Fin n} (hq : q.val ≠ i ∧ q.val ≠ i + 1)
    {z : ℂ} (hz₁ : ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < z.re)
    (hz₂ : z.re < ((n : ℝ) - i) ^ 2 - 1 / 2) (hi : i + 2 ≤ n) :
    z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  rcases lt_or_gt_of_ne hq.1 with h | h
  · have := re_sub_pos_of_lt h hz₂ hi
    rw [← neg_sub, h0] at this
    simp at this
  · have h' : i + 1 < q.val := lt_of_le_of_ne h (Ne.symm hq.2)
    have := re_sub_pos_of_gt h' hz₁
    rw [h0] at this
    simp at this

/-- The phase of every factor of a resting strand is smooth on the strip. -/
theorem contDiffOn_factorPhase {i : ℕ} {q : Fin n} (hq : q.val ≠ i ∧ q.val ≠ i + 1)
    (hi : i + 2 ≤ n) :
    ContDiffOn ℝ ∞ (factorPhase n i q)
      {z : ℂ | ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < z.re ∧ z.re < ((n : ℝ) - i) ^ 2 - 1 / 2} := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  unfold factorPhase
  split_ifs with h
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ) - z) z :=
      contDiffAt_const.sub contDiffAt_id
    have h2 := (contDiffAt_arg_of_mem_slitPlane
      (Complex.mem_slitPlane_iff.2 (Or.inl (re_sub_pos_of_lt h hz.2 hi)))).comp z h1
    exact h2.add contDiffAt_const
  · have h' : i + 1 < q.val :=
      lt_of_le_of_ne (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hq.1)) (Ne.symm hq.2)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)) z :=
      contDiffAt_id.sub contDiffAt_const
    exact (contDiffAt_arg_of_mem_slitPlane
      (Complex.mem_slitPlane_iff.2 (Or.inl (re_sub_pos_of_gt h' hz.1)))).comp z h1

/-- The total phase, at the point `z` of the `V`-plane, of the factors of the strands that rest
while a letter moves the slots `i` and `i + 1`. -/
def boxPhase (n i : ℕ) (z : ℂ) : ℝ :=
  ∑ q ∈ Finset.univ.filter fun q : Fin n => q.val ≠ i ∧ q.val ≠ i + 1, factorPhase n i q z

/-- The total phase is smooth on the strip. -/
theorem contDiffOn_boxPhase {i : ℕ} (hi : i + 2 ≤ n) :
    ContDiffOn ℝ ∞ (boxPhase n i)
      {z : ℂ | ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < z.re ∧ z.re < ((n : ℝ) - i) ^ 2 - 1 / 2} := by
  unfold boxPhase
  refine ContDiffOn.sum fun q hq => ?_
  exact contDiffOn_factorPhase (Finset.mem_filter.1 hq).2 hi

/-- On the strip the product of the resting factors is a positive multiple of `exp (i boxPhase)`. -/
theorem exists_prod_eq_mul_exp_boxPhase {i : ℕ} {z : ℂ}
    (hz₁ : ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < z.re) (hz₂ : z.re < ((n : ℝ) - i) ^ 2 - 1 / 2)
    (hi : i + 2 ≤ n) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∏ q ∈ Finset.univ.filter fun q : Fin n => q.val ≠ i ∧ q.val ≠ i + 1,
        (z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)) =
      (ρ : ℂ) * Complex.exp ((boxPhase n i z : ℝ) * Complex.I) := by
  refine ⟨∏ q ∈ Finset.univ.filter fun q : Fin n => q.val ≠ i ∧ q.val ≠ i + 1,
    ‖z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)‖, ?_, ?_⟩
  · refine Finset.prod_pos fun q hq => ?_
    exact norm_pos_iff.2 (sub_ne_zero_of_mem_strip (Finset.mem_filter.1 hq).2 hz₁ hz₂ hi)
  · unfold boxPhase
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    exact sub_eq_norm_mul_exp_factorPhase i q z


/-- The real part of the complex coordinate is the square of the norm less one. -/
theorem pageCoord_re (x : EuclideanSpace ℝ (Fin 3)) : (pageCoord x).re = ‖x‖ ^ 2 - 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The term of one letter in the phase of the correction: an angular cut-off around the
angle `θc`, times a cut-off around the box of the slots `i` and `i + 1` in the `V`-plane, times
the total phase of the resting strands less a half turn. -/
def corrTerm (n i : ℕ) (θc c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition
      (((x 0 * Real.cos θc + x 1 * Real.sin θc) / √(x 0 ^ 2 + x 1 ^ 2) - c₀) / (c₁ - c₀)) *
    (stripCut (((n : ℝ) - i - 1) ^ 2 - 5 / 4) (((n : ℝ) - i) ^ 2 - 3 / 4) (pageCoord x).re *
      stripCut (-(5 / 4)) (5 / 4) (pageCoord x).im) *
    (boxPhase n i (pageCoord x) - Real.pi)

/-- The term of one letter is a smooth function on space. -/
theorem contDiff_corrTerm {i : ℕ} (hi : i + 2 ≤ n) (θc c₀ c₁ : ℝ) :
    ContDiff ℝ ∞ (corrTerm n i θc c₀ c₁) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x k :=
    fun k => contDiff_euclidean.1 contDiff_id k
  have hre : ContDiff ℝ ∞ fun x => (pageCoord x).re :=
    Complex.reCLM.contDiff.comp contDiff_pageCoord
  have him : ContDiff ℝ ∞ fun x => (pageCoord x).im :=
    Complex.imCLM.contDiff.comp contDiff_pageCoord
  have hrad : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hi' : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  refine contDiff_of_contDiffOn_of_eq_zero
    (U := {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ ((n : ℝ) - i - 1) ^ 2 - 3 / 2 < (pageCoord x).re ∧
      (pageCoord x).re < ((n : ℝ) - i) ^ 2 - 1 / 2})
    (K := {x | ((n : ℝ) - i - 1) ^ 2 - 5 / 4 ≤ (pageCoord x).re ∧
      (pageCoord x).re ≤ ((n : ℝ) - i) ^ 2 - 3 / 4 ∧ -(5 / 4) ≤ (pageCoord x).im ∧
      (pageCoord x).im ≤ 5 / 4}) ?_ ?_ ?_ ?_ ?_
  · exact (isOpen_lt continuous_const hrad.continuous).inter
      ((isOpen_lt continuous_const hre.continuous).inter
        (isOpen_lt hre.continuous continuous_const))
  · exact (isClosed_le continuous_const hre.continuous).inter
      ((isClosed_le hre.continuous continuous_const).inter
        ((isClosed_le continuous_const him.continuous).inter
          (isClosed_le him.continuous continuous_const)))
  · rintro x ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, by linarith, by linarith⟩
    have e₁ : (pageCoord x).re = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 := rfl
    have e₂ : (pageCoord x).im = -2 * x 2 := rfl
    rw [e₁] at h₁
    rw [e₂] at h₃ h₄
    nlinarith
  · intro x hx
    have hx0 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hx.1.ne'
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
        ((x 0 * Real.cos θc + x 1 * Real.sin θc) / √(x 0 ^ 2 + x 1 ^ 2) - c₀) / (c₁ - c₀)) x :=
      (((((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)).contDiffAt.div
        (hrad.contDiffAt.sqrt hx0) (Real.sqrt_ne_zero'.2 hx.1)).sub contDiffAt_const).div_const _
    have h2 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
        boxPhase n i (pageCoord x) - Real.pi) x :=
      (((contDiffOn_boxPhase hi).contDiffAt
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds hx.2)).comp x
        contDiff_pageCoord.contDiffAt).sub contDiffAt_const
    exact (((Real.smoothTransition.contDiff.contDiffAt.comp x h1).mul
      ((((contDiff_stripCut _ _).comp hre).mul ((contDiff_stripCut _ _).comp him)).contDiffAt)).mul
      h2).contDiffWithinAt
  · intro x hx
    have hx' : (pageCoord x).re ≤ ((n : ℝ) - i - 1) ^ 2 - 5 / 4 ∨
        ((n : ℝ) - i) ^ 2 - 3 / 4 ≤ (pageCoord x).re ∨ (pageCoord x).im ≤ -(5 / 4) ∨
        5 / 4 ≤ (pageCoord x).im := by
      by_contra hcon
      rw [not_or, not_or, not_or, not_le, not_le, not_le, not_le] at hcon
      exact hx ⟨hcon.1.le, hcon.2.1.le, hcon.2.2.1.le, hcon.2.2.2.le⟩
    unfold corrTerm
    rcases hx' with h | h | h | h
    · rw [stripCut_eq_zero_of_le h]
      ring
    · rw [stripCut_eq_zero_of_ge h]
      ring
    · rw [stripCut_eq_zero_of_le h]
      ring
    · rw [stripCut_eq_zero_of_ge h]
      ring

/-- The term of one letter vanishes outside the ball of radius `n + 1`. -/
theorem corrTerm_eq_zero_of_le_norm {i : ℕ} (hi : i + 2 ≤ n) (θc c₀ c₁ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (n : ℝ) + 1 ≤ ‖x‖) : corrTerm n i θc c₀ c₁ x = 0 := by
  have hi' : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h : ((n : ℝ) - i) ^ 2 - 3 / 4 ≤ (pageCoord x).re := by
    rw [pageCoord_re]
    nlinarith
  unfold corrTerm
  rw [stripCut_eq_zero_of_ge h]
  ring

/-- The horizontal direction of a point off the axis makes the angle `θ - θc` with that of `θc`. -/
theorem cyl_direction {p : ℝ × ℝ} (hp : 0 < p.1) (θ θc : ℝ) :
    (cyl p θ 0 * Real.cos θc + cyl p θ 1 * Real.sin θc) / √(cyl p θ 0 ^ 2 + cyl p θ 1 ^ 2) =
      Real.cos (θ - θc) := by
  rw [cyl_apply_zero, cyl_apply_one, Real.cos_sub]
  have h : (p.1 * Real.cos θ) ^ 2 + (p.1 * Real.sin θ) ^ 2 = p.1 ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [h, Real.sqrt_sq hp.le]
  field_simp

/-- The term of one letter vanishes at the angles far from its own. -/
theorem corrTerm_cyl_of_cos_le {i : ℕ} {θ θc c₀ c₁ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1)
    (h01 : c₀ < c₁) (h : Real.cos (θ - θc) ≤ c₀) : corrTerm n i θc c₀ c₁ (cyl p θ) = 0 := by
  unfold corrTerm
  rw [cyl_direction hp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- On the box of its slots, near its own angle, the term of a letter is the phase less `π`. -/
theorem corrTerm_cyl_of_le_cos {i : ℕ} {θ θc c₀ c₁ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1)
    (h01 : c₀ < c₁) (h : c₁ ≤ Real.cos (θ - θc))
    (h₁ : ((n : ℝ) - i - 1) ^ 2 - 1 ≤ (pageMap p).re)
    (h₂ : (pageMap p).re ≤ ((n : ℝ) - i) ^ 2 - 1) (h₃ : |(pageMap p).im| ≤ 1) :
    corrTerm n i θc c₀ c₁ (cyl p θ) = boxPhase n i (pageMap p) - Real.pi := by
  unfold corrTerm
  rw [cyl_direction hp, pageCoord_cyl, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)),
    stripCut_eq_one (by linarith) (by linarith),
    stripCut_eq_one (by linarith [(abs_le.1 h₃).1]) (by linarith [(abs_le.1 h₃).2])]
  ring


/-- The cosine of an angle of absolute value at most `a ≤ π` is at least `cos a`. -/
theorem cos_le_cos_of_abs_le_of_le_pi {a φ : ℝ} (ha : a ≤ Real.pi) (h : |φ| ≤ a) :
    Real.cos a ≤ Real.cos φ := by
  rw [← Real.cos_abs φ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) ha h

/-- An angle in the interval of the letter `j`, of `ℓ` letters, is far from the other middles. -/
theorem cos_letter_le {ℓ j j' : ℕ} (hj : j < ℓ) (hj' : j' < ℓ) (hne : j' ≠ j) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Real.cos (2 * Real.pi * ((j + s) / ℓ) - 2 * Real.pi * ((j' + 1 / 2) / ℓ)) ≤
      Real.cos (Real.pi / ℓ) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hπ : 0 < Real.pi / ℓ := div_pos Real.pi_pos hℓ
  have e : 2 * Real.pi * ((j + s) / ℓ) - 2 * Real.pi * ((j' + 1 / 2) / ℓ) =
      Real.pi / ℓ * (2 * ((j : ℝ) - j' + s) - 1) := by
    field_simp
    ring
  have hjℓ : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast hj
  have hj'ℓ : (j' : ℝ) + 1 ≤ ℓ := by exact_mod_cast hj'
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj'0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg j'
  have key : 1 ≤ |2 * ((j : ℝ) - j' + s) - 1| ∧ |2 * ((j : ℝ) - j' + s) - 1| ≤ 2 * ℓ - 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      constructor <;> linarith
    · have h' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      constructor <;> linarith
  rw [e]
  refine cos_le_cos_of_le_abs hπ.le ?_ ?_
  · rw [abs_mul, abs_of_pos hπ]
    nlinarith [key.1]
  · rw [abs_mul, abs_of_pos hπ]
    have e2 : 2 * Real.pi - Real.pi / ℓ = Real.pi / ℓ * (2 * ℓ - 1) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left key.2 hπ.le

/-- The box property of a correction `E` for the word `w`: in the middle of every letter, on the
part of the page between the two slots of the letter, the product of `E` with the factors of the
strands that the letter does not move is a negative real number. -/
def IsCorrection (w : List (Fin (n - 1) × Bool)) (E : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ (j : Fin w.length) (s : ℝ), Real.smoothTransition s ∈ Icc (1 / 4 : ℝ) (3 / 4) →
    ∀ p : ℝ × ℝ, 0 < p.1 →
      ((n : ℝ) - (w.get j).1 - 1) ^ 2 - 1 ≤ (pageMap p).re →
      (pageMap p).re ≤ ((n : ℝ) - (w.get j).1) ^ 2 - 1 → |(pageMap p).im| ≤ 1 →
      ∃ ρ : ℝ, 0 < ρ ∧
        E (cyl p (2 * Real.pi * ((j + s) / w.length))) *
          ∏ q ∈ Finset.univ.filter fun q : Fin n =>
              q.val ≠ (w.get j).1.val ∧ q.val ≠ (w.get j).1.val + 1,
            (pageMap p - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)) = -(ρ : ℂ)

/-- **A correction exists.**  For every braid word there is a smooth function on `ℝ³` with values
of modulus one, equal to `1` far away, which has the box property `IsCorrection` of the word. -/
theorem exists_contDiff_isCorrection (w : List (Fin (n - 1) × Bool)) :
    ∃ E : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ E ∧ (∀ x, ‖E x‖ = 1) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → E x = 1) ∧ IsCorrection w E := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_margin_smoothTransition
  have hi : ∀ j : Fin w.length, (w.get j).1.val + 2 ≤ n := fun j => by
    have := (w.get j).1.isLt
    omega
  have hΦc : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      ∑ j : Fin w.length, corrTerm n (w.get j).1.val (2 * Real.pi * ((j + 1 / 2) / w.length))
        (Real.cos (Real.pi / w.length)) (Real.cos (Real.pi * (1 - 2 * δ) / w.length)) x :=
    ContDiff.sum fun j _ => contDiff_corrTerm (hi j) _ _ _
  refine ⟨fun x => Complex.exp (((-∑ j : Fin w.length,
    corrTerm n (w.get j).1.val (2 * Real.pi * ((j + 1 / 2) / w.length))
      (Real.cos (Real.pi / w.length)) (Real.cos (Real.pi * (1 - 2 * δ) / w.length)) x : ℝ) : ℂ) *
        Complex.I), ?_, ?_, ⟨(n : ℝ) + 1, ?_⟩, ?_⟩
  · exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp hΦc.neg).mul contDiff_const)
  · intro x
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x hx
    have h0 : ∑ j : Fin w.length,
        corrTerm n (w.get j).1.val (2 * Real.pi * ((j + 1 / 2) / w.length))
          (Real.cos (Real.pi / w.length)) (Real.cos (Real.pi * (1 - 2 * δ) / w.length)) x = 0 :=
      Finset.sum_eq_zero fun j _ => corrTerm_eq_zero_of_le_norm (hi j) _ _ _ hx
    simp only [h0, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · intro j s hs p hp h₁ h₂ h₃
    obtain ⟨hs₁, hs₂⟩ := hδ s hs
    have hℓ : (1 : ℝ) ≤ w.length := by exact_mod_cast j.pos
    have hπℓ : Real.pi / w.length ≤ Real.pi := div_le_self Real.pi_pos.le hℓ
    have hlt : Real.pi * (1 - 2 * δ) / w.length < Real.pi / w.length := by
      refine div_lt_div_of_pos_right ?_ (by linarith)
      nlinarith [Real.pi_pos]
    have h01 : Real.cos (Real.pi / w.length) < Real.cos (Real.pi * (1 - 2 * δ) / w.length) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)) hπℓ hlt
    have hsum : ∑ j' : Fin w.length,
        corrTerm n (w.get j').1.val (2 * Real.pi * ((j' + 1 / 2) / w.length))
          (Real.cos (Real.pi / w.length)) (Real.cos (Real.pi * (1 - 2 * δ) / w.length))
          (cyl p (2 * Real.pi * ((j + s) / w.length))) =
        boxPhase n (w.get j).1.val (pageMap p) - Real.pi := by
      rw [Finset.sum_eq_single j]
      · refine corrTerm_cyl_of_le_cos hp h01 ?_ h₁ h₂ h₃
        refine cos_le_cos_of_abs_le_of_le_pi (hlt.le.trans hπℓ) ?_
        have e : 2 * Real.pi * ((j + s) / w.length) - 2 * Real.pi * ((j + 1 / 2) / w.length) =
            Real.pi * (2 * s - 1) / w.length := by
          field_simp
          ring
        rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < w.length), abs_mul,
          abs_of_pos Real.pi_pos]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
        rw [abs_le]
        constructor <;> linarith
      · intro j' _ hj'
        refine corrTerm_cyl_of_cos_le hp h01 ?_
        exact cos_letter_le j.isLt j'.isLt (fun h => hj' (Fin.ext h)) (by linarith) (by linarith)
      · intro h
        exact absurd (Finset.mem_univ j) h
    obtain ⟨ρ, hρ, hprod⟩ := exists_prod_eq_mul_exp_boxPhase (n := n) (i := (w.get j).1.val)
      (z := pageMap p) (by linarith) (by linarith) (hi j)
    refine ⟨ρ, hρ, ?_⟩
    rw [hprod]
    simp only [hsum]
    rw [mul_left_comm, ← Complex.exp_add]
    have e : ((-(boxPhase n (w.get j).1.val (pageMap p) - Real.pi) : ℝ) : ℂ) * Complex.I +
        ((boxPhase n (w.get j).1.val (pageMap p) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]
    ring

end ClosedBraid

end Braid
