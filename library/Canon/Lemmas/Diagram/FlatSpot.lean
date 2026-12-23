/-
Every plane diagram is plane isotopic to a diagram with a straight spot.
-/
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Diagram.RegularHomotopy
import Canon.Lemmas.Diagram.Kink

/-!
# Straight spots of plane diagrams

Every plane diagram can be moved by an isotopy of the plane to a diagram one of whose circles
runs, for the parameters near some parameter `l₀`, along a straight line at constant speed,
through a point that the diagram passes only once.  The isotopy comes from the family of curves
that moves a short arc of the circle linearly onto its tangent line, cut off by a plateau
function; the family stays a family of diagrams because the arc is short and no other point of
the diagram is near.  The crossings do not change.

## Main definitions

* `Diagram.PlaneDiagram.AgreesAtCrossings`: two diagrams with the same crossings.

## Main results

* `Diagram.PlaneDiagram.exists_forall_dist_lt_imp`: a point of a diagram that is passed only once
  is isolated from the rest of the diagram.
* `Diagram.PlaneDiagram.exists_numberedIsotopic_flat_at`: the straight spot at a given parameter.
* `Diagram.PlaneDiagram.exists_numberedIsotopic_flat`: a straight spot.
-/

open scoped ContDiff Topology Manifold
open Set Filter

namespace Diagram

section FlatSpot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mean value inequality around a constant velocity.**  If the velocity of a curve `f` stays
within `C` of the vector `v` on a convex set of parameters, then the chord of `f` between two
parameters `x`, `y` of this set differs from `(y - x) • v` by at most `C * |y - x|`. -/
theorem norm_sub_sub_smul_le {f : ℝ → E} (hf : Differentiable ℝ f) {v : E} {C : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hC : ∀ x ∈ s, ‖deriv f x - v‖ ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - (y - x) • v‖ ≤ C * |y - x| := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun t => f t - t • v) (deriv f t - v) s t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact ((hf t).hasDerivAt.sub h1).hasDerivWithinAt
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd hC hx hy
  have e : f y - y • v - (f x - x • v) = f y - f x - (y - x) • v := by
    rw [sub_smul]
    abel
  rw [← e, ← Real.norm_eq_abs]
  exact h

/-- The plateau function of size `ε`: the smooth function `y ↦ smoothTransition (2 - y² / ε²)`,
equal to `1` for `|y| ≤ ε` and to `0` for `2 ε² ≤ y²`. -/
noncomputable def flatBump (ε y : ℝ) : ℝ := Real.smoothTransition (2 - y ^ 2 / ε ^ 2)

/-- The plateau function is smooth. -/
theorem contDiff_flatBump (ε : ℝ) : ContDiff ℝ ∞ (flatBump ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))

/-- The plateau function is `1` on the plateau `y² ≤ ε²`. -/
theorem flatBump_of_sq_le {ε y : ℝ} (hε : 0 < ε) (h : y ^ 2 ≤ ε ^ 2) : flatBump ε y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : y ^ 2 / ε ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h
  linarith

/-- The plateau function vanishes where `2 ε² ≤ y²`. -/
theorem flatBump_of_le_sq {ε y : ℝ} (hε : 0 < ε) (h : 2 * ε ^ 2 ≤ y ^ 2) : flatBump ε y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ y ^ 2 / ε ^ 2 := (le_div_iff₀ (by positivity)).2 h
  linarith

/-- The plateau function is nowhere negative. -/
theorem flatBump_nonneg (ε y : ℝ) : 0 ≤ flatBump ε y := Real.smoothTransition.nonneg _

/-- The plateau function is at most `1`. -/
theorem flatBump_le_one (ε y : ℝ) : flatBump ε y ≤ 1 := Real.smoothTransition.le_one _

/-- The derivative of the plateau function. -/
theorem hasDerivAt_flatBump (ε y : ℝ) :
    HasDerivAt (flatBump ε)
      (deriv Real.smoothTransition (2 - y ^ 2 / ε ^ 2) * -(2 * y / ε ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2 / ε ^ 2) (-(2 * y / ε ^ 2)) y := by
    have h2 := ((hasDerivAt_pow 2 y).div_const (ε ^ 2)).const_sub 2
    simpa using h2
  exact (Real.hasDerivAt_smoothTransition _).comp y h1

/-- The derivative of the plateau function at `y`, times `y`, is at most `60` in absolute value,
whatever the size of the plateau. -/
theorem abs_deriv_flatBump_mul_le {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |deriv (flatBump ε) y| * |y| ≤ 60 := by
  rw [(hasDerivAt_flatBump ε y).deriv, abs_mul, abs_neg,
    abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
  have hε2 : 0 < ε ^ 2 := by positivity
  have e : |2 * y / ε ^ 2| * |y| = 2 * (y ^ 2 / ε ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos hε2, abs_of_pos (two_pos : (0:ℝ) < 2),
      show 2 * |y| / ε ^ 2 * |y| = 2 * (|y| * |y|) / ε ^ 2 by ring, abs_mul_abs_self]
    ring
  rw [mul_assoc, e]
  rcases le_or_gt 2 (y ^ 2 / ε ^ 2) with h | h
  · rw [Real.deriv_smoothTransition_of_nonpos (by linarith)]
    norm_num
  · have h0 : 0 ≤ y ^ 2 / ε ^ 2 := by positivity
    have h1 := Real.deriv_smoothTransition_le (2 - y ^ 2 / ε ^ 2)
    have h2 := Real.deriv_smoothTransition_nonneg (2 - y ^ 2 / ε ^ 2)
    nlinarith

/-- The displacement that flattens a curve `γ` near the parameter `0`: the plateau function of
size `ε` times the difference between the line `y ↦ p + y • v` and the curve. -/
noncomputable def flatShift (γ : ℝ → E) (p v : E) (ε y : ℝ) : E :=
  flatBump ε y • (p + y • v - γ y)

/-- The displacement that flattens a smooth curve is smooth. -/
theorem contDiff_flatShift {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (p v : E) (ε : ℝ) :
    ContDiff ℝ ∞ (flatShift γ p v ε) :=
  (contDiff_flatBump ε).smul ((contDiff_const.add (contDiff_id.smul contDiff_const)).sub hγ)

/-- The flattening displacement vanishes where `2 ε² ≤ y²`. -/
theorem flatShift_of_le_sq (γ : ℝ → E) (p v : E) {ε y : ℝ} (hε : 0 < ε)
    (h : 2 * ε ^ 2 ≤ y ^ 2) : flatShift γ p v ε y = 0 := by
  rw [flatShift, flatBump_of_le_sq hε h, zero_smul]

/-- On the plateau `y² ≤ ε²` the flattening displacement moves the curve onto the line. -/
theorem add_flatShift_of_sq_le (γ : ℝ → E) (p v : E) {ε y : ℝ} (hε : 0 < ε)
    (h : y ^ 2 ≤ ε ^ 2) : γ y + flatShift γ p v ε y = p + y • v := by
  rw [flatShift, flatBump_of_sq_le hε h, one_smul]
  abel

/-- The derivative of the flattening displacement. -/
theorem hasDerivAt_flatShift {γ : ℝ → E} (hγ : Differentiable ℝ γ) (p v : E) (ε y : ℝ) :
    HasDerivAt (flatShift γ p v ε)
      (flatBump ε y • (v - deriv γ y) + deriv (flatBump ε) y • (p + y • v - γ y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v - γ t) (v - deriv γ y) y := by
    have h2 : HasDerivAt (fun t : ℝ => t • v) v y := by
      simpa using (hasDerivAt_id y).smul_const v
    exact (h2.const_add p).sub (hγ y).hasDerivAt
  exact ((contDiff_flatBump ε).differentiable (by simp) y).hasDerivAt.smul h1

/-- The curve `γ` partly flattened: the point of parameter `y` is moved by `a` times the
flattening displacement.  For `a = 0` this is `γ`, for `a = 1` it is the line `y ↦ p + y • v` on
the plateau `|y| ≤ ε`, and for all `a` it is `γ` where `2 ε² ≤ y²`. -/
noncomputable def flattened (γ : ℝ → E) (p v : E) (ε a y : ℝ) : E := γ y + a • flatShift γ p v ε y

/-- The partly flattened curve is the curve itself where `2 ε² ≤ y²`. -/
theorem flattened_of_le_sq (γ : ℝ → E) (p v : E) {ε : ℝ} (a : ℝ) {y : ℝ} (hε : 0 < ε)
    (h : 2 * ε ^ 2 ≤ y ^ 2) : flattened γ p v ε a y = γ y := by
  rw [flattened, flatShift_of_le_sq γ p v hε h, smul_zero, add_zero]

/-- The partly flattened curve agrees with the curve near every parameter with `2 ε² < y²`. -/
theorem flattened_eventuallyEq (γ : ℝ → E) (p v : E) {ε : ℝ} (a : ℝ) {y : ℝ} (hε : 0 < ε)
    (h : 2 * ε ^ 2 < y ^ 2) : flattened γ p v ε a =ᶠ[𝓝 y] γ := by
  have hopen : IsOpen {z : ℝ | 2 * ε ^ 2 < z ^ 2} :=
    isOpen_lt continuous_const (continuous_pow 2)
  filter_upwards [hopen.mem_nhds h] with z hz
  exact flattened_of_le_sq γ p v a hε (le_of_lt hz)

/-- The fully flattened curve is the line on the plateau. -/
theorem flattened_one_of_sq_le (γ : ℝ → E) (p v : E) {ε y : ℝ} (hε : 0 < ε) (h : y ^ 2 ≤ ε ^ 2) :
    flattened γ p v ε 1 y = p + y • v := by
  rw [flattened, one_smul, add_flatShift_of_sq_le γ p v hε h]

/-- The partly flattened curve passes through `p` at the parameter `0` if the curve does. -/
theorem flattened_zero {γ : ℝ → E} {p : E} (h0 : γ 0 = p) (v : E) (ε a : ℝ) :
    flattened γ p v ε a 0 = p := by
  simp [flattened, flatShift, h0]

/-- The partly flattened curve is differentiable. -/
theorem differentiable_flattened {γ : ℝ → E} (hγ : Differentiable ℝ γ) (p v : E) (ε a : ℝ) :
    Differentiable ℝ (flattened γ p v ε a) := fun y =>
  ((hγ y).hasDerivAt.add ((hasDerivAt_flatShift hγ p v ε y).const_smul a)).differentiableAt

/-- **The velocity of the partly flattened curve.**  If the velocity of `γ` stays within `C` of
`v` for the parameters `|y| ≤ η` and `γ 0 = p`, then for `0 ≤ a ≤ 1` the velocity of the partly
flattened curve stays within `61 * C` of `v` for these parameters, whatever the size of the
plateau. -/
theorem norm_deriv_flattened_sub_le {γ : ℝ → E} (hγ : Differentiable ℝ γ) {p v : E} (h0 : γ 0 = p)
    {C η : ℝ} (hC : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {y : ℝ} (hy : |y| ≤ η) : ‖deriv (flattened γ p v ε a) y - v‖ ≤ 61 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y hy)
  have hd : deriv (flattened γ p v ε a) y = deriv γ y + a • (flatBump ε y • (v - deriv γ y) +
      deriv (flatBump ε) y • (p + y • v - γ y)) :=
    ((hγ y).hasDerivAt.add ((hasDerivAt_flatShift hγ p v ε y).const_smul a)).deriv
  have hR : ‖p + y • v - γ y‖ ≤ C * |y| := by
    have hs : Convex ℝ (Icc (-η) η) := convex_Icc _ _
    have hη : 0 ≤ η := (abs_nonneg y).trans hy
    have h := norm_sub_sub_smul_le hγ hs (fun x hx => hC x (abs_le.2 hx))
      (x := 0) (y := y) ⟨by linarith, hη⟩ (abs_le.1 hy)
    rw [sub_zero, h0] at h
    have e1 : p + y • v - γ y = -(γ y - p - y • v) := by abel
    rw [e1, norm_neg]
    exact h
  have e : deriv (flattened γ p v ε a) y - v = (1 - a * flatBump ε y) • (deriv γ y - v) +
      (a * deriv (flatBump ε) y) • (p + y • v - γ y) := by
    rw [hd]
    module
  have hb0 := flatBump_nonneg ε y
  have hb1 := flatBump_le_one ε y
  have h1 : ‖(1 - a * flatBump ε y) • (deriv γ y - v)‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    have := hC y hy
    have h2 : 1 - a * flatBump ε y ≤ 1 := by nlinarith
    have h3 : 0 ≤ 1 - a * flatBump ε y := by nlinarith
    nlinarith [norm_nonneg (deriv γ y - v)]
  have h2 : ‖(a * deriv (flatBump ε) y) • (p + y • v - γ y)‖ ≤ 60 * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha0]
    have h3 := abs_deriv_flatBump_mul_le hε y
    have h4 : |deriv (flatBump ε) y| * ‖p + y • v - γ y‖ ≤ 60 * C := by
      calc |deriv (flatBump ε) y| * ‖p + y • v - γ y‖
          ≤ |deriv (flatBump ε) y| * (C * |y|) := by gcongr
        _ = C * (|deriv (flatBump ε) y| * |y|) := by ring
        _ ≤ C * 60 := by gcongr
        _ = 60 * C := by ring
    have h5 : 0 ≤ |deriv (flatBump ε) y| * ‖p + y • v - γ y‖ := by positivity
    nlinarith
  rw [e]
  calc ‖(1 - a * flatBump ε y) • (deriv γ y - v) +
        (a * deriv (flatBump ε) y) • (p + y • v - γ y)‖
      ≤ ‖(1 - a * flatBump ε y) • (deriv γ y - v)‖ +
        ‖(a * deriv (flatBump ε) y) • (p + y • v - γ y)‖ := norm_add_le _ _
    _ ≤ C + 60 * C := add_le_add h1 h2
    _ = 61 * C := by ring

/-- The partly flattened curve has no stationary point on the window `|y| ≤ η`, provided the
velocity of `γ` stays within `C` of `v` there and `61 * C < ‖v‖`. -/
theorem deriv_flattened_ne_zero {γ : ℝ → E} (hγ : Differentiable ℝ γ) {p v : E} (h0 : γ 0 = p)
    {C η : ℝ} (hC : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C) (hv : 61 * C < ‖v‖) {ε a : ℝ}
    (hε : 0 < ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {y : ℝ} (hy : |y| ≤ η) :
    deriv (flattened γ p v ε a) y ≠ 0 := by
  intro h
  have h1 := norm_deriv_flattened_sub_le hγ h0 hC hε ha0 ha1 hy
  rw [h, zero_sub, norm_neg] at h1
  linarith

/-- The chords of the partly flattened curve on the window `|y| ≤ η` differ from the chords of
the line with velocity `v` by at most `61 * C` times their length of parameter. -/
theorem norm_flattened_sub_sub_le {γ : ℝ → E} (hγ : Differentiable ℝ γ) {p v : E} (h0 : γ 0 = p)
    {C η : ℝ} (hC : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {x y : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η) :
    ‖flattened γ p v ε a y - flattened γ p v ε a x - (y - x) • v‖ ≤ 61 * C * |y - x| :=
  norm_sub_sub_smul_le (differentiable_flattened hγ p v ε a) (convex_Icc (-η) η)
    (fun _ hz => norm_deriv_flattened_sub_le hγ h0 hC hε ha0 ha1 (abs_le.2 hz)) (abs_le.1 hx)
    (abs_le.1 hy)

/-- The partly flattened curve is injective on the window `|y| ≤ η`. -/
theorem eq_of_flattened_eq {γ : ℝ → E} (hγ : Differentiable ℝ γ) {p v : E} (h0 : γ 0 = p)
    {C η : ℝ} (hC : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C) (hv : 61 * C < ‖v‖) {ε a : ℝ}
    (hε : 0 < ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x y : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η)
    (h : flattened γ p v ε a x = flattened γ p v ε a y) : x = y := by
  have h1 := norm_flattened_sub_sub_le hγ h0 hC hε ha0 ha1 hx hy
  rw [h, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at h1
  by_contra hne
  have h2 : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith

/-- On the window `|y| ≤ η` the partly flattened curve stays within `(‖v‖ + 61 * C) * |y|` of
the point `p`. -/
theorem norm_flattened_sub_le {γ : ℝ → E} (hγ : Differentiable ℝ γ) {p v : E} (h0 : γ 0 = p)
    {C η : ℝ} (hC : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {y : ℝ} (hy : |y| ≤ η) :
    ‖flattened γ p v ε a y - p‖ ≤ (‖v‖ + 61 * C) * |y| := by
  have hη : 0 ≤ η := (abs_nonneg y).trans hy
  have h1 := norm_flattened_sub_sub_le hγ h0 hC hε ha0 ha1 (x := 0) (by simpa using hη) hy
  rw [flattened_zero h0, sub_zero] at h1
  have h2 : flattened γ p v ε a y - p = (flattened γ p v ε a y - p - y • v) + y • v := by abel
  rw [h2]
  calc ‖flattened γ p v ε a y - p - y • v + y • v‖
      ≤ ‖flattened γ p v ε a y - p - y • v‖ + ‖y • v‖ := norm_add_le _ _
    _ ≤ 61 * C * |y| + |y| * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add h1 le_rfl
    _ = (‖v‖ + 61 * C) * |y| := by ring

end FlatSpot

namespace PlaneDiagram

variable {n : ℕ}

/-- **A point passed once is isolated from the rest of the diagram.**  If the point of parameter
`l` of the `i`-th circle of a plane diagram is passed only once, then for every `η > 0` the points
of the diagram close to it are points of the `i`-th circle whose parameters are within `η` of `l`,
up to multiples of `2π`. -/
theorem exists_forall_dist_lt_imp (D : PlaneDiagram n) {i : Fin n} {l : ℝ}
    (hl : ∀ j t, D j t = D i l → SameParam j i t l) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ j t, dist (D j t) (D i l) < r →
      j = i ∧ ∃ m : ℤ, |t - l - m * (2 * Real.pi)| < η := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set K : Set (Fin n × ℝ) :=
    {x | x.2 ∈ Icc (l - Real.pi) (l + Real.pi) ∧ (x.1 = i → η ≤ |x.2 - l|)} with hK
  have hKc : IsCompact K := by
    have h1 : IsCompact ((Set.univ : Set (Fin n)) ×ˢ Icc (l - Real.pi) (l + Real.pi)) :=
      isCompact_univ.prod isCompact_Icc
    have h2 : IsClosed {x : Fin n × ℝ | x.1 ≠ i} :=
      (isClosed_discrete ({i}ᶜ : Set (Fin n))).preimage continuous_fst
    have h3 : IsClosed {x : Fin n × ℝ | η ≤ |x.2 - l|} :=
      isClosed_le continuous_const (continuous_abs.comp (continuous_snd.sub continuous_const))
    have h4 : K = ((Set.univ : Set (Fin n)) ×ˢ Icc (l - Real.pi) (l + Real.pi)) ∩
        ({x : Fin n × ℝ | x.1 ≠ i} ∪ {x : Fin n × ℝ | η ≤ |x.2 - l|}) := by
      ext x
      simp only [hK, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h5, h6⟩
        refine ⟨h5, ?_⟩
        by_cases h7 : x.1 = i
        · exact Or.inr (h6 h7)
        · exact Or.inl h7
      · rintro ⟨h5, h6 | h6⟩
        · exact ⟨h5, fun h7 => absurd h7 h6⟩
        · exact ⟨h5, fun _ => h6⟩
    rw [h4]
    exact h1.inter_right (h2.union h3)
  have hcont : Continuous fun x : Fin n × ℝ => dist (D x.1 x.2) (D i l) := by
    refine Continuous.dist ?_ continuous_const
    exact continuous_prod_of_discrete_left.2 fun j => (D.contDiff j).continuous
  have hpos : ∀ x ∈ K, 0 < dist (D x.1 x.2) (D i l) := by
    rintro ⟨j, t⟩ ⟨ht, hjt⟩
    rw [dist_pos]
    intro h
    obtain ⟨rfl, k, hk⟩ := hl j t h
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      have h2 : |t - l| ≤ Real.pi := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2
      nlinarith
    have h3 := hjt rfl
    rw [hk, hk0] at h3
    simp at h3
    linarith
  have hr : ∃ r > 0, ∀ x ∈ K, r ≤ dist (D x.1 x.2) (D i l) := by
    rcases K.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun x hx => by rw [hempty] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hpos x₀ hx₀, fun x hx => hmin hx⟩
  obtain ⟨r, hr0, hr⟩ := hr
  refine ⟨r, hr0, fun j t hlt => ?_⟩
  obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi (t - l)
  have hD : D j (t - m * (2 * Real.pi)) = D j t := by
    have h2 := ((D.periodic j).int_mul m) (t - m * (2 * Real.pi))
    rw [sub_add_cancel] at h2
    exact h2.symm
  have hx : ((j, t - m * (2 * Real.pi)) : Fin n × ℝ) ∉ K := by
    intro hx
    have h1 := hr _ hx
    rw [hD] at h1
    linarith
  have hmem : t - m * (2 * Real.pi) ∈ Icc (l - Real.pi) (l + Real.pi) := by
    rw [abs_le] at hm
    exact ⟨by linarith, by linarith⟩
  have hx' : ¬ (j = i → η ≤ |t - m * (2 * Real.pi) - l|) := fun h => hx ⟨hmem, h⟩
  rw [Classical.not_imp] at hx'
  refine ⟨hx'.1, m, ?_⟩
  rw [show t - l - m * (2 * Real.pi) = t - m * (2 * Real.pi) - l by ring]
  exact not_le.1 hx'.2

/-- The diagrams `D` and `D'` **agree at their crossings**: they have the same crossings with the
same overcrossings, and the same curves near them. -/
structure AgreesAtCrossings (D D' : PlaneDiagram n) : Prop where
  eq_iff : ∀ i j s t, ¬ SameParam i j s t → (D' i s = D' j t ↔ D i s = D j t)
  eventuallyEq : ∀ i j s t, ¬ SameParam i j s t → D i s = D j t → D' i =ᶠ[𝓝 s] D i
  isOver_iff : ∀ i s, D'.IsOver i s ↔ D.IsOver i s

/-- **A straight spot.**  A plane diagram that passes the point of parameter `l` of its `i`-th
circle only once is plane isotopic to a diagram whose `i`-th circle runs, for the parameters within
`d` of `l`, along its tangent there with constant velocity.  The other circles, this one off the
parameters within `ρ` of `l`, and the crossings stay. -/
theorem exists_numberedIsotopic_flat_at (D : PlaneDiagram n) {i : Fin n} {l : ℝ}
    (hl : ∀ j t, D j t = D i l → SameParam j i t l) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (D₀ : PlaneDiagram n) (d : ℝ), D.NumberedIsotopic D₀ ∧ 0 < d ∧
      (∀ t, |t - l| ≤ d → D₀ i t = D i l + (t - l) • deriv (D i) l) ∧
        (∀ j t, (j = i → ∀ m : ℤ, ρ ≤ |t - l - m * (2 * Real.pi)|) → D₀ j t = D j t) ∧
          D.AgreesAtCrossings D₀ := by
  classical
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨p, hp⟩ : ∃ p, p = D i l := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = deriv (D i) l := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := hv ▸ D.deriv_ne_zero i l
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- the circle in the chart at `l`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∀ y, γ y = D i (l + y) :=
    ⟨_, fun _ => rfl⟩
  have hγf : γ = fun y => D i (l + y) := funext hγ
  have hγs : ContDiff ℝ ∞ γ := by
    rw [hγf]
    exact (D.contDiff i).comp (contDiff_const.add contDiff_id)
  have hγd : Differentiable ℝ γ := hγs.differentiable (by simp)
  have hγ0 : γ 0 = p := by rw [hγ, add_zero, hp]
  have hγ' : ∀ y, deriv γ y = deriv (D i) (l + y) := fun y => by
    rw [hγf]
    exact deriv_comp_const_add (D i) l y
  have hγm : ∀ (t : ℝ) (m : ℤ), γ (t - l - m * (2 * Real.pi)) = D i t := fun t m => by
    rw [hγ, show l + (t - l - m * (2 * Real.pi)) = t - m * (2 * Real.pi) by ring]
    have h2 := ((D.periodic i).int_mul m) (t - m * (2 * Real.pi))
    rw [sub_add_cancel] at h2
    exact h2.symm
  -- the window in which the velocity is almost constant
  obtain ⟨C, hC⟩ : ∃ C, C = ‖v‖ / 100 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hC61 : 61 * C < ‖v‖ := by rw [hC]; linarith
  have hcont : ContinuousAt (deriv (D i)) l :=
    ((D.contDiff i).continuous_deriv (by simp)).continuousAt
  obtain ⟨η₀, hη₀, hη₀'⟩ : ∃ η₀ > 0, ∀ t, |t - l| < η₀ → ‖deriv (D i) t - v‖ < C := by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont C hC0
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := hδ' (x := t) (by rwa [Real.dist_eq])
    rwa [dist_eq_norm, ← hv] at h1
  obtain ⟨η, hηpos, hη1, hηη₀, hηρ⟩ : ∃ η > 0, η ≤ 1 ∧ η < η₀ ∧ η ≤ ρ :=
    ⟨min (min (η₀ / 2) 1) ρ, by positivity, (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith), min_le_right _ _⟩
  have hCγ : ∀ y, |y| ≤ η → ‖deriv γ y - v‖ ≤ C := fun y hy => by
    rw [hγ']
    exact (hη₀' (l + y) (by simpa using hy.trans_lt hηη₀)).le
  -- the point `p` is isolated from the rest of the diagram
  obtain ⟨r, hr, hiso⟩ := D.exists_forall_dist_lt_imp hl hηpos
  -- the size of the plateau
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, 2 * ε ≤ η ∧ (‖v‖ + 61 * C) * (2 * ε) < r := by
    have h2 : 0 < ‖v‖ + 61 * C := by positivity
    refine ⟨min (η / 2) (r / (4 * (‖v‖ + 61 * C))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (η / 2) (r / (4 * (‖v‖ + 61 * C)))]
    · have h1 := min_le_right (η / 2) (r / (4 * (‖v‖ + 61 * C)))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
  -- the displacement, made periodic
  have hWsupp : ∀ y, 1 ≤ |y| → flatShift γ p v ε y = 0 := fun y hy => by
    apply flatShift_of_le_sq γ p v hε
    have h1 : ε ≤ 1 / 2 := by linarith
    have h2 : 1 ≤ y ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    nlinarith
  obtain ⟨Δ, hΔs, hΔper, hΔev⟩ := RegularHomotopy.exists_periodic_of_eq_zero
    (Δ := fun q : ℝ × ℝ => flatShift γ p v ε (q.2 - l)) (a := l - 1) (b := l + 1)
    (T := 2 * Real.pi) ((contDiff_flatShift hγs p v ε).comp (contDiff_snd.sub contDiff_const))
    (by linarith) (by linarith) (fun u s hs => hWsupp _ (by
      by_contra h
      rw [not_le, abs_lt] at h
      exact hs ⟨by linarith [h.1], by linarith [h.2]⟩))
  obtain ⟨w, hw⟩ : ∃ w : ℝ → EuclideanSpace ℝ (Fin 2), ∀ t, w t = Δ (0, t) := ⟨_, fun _ => rfl⟩
  have hws : ContDiff ℝ ∞ w := by
    rw [funext hw]
    exact hΔs.comp (contDiff_const.prodMk contDiff_id)
  have hwper : Function.Periodic w (2 * Real.pi) := fun t => by rw [hw, hw, hΔper]
  have hwW : ∀ (t : ℝ) (m : ℤ), |t - l - m * (2 * Real.pi)| ≤ Real.pi + 1 / 2 →
      w t = flatShift γ p v ε (t - l - m * (2 * Real.pi)) := fun t m hm => by
    rw [abs_le] at hm
    rw [hw, hΔev 0 t (-m) ⟨by push_cast; linarith, by push_cast; linarith⟩]
    show flatShift γ p v ε (t + ((-m : ℤ) : ℝ) * (2 * Real.pi) - l) = _
    congr 1
    push_cast
    ring
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = Real.smoothTransition := ⟨_, rfl⟩
  have hσ0 : ∀ u, 0 ≤ σ u := fun u => hσ ▸ Real.smoothTransition.nonneg u
  have hσ1 : ∀ u, σ u ≤ 1 := fun u => hσ ▸ Real.smoothTransition.le_one u
  have hσs : ContDiff ℝ ∞ σ := hσ ▸ Real.smoothTransition.contDiff
  -- the family of curves
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      ∀ u j t, G u j t = D j t + σ u • (if j = i then w t else 0) := ⟨_, fun _ _ _ => rfl⟩
  have hGother : ∀ u j, j ≠ i → G u j = D j := fun u j hj => by
    funext t
    rw [hG, if_neg hj, smul_zero, add_zero]
  have hGchart : ∀ u (t : ℝ) (m : ℤ), |t - l - m * (2 * Real.pi)| ≤ Real.pi + 1 / 2 →
      G u i t = flattened γ p v ε (σ u) (t - l - m * (2 * Real.pi)) := fun u t m hm => by
    rw [hG, if_pos rfl, hwW t m hm, flattened, hγm]
  have hGper : ∀ u j, Function.Periodic (G u j) (2 * Real.pi) := fun u j t => by
    rw [hG, hG, D.periodic j t]
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj, hwper t]
    · rw [if_neg hj, if_neg hj]
  have hGs : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 j q.2 := fun j => by
    have hD : ContDiff ℝ ∞ fun q : ℝ × ℝ => D j q.2 := (D.contDiff j).comp contDiff_snd
    have hσq : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 := hσs.comp contDiff_fst
    by_cases hj : j = i
    · have e : (fun q : ℝ × ℝ => G q.1 j q.2) = fun q => D j q.2 + σ q.1 • w q.2 :=
        funext fun q => by rw [hG, if_pos hj]
      rw [e]
      exact hD.add (hσq.smul (hws.comp contDiff_snd))
    · have e : (fun q : ℝ × ℝ => G q.1 j q.2) = fun q => D j q.2 :=
        funext fun q => by rw [hGother _ j hj]
      rw [e]
      exact hD
  have hGsu : ∀ u j, ContDiff ℝ ∞ (G u j) := fun u j =>
    (hGs j).comp (contDiff_const.prodMk contDiff_id)
  -- the parameters at which the curve is moved
  have hGoff : ∀ u j t, ¬ (j = i ∧ ∃ m : ℤ, |t - l - m * (2 * Real.pi)| < 2 * ε) →
      G u j =ᶠ[𝓝 t] D j := by
    intro u j t hin
    by_cases hj : j = i
    · subst hj
      obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi (t - l)
      have hy : 2 * ε ≤ |t - l - m * (2 * Real.pi)| := by
        by_contra hlt
        exact hin ⟨rfl, m, not_le.1 hlt⟩
      have hy2 : 2 * ε ^ 2 < (t - l - m * (2 * Real.pi)) ^ 2 := by
        have h6 : (2 * ε) ^ 2 ≤ |t - l - m * (2 * Real.pi)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hy 2
        rw [sq_abs] at h6
        nlinarith
      have htend : Filter.Tendsto (fun t' : ℝ => t' - l - m * (2 * Real.pi)) (𝓝 t)
          (𝓝 (t - l - m * (2 * Real.pi))) :=
        ((continuous_id.sub continuous_const).sub continuous_const).tendsto t
      have hnear : ∀ᶠ t' in 𝓝 t, |t' - t| < 1 / 2 := by
        have h1 : Metric.ball t (1 / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (by norm_num)
        filter_upwards [h1] with t' ht'
        rwa [Metric.mem_ball, Real.dist_eq] at ht'
      filter_upwards [htend.eventually (flattened_eventuallyEq γ p v (σ u) hε hy2), hnear]
        with t' h1 h2
      have h3 : |t' - l - m * (2 * Real.pi)| ≤ Real.pi + 1 / 2 := by
        rw [abs_le] at hm ⊢
        rw [abs_lt] at h2
        constructor <;> linarith
      rw [hGchart u t' m h3, h1, hγm]
    · rw [hGother u j hj]
  have hGderiv : ∀ u j t, deriv (G u j) t ≠ 0 := by
    intro u j t
    by_cases hin : j = i ∧ ∃ m : ℤ, |t - l - m * (2 * Real.pi)| < 2 * ε
    · obtain ⟨rfl, m, hm⟩ := hin
      have hev : G u j =ᶠ[𝓝 t]
          fun t' => flattened γ p v ε (σ u) (t' - (l + m * (2 * Real.pi))) := by
        have h1 : Metric.ball t (1 / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (by norm_num)
        filter_upwards [h1] with t' ht'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
        have h3 : |t' - l - m * (2 * Real.pi)| ≤ Real.pi + 1 / 2 := by
          rw [abs_lt] at hm
          rw [abs_le]
          constructor <;> linarith
        rw [hGchart u t' m h3]
        congr 1
        ring
      rw [hev.deriv_eq, deriv_comp_sub_const]
      refine deriv_flattened_ne_zero hγd hγ0 hCγ hC61 hε (hσ0 u) (hσ1 u) ?_
      rw [show t - (l + m * (2 * Real.pi)) = t - l - m * (2 * Real.pi) by ring]
      linarith
    · rw [(hGoff u j t hin).deriv_eq]
      exact D.deriv_ne_zero j t
  have hGkey : ∀ u j j' s t, (j = i ∧ ∃ m : ℤ, |s - l - m * (2 * Real.pi)| < 2 * ε) →
      G u j s = G u j' t → SameParam j j' s t := by
    rintro u j j' s t ⟨rfl, m, hm⟩ heq
    have hs : G u j s = flattened γ p v ε (σ u) (s - l - m * (2 * Real.pi)) :=
      hGchart u s m (by linarith)
    have hball : dist (G u j s) (D j l) < r := by
      rw [hs, dist_eq_norm, ← hp]
      refine lt_of_le_of_lt
        (norm_flattened_sub_le hγd hγ0 hCγ hε (hσ0 u) (hσ1 u) (by linarith)) ?_
      have h2 : 0 < ‖v‖ + 61 * C := by positivity
      nlinarith
    have ht : j' = j ∧ ∃ m' : ℤ, |t - l - m' * (2 * Real.pi)| < η := by
      by_cases hin' : j' = j ∧ ∃ m : ℤ, |t - l - m * (2 * Real.pi)| < 2 * ε
      · obtain ⟨h1, m', hm'⟩ := hin'
        exact ⟨h1, m', by linarith⟩
      · have h1 : G u j' t = D j' t := (hGoff u j' t hin').self_of_nhds
        rw [heq, h1] at hball
        exact hiso j' t hball
    obtain ⟨rfl, m', hm'⟩ := ht
    have ht' : G u j' t = flattened γ p v ε (σ u) (t - l - m' * (2 * Real.pi)) :=
      hGchart u t m' (by linarith)
    rw [hs, ht'] at heq
    have h1 := eq_of_flattened_eq hγd hγ0 hCγ hC61 hε (hσ0 u) (hσ1 u) (by linarith) hm'.le heq
    exact ⟨rfl, m - m', by push_cast; linarith⟩
  have hGdouble : ∀ u j j' s t, G u j s = G u j' t → ¬ SameParam j j' s t →
      G u j =ᶠ[𝓝 s] D j ∧ G u j' =ᶠ[𝓝 t] D j' := fun u j j' s t heq hne =>
    ⟨hGoff u j s fun h => hne (hGkey u j j' s t h heq),
      hGoff u j' t fun h => hne (hGkey u j' j t s h heq.symm).symm⟩
  -- the heights of a link over the diagram
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  have hhs : ∀ j, ContDiff ℝ ∞ fun t => L j t 2 := fun j =>
    contDiff_euclidean.1 (L.contDiff j) 2
  have hhp : ∀ j, Function.Periodic (fun t => L j t 2) (2 * Real.pi) := fun j t => by
    show L j (t + 2 * Real.pi) 2 = L j t 2
    rw [L.periodic j t]
  have hhD : ∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t → L j s 2 ≠ L j' t 2 := by
    intro j j' s t e ne
    rcases hL.height_lt_or e ne with h | h
    · exact h.2.ne'
    · exact h.2.ne
  -- the diagrams of the family
  have hGtrans : ∀ u j j' s t, G u j s = G u j' t → ¬ SameParam j j' s t →
      planeDet (deriv (G u j) s) (deriv (G u j') t) ≠ 0 := by
    intro u j j' s t heq hne
    obtain ⟨h1, h2⟩ := hGdouble u j j' s t heq hne
    have e : D j s = D j' t := by rw [← h1.self_of_nhds, ← h2.self_of_nhds, heq]
    rw [h1.deriv_eq, h2.deriv_eq]
    exact planeDet_ne_zero_of_linearIndependent (D.transversal e hne)
  have hGtriple : ∀ u j j' j'' s t x, G u j s = G u j' t → G u j' t = G u j'' x →
      SameParam j j' s t ∨ SameParam j' j'' t x ∨ SameParam j j'' s x := by
    intro u j j' j'' s t x h1 h2
    by_cases n1 : SameParam j j' s t
    · exact Or.inl n1
    by_cases n2 : SameParam j' j'' t x
    · exact Or.inr (Or.inl n2)
    obtain ⟨e1, e2⟩ := hGdouble u j j' s t h1 n1
    obtain ⟨-, e3⟩ := hGdouble u j' j'' t x h2 n2
    exact D.no_triple (by rw [← e1.self_of_nhds, ← e2.self_of_nhds, h1])
      (by rw [← e2.self_of_nhds, ← e3.self_of_nhds, h2])
  have hGh : ∀ u j j' s t, G u j s = G u j' t → ¬ SameParam j j' s t → L j s 2 ≠ L j' t 2 := by
    intro u j j' s t heq hne
    obtain ⟨h1, h2⟩ := hGdouble u j j' s t heq hne
    exact hhD j j' s t (by rw [← h1.self_of_nhds, ← h2.self_of_nhds, heq]) hne
  obtain ⟨Dfam, hDfam⟩ : ∃ Dfam : ℝ → PlaneDiagram n, ∀ u, Dfam u =
      Witness.ofHeight (G u) (fun j t => L j t 2) (hGsu u) (hGper u) (hGderiv u) (hGtrans u)
        (hGtriple u) hhp (hGh u) := ⟨_, fun _ => rfl⟩
  have hDfam_apply : ∀ u j t, Dfam u j t = G u j t := fun u j t => by rw [hDfam]; rfl
  -- the links of the family
  have hlinks : ∀ u, ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (Dfam u).IsProjectionOf K ∧ ∀ j t, K j t 2 = L j t 2 := fun u =>
    (Dfam u).exists_isProjectionOf_of_height (fun j t => L j t 2) hhs hhp
      (fun j j' s t e ne => by
        rw [hDfam] at e ⊢
        exact Witness.ofHeight_isOver_iff_lt _ _ _ _ _ _ _ _ _ e ne)
  choose F hF1 hF2 using hlinks
  have hFs : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 j q.2 := by
    intro j
    have hcoord : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 j q.2 k := fun k =>
      contDiff_euclidean.1 (hGs j) k
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · have e : (fun q : ℝ × ℝ => F q.1 j q.2 0) = fun q => G q.1 j q.2 0 := funext fun q => by
        rw [← hDfam_apply, (hF1 q.1).1 j q.2, vertProj_apply_zero]
      exact e ▸ hcoord 0
    · have e : (fun q : ℝ × ℝ => F q.1 j q.2 1) = fun q => G q.1 j q.2 1 := funext fun q => by
        rw [← hDfam_apply, (hF1 q.1).1 j q.2, vertProj_apply_one]
      exact e ▸ hcoord 1
    · have e : (fun q : ℝ × ℝ => F q.1 j q.2 2) = fun q => L j q.2 2 := funext fun q =>
        hF2 q.1 j q.2
      exact e ▸ (hhs j).comp contDiff_snd
  have hfam : (Dfam 0).NumberedIsotopic (Dfam 1) :=
    numberedIsotopic_of_family F hFs zero_le_one Dfam fun u _ => hF1 u
  -- the diagram at time `0` is the given one
  have hG0 : ∀ j t, G 0 j t = D j t := fun j t => by
    rw [hG, hσ, Real.smoothTransition.zero, zero_smul, add_zero]
  have hD0 : Dfam 0 = D := by
    refine PlaneDiagram.ext (fun j t => by rw [hDfam_apply, hG0]) fun j s => ?_
    rw [hDfam, Witness.ofHeight_isOver_iff]
    constructor
    · rintro ⟨j', t, e, ne, hlt⟩
      rw [hG0, hG0] at e
      exact (hL.2 j j' s t e ne).2 hlt
    · intro ho
      obtain ⟨j', t, e, ne⟩ := D.isOver_crossing ho
      exact ⟨j', t, by rw [hG0, hG0]; exact e, ne, (hL.2 j j' s t e ne).1 ho⟩
  rw [hD0] at hfam
  -- the straight spot of the diagram at time `1`
  have hflat : ∀ t, |t - l| ≤ ε → Dfam 1 i t = p + (t - l) • v := by
    intro t ht
    have h1 : |t - l - ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ Real.pi + 1 / 2 := by
      rw [Int.cast_zero, zero_mul, sub_zero]
      linarith
    rw [hDfam_apply, hGchart 1 t 0 h1, hσ, Real.smoothTransition.one, Int.cast_zero, zero_mul,
      sub_zero]
    exact flattened_one_of_sq_le γ p v hε (sq_le_sq' (by linarith [(abs_le.1 ht).1])
      (abs_le.1 ht).2)
  -- the crossings of the diagram at time `1`
  have hcross : ∀ j j' s t, ¬ SameParam j j' s t → D j s = D j' t → G 1 j =ᶠ[𝓝 s] D j :=
    fun j j' s t hne heq => hGoff 1 j s fun h =>
      hne (hGkey 0 j j' s t h (by rw [hG0, hG0, heq]))
  have hback : ∀ j j' s t, ¬ SameParam j j' s t → G 1 j s = G 1 j' t → D j s = D j' t :=
    fun j j' s t hne heq => by
      obtain ⟨h1, h2⟩ := hGdouble 1 j j' s t heq hne
      rw [← h1.self_of_nhds, ← h2.self_of_nhds, heq]
  refine ⟨Dfam 1, ε, hfam, hε, fun t ht => by rw [hflat t ht, hp, hv],
    fun j t hj => (hDfam_apply 1 j t).trans (hGoff 1 j t fun ⟨h, m, hm⟩ =>
      (hj h m).not_gt (by linarith)).self_of_nhds,
    fun j j' s t hne => ?_, fun j j' s t hne heq => ?_, fun j s => ?_⟩
  · rw [hDfam_apply, hDfam_apply]
    exact ⟨hback j j' s t hne, fun heq => by
      rw [(hcross j j' s t hne heq).self_of_nhds,
        (hcross j' j t s (fun h => hne h.symm) heq.symm).self_of_nhds, heq]⟩
  · rw [show ⇑(Dfam 1) j = G 1 j from funext (hDfam_apply 1 j)]
    exact hcross j j' s t hne heq
  · rw [hDfam, Witness.ofHeight_isOver_iff]
    constructor
    · rintro ⟨j', t, e, ne, hlt⟩
      exact (hL.2 j j' s t (hback j j' s t ne e) ne).2 hlt
    · intro ho
      obtain ⟨j', t, e, ne⟩ := D.isOver_crossing ho
      exact ⟨j', t, by
        rw [(hcross j j' s t ne e).self_of_nhds,
          (hcross j' j t s (fun h => ne h.symm) e.symm).self_of_nhds, e], ne,
        (hL.2 j j' s t e ne).1 ho⟩

/-- **A straight spot.**  Every plane diagram is plane isotopic to a diagram whose `i`-th circle
runs, for the parameters within `d` of some `l₀`, along a straight line with constant velocity
`v ≠ 0`, through a point `p` that the diagram passes only once. -/
theorem exists_numberedIsotopic_flat (D : PlaneDiagram n) (i : Fin n) :
    ∃ (D₀ : PlaneDiagram n) (l₀ d : ℝ) (p v : EuclideanSpace ℝ (Fin 2)),
      D.NumberedIsotopic D₀ ∧ 0 < d ∧ v ≠ 0 ∧ (∀ t, |t - l₀| ≤ d → D₀ i t = p + (t - l₀) • v) ∧
        ∀ j t, D₀ j t = p → j = i ∧ ∃ k : ℤ, t - l₀ = k * (2 * Real.pi) := by
  obtain ⟨l, hl⟩ := D.exists_forall_sameParam i
  obtain ⟨D₀, d, h, hd, hflat, -, hsame⟩ := D.exists_numberedIsotopic_flat_at hl one_pos
  refine ⟨D₀, l, d, D i l, deriv (D i) l, h, hd, D.deriv_ne_zero i l, hflat, fun j t hjt => ?_⟩
  by_contra hne
  refine hne (hl j t ((hsame.eq_iff j i t l hne).1 (hjt.trans ?_)))
  rw [hflat l (by simpa using hd.le), sub_self, zero_smul, add_zero]

end PlaneDiagram

end Diagram
