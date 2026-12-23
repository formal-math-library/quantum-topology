/-
Tests for Bing doubles, iterated Bing doubles of the Hopf link and Milnor's links.
-/
import Canon.Knot.BingDouble
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Knot.BingBorromean
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.TubeRelabelFraming
import Canon.Lemmas.Knot.TubeUniqueIsotopy
import Canon.Knot.Framing.Sanity
import Canon.Knot.LinkingNumber.Sanity
import Canon.Knot.Standard.Sanity

/-!
# Tests for Bing doubles and Milnor's links

* The pattern: the two curves are disjoint simple closed curves in the solid torus of radius
  `1/2`, neither winds around the solid torus, the curve `1` crosses the flat disc of the curve
  `0` twice, on the core and in opposite directions (`bingPattern_one_meets_disc`,
  `hasDerivAt_bingPattern_one_crossings`), a screw motion exchanges the two curves and a half
  turn of the discs reverses both.
* The clasp: in the universal cover of the solid torus the lifts of the two curves form a chain.
  The lift of the curve `0` has Gauss linking integral `-4π` with the lift of the curve `1` half
  a turn ahead, `4π` with the one half a turn behind and `0` with all the others
  (`linkingIntegral_liftedPattern_int`, `linkingIntegral_bingPattern`).
* Bing doubles: every link of the 3-sphere has one along each component
  (`exists_isBingDouble`); the other components are kept, the doubled one is not; each new
  component has linking number `0` with every other component
  (`Knot.Link.IsBingDouble.sphereLinkingNumber_eq_zero`), the linking numbers of the components
  that are kept do not change, and the two new components form a chain in the universal cover of
  the tube (`Knot.Link.IsBingDouble.exists_chain`).
* Iterated Bing doubles of the Hopf link: with two components they are the links equivalent to
  the Hopf link; they exist with any number `n ≥ 2` of components; they are algebraically split
  exactly for `n ≥ 3` (`Knot.Link.IsIteratedBingDouble.isAlgebraicallySplit_iff`).  The trivial
  link with two components, knots, and the Hopf link with a distant circle are not iterated
  Bing doubles.
* Milnor's links: `L₂` is the Hopf link, there is no `L₁`, `L_{k+1}` exists for every `k ≥ 1`
  and is an iterated Bing double, `L₃` and `L₄` are written out, `L_{k+2}` is a Bing double of
  `L_{k+1}` with clasped new components (`Knot.Link.IsMilnorLink.exists_isBingDouble_chain`),
  and `L_{k+1}` is algebraically split exactly for `k ≥ 2`.  A doubling along a component that
  is not one of the two created last does not continue the chain
  (`exists_isIteratedBingDouble_not_isMilnorChain`).
* The tube does not matter: two Bing doubles of a link along the same component are equivalent
  as unoriented links (`Knot.Link.IsBingDouble.unorientedEquivalent`), by the uniqueness of
  zero-framed tubes up to isotopy and the reflection of the discs, which maps the pattern to
  itself.  So doubling is an operation on iterated Bing doubles
  (`Knot.Link.IsIteratedBingDouble.double_unique`), and Milnor's link `L₃` is one of the two
  Bing doubles of the Hopf link (`isMilnorLink_two_iff_of_isBingDouble`).
* Doubling and equivalence: a Bing double of a link gives a Bing double, equivalent to it as an
  unoriented link, of every link obtained by an isotopy, a renumbering of the components and
  reversals of components (`Knot.Link.IsBingDouble.exists_of_isotopic_reorient_reindex`), so
  Bing doubling is an operation on unoriented link types.
* The Borromean rings: the Bing pattern in the untwisted solid torus around one great circle of
  the complex Hopf link, with the other great circle, is isotopic to the Borromean rings
  (`isIteratedBingDouble_borromeanRings`).  Hence every Bing double of the Hopf link is the
  Borromean rings (`Knot.Link.IsBingDouble.unorientedEquivalent_borromeanRings`), Milnor's link
  `L₃` is the Borromean rings (`isMilnorLink_two_iff_borromeanRings`), and so is every iterated
  Bing double of the Hopf link with three components (`isIteratedBingDouble_three_iff`).
* Milnor's links are well defined: the two new components of a Bing double can be exchanged by
  an isotopy (`Knot.Link.IsBingDouble.isotopic_swap_new`), so the choice between the two
  components created last does not matter, and any two links that are Milnor's link `L_{k+1}`
  are equivalent as unoriented links (`Knot.Link.IsMilnorLink.unorientedEquivalent`).
-/

namespace Knot

namespace BingDoubleSanity

open scoped Manifold ContDiff
open Metric Real

/-! ### The Bing pattern -/

/-- The curve `0` of the Bing pattern. -/
theorem bingPattern_zero (s : ℝ) :
    bingPattern 0 s = (2 * π / 3 * sin s, ⟨cos s / 2, 0⟩) := rfl

/-- The curve `1` of the Bing pattern. -/
theorem bingPattern_one (s : ℝ) :
    bingPattern 1 s = (π + 2 * π / 3 * sin s, ⟨0, cos s / 2⟩) := rfl

/-- Both curves are closed, and their circle coordinate comes back to its value: they do not wind
around the solid torus. -/
theorem bingPattern_add_two_pi (j : Fin 2) (s : ℝ) :
    bingPattern j (s + 2 * π) = bingPattern j s := by
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · simp [bingPattern_zero]
  · simp [bingPattern_one]

/-- A complex number with real part `0`. -/
theorem mk_zero_eq (x : ℝ) : (⟨0, x⟩ : ℂ) = (x : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)

/-- The curves lie in the solid torus of radius `1/2`, inside the open solid torus. -/
theorem norm_bingPattern_snd_le (j : Fin 2) (s : ℝ) : ‖(bingPattern j s).2‖ ≤ 1 / 2 := by
  have h : |cos s / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    have := abs_cos_le_one s
    linarith
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · have e : (bingPattern 0 s).2 = ((cos s / 2 : ℝ) : ℂ) := Complex.ext rfl rfl
    rw [e, Complex.norm_real]
    exact h
  · have e : (bingPattern 1 s).2 = ((cos s / 2 : ℝ) : ℂ) * Complex.I := mk_zero_eq _
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact h

/-- The two curves of the Bing pattern are disjoint, simple closed curves of the solid torus:
two parameters, on the same curve or not, give the same point of the solid torus only if they
are on the same curve and differ by a multiple of the period. -/
theorem bingPattern_injective {i j : Fin 2} {s t : ℝ}
    (h₂ : (bingPattern i s).2 = (bingPattern j t).2)
    (h₁ : ∃ k : ℤ, (bingPattern i s).1 - (bingPattern j t).1 = k * (2 * π)) :
    i = j ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  have hπ := pi_pos
  obtain ⟨k, hk⟩ := h₁
  have hss := sin_le_one s
  have hss' := neg_one_le_sin s
  have hst := sin_le_one t
  have hst' := neg_one_le_sin t
  -- an integer strictly between `-1` and `1` is `0`
  have hk0 : ∀ {x : ℝ} {k : ℤ}, x = k → -1 < x → x < 1 → k = 0 := by
    intro x k hx h1 h2
    rw [hx] at h1 h2
    have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj i with rfl | rfl <;> rcases hj j with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have hc : cos s = cos t := by
      have := congrArg Complex.re h₂
      simp only [bingPattern_zero] at this
      linarith
    have hk' : 2 * π / 3 * sin s - 2 * π / 3 * sin t = k * (2 * π) := hk
    have hkk : (sin s - sin t) / 3 = k := by
      field_simp
      nlinarith
    have : k = 0 := hk0 hkk (by linarith) (by linarith)
    rw [this] at hkk
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc (by push_cast at hkk; linarith)
  · exfalso
    have hc : cos s = 0 := by
      have := congrArg Complex.re h₂
      simp only [bingPattern_zero, bingPattern_one] at this
      linarith
    have hc' : cos t = 0 := by
      have := congrArg Complex.im h₂
      simp only [bingPattern_zero, bingPattern_one] at this
      linarith
    have hk' : 2 * π / 3 * sin s - (π + 2 * π / 3 * sin t) = k * (2 * π) := hk
    have h1 := sin_sq_add_cos_sq s
    have h2 := sin_sq_add_cos_sq t
    rw [hc] at h1
    rw [hc'] at h2
    have hkk : (sin s - sin t) / 3 - 1 / 2 = k := by
      field_simp
      nlinarith
    have hs1 : sin s = 1 ∨ sin s = -1 := by
      have : (sin s - 1) * (sin s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have ht1 : sin t = 1 ∨ sin t = -1 := by
      have : (sin t - 1) * (sin t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hs1 with e | e <;> rcases ht1 with e' | e' <;> rw [e, e'] at hkk
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
    · have h3 : ((-7 / 6 : ℝ)) = k := by rw [← hkk]; norm_num
      have h4 : (-2 : ℤ) < k := by
        have : ((-2 : ℤ) : ℝ) < k := by rw [← h3]; norm_num
        exact_mod_cast this
      have h5 : k < (-1 : ℤ) := by
        have : (k : ℝ) < ((-1 : ℤ) : ℝ) := by rw [← h3]; norm_num
        exact_mod_cast this
      omega
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
  · exfalso
    have hc : cos t = 0 := by
      have := congrArg Complex.re h₂
      simp only [bingPattern_zero, bingPattern_one] at this
      linarith
    have hc' : cos s = 0 := by
      have := congrArg Complex.im h₂
      simp only [bingPattern_zero, bingPattern_one] at this
      linarith
    have hk' : π + 2 * π / 3 * sin s - 2 * π / 3 * sin t = k * (2 * π) := hk
    have h1 := sin_sq_add_cos_sq s
    have h2 := sin_sq_add_cos_sq t
    rw [hc'] at h1
    rw [hc] at h2
    have hkk : (sin s - sin t) / 3 + 1 / 2 = k := by
      field_simp
      nlinarith
    have hs1 : sin s = 1 ∨ sin s = -1 := by
      have : (sin s - 1) * (sin s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have ht1 : sin t = 1 ∨ sin t = -1 := by
      have : (sin t - 1) * (sin t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hs1 with e | e <;> rcases ht1 with e' | e' <;> rw [e, e'] at hkk
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
    · have h3 : ((7 / 6 : ℝ)) = k := by rw [← hkk]; norm_num
      have h4 : (1 : ℤ) < k := by
        have : ((1 : ℤ) : ℝ) < k := by rw [← h3]; norm_num
        exact_mod_cast this
      have h5 : k < (2 : ℤ) := by
        have : (k : ℝ) < ((2 : ℤ) : ℝ) := by rw [← h3]; norm_num
        exact_mod_cast this
      omega
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
    · have : k = 0 := hk0 hkk (by norm_num) (by norm_num)
      rw [this] at hkk; norm_num at hkk
  · refine ⟨rfl, ?_⟩
    have hc : cos s = cos t := by
      have := congrArg Complex.im h₂
      simp only [bingPattern_one] at this
      linarith
    have hk' : π + 2 * π / 3 * sin s - (π + 2 * π / 3 * sin t) = k * (2 * π) := hk
    have hkk : (sin s - sin t) / 3 = k := by
      field_simp
      nlinarith
    have : k = 0 := hk0 hkk (by linarith) (by linarith)
    rw [this] at hkk
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc (by push_cast at hkk; linarith)

/-- The circle coordinate of the Bing pattern is smooth. -/
theorem contDiff_bingPattern_fst (j : Fin 2) : ContDiff ℝ ∞ fun s => (bingPattern j s).1 := by
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · exact contDiff_const.mul contDiff_sin
  · exact contDiff_const.add (contDiff_const.mul contDiff_sin)

/-- The disc coordinate of the Bing pattern is smooth. -/
theorem contDiff_bingPattern_snd (j : Fin 2) : ContDiff ℝ ∞ fun s => (bingPattern j s).2 := by
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · exact Clasp.contDiff_mk (contDiff_cos.div_const 2) contDiff_const
  · exact Clasp.contDiff_mk contDiff_const (contDiff_cos.div_const 2)

/-- The velocity of the circle coordinate of the Bing pattern. -/
theorem hasDerivAt_bingPattern_fst (j : Fin 2) (s : ℝ) :
    HasDerivAt (fun s => (bingPattern j s).1) (2 * π / 3 * cos s) s := by
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · exact (hasDerivAt_sin s).const_mul _
  · exact ((hasDerivAt_sin s).const_mul _).const_add _

/-- The velocity of the disc coordinate of the Bing pattern: `-sin s / 2` along the real axis for
the curve `0` and along the imaginary axis for the curve `1`. -/
theorem hasDerivAt_bingPattern_snd (j : Fin 2) (s : ℝ) :
    HasDerivAt (fun s => (bingPattern j s).2)
      (if j = 0 then ⟨-sin s / 2, 0⟩ else ⟨0, -sin s / 2⟩) s := by
  have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hj j with rfl | rfl
  · exact Clasp.hasDerivAt_mk ((hasDerivAt_cos s).div_const 2) (hasDerivAt_const s 0)
  · exact Clasp.hasDerivAt_mk (hasDerivAt_const s 0) ((hasDerivAt_cos s).div_const 2)

/-- The velocity of the Bing pattern vanishes nowhere. -/
theorem bingPattern_velocity_ne_zero (j : Fin 2) (s : ℝ) :
    2 * π / 3 * cos s ≠ 0 ∨
      (if j = 0 then (⟨-sin s / 2, 0⟩ : ℂ) else ⟨0, -sin s / 2⟩) ≠ 0 := by
  have hπ := pi_pos
  by_cases hc : cos s = 0
  · right
    have hs : sin s ≠ 0 := fun h0 => by
      have := sin_sq_add_cos_sq s
      rw [hc, h0] at this
      norm_num at this
    have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hj j with rfl | rfl
    · intro h
      have := congrArg Complex.re h
      simp at this
      exact hs this
    · intro h
      have := congrArg Complex.im h
      simp at this
      exact hs this
  · left
    positivity

/-- Values of the pattern: the curve `0` starts at the point `1/2` of the disc over `θ = 0` and
turns back on the core at `θ = 2π/3`; the curve `1` starts at the point `i/2` of the disc over
`θ = π` and crosses the core at `θ = π/3` and at `θ = 5π/3`. -/
theorem bingPattern_values :
    bingPattern 0 0 = (0, ((1 / 2 : ℝ) : ℂ)) ∧ bingPattern 0 (π / 2) = (2 * π / 3, 0) ∧
      bingPattern 1 0 = (π, ((1 / 2 : ℝ) : ℂ) * Complex.I) ∧
      bingPattern 1 (-(π / 2)) = (π / 3, 0) ∧ bingPattern 1 (π / 2) = (5 * π / 3, 0) := by
  have e : (⟨0, 0⟩ : ℂ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bingPattern_zero, sin_zero, cos_zero, mul_zero]
    exact Prod.ext rfl (Complex.ext rfl rfl)
  · rw [bingPattern_zero, sin_pi_div_two, cos_pi_div_two, zero_div, mul_one, e]
  · rw [bingPattern_one, sin_zero, cos_zero, mul_zero, add_zero, mk_zero_eq]
  · rw [bingPattern_one, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, zero_div, e]
    exact Prod.ext (by show π + 2 * π / 3 * -1 = π / 3; ring) rfl
  · rw [bingPattern_one, sin_pi_div_two, cos_pi_div_two, zero_div, e]
    exact Prod.ext (by show π + 2 * π / 3 * 1 = 5 * π / 3; ring) rfl

/-- The screw motion `(θ, w) ↦ (θ + π, i w)` of the solid torus, a half turn along the circle
with a quarter turn of the discs, carries the curve `0` of the Bing pattern onto the curve `1`,
with the parametrization. -/
theorem bingPattern_one_eq_screw (s : ℝ) :
    bingPattern 1 s = ((bingPattern 0 s).1 + π, Complex.I * (bingPattern 0 s).2) := by
  rw [bingPattern_one, bingPattern_zero]
  refine Prod.ext (add_comm _ _) (Complex.ext ?_ ?_) <;> simp

/-- The same screw motion carries the curve `1` onto the curve `0`, one turn further along the
circle and with the parameter `s` replaced by `π - s`: it exchanges the two curves. -/
theorem screw_bingPattern_one (s : ℝ) :
    ((bingPattern 1 s).1 + π, Complex.I * (bingPattern 1 s).2) =
      ((bingPattern 0 (π - s)).1 + 2 * π, (bingPattern 0 (π - s)).2) := by
  rw [bingPattern_one, bingPattern_zero, sin_pi_sub, cos_pi_sub]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · show π + 2 * π / 3 * sin s + π = 2 * π / 3 * sin s + 2 * π
    ring
  · simp
    ring
  · simp

/-- The half turn of the discs `(θ, w) ↦ (θ, -w)` carries each curve of the Bing pattern onto
itself, with the parameter `s` replaced by `π - s`: it reverses both curves. -/
theorem bingPattern_pi_sub (j : Fin 2) (s : ℝ) :
    bingPattern j (π - s) = ((bingPattern j s).1, -(bingPattern j s).2) := by
  fin_cases j
  · change bingPattern 0 (π - s) = ((bingPattern 0 s).1, -(bingPattern 0 s).2)
    simp only [bingPattern_zero, sin_pi_sub, cos_pi_sub]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
    ring
  · change bingPattern 1 (π - s) = ((bingPattern 1 s).1, -(bingPattern 1 s).2)
    simp only [bingPattern_one, sin_pi_sub, cos_pi_sub]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
    ring

/-- **The clasp.**  The flat disc spanned by the curve `0` consists of the points
`((2π/3) r sin s, r cos s / 2)` with `0 ≤ r ≤ 1`.  If the curve `1` passes through such a point
of the solid torus, then `r = 1/2` and both curves are at a turning parameter: the curve `1`
meets the disc only on the core, at the interior points `θ = ± π/3`. -/
theorem bingPattern_one_meets_disc {r s t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h₂ : (⟨r * cos s / 2, 0⟩ : ℂ) = (bingPattern 1 t).2)
    (h₁ : ∃ k : ℤ, 2 * π / 3 * (r * sin s) - (bingPattern 1 t).1 = k * (2 * π)) :
    r = 1 / 2 ∧ cos s = 0 ∧ cos t = 0 ∧ sin s = -sin t := by
  have hπ := pi_pos
  obtain ⟨k, hk⟩ := h₁
  have hrc : r * cos s = 0 := by
    have := congrArg Complex.re h₂
    simp only [bingPattern_one] at this
    linarith
  have hct : cos t = 0 := by
    have := congrArg Complex.im h₂
    simp only [bingPattern_one] at this
    linarith
  have hk' : 2 * π / 3 * (r * sin s) - (π + 2 * π / 3 * sin t) = k * (2 * π) := hk
  have hkk : (r * sin s - sin t) / 3 - 1 / 2 = k := by
    field_simp
    nlinarith
  have h2 := sin_sq_add_cos_sq t
  rw [hct] at h2
  have ht1 : sin t = 1 ∨ sin t = -1 := by
    have : (sin t - 1) * (sin t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hx1 : r * sin s ≤ 1 := by nlinarith [sin_le_one s, neg_one_le_sin s]
  have hx2 : -1 ≤ r * sin s := by nlinarith [sin_le_one s, neg_one_le_sin s]
  -- the value of `r sin s`
  have hx : r * sin s = -sin t / 2 := by
    rcases ht1 with e | e
    · rw [e] at hkk ⊢
      have h3 : (-2 : ℤ) < k := by
        have : ((-2 : ℤ) : ℝ) < k := by rw [← hkk]; push_cast; linarith
        exact_mod_cast this
      have h4 : k < (0 : ℤ) := by
        have : (k : ℝ) < ((0 : ℤ) : ℝ) := by rw [← hkk]; push_cast; linarith
        exact_mod_cast this
      have h5 : k = -1 := by omega
      rw [h5] at hkk
      push_cast at hkk
      linarith
    · rw [e] at hkk ⊢
      have h3 : (-1 : ℤ) < k := by
        have : ((-1 : ℤ) : ℝ) < k := by rw [← hkk]; push_cast; linarith
        exact_mod_cast this
      have h4 : k < (1 : ℤ) := by
        have : (k : ℝ) < ((1 : ℤ) : ℝ) := by rw [← hkk]; push_cast; linarith
        exact_mod_cast this
      have h5 : k = 0 := by omega
      rw [h5] at hkk
      push_cast at hkk
      linarith
  have hr : r ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hx
    rcases ht1 with e | e <;> rw [e] at hx <;> norm_num at hx
  have hcs : cos s = 0 := (mul_eq_zero.1 hrc).resolve_left hr
  have h1 := sin_sq_add_cos_sq s
  rw [hcs] at h1
  have hs1 : sin s = 1 ∨ sin s = -1 := by
    have : (sin s - 1) * (sin s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hs1 with e | e <;> rcases ht1 with e' | e' <;> rw [e, e'] at hx
  · exfalso; linarith
  · exact ⟨by linarith, hcs, hct, by rw [e, e']; norm_num⟩
  · exact ⟨by linarith, hcs, hct, by rw [e, e']⟩
  · exfalso; linarith

/-- At its two crossings of the disc spanned by the curve `0`, the curve `1` runs across the disc
in opposite directions: its disc coordinate has velocity `-i/2` at the parameter `π/2` and `i/2`
at the parameter `-π/2`. -/
theorem hasDerivAt_bingPattern_one_crossings :
    HasDerivAt (fun s => (bingPattern 1 s).2) (⟨0, -1 / 2⟩ : ℂ) (π / 2) ∧
      HasDerivAt (fun s => (bingPattern 1 s).2) (⟨0, 1 / 2⟩ : ℂ) (-(π / 2)) := by
  have h := hasDerivAt_bingPattern_snd 1 (π / 2)
  have h' := hasDerivAt_bingPattern_snd 1 (-(π / 2))
  rw [if_neg (by decide), sin_pi_div_two] at h
  rw [if_neg (by decide), sin_neg, sin_pi_div_two, neg_neg] at h'
  exact ⟨h, h'⟩

/-! ### The chain in the universal cover -/

/-- The curve `j` of the Bing pattern in the universal cover `ℂ × ℝ = ℝ³` of the open solid torus
`ℂ × S¹`, with the circle coordinate as third coordinate, moved `k` turns along it. -/
noncomputable def liftedPattern (j : Fin 2) (k : ℤ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(bingPattern j s).2.re, (bingPattern j s).2.im, (bingPattern j s).1 + k * (2 * π)]

/-- The lifts of the curve `0`: ellipses in the plane `y = 0`. -/
theorem liftedPattern_zero (k : ℤ) (s : ℝ) :
    liftedPattern 0 k s = !₂[cos s / 2, 0, 2 * π / 3 * sin s + k * (2 * π)] := rfl

/-- The lifts of the curve `1`: ellipses in the plane `x = 0`. -/
theorem liftedPattern_one (k : ℤ) (s : ℝ) :
    liftedPattern 1 k s = !₂[0, cos s / 2, π + 2 * π / 3 * sin s + k * (2 * π)] := rfl

/-- The lifted curves are smooth. -/
theorem contDiff_liftedPattern (j : Fin 2) (k : ℤ) : ContDiff ℝ ∞ (liftedPattern j k) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (contDiff_bingPattern_snd j)
  · exact Complex.imCLM.contDiff.comp (contDiff_bingPattern_snd j)
  · exact (contDiff_bingPattern_fst j).add contDiff_const

/-- The lifted curves are closed. -/
theorem liftedPattern_add_two_pi (j : Fin 2) (k : ℤ) (s : ℝ) :
    liftedPattern j k (s + 2 * π) = liftedPattern j k s := by
  unfold liftedPattern
  rw [bingPattern_add_two_pi]

/-- The velocity of the lifts of the curve `0`. -/
theorem hasDerivAt_liftedPattern_zero (k : ℤ) (s : ℝ) :
    HasDerivAt (liftedPattern 0 k) !₂[-sin s / 2, 0, 2 * π / 3 * cos s] s := by
  refine hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · have h := (hasDerivAt_cos s).div_const 2
    simpa [liftedPattern_zero] using h
  · simpa [liftedPattern_zero] using hasDerivAt_const s (0 : ℝ)
  · have h := ((hasDerivAt_sin s).const_mul (2 * π / 3)).add_const ((k : ℝ) * (2 * π))
    simpa [liftedPattern_zero] using h

/-- The velocity of the lifts of the curve `1`. -/
theorem hasDerivAt_liftedPattern_one (k : ℤ) (s : ℝ) :
    HasDerivAt (liftedPattern 1 k) !₂[0, -sin s / 2, 2 * π / 3 * cos s] s := by
  refine hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · simpa [liftedPattern_one] using hasDerivAt_const s (0 : ℝ)
  · have h := (hasDerivAt_cos s).div_const 2
    simpa [liftedPattern_one] using h
  · have h := (((hasDerivAt_sin s).const_mul (2 * π / 3)).const_add π).add_const
      ((k : ℝ) * (2 * π))
    simpa [liftedPattern_one] using h

/-- **The clasp, in the universal cover.**  The lifts of the two curves of the Bing pattern with
centres half a turn apart are linked once: their Gauss linking integral is `-4π`.  The ellipses
`H u = ((1 - u) / 2) · (curve 0)`, for `-1 ≤ u ≤ 1`, sweep out the flat disc spanned by the
lift of the curve `0`; the lift of the curve `1` meets this disc in one point only, the point
`(0, 0, π/3)` of the ellipse `H 0`, and crosses it there. -/
theorem linkingIntegral_liftedPattern :
    linkingIntegral (liftedPattern 0 0) (liftedPattern 1 0) = -(4 * π) := by
  let g₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => ((1 - u) / 2) • liftedPattern 0 0 s
  let g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t => liftedPattern 1 0 t
  have h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).div_const 2).smul
      (((contDiff_liftedPattern 0 0).of_le ENat.LEInfty.out).comp contDiff_snd)
  have h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2 :=
    ((contDiff_liftedPattern 1 0).of_le ENat.LEInfty.out).comp contDiff_snd
  have hS : g₁ 0 (π / 2) = g₂ 0 (-(π / 2)) := by
    simp only [g₁, g₂, liftedPattern_zero, liftedPattern_one]
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring
  have honly : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ s t, g₁ u s = g₂ u t → u = 0 ∧
      ∃ p ∈ ({(π / 2, -(π / 2))} : Finset (ℝ × ℝ)), (∃ m : ℤ, s = p.1 + m * (2 * π)) ∧
        ∃ n : ℤ, t = p.2 + n * (2 * π) := by
    intro u hu s t h
    simp only [g₁, g₂, liftedPattern_zero, liftedPattern_one] at h
    have e0 : (1 - u) / 2 * (cos s / 2) = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have e1 : (0 : ℝ) = cos t / 2 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    have e2 : (1 - u) / 2 * (2 * π / 3 * sin s) = π + 2 * π / 3 * sin t := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    have hr0 : 0 ≤ (1 - u) / 2 := by linarith [hu.2]
    have hr1 : (1 - u) / 2 ≤ 1 := by linarith [hu.1]
    have hct : cos t = 0 := by linarith
    have hst : sin t = -1 := by
      have h1 := sin_sq_add_cos_sq t
      rw [hct] at h1
      have h2 : (sin t - 1) * (sin t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exfalso
        have h4 : sin t = 1 := by linarith
        rw [h4] at e2
        have h5 : (1 - u) / 2 * sin s ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left (sin_le_one s) hr0]
        nlinarith [pi_pos]
      · linarith
    rw [hst] at e2
    have hrs : (1 - u) / 2 * sin s = 1 / 2 := by
      have h1 : 2 * π / 3 * ((1 - u) / 2 * sin s) = 2 * π / 3 * (1 / 2) := by
        linear_combination e2
      exact mul_left_cancel₀ (by positivity) h1
    have hr : (1 - u) / 2 ≠ 0 := by
      intro h0
      rw [h0] at hrs
      norm_num at hrs
    have hcs : cos s = 0 := by
      rcases mul_eq_zero.1 e0 with h0 | h0
      · exact absurd h0 hr
      · linarith
    have hss : sin s = 1 := by
      have h1 := sin_sq_add_cos_sq s
      rw [hcs] at h1
      have h2 : (sin s - 1) * (sin s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exfalso
        have h4 : sin s = -1 := by linarith
        rw [h4] at hrs
        linarith
    rw [hss] at hrs
    refine ⟨by linarith, (π / 2, -(π / 2)), Finset.mem_singleton_self _, ?_, ?_⟩
    · have h1 : cos (s - π / 2) = 1 := by rw [cos_sub_pi_div_two, hss]
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
      exact ⟨m, by linarith⟩
    · have h1 : cos (t + π / 2) = 1 := by rw [cos_add_pi_div_two, hst, neg_neg]
      obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1
      exact ⟨n, by linarith⟩
  -- the three vectors at the crossing
  have hds : deriv (g₁ 0) (π / 2) = !₂[-(1 / 4), 0, 0] := by
    have h := (hasDerivAt_liftedPattern_zero 0 (π / 2)).const_smul ((1 - 0 : ℝ) / 2)
    have h' : HasDerivAt (g₁ 0) (((1 - 0 : ℝ) / 2) •
        (!₂[-sin (π / 2) / 2, 0, 2 * π / 3 * cos (π / 2)] : EuclideanSpace ℝ (Fin 3)))
        (π / 2) := h
    rw [h'.deriv]
    ext i
    fin_cases i
    · simp
      norm_num
    · simp
    · simp
  have hdt : deriv (g₂ 0) (-(π / 2)) = !₂[0, 1 / 2, 0] := by
    have h : HasDerivAt (g₂ 0) _ (-(π / 2)) := hasDerivAt_liftedPattern_one 0 (-(π / 2))
    rw [h.deriv]
    ext i
    fin_cases i <;> simp
  have hdu : deriv (fun v => g₁ v (π / 2)) 0 = !₂[0, 0, -(π / 3)] := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_sub 1).div_const 2).smul_const
      (liftedPattern 0 0 (π / 2))
    have h' : HasDerivAt (fun v => g₁ v (π / 2)) ((-1 / 2 : ℝ) • liftedPattern 0 0 (π / 2)) 0 := h
    rw [h'.deriv, liftedPattern_zero]
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring
  have hdv : deriv (fun v => g₂ v (-(π / 2))) 0 = 0 := deriv_const _ _
  have htp : tripleProduct (deriv (g₁ 0) (π / 2)) (deriv (g₂ 0) (-(π / 2)))
      (deriv (fun v => g₁ v (π / 2)) 0 - deriv (fun v => g₂ v (-(π / 2))) 0) = π / 24 := by
    rw [hds, hdt, hdu, hdv, sub_zero, tripleProduct, Matrix.det_fin_three]
    simp
    ring
  have key := linkingIntegral_sub_eq_of_crossings (g₁ := g₁) (g₂ := g₂) (a := -1) (b := 1)
    (x₀ := 0) (y₀ := -π) (by norm_num) one_pos h₁ h₂
    (fun u s => by simp only [g₁, liftedPattern_add_two_pi])
    (fun u t => liftedPattern_add_two_pi 1 0 t) {(π / 2, -(π / 2))}
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      constructor <;> constructor <;> linarith [pi_pos])
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hS)
    honly
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp, htp]
      positivity)
  rw [Finset.sum_singleton, htp, Real.sign_of_pos (by positivity), mul_one] at key
  have hb : g₁ 1 = fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
    funext s
    simp [g₁]
  have ha : g₁ (-1) = liftedPattern 0 0 := by
    funext s
    simp only [g₁]
    norm_num
  have hconst : linkingIntegral (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) (liftedPattern 1 0) = 0 :=
    GaussLinking.gaussLinking_const_left (2 * π) (fun t => coords3 (liftedPattern 1 0 t))
      (coords3 0)
  rw [hb, ha, hconst] at key
  linarith

/-- The reflection `θ ↦ -θ` of the circle coordinate carries the lifts of the curve `0` to
themselves and the lift `k` of the curve `1` to the lift `-1 - k`, both run backwards. -/
theorem liftedPattern_mirror (k : ℤ) (s : ℝ) :
    (!₂[liftedPattern 0 0 s 0, liftedPattern 0 0 s 1, -liftedPattern 0 0 s 2] :
        EuclideanSpace ℝ (Fin 3)) = liftedPattern 0 0 (-s) ∧
      (!₂[liftedPattern 1 k s 0, liftedPattern 1 k s 1, -liftedPattern 1 k s 2] :
        EuclideanSpace ℝ (Fin 3)) = liftedPattern 1 (-1 - k) (-s) := by
  constructor
  · rw [liftedPattern_zero, liftedPattern_zero]
    ext i
    fin_cases i <;> simp
  · rw [liftedPattern_one, liftedPattern_one]
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring

/-- The lift of the curve `0` and the lift of the curve `1` one turn back are linked once as
well, in the opposite sense: their Gauss linking integral is `4π`. -/
theorem linkingIntegral_liftedPattern_neg_one :
    linkingIntegral (liftedPattern 0 0) (liftedPattern 1 (-1)) = 4 * π := by
  have h := linkingIntegral_mirror (liftedPattern 0 0) (liftedPattern 1 0)
  have e₀ : (fun s => (!₂[liftedPattern 0 0 s 0, liftedPattern 0 0 s 1,
      -liftedPattern 0 0 s 2] : EuclideanSpace ℝ (Fin 3))) = fun s => liftedPattern 0 0 (-s) :=
    funext fun s => (liftedPattern_mirror 0 s).1
  have e₁ : (fun s => (!₂[liftedPattern 1 0 s 0, liftedPattern 1 0 s 1,
      -liftedPattern 1 0 s 2] : EuclideanSpace ℝ (Fin 3))) = fun s => liftedPattern 1 (-1) (-s) :=
    funext fun s => (liftedPattern_mirror 0 s).2
  rw [e₀, e₁, linkingIntegral_comp_neg_left _ (liftedPattern_add_two_pi 0 0),
    linkingIntegral_comp_neg_right _ (liftedPattern_add_two_pi 1 (-1)),
    linkingIntegral_liftedPattern] at h
  linarith

/-- The lift of the curve `0` is not linked with the lifts of the curve `1` further away: the
flat disc that it spans does not meet them. -/
theorem linkingIntegral_liftedPattern_of_far {m : ℤ} (hm : 1 ≤ m ∨ m ≤ -2) :
    linkingIntegral (liftedPattern 0 0) (liftedPattern 1 m) = 0 := by
  let g₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => (1 - u) • liftedPattern 0 0 s
  let g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t => liftedPattern 1 m t
  have h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2 :=
    (contDiff_const.sub contDiff_fst).smul
      (((contDiff_liftedPattern 0 0).of_le ENat.LEInfty.out).comp contDiff_snd)
  have h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2 :=
    ((contDiff_liftedPattern 1 m).of_le ENat.LEInfty.out).comp contDiff_snd
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := g₁) (g₂ := g₂) h₁ h₂
    (fun u s => by simp only [g₁, liftedPattern_add_two_pi])
    (fun u t => liftedPattern_add_two_pi 1 m t) (u := 0) (u' := 1)
    (fun v hv s t h => by
      rw [Set.uIcc_of_le zero_le_one] at hv
      simp only [g₁, g₂, liftedPattern_zero, liftedPattern_one] at h
      have e2 : (1 - v) * (2 * π / 3 * sin s) = π + 2 * π / 3 * sin t + m * (2 * π) := by
        simpa using congrFun (congrArg WithLp.ofLp h) 2
      have hs1 := sin_le_one s
      have hs2 := neg_one_le_sin s
      have ht1 := sin_le_one t
      have ht2 := neg_one_le_sin t
      have hp := pi_pos
      have h1 : (1 - v) * sin s ≤ 1 := by nlinarith [hv.1, hv.2]
      have h2 : -1 ≤ (1 - v) * sin s := by nlinarith [hv.1, hv.2]
      rcases hm with hm | hm
      · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      · have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast hm
        nlinarith)
  have hb : g₁ 1 = fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
    funext s
    simp [g₁]
  have ha : g₁ 0 = liftedPattern 0 0 := by
    funext s
    simp [g₁]
  have hconst : linkingIntegral (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) (liftedPattern 1 m) = 0 :=
    GaussLinking.gaussLinking_const_left (2 * π) (fun t => coords3 (liftedPattern 1 m t))
      (coords3 0)
  rw [hb, ha, hconst] at key
  exact key

/-- **The chain.**  In the universal cover the lift of the curve `0` of the Bing pattern is
linked with exactly two lifts of the curve `1`, the two next to it, once with each and in
opposite senses. -/
theorem linkingIntegral_liftedPattern_int (m : ℤ) :
    linkingIntegral (liftedPattern 0 0) (liftedPattern 1 m) =
      if m = 0 then -(4 * π) else if m = -1 then 4 * π else 0 := by
  by_cases h0 : m = 0
  · rw [if_pos h0, h0]
    exact linkingIntegral_liftedPattern
  · by_cases h1 : m = -1
    · rw [if_neg h0, if_pos h1, h1]
      exact linkingIntegral_liftedPattern_neg_one
    · rw [if_neg h0, if_neg h1]
      exact linkingIntegral_liftedPattern_of_far (by omega)

/-- The clasp with the lifted curves written out: the curves
`s ↦ (re w, im w, θ)` of `ℝ³` given by the two curves `s ↦ (θ, w)` of the Bing pattern have Gauss
linking integral `-4π`. -/
theorem linkingIntegral_bingPattern :
    linkingIntegral
      (fun s => !₂[(bingPattern 0 s).2.re, (bingPattern 0 s).2.im, (bingPattern 0 s).1])
      (fun s => !₂[(bingPattern 1 s).2.re, (bingPattern 1 s).2.im, (bingPattern 1 s).1]) =
        -(4 * π) := by
  have h := linkingIntegral_liftedPattern
  have e : ∀ j : Fin 2, liftedPattern j 0 = fun s =>
      !₂[(bingPattern j s).2.re, (bingPattern j s).2.im, (bingPattern j s).1] := fun j => by
    funext s
    simp [liftedPattern]
  rwa [e 0, e 1] at h

/-! ### The image of the pattern under a tube -/

section Tubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The knot carried by the solid torus around the component `c` from the curve `j` of the Bing
pattern. -/
noncomputable def bingKnot (T : Tube L) (c : Fin n) (j : Fin 2) : Link (𝓡 3) M 1 :=
  T.curve c (fun s => (bingPattern j s).1) (fun s => (bingPattern j s).2) 0
    (fun s => 2 * π / 3 * cos s)
    (fun s => if j = 0 then ⟨-sin s / 2, 0⟩ else ⟨0, -sin s / 2⟩)
    (contDiff_bingPattern_fst j) (contDiff_bingPattern_snd j)
    (fun t => by rw [bingPattern_add_two_pi]; simp)
    (fun t => by rw [bingPattern_add_two_pi])
    (hasDerivAt_bingPattern_fst j) (hasDerivAt_bingPattern_snd j)
    (bingPattern_velocity_ne_zero j)
    (fun _ _ h₂ h₁ => (bingPattern_injective h₂ h₁).2)

/-- The knot carried from a curve of the Bing pattern is the image of that curve. -/
@[simp] theorem bingKnot_apply (T : Tube L) (c : Fin n) (j : Fin 2) (i : Fin 1) (s : ℝ) :
    bingKnot T c j i s = T c (bingPattern j s) := rfl

/-- Knots no two of which share a point have pairwise disjoint images. -/
theorem pairwise_disjoint_carrier (K : Fin n → Link (𝓡 3) M 1)
    (h : ∀ i j s t, K i 0 s = K j 0 t → i = j) :
    Pairwise (Function.onFun Disjoint fun i => (K i).carrier) := fun i j hij =>
  Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨a, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, t, e⟩ := Set.mem_iUnion.1 hx'
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact hij (h i j s t e.symm)

/-- The components of the link made of knots with pairwise disjoint images are those knots. -/
@[simp] theorem ofKnots_apply [IsManifold (𝓡 3) ∞ M] [T2Space M] (K : Fin n → Link (𝓡 3) M 1)
    (h : Pairwise (Function.onFun Disjoint fun i => (K i).carrier)) (i : Fin n) (s : ℝ) :
    Link.ofKnots K h i s = K i 0 s := rfl

/-- The images of the two curves of the Bing pattern under a solid torus of a tube do not meet. -/
theorem bingPattern_apply_ne (T : Tube L) (c : Fin n) (s t : ℝ) :
    T c (bingPattern 1 s) ≠ T c (bingPattern 0 t) := fun e => by
  have h := T.injective e
  exact absurd (bingPattern_injective (i := 1) (j := 0) h.2.1 h.2.2).1 (by decide)

/-- The image of the Bing pattern under the solid torus around the component `c` does not meet
the other components. -/
theorem bingPattern_apply_ne_component (T : Tube L) {c i : Fin n} (hi : i ≠ c) (j : Fin 2)
    (s t : ℝ) : T c (bingPattern j s) ≠ L i t := fun e => by
  rw [← T.core i t] at e
  exact hi (T.injective e).1.symm

/-- The link made of the components of `L` other than `c` and of the image of the Bing pattern
under the solid torus `T c`: the curve `0` takes the number of `c` and the curve `1` comes
last. -/
noncomputable def bingLink (T : Tube L) (c : Fin n) : Link (𝓡 3) M (n + 1) :=
  haveI := L.isManifold
  haveI := L.t2Space
  Link.ofKnots
    (Fin.lastCases (motive := fun _ => Link (𝓡 3) M 1) (bingKnot T c 1)
      fun i => if i = c then bingKnot T c 0 else L.component i)
    (pairwise_disjoint_carrier _ fun i j s t => by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact fun _ => rfl
        | cast j =>
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro e
          exfalso
          by_cases hj : j = c
          · rw [if_pos hj] at e
            exact bingPattern_apply_ne T c s t e
          · rw [if_neg hj] at e
            exact bingPattern_apply_ne_component T hj 1 s t e
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro e
          exfalso
          by_cases hi : i = c
          · rw [if_pos hi] at e
            exact bingPattern_apply_ne T c t s e.symm
          · rw [if_neg hi] at e
            exact bingPattern_apply_ne_component T hi 1 t s e.symm
        | cast j =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          intro e
          by_cases hi : i = c <;> by_cases hj : j = c
          · rw [hi, hj]
          · rw [if_pos hi, if_neg hj] at e
            exact absurd e (bingPattern_apply_ne_component T hj 0 s t)
          · rw [if_neg hi, if_pos hj] at e
            exact absurd e.symm (bingPattern_apply_ne_component T hi 0 t s)
          · rw [if_neg hi, if_neg hj] at e
            exact congrArg Fin.castSucc (L.injective e).1)

/-- The last component of `bingLink T c` is the image of the curve `1` of the Bing pattern. -/
theorem bingLink_last (T : Tube L) (c : Fin n) (s : ℝ) :
    bingLink T c (Fin.last n) s = T c (bingPattern 1 s) := by
  simp [bingLink]

/-- The component of `bingLink T c` with the number of `c` is the image of the curve `0` of the
Bing pattern. -/
theorem bingLink_castSucc_self (T : Tube L) (c : Fin n) (s : ℝ) :
    bingLink T c c.castSucc s = T c (bingPattern 0 s) := by
  simp [bingLink]

/-- The other components of `bingLink T c` are those of the link. -/
theorem bingLink_castSucc_of_ne (T : Tube L) {c i : Fin n} (hi : i ≠ c) (s : ℝ) :
    bingLink T c i.castSucc s = L i s := by
  simp [bingLink, hi]

end Tubes

/-! ### Bing doubles -/

section Doubles

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {c : Fin n}
  {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}

/-- Every zero-framed tube around a link gives a Bing double along each component: the link made
of the other components and of the image of the Bing pattern. -/
theorem isBingDouble_bingLink (T : Tube L) (hT : T.IsZeroFramed) (c : Fin n) :
    L.IsBingDouble c (bingLink T c) :=
  ⟨T, hT, fun _ hi s => bingLink_castSucc_of_ne T hi s, bingLink_castSucc_self T c,
    bingLink_last T c⟩

/-- Every link of the 3-sphere has a Bing double along each of its components. -/
theorem exists_isBingDouble (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (c : Fin n) : ∃ L', L.IsBingDouble c L' := by
  obtain ⟨T, hT⟩ := Tube.exists_isZeroFramed_sphere L
  exact ⟨bingLink T c, isBingDouble_bingLink T hT c⟩

/-- A Bing double along `c` keeps the other components, as parametrized knots. -/
theorem _root_.Knot.Link.IsBingDouble.component_castSucc (h : L.IsBingDouble c L') {i : Fin n}
    (hi : i ≠ c) :
    L'.component i.castSucc = L.component i := by
  obtain ⟨T, -, h₁, -, -⟩ := h
  exact Link.ext fun _ s => h₁ i hi s

/-- The two new components of a Bing double along `c` lie in the open solid torus of a
zero-framed tube around `c`, within half its radius. -/
theorem _root_.Knot.Link.IsBingDouble.exists_tube (h : L.IsBingDouble c L') :
    ∃ T : Tube L, T.IsZeroFramed ∧ ∀ s,
      L' c.castSucc s ∈ T c '' (Set.univ ×ˢ closedBall (0 : ℂ) (1 / 2)) ∧
        L' (Fin.last n) s ∈ T c '' (Set.univ ×ˢ closedBall (0 : ℂ) (1 / 2)) := by
  obtain ⟨T, hT, -, h₂, h₃⟩ := h
  refine ⟨T, hT, fun s => ⟨?_, ?_⟩⟩
  · rw [h₂]
    exact ⟨_, ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 (norm_bingPattern_snd_le 0 s)⟩, rfl⟩
  · rw [h₃]
    exact ⟨_, ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 (norm_bingPattern_snd_le 1 s)⟩, rfl⟩

/-- The two new components of a Bing double do not meet the components that are kept. -/
theorem _root_.Knot.Link.IsBingDouble.apply_ne (h : L.IsBingDouble c L') {i : Fin n} (hi : i ≠ c)
    (s t : ℝ) :
    L' c.castSucc s ≠ L i t ∧ L' (Fin.last n) s ≠ L i t := by
  obtain ⟨T, -, -, h₂, h₃⟩ := h
  rw [h₂, h₃]
  exact ⟨bingPattern_apply_ne_component T hi 0 s t, bingPattern_apply_ne_component T hi 1 s t⟩

/-- The two new components of a Bing double pass through the component that was doubled: the
first one at the parameters `2π/3` and `-2π/3` of that component, the second one at `π/3` and
`5π/3`, where the curves of the pattern cross the core. -/
theorem _root_.Knot.Link.IsBingDouble.apply_core (h : L.IsBingDouble c L') :
    L' c.castSucc (π / 2) = L c (2 * π / 3) ∧ L' c.castSucc (-(π / 2)) = L c (-(2 * π / 3)) ∧
      L' (Fin.last n) (-(π / 2)) = L c (π / 3) ∧ L' (Fin.last n) (π / 2) = L c (5 * π / 3) := by
  obtain ⟨T, -, -, h₂, h₃⟩ := h
  have e : (⟨0, 0⟩ : ℂ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₂, ← T.core, bingPattern_zero, cos_pi_div_two, sin_pi_div_two, zero_div, mul_one, e]
  · rw [h₂, ← T.core, bingPattern_zero, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two,
      zero_div, mul_neg, mul_one, e]
  · rw [h₃, ← T.core, bingPattern_one, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two,
      zero_div, mul_neg, mul_one, e]
    congr 2
    ring
  · rw [h₃, ← T.core, bingPattern_one, cos_pi_div_two, sin_pi_div_two, zero_div, mul_one, e]
    congr 2
    ring

/-- A link that still has the component `c` of `L` in its place is no Bing double of `L` along
`c`: adding a component to a link is not a Bing doubling. -/
theorem not_isBingDouble_of_apply_castSucc_eq (h : ∀ s, L' c.castSucc s = L c s) :
    ¬ L.IsBingDouble c L' := by
  rintro ⟨T, -, -, h₂, -⟩
  have e := (h₂ 0).symm.trans (h 0)
  rw [← T.core, bingPattern_zero] at e
  have h0 := congrArg Complex.re (T.injective e).2.1
  simp at h0

end Doubles

/-! ### Iterated Bing doubles of the Hopf link -/

section Iterated

open Link

/-- An iterated Bing double of the Hopf link has at least two components. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.two_le {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsIteratedBingDouble) :
    2 ≤ n := by
  induction h with
  | hopf => exact le_rfl
  | double c _ _ ih => omega
  | equiv _ _ ih => exact ih

/-- The Hopf link `Knot.Link.hopfSphere` of the 3-sphere, from which the iterated Bing doubles and
Milnor's links start, is the image in the 3-sphere of the standard Hopf link `Knot.hopfLink` of
`ℝ³`, and it is the iterated Bing double with no doubling. -/
theorem hopfSphere_eq_toSphere_hopfLink :
    Link.hopfSphere = hopfLink.toSphere ∧ Link.hopfSphere.IsIteratedBingDouble :=
  ⟨rfl, .hopf⟩

/-- An iterated Bing double of the Hopf link with two components is the Hopf link, as an
unoriented link. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.unorientedEquivalent_of_eq_two {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsIteratedBingDouble) :
    ∀ hn : n = 2, hopfLink.toSphere.UnorientedEquivalent (hn ▸ L) := by
  induction h with
  | hopf => exact fun _ => UnorientedEquivalent.refl _
  | double c hL _ _ =>
    intro hn
    have := hL.two_le
    omega
  | equiv _ he ih =>
    intro hn
    subst hn
    exact (ih rfl).trans he

/-- With two components, the iterated Bing doubles of the Hopf link are the links equivalent to
the Hopf link: no doubling has been made. -/
theorem isIteratedBingDouble_two_iff
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} :
    L.IsIteratedBingDouble ↔ hopfLink.toSphere.UnorientedEquivalent L :=
  ⟨fun h => h.unorientedEquivalent_of_eq_two rfl, fun h => .equiv .hopf h⟩

/-- The Hopf link is an iterated Bing double of the Hopf link. -/
theorem isIteratedBingDouble_hopfLink : hopfLink.toSphere.IsIteratedBingDouble := .hopf

/-- The mirror image of the Hopf link, the Hopf link of linking number `+1`, is an iterated Bing
double of the Hopf link: it is the Hopf link with one component reversed. -/
theorem isIteratedBingDouble_mirror_hopfLink : hopfLink.mirror.toSphere.IsIteratedBingDouble := by
  refine isIteratedBingDouble_two_iff.2 (unorientedEquivalent_toSphere_iff.2 ?_)
  rw [Standard.Sanity.mirror_hopfLink]
  exact unorientedEquivalent_reorient _ _

/-- The trivial link with two components is not an iterated Bing double of the Hopf link. -/
theorem not_isIteratedBingDouble_trivialLink : ¬ (trivialLink 2).toSphere.IsIteratedBingDouble :=
  fun h => not_unorientedEquivalent_hopfLink_unlink (unorientedEquivalent_trivialLink_iff_unlink.1
    (unorientedEquivalent_toSphere_iff.1 (isIteratedBingDouble_two_iff.1 h)))

/-- A knot is not an iterated Bing double of the Hopf link. -/
theorem not_isIteratedBingDouble_knot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ¬ K.IsIteratedBingDouble :=
  fun h => absurd h.two_le (by norm_num)

/-- Every Bing double of the Hopf link is an iterated Bing double of the Hopf link, with three
components. -/
theorem _root_.Knot.Link.IsBingDouble.isIteratedBingDouble_of_hopfLink {c : Fin 2}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : hopfLink.toSphere.IsBingDouble c L') : L'.IsIteratedBingDouble :=
  .double c .hopf h

end Iterated

/-! ### Milnor's links -/

section Milnor

open Link

/-- Nothing is reached from the Hopf link by `-1` doublings. -/
theorem not_isMilnorChain_zero (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + 1))
    (a b : Fin (0 + 1)) : ¬ IsMilnorChain 0 L a b := fun h => h

/-- With no doubling the chain is at the Hopf link, whose two components are marked. -/
theorem isMilnorChain_one_iff {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1)}
    {a b : Fin (1 + 1)} : IsMilnorChain 1 L a b ↔ L = hopfLink.toSphere ∧ a = 0 ∧ b = 1 :=
  Iff.rfl

/-- One more doubling: the link doubled is the end of a chain, it is doubled along one of its two
marked components, and the two components created are marked. -/
theorem isMilnorChain_succ_iff {k : ℕ}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1 + 1)}
    {a' b' : Fin (k + 1 + 1 + 1)} :
    IsMilnorChain (k + 2) L' a' b' ↔
      ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1))
        (a b c : Fin (k + 1 + 1)), IsMilnorChain (k + 1) L a b ∧ (c = a ∨ c = b) ∧
          L.IsBingDouble c L' ∧ a' = c.castSucc ∧ b' = Fin.last (k + 1 + 1) :=
  Iff.rfl

/-- A chain of doublings starts from the Hopf link: `k ≥ 1`. -/
theorem _root_.Knot.Link.IsMilnorChain.one_le {k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)} {a b : Fin (k + 1)}
    (h : IsMilnorChain k L a b) : 1 ≤ k := by
  rcases k with _ | k
  · exact absurd h (not_isMilnorChain_zero L a b)
  · omega

/-- The two components created by the last doubling are different. -/
theorem _root_.Knot.Link.IsMilnorChain.ne :
    ∀ {k : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
      {a b : Fin (k + 1)}, IsMilnorChain k L a b → a ≠ b
  | 0, L, a, b, h => absurd h (not_isMilnorChain_zero L a b)
  | 1, _, _, _, h => by
    obtain ⟨-, rfl, rfl⟩ := isMilnorChain_one_iff.1 h
    decide
  | k + 2, _, _, _, h => by
    obtain ⟨L, a, b, c, -, -, -, rfl, rfl⟩ := isMilnorChain_succ_iff.1 h
    exact (Fin.castSucc_lt_last c).ne

/-- The links of a chain of doublings are iterated Bing doubles of the Hopf link. -/
theorem _root_.Knot.Link.IsMilnorChain.isIteratedBingDouble :
    ∀ {k : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
      {a b : Fin (k + 1)}, IsMilnorChain k L a b → L.IsIteratedBingDouble
  | 0, L, a, b, h => absurd h (not_isMilnorChain_zero L a b)
  | 1, _, _, _, h => by
    obtain ⟨rfl, -, -⟩ := isMilnorChain_one_iff.1 h
    exact .hopf
  | k + 2, _, _, _, h => by
    obtain ⟨L, a, b, c, hch, -, hd, -, -⟩ := isMilnorChain_succ_iff.1 h
    exact .double c hch.isIteratedBingDouble hd

variable {k : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}

/-- Every Milnor link is an iterated Bing double of the Hopf link. -/
theorem _root_.Knot.Link.IsMilnorLink.isIteratedBingDouble (h : L.IsMilnorLink k) :
    L.IsIteratedBingDouble := by
  obtain ⟨L₀, a, b, hch, he⟩ := h
  exact .equiv hch.isIteratedBingDouble he

/-- There is no Milnor link `L₁`: a knot is not a Milnor link. -/
theorem not_isMilnorLink_zero (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + 1)) :
    ¬ K.IsMilnorLink 0 := by
  rintro ⟨L₀, a, b, hch, -⟩
  exact not_isMilnorChain_zero L₀ a b hch

/-- Milnor's link `L₂` is the Hopf link: a link with two components is `L₂` exactly if it is
equivalent to the Hopf link as an unoriented link. -/
theorem isMilnorLink_one_iff {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1)} :
    L.IsMilnorLink 1 ↔ hopfLink.toSphere.UnorientedEquivalent L := by
  constructor
  · rintro ⟨L₀, a, b, hch, he⟩
    obtain ⟨rfl, -, -⟩ := isMilnorChain_one_iff.1 hch
    exact he
  · exact fun h => ⟨_, 0, 1, isMilnorChain_one_iff.2 ⟨rfl, rfl, rfl⟩, h⟩

/-- The Hopf link is Milnor's link `L₂`. -/
theorem isMilnorLink_one_hopfLink : hopfLink.toSphere.IsMilnorLink 1 :=
  isMilnorLink_one_iff.2 (UnorientedEquivalent.refl _)

/-- The Hopf link of linking number `+1`, the mirror image of `Knot.hopfLink`, is Milnor's link
`L₂` as well. -/
theorem isMilnorLink_one_mirror_hopfLink : hopfLink.mirror.toSphere.IsMilnorLink 1 :=
  isMilnorLink_one_iff.2 (isIteratedBingDouble_two_iff.1 isIteratedBingDouble_mirror_hopfLink)

/-- The trivial link with two components is not Milnor's link `L₂`. -/
theorem not_isMilnorLink_one_trivialLink : ¬ (trivialLink 2).toSphere.IsMilnorLink 1 :=
  fun h => not_isIteratedBingDouble_trivialLink h.isIteratedBingDouble

/-- Being a Milnor link is a property of unoriented links with unnumbered components. -/
theorem _root_.Knot.Link.IsMilnorLink.of_unorientedEquivalent
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)} (h : L.IsMilnorLink k)
    (he : L.UnorientedEquivalent L') : L'.IsMilnorLink k := by
  obtain ⟨L₀, a, b, hch, he₀⟩ := h
  exact ⟨L₀, a, b, hch, he₀.trans he⟩

/-- A chain of doublings can be continued: for every `k ≥ 1` there is a chain of `k - 1`
doublings. -/
theorem exists_isMilnorChain (k : ℕ) (hk : 1 ≤ k) :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (a b : Fin (k + 1)),
      IsMilnorChain k L a b := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨_, 0, 1, isMilnorChain_one_iff.2 ⟨rfl, rfl, rfl⟩⟩
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨L, a, b, h⟩ := ih
    obtain ⟨L', hL'⟩ := exists_isBingDouble L b
    exact ⟨L', _, _, isMilnorChain_succ_iff.2 ⟨L, a, b, b, h, Or.inr rfl, hL', rfl, rfl⟩⟩

/-- Milnor's link `L_{k+1}` exists for every `k ≥ 1`. -/
theorem exists_isMilnorLink (k : ℕ) (hk : 1 ≤ k) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1), L.IsMilnorLink k := by
  obtain ⟨L, a, b, h⟩ := exists_isMilnorChain k hk
  exact ⟨L, L, a, b, h, UnorientedEquivalent.refl _⟩

/-- Iterated Bing doubles of the Hopf link exist with any number `n ≥ 2` of components. -/
theorem exists_isIteratedBingDouble (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, L.IsIteratedBingDouble := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L, hL⟩ := exists_isMilnorLink m (by omega)
  exact ⟨L, hL.isIteratedBingDouble⟩

/-- Milnor's link `L₃` is the Bing double of the Hopf link along either of its components. -/
theorem isMilnorLink_two_iff {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)} :
    L.IsMilnorLink 2 ↔ ∃ (c : Fin 2)
      (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)),
        hopfLink.toSphere.IsBingDouble c L' ∧ L'.UnorientedEquivalent L := by
  constructor
  · rintro ⟨L₀, a, b, hch, he⟩
    obtain ⟨L₁, a₁, b₁, c, h₁, -, hd, -, -⟩ := isMilnorChain_succ_iff.1 hch
    obtain ⟨rfl, -, -⟩ := isMilnorChain_one_iff.1 h₁
    exact ⟨c, L₀, hd, he⟩
  · rintro ⟨c, L', hd, he⟩
    have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    exact ⟨L', _, _, isMilnorChain_succ_iff.2
      ⟨_, 0, 1, c, isMilnorChain_one_iff.2 ⟨rfl, rfl, rfl⟩, hc c, hd, rfl, rfl⟩, he⟩

/-- Milnor's link `L₄`: the Hopf link is doubled along a component `c`, and the result is
doubled along one of the two components that this first doubling created, the one numbered `c`
or the last one; the component of the Hopf link that was kept is not doubled. -/
theorem isMilnorLink_three_iff
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1)} :
    L.IsMilnorLink 3 ↔ ∃ (c : Fin 2)
      (L₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)) (c₁ : Fin 3)
      (L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1)),
        hopfLink.toSphere.IsBingDouble c L₁ ∧ (c₁ = c.castSucc ∨ c₁ = Fin.last 2) ∧
          L₁.IsBingDouble c₁ L₂ ∧ L₂.UnorientedEquivalent L := by
  constructor
  · rintro ⟨L₀, a, b, hch, he⟩
    obtain ⟨L₁, a₁, b₁, c₁, h₁, hc₁, hd₁, -, -⟩ := isMilnorChain_succ_iff.1 hch
    obtain ⟨L₂, a₂, b₂, c, h₂, -, hd, rfl, rfl⟩ := isMilnorChain_succ_iff.1 h₁
    obtain ⟨rfl, -, -⟩ := isMilnorChain_one_iff.1 h₂
    exact ⟨c, L₁, c₁, L₀, hd, hc₁, hd₁, he⟩
  · rintro ⟨c, L₁, c₁, L₂, hd, hc₁, hd₁, he⟩
    have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    exact ⟨L₂, _, _, isMilnorChain_succ_iff.2 ⟨L₁, _, _, c₁, isMilnorChain_succ_iff.2
      ⟨_, 0, 1, c, isMilnorChain_one_iff.2 ⟨rfl, rfl, rfl⟩, hc c, hd, rfl, rfl⟩, hc₁, hd₁, rfl,
        rfl⟩, he⟩

/-- **The chain rule.**  Double the Hopf link along its first component, and the result along the
component that was kept.  The link obtained is an iterated Bing double of the Hopf link, but it
does not continue Milnor's chain: with the two components created last as marked components, it
is not reached by the rule, which allows the second doubling only along one of the two
components created by the first. -/
theorem exists_isIteratedBingDouble_not_isMilnorChain :
    ∃ (L₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1))
      (L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1)),
      hopfLink.toSphere.IsBingDouble 0 L₁ ∧ L₁.IsMilnorLink 2 ∧ L₁.IsBingDouble 1 L₂ ∧
        L₂.IsIteratedBingDouble ∧ ¬ IsMilnorChain 3 L₂ 1 (Fin.last 3) := by
  obtain ⟨L₁, h₁⟩ := exists_isBingDouble hopfLink.toSphere 0
  obtain ⟨L₂, h₂⟩ := exists_isBingDouble L₁ 1
  refine ⟨L₁, L₂, h₁, isMilnorLink_two_iff.2 ⟨0, L₁, h₁, Link.UnorientedEquivalent.refl _⟩, h₂,
    .double 1 h₁.isIteratedBingDouble_of_hopfLink h₂, fun hch => ?_⟩
  obtain ⟨L, a, b, c, hL, hc, hd, ha', -⟩ := isMilnorChain_succ_iff.1 hch
  obtain ⟨L₀, a₀, b₀, c₀, h0, -, hd₀, ha, hb⟩ := isMilnorChain_succ_iff.1 hL
  obtain ⟨rfl, -, -⟩ := isMilnorChain_one_iff.1 h0
  -- the second doubling of the chain is along the component `1`, so the first was too
  have hc1 : c = 1 := by
    have e : c.castSucc = (1 : Fin 3).castSucc := ha'.symm
    exact Fin.castSucc_injective _ e
  have key : ∀ x : Fin 2, (1 : Fin 3) = x.castSucc → x = 1 := by decide
  have hc₀ : c₀ = 1 := by
    rcases hc with h | h
    · exact key c₀ (by rw [← ha, ← h, hc1])
    · rw [hc1, hb] at h
      exact absurd h (by decide)
  subst hc1 hc₀
  -- so the first component of the Hopf link would still be in its place
  obtain ⟨-, -, k₁, -, -⟩ := hd
  obtain ⟨-, -, k₀, -, -⟩ := hd₀
  obtain ⟨-, -, k₂, -, -⟩ := h₂
  refine not_isBingDouble_of_apply_castSucc_eq (L := hopfLink.toSphere) (c := 0) (L' := L₁)
    (fun s => ?_) h₁
  have e1 := k₂ 0 (by decide) s
  have e2 := k₁ 0 (by decide) s
  have e3 := k₀ 0 (by decide) s
  exact e1.symm.trans (e2.trans e3)

end Milnor

/-! ### Moving the pattern inside the solid torus -/

section Moved

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The knot carried by the solid torus around the component `c` from the curve `j` of the Bing
pattern moved by the rigid motion `(θ, w) ↦ (θ + α, e^{iβ} w)` of the solid torus. -/
noncomputable def movedKnot (T : Tube L) (c : Fin n) (α β : ℝ) (j : Fin 2) : Link (𝓡 3) M 1 :=
  T.curve c (fun s => (bingPattern j s).1 + α)
    (fun s => Complex.exp (β * Complex.I) * (bingPattern j s).2) 0
    (fun s => 2 * π / 3 * cos s)
    (fun s => Complex.exp (β * Complex.I) *
      (if j = 0 then ⟨-sin s / 2, 0⟩ else ⟨0, -sin s / 2⟩))
    ((contDiff_bingPattern_fst j).add contDiff_const)
    (contDiff_const.mul (contDiff_bingPattern_snd j))
    (fun t => by rw [bingPattern_add_two_pi]; simp)
    (fun t => by rw [bingPattern_add_two_pi])
    (fun s => (hasDerivAt_bingPattern_fst j s).add_const α)
    (fun s => (hasDerivAt_bingPattern_snd j s).const_mul _)
    (fun s => (bingPattern_velocity_ne_zero j s).imp id
      fun h => mul_ne_zero (Complex.exp_ne_zero _) h)
    (fun _ _ h₂ h₁ => (bingPattern_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) h₂)
      (by simpa using h₁)).2)

/-- The moved knot is the image of the moved curve. -/
theorem movedKnot_apply (T : Tube L) (c : Fin n) (α β : ℝ) (j : Fin 2) (i : Fin 1) (s : ℝ) :
    movedKnot T c α β j i s =
      T c ((bingPattern j s).1 + α, Complex.exp (β * Complex.I) * (bingPattern j s).2) := rfl

/-- Moving the pattern at constant speed gives a smooth family of knots. -/
theorem isSmoothFamily_movedKnot (T : Tube L) (c : Fin n) (a b : ℝ) (j : Fin 2) :
    Link.IsSmoothFamily fun u => movedKnot T c (a * u) (b * u) j := by
  refine T.isSmoothFamily_of_curves c _ (fun u t => (bingPattern j t).1 + a * u)
    (fun u t => Complex.exp ((b * u : ℝ) * Complex.I) * (bingPattern j t).2) ?_ ?_
    (fun u t => rfl)
  · exact ((contDiff_bingPattern_fst j).comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  · refine ContDiff.mul ?_ ((contDiff_bingPattern_snd j).comp contDiff_snd)
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp

/-- A point of the solid torus around the component `c` is not on another component. -/
theorem tube_apply_ne_component (T : Tube L) {c i : Fin n} (hi : i ≠ c) (p : ℝ × ℂ) (t : ℝ) :
    T c p ≠ L i t := fun e => by
  rw [← T.core i t] at e
  exact hi (T.injective e).1.symm

/-- The link with two components made of two knots that do not meet. -/
noncomputable def pair (K₀ K₁ : Link (𝓡 3) M 1) (h : ∀ s t, K₀ 0 s ≠ K₁ 0 t) : Link (𝓡 3) M 2 :=
  haveI := K₀.isManifold
  haveI := K₀.t2Space
  Link.ofKnots ![K₀, K₁] (pairwise_disjoint_carrier _ fun i j s t e => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd e (h s t)
    · exact absurd e.symm (h t s)
    · rfl)

/-- The first component of a pair. -/
@[simp] theorem pair_zero (K₀ K₁ : Link (𝓡 3) M 1) (h : ∀ s t, K₀ 0 s ≠ K₁ 0 t) (s : ℝ) :
    pair K₀ K₁ h 0 s = K₀ 0 s := rfl

/-- The second component of a pair. -/
@[simp] theorem pair_one (K₀ K₁ : Link (𝓡 3) M 1) (h : ∀ s t, K₀ 0 s ≠ K₁ 0 t) (s : ℝ) :
    pair K₀ K₁ h 1 s = K₁ 0 s := rfl

/-- Two smooth families of knots that never meet form a smooth family of links with two
components. -/
theorem isSmoothFamily_pair {F G : ℝ → Link (𝓡 3) M 1} (hF : Link.IsSmoothFamily F)
    (hG : Link.IsSmoothFamily G) (h : ∀ u s t, F u 0 s ≠ G u 0 t) :
    Link.IsSmoothFamily fun u => pair (F u) (G u) (h u) := fun i => by
  fin_cases i
  · exact hF 0
  · exact hG 0

/-- The two curves of the Bing pattern, moved by the same rigid motion, do not meet. -/
theorem movedKnot_ne (T : Tube L) (c : Fin n) (α β : ℝ) (s t : ℝ) :
    movedKnot T c α β 0 0 s ≠ movedKnot T c α β 1 0 t := fun e => by
  have h := T.injective e
  exact absurd (bingPattern_injective (i := 0) (j := 1)
    (mul_left_cancel₀ (Complex.exp_ne_zero _) h.2.1) (by simpa using h.2.2)).1 (by decide)

/-- **A new component and a kept component.**  Turning the discs of the solid torus by half a
turn reverses a curve of the Bing pattern without leaving the solid torus.  So the link made of
the image of that curve and of another component of the link is isotopic to itself with the
first component reversed. -/
theorem isotopic_reorient_pair_kept (T : Tube L) {c i : Fin n} (hi : i ≠ c) (j : Fin 2) :
    (pair (bingKnot T c j) (L.component i)
      fun _ t => tube_apply_ne_component T hi _ t).IsotopicB
      ((pair (bingKnot T c j) (L.component i)
        fun _ t => tube_apply_ne_component T hi _ t).reorient ![true, false]) := by
  have hF := isSmoothFamily_pair (isSmoothFamily_movedKnot T c 0 π j)
    (Link.isSmoothFamily_const (L.component i)) (fun _ _ t => tube_apply_ne_component T hi _ t)
  have h01 := Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : pair (movedKnot T c (0 * 0) (π * 0) j) (L.component i)
      (fun _ t => tube_apply_ne_component T hi _ t) =
      pair (bingKnot T c j) (L.component i) fun _ t => tube_apply_ne_component T hi _ t := by
    refine Link.ext fun k t => ?_
    fin_cases k
    · change movedKnot T c (0 * 0) (π * 0) j 0 t = bingKnot T c j 0 t
      simp [movedKnot_apply]
    · rfl
  rw [h0] at h01
  refine h01.trans (Link.isotopic_shift ![π, 0] fun k t => ?_)
  fin_cases k
  · change bingKnot T c j 0 (-t) = movedKnot T c (0 * 1) (π * 1) j 0 (t + π)
    rw [movedKnot_apply, bingKnot_apply]
    have e : -t = π - (t + π) := by ring
    rw [e, bingPattern_pi_sub]
    simp [Complex.exp_pi_mul_I]
  · change L i t = L i (t + 0)
    rw [add_zero]

/-- **The two new components.**  The screw motion of the solid torus by half a turn along the
circle and a quarter turn of the discs exchanges the two curves of the Bing pattern and
reverses one of them.  So the link made of the images of the two curves is isotopic to itself
with the components exchanged and one of them reversed. -/
theorem isotopic_swap_pair_new (T : Tube L) (c : Fin n) :
    (pair (bingKnot T c 0) (bingKnot T c 1)
      fun s t => (bingPattern_apply_ne T c t s).symm).IsotopicB
      (((pair (bingKnot T c 0) (bingKnot T c 1)
        fun s t => (bingPattern_apply_ne T c t s).symm).reindex (Equiv.swap 0 1)).reorient
          ![false, true]) := by
  have hF := isSmoothFamily_pair (isSmoothFamily_movedKnot T c π (π / 2) 0)
    (isSmoothFamily_movedKnot T c π (π / 2) 1) (fun u s t => movedKnot_ne T c _ _ s t)
  have h01 := Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : pair (movedKnot T c (π * 0) (π / 2 * 0) 0) (movedKnot T c (π * 0) (π / 2 * 0) 1)
      (fun s t => movedKnot_ne T c _ _ s t) =
      pair (bingKnot T c 0) (bingKnot T c 1) fun s t => (bingPattern_apply_ne T c t s).symm := by
    refine Link.ext fun k t => ?_
    fin_cases k
    · change movedKnot T c (π * 0) (π / 2 * 0) 0 0 t = bingKnot T c 0 0 t
      simp [movedKnot_apply]
    · change movedKnot T c (π * 0) (π / 2 * 0) 1 0 t = bingKnot T c 1 0 t
      simp [movedKnot_apply]
  rw [h0] at h01
  have hI : Complex.exp ((π / 2 * 1 : ℝ) * Complex.I) = Complex.I := by
    rw [mul_one]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  refine h01.trans (Link.isotopic_shift ![0, π] fun k t => ?_)
  fin_cases k
  · change bingKnot T c 1 0 t = movedKnot T c (π * 1) (π / 2 * 1) 0 0 (t + 0)
    rw [movedKnot_apply, bingKnot_apply, hI, add_zero, mul_one, bingPattern_one_eq_screw]
  · change bingKnot T c 0 0 (-t) = movedKnot T c (π * 1) (π / 2 * 1) 1 0 (t + π)
    rw [movedKnot_apply, bingKnot_apply, hI, mul_one, screw_bingPattern_one, T.periodic]
    have e : π - (t + π) = -t := by ring
    rw [e]

end Moved

/-! ### Linking numbers -/

section Linking

open LinkingNumberSanity

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {c : Fin n}
  {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}

/-- A link with two components that is isotopic to itself with the first component reversed has
linking number `0`. -/
theorem sphereLinkingNumber_eq_zero_of_isotopic_reorient
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : D.IsotopicB (D.reorient ![true, false])) : D.sphereLinkingNumber 0 1 = 0 := by
  have e := sphereLinkingNumber_eq_of_isotopic h 0 1
  rw [sphereLinkingNumber_reorient_of_ne D (by decide)] at e
  omega

/-- A link with two components that is isotopic to itself with the components exchanged and one
of them reversed has linking number `0`. -/
theorem sphereLinkingNumber_eq_zero_of_isotopic_swap
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : D.IsotopicB ((D.reindex (Equiv.swap 0 1)).reorient ![false, true])) :
    D.sphereLinkingNumber 0 1 = 0 := by
  have e := sphereLinkingNumber_eq_of_isotopic h 0 1
  rw [sphereLinkingNumber_reorient_of_ne _ (by decide), sphereLinkingNumber_reindex,
    Equiv.swap_apply_left, Equiv.swap_apply_right, sphereLinkingNumber_symm D 1 0] at e
  omega

/-- The embedding of `Fin 2` that picks two different indices. -/
def twoEmb {m : ℕ} (a b : Fin m) (h : a ≠ b) : Fin 2 ↪ Fin m :=
  ⟨![a, b], fun x y e => by
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd e h
    · exact absurd e.symm h
    · rfl⟩

/-- **Linking numbers of a Bing double.**  Each of the two new components of a Bing double has
linking number `0` with every other component: with the components that were kept, and with the
other new component. -/
theorem _root_.Knot.Link.IsBingDouble.sphereLinkingNumber_eq_zero (h : L.IsBingDouble c L')
    (j : Fin (n + 1)) :
    L'.sphereLinkingNumber c.castSucc j = 0 ∧ L'.sphereLinkingNumber (Fin.last n) j = 0 := by
  obtain ⟨T, -, h₁, h₂, h₃⟩ := h
  have hcl : c.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last c).ne
  -- the two new components
  have hnew : L'.sphereLinkingNumber c.castSucc (Fin.last n) = 0 := by
    have e : L'.sublink (twoEmb c.castSucc (Fin.last n) hcl) =
        pair (bingKnot T c 0) (bingKnot T c 1) fun s t => (bingPattern_apply_ne T c t s).symm := by
      refine Link.ext fun k t => ?_
      fin_cases k
      · exact h₂ t
      · exact h₃ t
    have z := sphereLinkingNumber_eq_zero_of_isotopic_swap (isotopic_swap_pair_new T c)
    rw [← e, sphereLinkingNumber_sublink] at z
    exact z
  -- a new component and a kept one
  have hkept : ∀ i : Fin n, i ≠ c → L'.sphereLinkingNumber c.castSucc i.castSucc = 0 ∧
      L'.sphereLinkingNumber (Fin.last n) i.castSucc = 0 := by
    intro i hi
    have hic : c.castSucc ≠ i.castSucc := fun e => hi (Fin.castSucc_injective _ e).symm
    have hil : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    constructor
    · have e : L'.sublink (twoEmb c.castSucc i.castSucc hic) =
          pair (bingKnot T c 0) (L.component i) fun _ t => tube_apply_ne_component T hi _ t := by
        refine Link.ext fun k t => ?_
        fin_cases k
        · exact h₂ t
        · exact h₁ i hi t
      have z := sphereLinkingNumber_eq_zero_of_isotopic_reorient
        (isotopic_reorient_pair_kept T hi 0)
      rw [← e, sphereLinkingNumber_sublink] at z
      exact z
    · have e : L'.sublink (twoEmb (Fin.last n) i.castSucc hil) =
          pair (bingKnot T c 1) (L.component i) fun _ t => tube_apply_ne_component T hi _ t := by
        refine Link.ext fun k t => ?_
        fin_cases k
        · exact h₃ t
        · exact h₁ i hi t
      have z := sphereLinkingNumber_eq_zero_of_isotopic_reorient
        (isotopic_reorient_pair_kept T hi 1)
      rw [← e, sphereLinkingNumber_sublink] at z
      exact z
  induction j using Fin.lastCases with
  | last => exact ⟨hnew, sphereLinkingNumber_self L' _⟩
  | cast i =>
    by_cases hi : i = c
    · subst hi
      exact ⟨sphereLinkingNumber_self L' _, by rw [sphereLinkingNumber_symm]; exact hnew⟩
    · exact hkept i hi

/-- A Bing double keeps the linking numbers of the components that are kept. -/
theorem _root_.Knot.Link.IsBingDouble.sphereLinkingNumber_castSucc (h : L.IsBingDouble c L')
    {i j : Fin n} (hi : i ≠ c) (hj : j ≠ c) :
    L'.sphereLinkingNumber i.castSucc j.castSucc = L.sphereLinkingNumber i j := by
  obtain ⟨T, -, h₁, -, -⟩ := h
  by_cases hij : i = j
  · subst hij
    rw [sphereLinkingNumber_self, sphereLinkingNumber_self]
  · have hij' : i.castSucc ≠ j.castSucc := fun e => hij (Fin.castSucc_injective _ e)
    have e : L'.sublink (twoEmb i.castSucc j.castSucc hij') = L.sublink (twoEmb i j hij) := by
      refine Link.ext fun k t => ?_
      fin_cases k
      · exact h₁ i hi t
      · exact h₁ j hj t
    have z := sphereLinkingNumber_sublink L' (twoEmb i.castSucc j.castSucc hij') 0 1
    rw [e, sphereLinkingNumber_sublink] at z
    exact z.symm

/-- Links that are equivalent as unoriented links are algebraically split together. -/
theorem isAlgebraicallySplit_of_unorientedEquivalent
    {L₁ L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L₁.UnorientedEquivalent L₂) (h₁ : L₁.IsAlgebraicallySplit) :
    L₂.IsAlgebraicallySplit := by
  obtain ⟨σ, ε, hiso⟩ := h
  refine (isAlgebraicallySplit_iff_of_isotopic hiso).1
    ((isAlgebraicallySplit_reorient _ ε).2 fun i j hij => ?_)
  rw [sphereLinkingNumber_reindex]
  exact h₁ _ _ fun e => hij (σ.injective e)

/-- **Iterated Bing doubles are algebraically split.**  In an iterated Bing double of the Hopf
link with at least three components, any two components have linking number `0`. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.isAlgebraicallySplit :
    ∀ {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
      L.IsIteratedBingDouble → 3 ≤ n → L.IsAlgebraicallySplit := by
  intro n L h
  induction h with
  | hopf => intro h3; omega
  | @double n L L' c hL hd ih =>
    intro h3 x y hxy
    induction x using Fin.lastCases with
    | last => exact (hd.sphereLinkingNumber_eq_zero y).2
    | cast i =>
      by_cases hi : i = c
      · subst hi
        exact (hd.sphereLinkingNumber_eq_zero y).1
      · induction y using Fin.lastCases with
        | last =>
          rw [sphereLinkingNumber_symm]
          exact (hd.sphereLinkingNumber_eq_zero _).2
        | cast j =>
          by_cases hj : j = c
          · subst hj
            rw [sphereLinkingNumber_symm]
            exact (hd.sphereLinkingNumber_eq_zero _).1
          · rw [hd.sphereLinkingNumber_castSucc hi hj]
            have hij : i ≠ j := fun e => hxy (congrArg Fin.castSucc e)
            have h3' : 3 ≤ n := by
              by_contra hlt
              have h1 := i.isLt
              have h2 := j.isLt
              have h4 := c.isLt
              have e1 : (i : ℕ) ≠ c := fun e => hi (Fin.ext e)
              have e2 : (j : ℕ) ≠ c := fun e => hj (Fin.ext e)
              have e3 : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
              omega
            exact ih h3' i j hij
  | equiv hL he ih =>
    intro h3
    exact isAlgebraicallySplit_of_unorientedEquivalent he (ih h3)

/-- **Linking numbers tell the Hopf link from its Bing doubles.**  An iterated Bing double of
the Hopf link is algebraically split exactly if it has at least three components: the two
components of the Hopf link have linking number `-1`, and the new components of a doubling have
linking number `0` with all the others. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.isAlgebraicallySplit_iff {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsIteratedBingDouble) :
    L.IsAlgebraicallySplit ↔ 3 ≤ n := by
  refine ⟨fun hs => ?_, h.isAlgebraicallySplit⟩
  by_contra h3
  have h2 := h.two_le
  obtain rfl : n = 2 := by omega
  exact not_isAlgebraicallySplit_hopfLink
    (isAlgebraicallySplit_of_unorientedEquivalent (isIteratedBingDouble_two_iff.1 h).symm hs)

/-- **Milnor's links are algebraically split.**  For `k ≥ 2`, any two components of Milnor's
link `L_{k+1}` have linking number `0`; the two components of `L₂`, the Hopf link, do not. -/
theorem _root_.Knot.Link.IsMilnorLink.isAlgebraicallySplit_iff {k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)} (h : L.IsMilnorLink k) :
    L.IsAlgebraicallySplit ↔ 2 ≤ k := by
  rw [h.isIteratedBingDouble.isAlgebraicallySplit_iff]
  omega

/-- The Hopf link with a distant circle, a link with three components two of which have linking
number `-1`, is not an iterated Bing double of the Hopf link. -/
theorem not_isIteratedBingDouble_hopfWithCircle :
    ¬ hopfWithCircle.toSphere.IsIteratedBingDouble := fun h =>
  not_isAlgebraicallySplit_hopfWithCircle (h.isAlgebraicallySplit le_rfl)

/-- The Hopf link with a distant circle is not Milnor's link `L₃`. -/
theorem not_isMilnorLink_two_hopfWithCircle : ¬ hopfWithCircle.toSphere.IsMilnorLink 2 :=
  fun h => not_isIteratedBingDouble_hopfWithCircle h.isIteratedBingDouble

/-- No Bing double of the Hopf link is the Hopf link with a distant circle, even up to
equivalence: after the doubling all linking numbers are `0`. -/
theorem not_unorientedEquivalent_hopfWithCircle_of_isBingDouble {c : Fin 2}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : hopfLink.toSphere.IsBingDouble c L') :
    ¬ L'.UnorientedEquivalent hopfWithCircle.toSphere := fun he =>
  not_isIteratedBingDouble_hopfWithCircle (.equiv h.isIteratedBingDouble_of_hopfLink he)

/-- **The two new components of a Bing double form a chain.**  They are carried by a
zero-framed tube around the doubled component from two closed curves `γ 0`, `γ 1` of the solid
torus, and in the universal cover `ℂ × ℝ = ℝ³` of the open solid torus the lift of `γ 0` is
linked with exactly two lifts of `γ 1`, the two next to it, once with each and in opposite
senses: the Gauss linking integrals are `-4π`, `4π` and `0`. -/
theorem _root_.Knot.Link.IsBingDouble.exists_chain (h : L.IsBingDouble c L') :
    ∃ (T : Tube L) (γ : Fin 2 → ℝ → ℝ × ℂ), T.IsZeroFramed ∧
      (∀ s, L' c.castSucc s = T c (γ 0 s)) ∧ (∀ s, L' (Fin.last n) s = T c (γ 1 s)) ∧
      ∀ m : ℤ, linkingIntegral (fun s => !₂[(γ 0 s).2.re, (γ 0 s).2.im, (γ 0 s).1])
        (fun s => !₂[(γ 1 s).2.re, (γ 1 s).2.im, (γ 1 s).1 + m * (2 * π)]) =
          if m = 0 then -(4 * π) else if m = -1 then 4 * π else 0 := by
  obtain ⟨T, hT, -, h₂, h₃⟩ := h
  refine ⟨T, bingPattern, hT, h₂, h₃, fun m => ?_⟩
  have e : liftedPattern 0 0 = fun s =>
      !₂[(bingPattern 0 s).2.re, (bingPattern 0 s).2.im, (bingPattern 0 s).1] := by
    funext s
    simp [liftedPattern]
  rw [← e]
  exact linkingIntegral_liftedPattern_int m

/-- **Doubling an iterated Bing double.**  A Bing double of an iterated Bing double of the Hopf
link is an iterated Bing double again, and its two new components are clasped: they are carried
by a zero-framed tube around the doubled component from two closed curves of the solid torus
whose lifts to the universal cover `ℂ × ℝ = ℝ³` form a chain, the lift of the first being linked
once with each of the two neighbouring lifts of the second, in opposite senses, and with no
other lift. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.double_chain (hL : L.IsIteratedBingDouble)
    (h : L.IsBingDouble c L') :
    L'.IsIteratedBingDouble ∧ ∃ (T : Tube L) (γ : Fin 2 → ℝ → ℝ × ℂ), T.IsZeroFramed ∧
      (∀ s, L' c.castSucc s = T c (γ 0 s)) ∧ (∀ s, L' (Fin.last n) s = T c (γ 1 s)) ∧
      ∀ m : ℤ, linkingIntegral (fun s => !₂[(γ 0 s).2.re, (γ 0 s).2.im, (γ 0 s).1])
        (fun s => !₂[(γ 1 s).2.re, (γ 1 s).2.im, (γ 1 s).1 + m * (2 * π)]) =
          if m = 0 then -(4 * π) else if m = -1 then 4 * π else 0 :=
  ⟨.double c hL h, h.exists_chain⟩

/-- **Milnor's links, one doubling at a time.**  For `k ≥ 1`, Milnor's link `L_{k+2}` is
equivalent to a Bing double `L₂` of Milnor's link `L_{k+1}`, and the two new components of `L₂`
are clasped: they are carried by a zero-framed tube around the doubled component from two closed
curves of the solid torus whose lifts to the universal cover `ℂ × ℝ = ℝ³` form a chain, the lift
of the first being linked once with each of the two neighbouring lifts of the second, in
opposite senses, and with no other lift. -/
theorem _root_.Knot.Link.IsMilnorLink.exists_isBingDouble_chain {k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1 + 1)}
    (h : L.IsMilnorLink (k + 2)) :
    ∃ (L₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1)) (c : Fin (k + 1 + 1))
      (L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1 + 1)) (T : Tube L₁)
      (γ : Fin 2 → ℝ → ℝ × ℂ), L₁.IsMilnorLink (k + 1) ∧ L₁.IsBingDouble c L₂ ∧
        L₂.UnorientedEquivalent L ∧ T.IsZeroFramed ∧
        (∀ s, L₂ c.castSucc s = T c (γ 0 s)) ∧ (∀ s, L₂ (Fin.last (k + 1 + 1)) s = T c (γ 1 s)) ∧
        ∀ m : ℤ, linkingIntegral (fun s => !₂[(γ 0 s).2.re, (γ 0 s).2.im, (γ 0 s).1])
          (fun s => !₂[(γ 1 s).2.re, (γ 1 s).2.im, (γ 1 s).1 + m * (2 * π)]) =
            if m = 0 then -(4 * π) else if m = -1 then 4 * π else 0 := by
  obtain ⟨L₀, a', b', hch, he⟩ := h
  obtain ⟨L₁, a, b, c, hch₁, -, hd, -, -⟩ := isMilnorChain_succ_iff.1 hch
  obtain ⟨T, γ, hT, h₂, h₃, hlk⟩ := hd.exists_chain
  exact ⟨L₁, c, L₀, T, γ, ⟨L₁, a, b, hch₁, Link.UnorientedEquivalent.refl _⟩, hd, he, hT, h₂, h₃,
    hlk⟩

/-- **Milnor's link `L₃` from the pattern.**  Some zero-framed tube `T` around the Hopf link
carries Milnor's link `L₃`, an iterated Bing double of the Hopf link: its components are the
second component of the Hopf link and the images of the two curves of the Bing pattern in the
solid torus around the first component.  These two curves are clasped: their lifts to the
universal cover `ℂ × ℝ = ℝ³` of the open solid torus have Gauss linking integral `-4π`. -/
theorem exists_isMilnorLink_two_clasped :
    ∃ (T : Tube hopfLink.toSphere)
      (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)),
      T.IsZeroFramed ∧ L'.IsMilnorLink 2 ∧ L'.IsIteratedBingDouble ∧
        (∀ s, L' (Fin.castSucc 0) s = T 0 (bingPattern 0 s)) ∧
        (∀ s, L' (Fin.castSucc 1) s = hopfLink.toSphere 1 s) ∧
        (∀ s, L' (Fin.last 2) s = T 0 (bingPattern 1 s)) ∧
        linkingIntegral
          (fun s => !₂[(bingPattern 0 s).2.re, (bingPattern 0 s).2.im, (bingPattern 0 s).1])
          (fun s => !₂[(bingPattern 1 s).2.re, (bingPattern 1 s).2.im, (bingPattern 1 s).1]) =
            -(4 * π) := by
  obtain ⟨T, hT⟩ := Tube.exists_isZeroFramed_sphere hopfLink.toSphere
  have hd := isBingDouble_bingLink T hT 0
  exact ⟨T, bingLink T 0, hT,
    isMilnorLink_two_iff.2 ⟨0, _, hd, Link.UnorientedEquivalent.refl _⟩,
    hd.isIteratedBingDouble_of_hopfLink, bingLink_castSucc_self T 0,
    bingLink_castSucc_of_ne T (c := 0) (i := 1) (by decide), bingLink_last T 0,
    linkingIntegral_bingPattern⟩

end Linking

/-! ### The double does not depend on the tube -/

section Carried

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link made of the components of `L` other than `c` and of two knots in place of `c`, the
first with the number of `c` and the second coming last, when the two knots lie in the solid
torus `T c` of a tube and do not meet. -/
noncomputable def replaceLink (T : Tube L) (c : Fin n) (K₀ K₁ : Link (𝓡 3) M 1)
    (h₀ : ∀ s, K₀ 0 s ∈ Set.range (T c)) (h₁ : ∀ s, K₁ 0 s ∈ Set.range (T c))
    (hne : ∀ s t, K₀ 0 s ≠ K₁ 0 t) : Link (𝓡 3) M (n + 1) :=
  haveI := L.isManifold
  haveI := L.t2Space
  Link.ofKnots
    (Fin.lastCases (motive := fun _ => Link (𝓡 3) M 1) K₁
      fun i => if i = c then K₀ else L.component i)
    (pairwise_disjoint_carrier _ fun i j s t => by
      have key : ∀ (K : Link (𝓡 3) M 1), (∀ s, K 0 s ∈ Set.range (T c)) → ∀ {i : Fin n},
          i ≠ c → ∀ s t, K 0 s ≠ L i t := fun K hK i hi s t => by
        obtain ⟨p, hp⟩ := hK s
        rw [← hp]
        exact tube_apply_ne_component T hi p t
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact fun _ => rfl
        | cast j =>
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro e
          exfalso
          by_cases hj : j = c
          · rw [if_pos hj] at e
            exact hne t s e.symm
          · rw [if_neg hj] at e
            exact key K₁ h₁ hj s t e
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro e
          exfalso
          by_cases hi : i = c
          · rw [if_pos hi] at e
            exact hne s t e
          · rw [if_neg hi] at e
            exact key K₁ h₁ hi t s e.symm
        | cast j =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          intro e
          by_cases hi : i = c <;> by_cases hj : j = c
          · rw [hi, hj]
          · rw [if_pos hi, if_neg hj] at e
            exact absurd e (key K₀ h₀ hj s t)
          · rw [if_neg hi, if_pos hj] at e
            exact absurd e.symm (key K₀ h₀ hi t s)
          · rw [if_neg hi, if_neg hj] at e
            exact congrArg Fin.castSucc (L.injective e).1)

variable (T : Tube L) (c : Fin n) (K₀ K₁ : Link (𝓡 3) M 1)
  (h₀ : ∀ s, K₀ 0 s ∈ Set.range (T c)) (h₁ : ∀ s, K₁ 0 s ∈ Set.range (T c))
  (hne : ∀ s t, K₀ 0 s ≠ K₁ 0 t)

/-- The last component of `replaceLink` is the second knot. -/
theorem replaceLink_last (s : ℝ) : replaceLink T c K₀ K₁ h₀ h₁ hne (Fin.last n) s = K₁ 0 s := by
  simp [replaceLink]

/-- The component of `replaceLink` with the number of `c` is the first knot. -/
theorem replaceLink_castSucc_self (s : ℝ) :
    replaceLink T c K₀ K₁ h₀ h₁ hne c.castSucc s = K₀ 0 s := by
  simp [replaceLink]

/-- The other components of `replaceLink` are those of the link. -/
theorem replaceLink_castSucc_of_ne {i : Fin n} (hi : i ≠ c) (s : ℝ) :
    replaceLink T c K₀ K₁ h₀ h₁ hne i.castSucc s = L i s := by
  simp [replaceLink, hi]

omit h₀ h₁ hne in
/-- Two smooth families of knots in the solid torus `T c` that never meet give, with the other
components of the link, a smooth family of links. -/
theorem isSmoothFamily_replaceLink {F₀ F₁ : ℝ → Link (𝓡 3) M 1} (hF₀ : Link.IsSmoothFamily F₀)
    (hF₁ : Link.IsSmoothFamily F₁) (h₀ : ∀ u s, F₀ u 0 s ∈ Set.range (T c))
    (h₁ : ∀ u s, F₁ u 0 s ∈ Set.range (T c)) (hne : ∀ u s t, F₀ u 0 s ≠ F₁ u 0 t) :
    Link.IsSmoothFamily fun u => replaceLink T c (F₀ u) (F₁ u) (h₀ u) (h₁ u) (hne u) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [replaceLink_last]
    exact hF₁ 0
  | cast i =>
    by_cases hi : i = c
    · subst hi
      simp only [replaceLink_castSucc_self]
      exact hF₀ 0
    · simp only [replaceLink_castSucc_of_ne _ _ _ _ _ _ _ hi]
      exact Link.isSmoothFamily_const L i

omit K₀ K₁ h₀ h₁ hne in
/-- **Moving the two new components inside the solid torus.**  Let `Γ` be a core family, a smooth
family of embeddings of the open solid torus into itself that fix the core, and let a link `D`
consist of the components of `L` other than `c` and of the images under `T c` of two closed
curves `γ 0`, `γ 1` of the solid torus moved by `Γ u₀`.  Then the link with the two curves moved
by `Γ u₁` instead exists and is isotopic to `D`. -/
theorem exists_isotopic_of_isCoreFamily {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ)
    {γ : Fin 2 → ℝ → ℝ × ℂ} (hγ : ∀ j, ContDiff ℝ ∞ (γ j)) (u₀ u₁ : ℝ)
    {D : Link (𝓡 3) M (n + 1)} (hD₁ : ∀ i, i ≠ c → ∀ s, D i.castSucc s = L i s)
    (hD₂ : ∀ s, D c.castSucc s = T c (Γ u₀ (γ 0 s)))
    (hD₃ : ∀ s, D (Fin.last n) s = T c (Γ u₀ (γ 1 s))) :
    ∃ D' : Link (𝓡 3) M (n + 1), (∀ i, i ≠ c → ∀ s, D' i.castSucc s = L i s) ∧
      (∀ s, D' c.castSucc s = T c (Γ u₁ (γ 0 s))) ∧
      (∀ s, D' (Fin.last n) s = T c (Γ u₁ (γ 1 s))) ∧ D.IsotopicB D' := by
  obtain ⟨F₀, hF₀, hv₀⟩ := T.exists_isSmoothFamily_of_isCoreFamily c hΓ (hγ 0) u₀
    (D := D.component c.castSucc) hD₂
  obtain ⟨F₁, hF₁, hv₁⟩ := T.exists_isSmoothFamily_of_isCoreFamily c hΓ (hγ 1) u₀
    (D := D.component (Fin.last n)) hD₃
  have hne : ∀ u s t, F₀ u 0 s ≠ F₁ u 0 t := by
    intro u s t e
    rw [hv₀, hv₁] at e
    obtain ⟨-, h2, h1⟩ := T.injective (s := (Γ u (γ 0 s)).1) (w := (Γ u (γ 0 s)).2)
      (t := (Γ u (γ 1 t)).1) (w' := (Γ u (γ 1 t)).2) e
    obtain ⟨h2', h1'⟩ := hΓ.inj u _ _ h2 h1
    obtain ⟨h2'', h1''⟩ := hΓ.apply_congr u₀ h2' h1'
    have e' : D c.castSucc s = D (Fin.last n) t := by
      rw [hD₂, hD₃]
      exact (T.apply_eq_iff (s := (Γ u₀ (γ 0 s)).1) (w := (Γ u₀ (γ 0 s)).2)
        (t := (Γ u₀ (γ 1 t)).1) (w' := (Γ u₀ (γ 1 t)).2)).2 ⟨rfl, h2'', h1''⟩
    exact (Fin.castSucc_lt_last c).ne (D.injective e').1
  have hm₀ : ∀ u s, F₀ u 0 s ∈ Set.range (T c) := fun u s => ⟨_, (hv₀ u s).symm⟩
  have hm₁ : ∀ u s, F₁ u 0 s ∈ Set.range (T c) := fun u s => ⟨_, (hv₁ u s).symm⟩
  have hfam := isSmoothFamily_replaceLink T c hF₀ hF₁ hm₀ hm₁ hne
  have e0 : replaceLink T c (F₀ u₀) (F₁ u₀) (hm₀ u₀) (hm₁ u₀) (hne u₀) = D := by
    refine Link.ext fun i s => ?_
    induction i using Fin.lastCases with
    | last => rw [replaceLink_last, hv₁, hD₃]
    | cast i =>
      by_cases hi : i = c
      · subst hi
        rw [replaceLink_castSucc_self, hv₀, hD₂]
      · rw [replaceLink_castSucc_of_ne _ _ _ _ _ _ _ hi, hD₁ i hi]
  refine ⟨replaceLink T c (F₀ u₁) (F₁ u₁) (hm₀ u₁) (hm₁ u₁) (hne u₁),
    fun i hi s => replaceLink_castSucc_of_ne _ _ _ _ _ _ _ hi s,
    fun s => by rw [replaceLink_castSucc_self, hv₀],
    fun s => by rw [replaceLink_last, hv₁], ?_⟩
  rw [← e0]
  exact Link.isotopic_of_isSmoothFamily hfam u₀ u₁

end Carried

section Unique

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {c : Fin n}
  {L₁ L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}

/-- Reflecting the discs of the solid torus, `(θ, w) ↦ (θ, conj w)`, fixes the curve `0` of the
Bing pattern and reverses the curve `1`. -/
theorem conj_bingPattern (s : ℝ) :
    ((bingPattern 0 s).1, (starRingEnd ℂ) (bingPattern 0 s).2) = bingPattern 0 s ∧
      ((bingPattern 1 s).1, (starRingEnd ℂ) (bingPattern 1 s).2) = bingPattern 1 (π - s) := by
  constructor
  · rw [bingPattern_zero]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
  · rw [bingPattern_pi_sub, bingPattern_one]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

/-- Two Bing doubles of a link of the 3-sphere along the same component are isotopic, possibly
after the reversal of the last component: two zero-framed tubes around the link carry isotopic
links from the Bing pattern, up to the reflection of the discs, which only reverses one of the
two new components. -/
theorem _root_.Knot.Link.IsBingDouble.exists_isotopic_reorient (h₁ : L.IsBingDouble c L₁)
    (h₂ : L.IsBingDouble c L₂) :
    ∃ b : Bool, (L₁.reorient fun i => b && decide (i = Fin.last n)).IsotopicB L₂ := by
  obtain ⟨A, hA, a₁, a₂, a₃⟩ := h₁
  obtain ⟨B, hB, b₁, b₂, b₃⟩ := h₂
  -- the three core families that compare the two tubes
  obtain ⟨S, G, hS, hG, hAG⟩ := A.exists_isCoreFamily_lift B c
  obtain ⟨Γ₃, a, b, hΓ₃, hΓ₃1, ha, hb, hpa, hpb, hdet, hne, hΓ₃0⟩ :=
    exists_isCoreFamily_straighten hG
  obtain ⟨Γ₄, k, ε, hΓ₄, hΓ₄0, hΓ₄1, -⟩ := exists_isCoreFamily_frame_twist_sign ha hb hpa hpb
    (fun t => by rw [hdet]; exact hne t)
  have hΓ₁ := isCoreFamily_radialShrink hS
  -- the twist vanishes, since both tubes are zero-framed
  have hk : k = 0 := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => ((t, 1) : ℝ × ℂ) := contDiff_id.prodMk contDiff_const
    obtain ⟨E₁, hE₁, e1⟩ := B.exists_isotopicOff_of_isCoreFamily c hΓ₁ hc 0 1
      (D := B.longKnot c 0 1) (fun t => by
        simp [Real.smoothTransition.zero, radialShrink_zero_left])
    obtain ⟨E₂, hE₂, e2⟩ := A.exists_isotopicOff_of_isCoreFamily c hΓ₃ hc 1 0 (D := E₁)
      (fun t => by
        rw [hE₁, hΓ₃1, hAG]
        simp [Real.smoothTransition.one])
    obtain ⟨E₃, hE₃, e3⟩ := A.exists_isotopicOff_of_isCoreFamily c hΓ₄ hc 0 1 (D := E₂)
      (fun t => by rw [hE₂, hΓ₃0, hΓ₄0])
    obtain ⟨F, hF, hF0, hF1, hoff⟩ := (e1.trans e2).trans e3
    have hfr := B.parallelHomology_eq_one_iff_of_isSmoothFamily (A.twist fun _ => k) c F hF
      (fun u t hx => hoff u 0 t ⟨hx, fun t' h0 => absurd h0 one_ne_zero⟩)
      (fun t => by rw [hF0]; simp) (fun t => by
        rw [hF1, hE₃, hΓ₄1, Tube.twist_apply]
        cases ε <;> simp)
    have f1 : (A.twist fun _ => k).HasFraming c (-k + k) := by
      unfold Tube.HasFraming
      rw [neg_add_cancel, zpow_zero]
      exact hfr.1 (hB c)
    have f2 : A.HasFraming c (-k) := (A.hasFraming_twist_iff (fun _ => k) c (-k)).1 f1
    have f3 : A.HasFraming c 0 := by
      unfold Tube.HasFraming
      rw [zpow_zero]
      exact hA c
    exact neg_eq_zero.1 (f2.unique_sphere f3)
  subst hk
  have hγ : ∀ j, ContDiff ℝ ∞ (bingPattern j) := fun j =>
    (contDiff_bingPattern_fst j).prodMk (contDiff_bingPattern_snd j)
  -- the double carried by `B` moves to the one carried by `A`, with the discs reflected or not
  obtain ⟨D₁, d₁, d₂, d₃, i1⟩ := exists_isotopic_of_isCoreFamily B c hΓ₁ hγ 0 1 (D := L₂) b₁
    (fun s => by rw [b₂]; simp [Real.smoothTransition.zero, radialShrink_zero_left])
    (fun s => by rw [b₃]; simp [Real.smoothTransition.zero, radialShrink_zero_left])
  obtain ⟨D₂, d₁', d₂', d₃', i2⟩ := exists_isotopic_of_isCoreFamily A c hΓ₃ hγ 1 0 (D := D₁) d₁
    (fun s => by rw [d₂, hΓ₃1, hAG]; simp [Real.smoothTransition.one])
    (fun s => by rw [d₃, hΓ₃1, hAG]; simp [Real.smoothTransition.one])
  obtain ⟨D₃, d₁'', d₂'', d₃'', i3⟩ := exists_isotopic_of_isCoreFamily A c hΓ₄ hγ 0 1 (D := D₂)
    d₁' (fun s => by rw [d₂', hΓ₃0, hΓ₄0]) (fun s => by rw [d₃', hΓ₃0, hΓ₄0])
  have hiso : L₂.IsotopicB D₃ := (i1.trans i2).trans i3
  have hexp : ∀ x : ℝ, Complex.exp (((0 : ℤ) : ℂ) * (x : ℂ) * Complex.I) = 1 := fun x => by simp
  cases ε with
  | true =>
    have e : D₃ = L₁ := by
      refine Link.ext fun i s => ?_
      induction i using Fin.lastCases with
      | last => rw [d₃'', hΓ₄1, a₃, hexp]; simp
      | cast i =>
        by_cases hi : i = c
        · subst hi
          rw [d₂'', hΓ₄1, a₂, hexp]
          simp
        · rw [d₁'' i hi, a₁ i hi]
    rw [e] at hiso
    refine ⟨false, ?_⟩
    rw [show (fun i : Fin (n + 1) => false && decide (i = Fin.last n)) = fun _ => false from rfl,
      Link.reorient_false]
    exact hiso.symm
  | false =>
    -- the last component is reversed
    have hsh : (L₁.reorient fun i => decide (i = Fin.last n)).IsotopicB D₃ := by
      refine Link.isotopic_shift (fun i => if i = Fin.last n then -π else 0) fun i s => ?_
      induction i using Fin.lastCases with
      | last =>
        rw [d₃'', hΓ₄1, hexp, if_pos rfl]
        simp only [Bool.false_eq_true, if_false, one_mul]
        rw [(conj_bingPattern s).2]
        change _ = L₁ (Fin.last n) (Link.flip (decide (Fin.last n = Fin.last n)) (s + -π))
        rw [a₃]
        simp only [decide_true, Link.flip, cond_true]
        congr 2
        ring
      | cast i =>
        have hne' : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
        rw [if_neg hne', add_zero]
        change _ = L₁ i.castSucc (Link.flip (decide (i.castSucc = Fin.last n)) s)
        simp only [hne', decide_false, Link.flip, cond_false]
        by_cases hi : i = c
        · subst hi
          rw [d₂'', hΓ₄1, hexp, a₂]
          simp only [Bool.false_eq_true, if_false, one_mul]
          rw [(conj_bingPattern s).1]
        · rw [d₁'' i hi, a₁ i hi]
    exact ⟨true, hsh.trans hiso.symm⟩

/-- **The Bing double does not depend on the tube.**  Two Bing doubles of a link of the 3-sphere
along the same component are equivalent as unoriented links: two zero-framed tubes around the
link carry isotopic links from the Bing pattern, up to the reflection of the discs, which only
reverses one of the two new components. -/
theorem _root_.Knot.Link.IsBingDouble.unorientedEquivalent (h₁ : L.IsBingDouble c L₁)
    (h₂ : L.IsBingDouble c L₂) : L₁.UnorientedEquivalent L₂ := by
  obtain ⟨b, h⟩ := h₁.exists_isotopic_reorient h₂
  exact ⟨1, _, h⟩

/-- **Doubling is an operation on iterated Bing doubles.**  The Bing double of an iterated Bing
double of the Hopf link along a given component does not depend on the tube: any two such
doubles are iterated Bing doubles of the Hopf link and are equivalent as unoriented links. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.double_unique (hL : L.IsIteratedBingDouble)
    (h₁ : L.IsBingDouble c L₁) (h₂ : L.IsBingDouble c L₂) :
    L₁.IsIteratedBingDouble ∧ L₂.IsIteratedBingDouble ∧ L₁.UnorientedEquivalent L₂ :=
  ⟨.double c hL h₁, .double c hL h₂, h₁.unorientedEquivalent h₂⟩

/-- **Milnor's link `L₃` through two fixed doubles.**  Let `D₀` and `D₁` be Bing doubles of the
Hopf link along its first and along its second component.  A link with three components is
Milnor's link `L₃` exactly if it is equivalent, as an unoriented link, to `D₀` or to `D₁`: the
tubes do not matter. -/
theorem isMilnorLink_two_iff_of_isBingDouble
    {D₀ D₁ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)}
    (h₀ : hopfLink.toSphere.IsBingDouble 0 D₀) (h₁ : hopfLink.toSphere.IsBingDouble 1 D₁) :
    L.IsMilnorLink 2 ↔ D₀.UnorientedEquivalent L ∨ D₁.UnorientedEquivalent L := by
  rw [isMilnorLink_two_iff]
  constructor
  · rintro ⟨c, L', hd, he⟩
    have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    rcases hc c with rfl | rfl
    · exact Or.inl ((h₀.unorientedEquivalent hd).trans he)
    · exact Or.inr ((h₁.unorientedEquivalent hd).trans he)
  · rintro (h | h)
    · exact ⟨0, D₀, h₀, h⟩
    · exact ⟨1, D₁, h₁, h⟩

end Unique

/-! ### Doubling and the equivalence of links -/

section Transport

open Link

variable {n : ℕ} {L L₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {c : Fin n}
  {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}

/-- Doubling is defined on isotopy classes: a Bing double of a link gives, for every link
isotopic to it, a Bing double along the same component that is isotopic to the first double.
The diffeomorphism of the sphere at the end of an ambient isotopy carries the zero-framed tube
and the double along. -/
theorem _root_.Knot.Link.IsBingDouble.exists_of_isotopic (h : L.IsBingDouble c D)
    (hL : L.IsotopicB L₁) : ∃ D₁, L₁.IsBingDouble c D₁ ∧ D.IsotopicB D₁ := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hL.exists_diffeomorph_family_sphere
  obtain ⟨T, hz, h1, h2, h3⟩ := h
  obtain rfl : L.mapDiffeo (ψ 1) = L₁ := Link.ext hψ1
  refine ⟨D.mapDiffeo (ψ 1), ⟨T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    fun i hi s => ?_, fun s => ?_, fun s => ?_⟩,
    Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩⟩
  · rw [Link.mapDiffeo_apply, h1 i hi s]
    rfl
  · rw [Link.mapDiffeo_apply, h2 s]
    rfl
  · rw [Link.mapDiffeo_apply, h3 s]
    rfl

/-- The half turn `(θ, w) ↦ (-θ, conj w)` of the solid torus reverses the curve `0` of the Bing
pattern, and carries the curve `1` onto itself, one turn back along the circle and with the
parameter moved by `π`. -/
theorem halfTurn_bingPattern (s : ℝ) :
    Tube.halfTurn (bingPattern 0 s) = bingPattern 0 (-s) ∧
      Tube.halfTurn (bingPattern 1 s) =
        ((bingPattern 1 (s + π)).1 - 2 * π, (bingPattern 1 (s + π)).2) := by
  constructor
  · rw [Tube.halfTurn_apply, bingPattern_zero, bingPattern_zero, sin_neg, cos_neg]
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
  · rw [Tube.halfTurn_apply, bingPattern_one, bingPattern_one, sin_add_pi, cos_add_pi]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · show -(π + 2 * π / 3 * sin s) = π + 2 * π / 3 * -sin s - 2 * π
      ring
    · simp
    · simp
      ring

/-- **Doubling and the symmetries of a link.**  Let `D` be a Bing double of the link `L` along
its component `c`.  The link `L` with its components renumbered by a permutation `σ` and some of
them reversed has a Bing double along the same component, which now has the number `σ⁻¹ c`,
that is `D` with its components renumbered by `σ`, the last one staying last, and some of them
reversed, up to isotopy: the same tube, with a half turn of the solid tori around the reversed
components, carries the Bing pattern to the same curves, reversed or moved along themselves. -/
theorem _root_.Knot.Link.IsBingDouble.exists_of_reindex_reorient (h : L.IsBingDouble c D)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    ∃ D', ((L.reindex σ).reorient ε).IsBingDouble (σ.symm c) D' ∧
      ∃ ε', ((D.reindex (σ.viaFintypeEmbedding Fin.castSuccEmb)).reorient ε').IsotopicB D' := by
  obtain ⟨T, hz, h1, h2, h3⟩ := h
  let T' : Tube ((L.reindex σ).reorient ε) := T.relabel σ.toEmbedding ε
  have hz' : T'.IsZeroFramed := hz.relabel σ.toEmbedding ε
  have hσ : σ.toEmbedding (σ.symm c) = c := σ.apply_symm_apply c
  refine ⟨bingLink T' (σ.symm c), isBingDouble_bingLink T' hz' _, Fin.lastCases false ε, ?_⟩
  refine Link.isotopic_shift (fun i => if i = Fin.last n ∧ ε (σ.symm c) = true then π else 0)
    fun i t => ?_
  have hlast : σ.viaFintypeEmbedding Fin.castSuccEmb (Fin.last n) = Fin.last n :=
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
      rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj)
  have hcast : ∀ j : Fin n,
      σ.viaFintypeEmbedding Fin.castSuccEmb j.castSucc = (σ j).castSucc :=
    fun j => Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb j
  induction i using Fin.lastCases with
  | last =>
    rw [bingLink_last, Link.reorient_apply, Link.reindex_apply, hlast, Fin.lastCases_last, h3]
    show T (σ.toEmbedding (σ.symm c)) (Tube.flipCLE (ε (σ.symm c)) (bingPattern 1 t)) = _
    rw [hσ]
    cases hε : ε (σ.symm c)
    · simp [Link.flip]
    · have e : Tube.flipCLE true (bingPattern 1 t) =
          ((bingPattern 1 (t + π)).1 - 2 * π, (bingPattern 1 (t + π)).2) :=
        (halfTurn_bingPattern t).2
      rw [e, ← T.periodic c ((bingPattern 1 (t + π)).1 - 2 * π), sub_add_cancel]
      simp [Link.flip]
  | cast j =>
    have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    rw [Link.reorient_apply, Link.reindex_apply, hcast, Fin.lastCases_castSucc]
    simp only [hne, false_and, if_false, add_zero]
    by_cases hj : j = σ.symm c
    · subst hj
      rw [bingLink_castSucc_self, σ.apply_symm_apply, h2]
      show T (σ.toEmbedding (σ.symm c)) (Tube.flipCLE (ε (σ.symm c)) (bingPattern 0 t)) = _
      rw [hσ]
      cases hε : ε (σ.symm c)
      · rfl
      · exact congrArg _ (halfTurn_bingPattern t).1
    · have hj' : σ j ≠ c := fun e => hj (by rw [← e, σ.symm_apply_apply])
      rw [bingLink_castSucc_of_ne T' hj, h1 (σ j) hj']
      rfl

/-- **Doubling is defined on unoriented link types.**  If `D` is a Bing double of the link `L`
along the component `c`, and the link `L₁` is isotopic to `L` with its components renumbered by
`σ` and some of them reversed, then `L₁` has a Bing double along the component `σ⁻¹ c` that is
isotopic to `D` with its components renumbered by `σ`, the last one staying last, and some of
them reversed. -/
theorem _root_.Knot.Link.IsBingDouble.exists_of_isotopic_reorient_reindex
    (h : L.IsBingDouble c D) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (hL : ((L.reindex σ).reorient ε).IsotopicB L₁) :
    ∃ D₁, L₁.IsBingDouble (σ.symm c) D₁ ∧
      ∃ ε', ((D.reindex (σ.viaFintypeEmbedding Fin.castSuccEmb)).reorient ε').IsotopicB D₁ := by
  obtain ⟨D', hD', ε', he⟩ := h.exists_of_reindex_reorient σ ε
  obtain ⟨D₁, hD₁, hi⟩ := hD'.exists_of_isotopic hL
  exact ⟨D₁, hD₁, ε', he.trans hi⟩

/-- A Bing double of a link gives a Bing double, along some component, of every link that is
equivalent to it as an unoriented link, and the two doubles are equivalent as unoriented links:
with the uniqueness of the double, Bing doubling along a component is an operation on unoriented
link types. -/
theorem _root_.Knot.Link.IsBingDouble.exists_of_unorientedEquivalent (h : L.IsBingDouble c D)
    (hL : L.UnorientedEquivalent L₁) :
    ∃ c₁ D₁, L₁.IsBingDouble c₁ D₁ ∧ D.UnorientedEquivalent D₁ := by
  obtain ⟨σ, ε, hiso⟩ := hL
  obtain ⟨D₁, hD₁, ε', he⟩ := h.exists_of_isotopic_reorient_reindex σ ε hiso
  exact ⟨σ.symm c, D₁, hD₁, _, ε', he⟩

/-- **The two new components of a Bing double can be exchanged.**  The screw motion of the solid
torus by half a turn along the circle and a quarter turn of the discs exchanges the two curves
of the Bing pattern and reverses one of them, without moving the other components.  So a Bing
double is isotopic to itself with the two new components exchanged and the last one reversed. -/
theorem _root_.Knot.Link.IsBingDouble.isotopic_swap_new (h : L.IsBingDouble c D) :
    ((D.reindex (Equiv.swap c.castSucc (Fin.last n))).reorient
      fun i => decide (i = Fin.last n)).IsotopicB D := by
  obtain ⟨T, -, h1, h2, h3⟩ := h
  have hm : ∀ (j : Fin 2) (u s : ℝ),
      movedKnot T c (π * u) (π / 2 * u) j 0 s ∈ Set.range (T c) := fun j u s => ⟨_, rfl⟩
  have hfam := isSmoothFamily_replaceLink T c (isSmoothFamily_movedKnot T c π (π / 2) 0)
    (isSmoothFamily_movedKnot T c π (π / 2) 1) (hm 0) (hm 1)
    (fun u s t => movedKnot_ne T c _ _ s t)
  have h01 := Link.isotopic_of_isSmoothFamily hfam 0 1
  have e0 : replaceLink T c (movedKnot T c (π * 0) (π / 2 * 0) 0)
      (movedKnot T c (π * 0) (π / 2 * 0) 1) (hm 0 0) (hm 1 0)
      (fun s t => movedKnot_ne T c _ _ s t) = D := by
    refine Link.ext fun i s => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [replaceLink_last, movedKnot_apply, h3]
      simp
    | cast i =>
      by_cases hi : i = c
      · subst hi
        rw [replaceLink_castSucc_self, movedKnot_apply, h2]
        simp
      · rw [replaceLink_castSucc_of_ne _ _ _ _ _ _ _ hi, h1 i hi]
  rw [e0] at h01
  have hI : Complex.exp ((π / 2 * 1 : ℝ) * Complex.I) = Complex.I := by
    rw [mul_one]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hne : c.castSucc ≠ Fin.last n := Fin.castSucc_ne_last c
  refine (Link.isotopic_shift (fun i => if i = Fin.last n then -π else 0) fun i s => ?_).trans
    h01.symm
  induction i using Fin.lastCases with
  | last =>
    rw [replaceLink_last, movedKnot_apply, hI, mul_one, screw_bingPattern_one, T.periodic,
      Link.reorient_apply, Link.reindex_apply, Equiv.swap_apply_right, h2, if_pos rfl]
    simp only [decide_true, Link.flip, cond_true]
    rw [show -(s + -π) = π - s by ring]
  | cast i =>
    rw [Link.reorient_apply, Link.reindex_apply, if_neg (Fin.castSucc_ne_last i), add_zero]
    simp only [Fin.castSucc_ne_last i, decide_false, Link.flip, cond_false]
    by_cases hi : i = c
    · subst hi
      rw [replaceLink_castSucc_self, movedKnot_apply, hI, mul_one, Equiv.swap_apply_left, h3,
        bingPattern_one_eq_screw]
    · have hi' : i.castSucc ≠ c.castSucc := fun e => hi (Fin.castSucc_injective _ e)
      rw [replaceLink_castSucc_of_ne _ _ _ _ _ _ _ hi,
        Equiv.swap_apply_of_ne_of_ne hi' (Fin.castSucc_ne_last i), h1 i hi]

end Transport

/-! ### The Borromean rings -/

section Borromean

open Link

/-- The complex Hopf link, two great circles of the 3-sphere, is the Hopf link as an unoriented
link. -/
theorem unorientedEquivalent_hopfLink_complexHopf :
    hopfLink.toSphere.UnorientedEquivalent Kirby.complexHopf :=
  BingBorromean.isotopic_toSphere_hopfLink.equivalent.unorientedEquivalent.trans
    (Link.unorientedEquivalent_reorient Kirby.complexHopf _).symm

/-- The double of the complex Hopf link that its untwisted tube carries around the first great
circle is the Borromean rings: the two curves of the Bing pattern in the solid torus, with the
other great circle, are carried to the three ellipses of the Borromean rings by an explicit
isotopy. -/
theorem unorientedEquivalent_bingLink_borromeanRings :
    (bingLink (Kirby.hopfTube 0) 0).UnorientedEquivalent borromeanRings :=
  (Link.Equivalent.unorientedEquivalent ⟨_, BingBorromean.isotopic_reindex_borromeanRings
    (bingLink (Kirby.hopfTube 0) 0) (bingLink_castSucc_self (Kirby.hopfTube 0) 0)
    (bingLink_castSucc_of_ne (Kirby.hopfTube 0) (c := 0) (i := 1) (by decide))
    (bingLink_last (Kirby.hopfTube 0) 0)⟩).symm

/-- **The Borromean rings are an iterated Bing double of the Hopf link**: they are the double of
the complex Hopf link, which is the Hopf link as an unoriented link, that its untwisted tube
carries. -/
theorem isIteratedBingDouble_borromeanRings : borromeanRings.IsIteratedBingDouble :=
  .equiv (.double 0 (.equiv .hopf unorientedEquivalent_hopfLink_complexHopf)
    (isBingDouble_bingLink (Kirby.hopfTube 0) Kirby.isZeroFramed_hopfTube_zero 0))
    unorientedEquivalent_bingLink_borromeanRings

/-- The Hopf link of the 3-sphere is symmetric: exchanging its two components gives an isotopic
link. -/
theorem isotopic_reindex_toSphere_hopfLink :
    (hopfLink.toSphere.reindex (Equiv.swap 0 1)).IsotopicB hopfLink.toSphere := by
  have e : hopfLink.toSphere.reindex (Equiv.swap 0 1) =
      (hopfLink.reindex (Equiv.swap 0 1)).toSphere := Link.ext fun i t => rfl
  rw [e]
  exact Link.isotopic_toSphere_iff.2 Standard.Sanity.reindex_hopfLink_isotopic

/-- **The Bing double of the Hopf link is the Borromean rings.**  Every Bing double of the Hopf
link, along either component and with any zero-framed tube, is equivalent to the Borromean rings
as an unoriented link. -/
theorem _root_.Knot.Link.IsBingDouble.unorientedEquivalent_borromeanRings {c : Fin 2}
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)}
    (h : hopfLink.toSphere.IsBingDouble c D) : D.UnorientedEquivalent borromeanRings := by
  -- the double of the complex Hopf link in its untwisted tube, which is the Borromean rings,
  -- gives a double of the Hopf link along the component `0`, and one along the component `1`
  have hB := isBingDouble_bingLink (Kirby.hopfTube 0) Kirby.isZeroFramed_hopfTube_zero 0
  have hBor := unorientedEquivalent_bingLink_borromeanRings
  obtain ⟨D₀, hD₀, ε₀, i₀⟩ := hB.exists_of_isotopic_reorient_reindex 1 ![false, true]
    BingBorromean.isotopic_toSphere_hopfLink.symm
  obtain ⟨D₁, hD₁, ε₁, i₁⟩ := hD₀.exists_of_isotopic_reorient_reindex (Equiv.swap 0 1)
    (fun _ => false) isotopic_reindex_toSphere_hopfLink
  have e₀ : (bingLink (Kirby.hopfTube 0) 0).UnorientedEquivalent D₀ := ⟨_, ε₀, i₀⟩
  have e₁ : D₀.UnorientedEquivalent D₁ := ⟨_, ε₁, i₁⟩
  have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases hc c with rfl | rfl
  · exact (h.unorientedEquivalent hD₀).trans (e₀.symm.trans hBor)
  · exact (h.unorientedEquivalent hD₁).trans (e₁.symm.trans (e₀.symm.trans hBor))

/-- **Milnor's link `L₃` is the Borromean rings.**  A link with three components is Milnor's
link `L₃` exactly if it is equivalent to the Borromean rings as an unoriented link. -/
theorem isMilnorLink_two_iff_borromeanRings
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)} :
    L.IsMilnorLink 2 ↔ borromeanRings.UnorientedEquivalent L := by
  rw [isMilnorLink_two_iff]
  constructor
  · rintro ⟨c, L', hd, he⟩
    exact hd.unorientedEquivalent_borromeanRings.symm.trans he
  · intro h
    obtain ⟨D, hD⟩ := exists_isBingDouble hopfLink.toSphere 0
    exact ⟨0, D, hD, hD.unorientedEquivalent_borromeanRings.trans h⟩

/-- The Borromean rings are Milnor's link `L₃`. -/
theorem isMilnorLink_two_borromeanRings : borromeanRings.IsMilnorLink 2 :=
  isMilnorLink_two_iff_borromeanRings.2 (Link.UnorientedEquivalent.refl _)

/-- An iterated Bing double of the Hopf link with three components is the Borromean rings, as an
unoriented link. -/
theorem _root_.Knot.Link.IsIteratedBingDouble.unorientedEquivalent_of_eq_three {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsIteratedBingDouble) :
    ∀ hn : n = 3, borromeanRings.UnorientedEquivalent (hn ▸ L) := by
  induction h with
  | hopf => exact fun hn => absurd hn (by decide)
  | @double n L L' c hL hd _ =>
    intro hn
    obtain rfl : n = 2 := by omega
    obtain ⟨c₁, D₁, hD₁, he⟩ := hd.exists_of_unorientedEquivalent
      (hL.unorientedEquivalent_of_eq_two rfl).symm
    exact (he.trans hD₁.unorientedEquivalent_borromeanRings).symm
  | equiv _ he ih =>
    intro hn
    subst hn
    exact (ih rfl).trans he

/-- **With three components, the iterated Bing doubles of the Hopf link are the Borromean
rings**: a link with three components is an iterated Bing double of the Hopf link exactly if it
is equivalent to the Borromean rings as an unoriented link. -/
theorem isIteratedBingDouble_three_iff
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3} :
    L.IsIteratedBingDouble ↔ borromeanRings.UnorientedEquivalent L :=
  ⟨fun h => h.unorientedEquivalent_of_eq_three rfl,
    fun h => .equiv isIteratedBingDouble_borromeanRings h⟩

end Borromean

/-! ### Milnor's links are well defined -/

section MilnorUnique

open Link

/-- Relabellings up to reversals and isotopy compose: if `L'` is isotopic to `L` with its
components renumbered by `σ` and some of them reversed, and `L''` to `L'` renumbered by `τ` with
some components reversed, then `L''` is isotopic to `L` renumbered by `σ * τ` with some
components reversed. -/
theorem exists_isotopic_reorient_reindex_mul {n : ℕ}
    {L L' L'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {σ τ : Equiv.Perm (Fin n)}
    (h : ∃ ε, ((L.reindex σ).reorient ε).IsotopicB L')
    (h' : ∃ ε, ((L'.reindex τ).reorient ε).IsotopicB L'') :
    ∃ ε, ((L.reindex (σ * τ)).reorient ε).IsotopicB L'' := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h'
  refine ⟨fun i => xor (ε (τ i)) (ε' i), ?_⟩
  have h2 : ((L.reindex (σ * τ)).reorient fun i => xor (ε (τ i)) (ε' i)) =
      (((L.reindex σ).reorient ε).reindex τ).reorient ε' := by
    ext i t
    simp only [Link.reorient_apply, Link.reindex_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    cases ε (τ i) <;> cases ε' i <;> simp [Link.flip]
  rw [h2]
  exact ((h.reindex τ).reorient ε').trans h'

/-- The two components created last by the chain rule can be exchanged: the link is isotopic to
itself with these two components exchanged and some components reversed. -/
theorem _root_.Knot.Link.IsMilnorChain.exists_isotopic_swap :
    ∀ {k : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
      {a b : Fin (k + 1)}, IsMilnorChain k L a b →
        ∃ ε, ((L.reindex (Equiv.swap a b)).reorient ε).IsotopicB L
  | 0, _, _, _, h => (not_isMilnorChain_zero _ _ _ h).elim
  | 1, L, a, b, h => by
    obtain ⟨rfl, rfl, rfl⟩ := isMilnorChain_one_iff.1 h
    exact ⟨fun _ => false, by rw [Link.reorient_false]; exact isotopic_reindex_toSphere_hopfLink⟩
  | k + 2, L, a, b, h => by
    obtain ⟨L₀, a₀, b₀, c, -, -, hd, rfl, rfl⟩ := isMilnorChain_succ_iff.1 h
    exact ⟨_, hd.isotopic_swap_new⟩

/-- **The chain rule leaves no choice.**  Two links reached from the Hopf link by the same
number of doublings of the chain rule are isotopic after a renumbering of the components, which
matches the two components created last, and the reversal of some components. -/
theorem _root_.Knot.Link.IsMilnorChain.exists_isotopic :
    ∀ {k : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
      {a b a' b' : Fin (k + 1)}, IsMilnorChain k L a b → IsMilnorChain k L' a' b' →
        ∃ σ : Equiv.Perm (Fin (k + 1)), σ a' = a ∧ σ b' = b ∧
          ∃ ε, ((L.reindex σ).reorient ε).IsotopicB L'
  | 0, _, _, _, _, _, _, h, _ => (not_isMilnorChain_zero _ _ _ h).elim
  | 1, L, L', a, b, a', b', h, h' => by
    obtain ⟨rfl, rfl, rfl⟩ := isMilnorChain_one_iff.1 h
    obtain ⟨rfl, rfl, rfl⟩ := isMilnorChain_one_iff.1 h'
    exact ⟨1, rfl, rfl, fun _ => false, by
      rw [Link.reindex_one, Link.reorient_false]
      exact Link.IsotopicB.refl _⟩
  | k + 2, _, _, _, _, _, _, h, h' => by
    obtain ⟨L, a, b, c, hL, hc, hd, rfl, rfl⟩ := isMilnorChain_succ_iff.1 h
    obtain ⟨L', a', b', c', hL', hc', hd', rfl, rfl⟩ := isMilnorChain_succ_iff.1 h'
    obtain ⟨σ, ha, hb, hσ⟩ := Link.IsMilnorChain.exists_isotopic hL hL'
    -- a renumbering that carries the doubled component to the doubled component
    obtain ⟨τ, hτc, ε, hiso⟩ : ∃ τ : Equiv.Perm (Fin (k + 1 + 1)), τ c' = c ∧
        ∃ ε, ((L.reindex τ).reorient ε).IsotopicB L' := by
      by_cases hcc : σ c' = c
      · exact ⟨σ, hcc, hσ⟩
      · refine ⟨Equiv.swap a b * σ, ?_,
          exists_isotopic_reorient_reindex_mul hL.exists_isotopic_swap hσ⟩
        rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
        · exact absurd ha hcc
        · rw [Equiv.Perm.mul_apply, hb, Equiv.swap_apply_right]
        · rw [Equiv.Perm.mul_apply, ha, Equiv.swap_apply_left]
        · exact absurd hb hcc
    -- the double of `L` gives a double of `L'` along the same component, and this is unique
    obtain ⟨D₁, hD₁, e₁⟩ := hd.exists_of_isotopic_reorient_reindex τ ε hiso
    have hc'' : τ.symm c = c' := by rw [← hτc, τ.symm_apply_apply]
    rw [hc''] at hD₁
    obtain ⟨b₀, e₂⟩ := hD₁.exists_isotopic_reorient hd'
    refine ⟨τ.viaFintypeEmbedding Fin.castSuccEmb, ?_, ?_, ?_⟩
    · rw [← hτc]
      exact Equiv.Perm.viaFintypeEmbedding_apply_image τ Fin.castSuccEmb c'
    · exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
        rintro ⟨j, hj⟩
        exact Fin.castSucc_ne_last j hj)
    · have h := exists_isotopic_reorient_reindex_mul (τ := 1) e₁
        ⟨_, by rw [Link.reindex_one]; exact e₂⟩
      rwa [mul_one] at h

variable {k : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}

/-- **Milnor's link is one link.**  Any two links that are Milnor's link `L_{k+1}` are equivalent
as unoriented links: neither the tubes nor the choice, at each doubling, of one of the two
components created by the doubling just before matters. -/
theorem _root_.Knot.Link.IsMilnorLink.unorientedEquivalent (h : L.IsMilnorLink k)
    (h' : L'.IsMilnorLink k) : L.UnorientedEquivalent L' := by
  obtain ⟨L₀, a, b, hch, he⟩ := h
  obtain ⟨L₀', a', b', hch', he'⟩ := h'
  obtain ⟨σ, -, -, ε, hiso⟩ := hch.exists_isotopic hch'
  exact he.symm.trans (Link.UnorientedEquivalent.trans ⟨σ, ε, hiso⟩ he')

/-- Milnor's link `L_{k+1}` is the unoriented link type of any one link that is `L_{k+1}`. -/
theorem isMilnorLink_iff_unorientedEquivalent (h : L.IsMilnorLink k) :
    L'.IsMilnorLink k ↔ L.UnorientedEquivalent L' :=
  ⟨fun h' => h.unorientedEquivalent h', fun he => h.of_unorientedEquivalent he⟩

end MilnorUnique

end BingDoubleSanity

end Knot
