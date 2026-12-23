/-
Tests for the spectral curve of a torus knot.
-/
import Canon.Homfly.TorusKnotCurve
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.Homfly.TorusKnot.CurvePage
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.FurtherNotions.TorusKnotCurve.Inversion

/-!
# Tests for the spectral curve

* values of `X`, also for the unknot of framing `-1`; the pairs `(X, V)` are the points of the
  page's polynomial curve; the page's forms for a rescaled `U` and for the framed unknot; mirror
  images and links;
* the point lies on the mirror curve, and values of `V`; `dx` and `dy` as rational functions, their
  values, and `dy` as a combination of `x` and `log V` as on the page;
* a coordinate exists for all `P ≥ 1`, `Q` and `λ`, it is unique up to a `P`-th root of unity, it
  serves the links as well, and at `λ = 1` it is `s` itself; the zero function is none;
* the page's series of `s` and of `-log V` in a coordinate, with the invariants of `T(2, 3)`,
  `T(2, 5)`, `T(3, 5)` and of the mirror image of `T(2, 3)`.
-/

namespace Homfly.TorusKnot.CurveSanity

open Filter FurtherNotions.TorusKnotCurve TopologicalRecursion
open scoped Topology Nat

/-- A value for `P = 2`, `Q = 1`, `l = 2`, `s = -1`: `2 · 5 / 2`. -/
theorem spectralX_value : spectralX 2 1 (Units.mk0 2 two_ne_zero) (-1) = 5 := by
  norm_num [spectralX, conifoldV]

/-- A value for the unknot of framing `-1`, at `l = 2`, `s = -1`: `-4 · 2 / 5`. -/
theorem spectralX_value_neg : spectralX 1 (-1) (Units.mk0 2 two_ne_zero) (-1) = -(8 / 5) := by
  norm_num [spectralX, conifoldV]

/-- **The polynomial equation of the curve**: with `λ = l² ≠ 1`, the pairs `(X, V)`, `V ≠ λ`, with
`V^Q (V - 1)^P = l^(Q - P) X (V - λ)^P` are the values of the two functions at the points `s ≠ 1`. -/
theorem spectralX_polynomial (P Q : ℤ) {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1) {V : ℂ}
    (hV : V ≠ (l : ℂ) ^ 2) (X : ℂ) :
    V ^ Q * (V - 1) ^ P = (l : ℂ) ^ (Q - P) * X * (V - (l : ℂ) ^ 2) ^ P ↔
      ∃ s, s ≠ 1 ∧ conifoldV l s = V ∧ spectralX P Q l s = X :=
  polynomial_spectralX_iff P Q hl hV X

/-- At `s = w U` with `w ^ P = l ^ (Q - P)` the prefactor goes into `U`. -/
theorem spectralX_page {P Q : ℤ} {l : ℂˣ} {w : ℂ} (hw : w ^ P = (l : ℂ) ^ (Q - P)) (U : ℂ) :
    spectralX P Q l (w * U) = U ^ P * ((1 - (l : ℂ) ^ 2 * w * U) / (1 - w * U)) ^ Q :=
  spectralX_rescale hw U

/-- The unknot of framing `f`, of either sign: `X = U ((1 - l^(f + 1) U) / (1 - l^(f - 1) U))^f`. -/
theorem spectralX_unknot (f : ℤ) (l : ℂˣ) (U : ℂ) :
    spectralX 1 f l ((l : ℂ) ^ (f - 1) * U) =
      U * ((1 - (l : ℂ) ^ (f + 1) * U) / (1 - (l : ℂ) ^ (f - 1) * U)) ^ f :=
  spectralX_framedUnknot f l U

/-- The mirror image `T(P, -Q)` has the curve of `T(P, Q)` with the inverse parameter. -/
theorem spectralX_mirrorImage (P Q : ℤ) (l : ℂˣ) (s : ℂ) :
    spectralX P (-Q) l⁻¹ ((l : ℂ) ^ 2 * s) = spectralX P Q l s :=
  spectralX_mirror P Q l s

/-- For the torus link of `L` parallel components `X` is the power `L`. -/
theorem spectralX_torusLink (L P Q : ℤ) (l : ℂˣ) (s : ℂ) :
    spectralX (L * P) (L * Q) l s = spectralX P Q l s ^ L :=
  spectralX_link L P Q l s

/-- Off the zeros and poles of `X` the differential is `P / s` plus `Q` times that of `log V`. -/
theorem spectralDx_rational (P Q : ℤ) (l : ℂˣ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : (l : ℂ) ^ 2 * s ≠ 1) : spectralDx P Q l s =
      P / s + Q * (1 / (1 - s) - (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) := by
  rw [spectralDx_eq_spectralDy, spectralDy_eq h0 h1 h2]
  push_cast
  ring

/-- The differential `dy` is `c / s` plus `d` times the differential of `log V`, for
`V = (1 - s) / (1 - λ s)`. -/
theorem spectralDy_rational (c d : ℤ) (l : ℂˣ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : (l : ℂ) ^ 2 * s ≠ 1) : spectralDy c d l s =
      c / s + d * (-1 / (1 - s) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) :=
  spectralDy_eq h0 h1 h2

/-- The values at `P = 1`, `Q = 2`, `l = 2`, `s = -1` of the two differentials: for the exponents
`(c, d) = (1, -1)` with `P d + Q c = 1`, and for the page's `(γ, δ) = (1, 3)`, `P δ - Q γ = 1`. -/
theorem differential_values :
    spectralDx 1 2 (Units.mk0 2 two_ne_zero) (-1) = -(8 / 5) ∧
      spectralDy 1 (-1) (Units.mk0 2 two_ne_zero) (-1) = -(13 / 10) ∧
      spectralDy 1 (-3) (Units.mk0 2 two_ne_zero) (-1) = -(19 / 10) := by
  rw [spectralDx_rational _ _ _ (by norm_num) (by norm_num) (by norm_num),
    spectralDy_rational _ _ _ (by norm_num) (by norm_num) (by norm_num),
    spectralDy_rational _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- With `x` and `y = log (U^c V^d)`, `V = (1 - s) / (1 - λ s)`, the change of variables is
unimodular: `P dy = c dx + d log V` when `P d + Q c = 1`. -/
theorem spectralDy_unimodular {P Q c d : ℤ} (hcd : P * d + Q * c = 1) (l : ℂˣ)
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    (P : ℂ) * spectralDy c d l s =
      c * spectralDx P Q l s + logDeriv (fun t => (1 - t) / (1 - (l : ℂ) ^ 2 * t)) s := by
  have h : (P : ℂ) * d + (Q : ℂ) * c = 1 := by exact_mod_cast hcd
  have hV : logDeriv (fun t => (1 - t) / (1 - (l : ℂ) ^ 2 * t)) s = spectralDy 0 1 l s := by
    simp [spectralDy, conifoldV]
  rw [hV, spectralDy_rational _ _ l h0 h1 h2, spectralDy_rational _ _ l h0 h1 h2,
    spectralDx_rational _ _ l h0 h1 h2]
  push_cast
  linear_combination (-1 / (1 - s) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) * h

/-- The point `(U, V) = (s, conifoldV l s)` lies on the mirror curve, and no other `V` does. -/
theorem conifoldV_iff (l : ℂˣ) {s : ℂ} (V : ℂ) (h1 : 1 - s ≠ 0) :
    V - s * V + (l : ℂ) ^ 2 * s - 1 = 0 ↔ V = conifoldV l s := by
  rw [conifoldV, eq_div_iff h1]
  constructor <;> intro h <;> linear_combination h

/-- In terms of `X` as on the page: `y = (γ / P) x + (1 / P) log V` when `P δ - Q γ = 1`. -/
theorem spectralDy_eq_page {P Q γ δ : ℤ} (hcd : P * δ - Q * γ = 1) (l : ℂˣ)
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    (P : ℂ) * spectralDy γ (-δ) l s = γ * spectralDx P Q l s + logDeriv (conifoldV l) s := by
  have h : (P : ℂ) * δ - (Q : ℂ) * γ = 1 := by exact_mod_cast hcd
  have hV : logDeriv (conifoldV l) s = spectralDy 0 (-1) l s := by
    simp [spectralDy, zpow_neg]
  rw [hV, spectralDy_rational _ _ l h0 h1 h2, spectralDy_rational _ _ l h0 h1 h2,
    spectralDx_rational _ _ l h0 h1 h2]
  push_cast
  linear_combination (1 / (1 - s) - (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) * h

/-- Both exponents reversed give the opposite differential. -/
theorem spectralDy_neg (c d : ℤ) (l : ℂˣ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : (l : ℂ) ^ 2 * s ≠ 1) : spectralDy (-c) (-d) l s = -spectralDy c d l s := by
  rw [spectralDy_rational _ _ l h0 h1 h2, spectralDy_rational _ _ l h0 h1 h2]
  push_cast
  ring

/-- At `s = U / c` and `λ = c²` the function is the `V` of the unknot, `(1 - c U) / (1 - c⁻¹ U)`;
at the scale of the torus knot it is the `V` of the curve. -/
theorem conifoldV_page (c : ℂˣ) (U : ℂ) :
    conifoldV c ((c : ℂ)⁻¹ * U) = (1 - (c : ℂ) * U) / (1 - (c : ℂ)⁻¹ * U) ∧
      ∀ w : ℂ, conifoldV c (w * U) = (1 - (c : ℂ) ^ 2 * w * U) / (1 - w * U) :=
  ⟨conifoldV_unknot c U, fun w => by rw [conifoldV, mul_assoc]⟩

/-- Values of `V`: over `s = 0` it is `1`, and `5 / 2` at `s = -1`, `λ = 4`, where the point
`(-1, 5 / 2)` lies on `V - U V + λ U - 1 = 0`. -/
theorem conifoldV_value :
    (∀ l : ℂˣ, conifoldV l 0 = 1) ∧ conifoldV (Units.mk0 2 two_ne_zero) (-1) = 5 / 2 ∧
      (conifoldV (Units.mk0 2 two_ne_zero) (-1) -
        (-1) * conifoldV (Units.mk0 2 two_ne_zero) (-1) + 4 * (-1) - 1 : ℂ) = 0 := by
  have h := (conifoldV_values (Units.mk0 2 two_ne_zero)).2
  exact ⟨fun l => (conifoldV_values l).1, h, by rw [h]; norm_num⟩

/-- **Existence**: there is a coordinate for every `P ≥ 1`, every `Q` and every `λ`. -/
theorem exists_localCoordinate {P : ℕ} (hP : 0 < P) (Q : ℤ) (l : ℂˣ) :
    ∃ S, IsLocalCoordinate P Q l S :=
  exists_isLocalCoordinate hP

/-- At `λ = 1` the function is `s^P` near `0` and `s` is a coordinate. -/
theorem isLocalCoordinate_id (P : ℕ) (Q : ℤ) (hP : 0 < P) : IsLocalCoordinate P Q 1 id := by
  refine ⟨hP, analyticAt_id, rfl, by simp, ?_⟩
  filter_upwards [eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with z hz
  simp [spectralX, conifoldV, div_self (sub_ne_zero.2 hz.symm)]

/-- A coordinate of a torus knot is one of its links of `L` parallel components. -/
theorem isLocalCoordinate_link {L P : ℕ} {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ} (hL : 0 < L)
    (h : IsLocalCoordinate P Q l S) : IsLocalCoordinate (L * P) (L * Q) l S := by
  refine ⟨Nat.mul_pos hL h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  filter_upwards [h.2.2.2.2] with z hz
  rw [Nat.cast_mul, spectralX_link, hz, zpow_natCast, ← pow_mul, mul_comm]

/-- A coordinate starts as `S ξ = κ ξ + ⋯` with `κ^P = λ^((Q - P) / 2)`. -/
theorem deriv_pow_of_isLocalCoordinate {P : ℕ} {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ}
    (h : IsLocalCoordinate P Q l S) : deriv S 0 ^ P = (l : ℂ) ^ (Q - P) :=
  (localCoordinate_scale h).1

/-- The zero function is no coordinate. -/
theorem not_isLocalCoordinate_zero (P : ℕ) (Q : ℤ) (l : ℂˣ) : ¬ IsLocalCoordinate P Q l 0 := fun h =>
  h.2.2.2.1 (by simp)

/-- There is no coordinate at `P = 0`. -/
theorem not_isLocalCoordinate_of_zero (Q : ℤ) (l : ℂˣ) (S : ℂ → ℂ) :
    ¬ IsLocalCoordinate 0 Q l S := fun h =>
  lt_irrefl 0 h.1

/-- **The series of `s` in a coordinate.**  With `S ξ = κ U`, where `κ` is the derivative at `0`,
it is the page's `U = ∑ a_n ξ^n`. -/
theorem iteratedDeriv_coordinate {P : ℕ} {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ}
    (h : IsLocalCoordinate P Q l S) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n S 0 / n ! = deriv S 0 ^ n * (Q / P / (n - 1)! *
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ (n - 1 - k) * (n - 1).choose k * ((l : ℂ) ^ 2) ^ k *
        ∏ j ∈ Finset.Ioo (-(k : ℤ)) ((n - 1 : ℕ) - k), ((Q : ℂ) / P * n - j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iteratedDeriv_localCoordinate h hn, Nat.factorial_succ]
  have : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  simp only [discSum, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- **The disc invariants.**  In a coordinate, `-log V = ∑ W_n ξ^n` with the page's `W_n`. -/
theorem iteratedDeriv_log {P : ℕ} {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ}
    (h : IsLocalCoordinate P Q l S) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z => -Complex.log (conifoldV l (S z))) 0 / n ! =
      deriv S 0 ^ n * ((n ! : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - k) * n.choose k * ((l : ℂ) ^ 2) ^ k *
          ∏ j ∈ Finset.Ioo (-(k : ℤ)) (n - k), ((Q : ℂ) / P * n - j)) := by
  rw [iteratedDeriv_neg_log_conifoldV h hn, discSum]
  ring

/-- The disc invariant of `T(2, Q)` with winding `1`, for `Q` of either sign. -/
theorem disc_two {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ} (h : IsLocalCoordinate 2 Q l S) :
    iteratedDeriv 2 (fun z => -Complex.log (conifoldV l (S z))) 0 / 2 ! =
      (l : ℂ) ^ (Q - 2) * ((Q - 1) - 2 * Q * (l : ℂ) ^ 2 + (Q + 1) * (l : ℂ) ^ 4) / 2 := by
  have h0 : deriv S 0 ^ 2 = (l : ℂ) ^ (Q - 2) := deriv_pow_of_isLocalCoordinate h
  rw [iteratedDeriv_log h two_pos, h0]
  simp [Finset.sum_range_succ, show Finset.Ioo (0 : ℤ) 2 = {1} from rfl,
    show Finset.Ioo (-1 : ℤ) 1 = {0} from rfl, show Finset.Ioo (-2 : ℤ) 0 = {-1} from rfl]
  ring

/-- The disc invariant of `T(3, Q)` with winding `1`. -/
theorem disc_three {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ} (h : IsLocalCoordinate 3 Q l S) :
    iteratedDeriv 3 (fun z => -Complex.log (conifoldV l (S z))) 0 / 3 ! =
      (l : ℂ) ^ (Q - 3) * (-(Q - 1) * (Q - 2) + 3 * Q * (Q - 1) * (l : ℂ) ^ 2 -
        3 * Q * (Q + 1) * (l : ℂ) ^ 4 + (Q + 1) * (Q + 2) * (l : ℂ) ^ 6) / 6 := by
  have h0 : deriv S 0 ^ 3 = (l : ℂ) ^ (Q - 3) := deriv_pow_of_isLocalCoordinate h
  rw [iteratedDeriv_log h three_pos, h0]
  simp [Finset.sum_range_succ, show Finset.Ioo (0 : ℤ) 3 = {1, 2} from rfl,
    show Finset.Ioo (-1 : ℤ) 2 = {0, 1} from rfl,
    show Finset.Ioo (-2 : ℤ) 1 = {-1, 0} from rfl,
    show Finset.Ioo (-3 : ℤ) 0 = {-2, -1} from rfl, Nat.factorial,
    show Nat.choose 3 2 = 3 from rfl]
  ring

/-- **The genus zero invariants of the page**, of `T(2, 3)`, `T(2, 5)` and `T(3, 5)`, and that of the
mirror image of `T(2, 3)`. -/
theorem disc_values (l : ℂˣ) (S : ℂ → ℂ) :
    (IsLocalCoordinate 2 3 l S →
      iteratedDeriv 2 (fun z => -Complex.log (conifoldV l (S z))) 0 / 2 ! =
        l - 3 * (l : ℂ) ^ 3 + 2 * (l : ℂ) ^ 5) ∧
    (IsLocalCoordinate 2 5 l S →
      iteratedDeriv 2 (fun z => -Complex.log (conifoldV l (S z))) 0 / 2 ! =
        (l : ℂ) ^ 3 * (3 * (l : ℂ) ^ 4 - 5 * (l : ℂ) ^ 2 + 2)) ∧
    (IsLocalCoordinate 3 5 l S →
      iteratedDeriv 3 (fun z => -Complex.log (conifoldV l (S z))) 0 / 3 ! =
        (l : ℂ) ^ 2 * (7 * (l : ℂ) ^ 6 - 15 * (l : ℂ) ^ 4 + 10 * (l : ℂ) ^ 2 - 2)) ∧
    (IsLocalCoordinate 2 (-3) l S →
      iteratedDeriv 2 (fun z => -Complex.log (conifoldV l (S z))) 0 / 2 ! =
        -((l : ℂ)⁻¹ - 3 * (l : ℂ)⁻¹ ^ 3 + 2 * (l : ℂ)⁻¹ ^ 5)) := by
  have hl : (l : ℂ) ≠ 0 := l.ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [disc_two h, show (3 : ℤ) - 2 = 1 by norm_num, zpow_one]
    push_cast
    ring
  · rw [disc_two h, show (5 : ℤ) - 2 = (3 : ℕ) by norm_num, zpow_natCast]
    push_cast
    ring
  · rw [disc_three h, show (5 : ℤ) - 3 = (2 : ℕ) by norm_num, zpow_natCast]
    push_cast
    ring
  · rw [disc_two h, show (-3 : ℤ) - 2 = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    push_cast
    field_simp
    ring

end Homfly.TorusKnot.CurveSanity

namespace ComplementaryLemmas.TorusKnotCurveSanity

open Filter Homfly.TorusKnot
open scoped Topology

/-- **The coordinate is unique up to a root of unity**: the other coordinates come from one when `ξ`
is multiplied by the `P`-th roots of unity. -/
theorem isLocalCoordinate_iff {P : ℕ} {Q : ℤ} {l : ℂˣ} {S T : ℂ → ℂ}
    (h : IsLocalCoordinate P Q l S) :
    IsLocalCoordinate P Q l T ↔ ∃ ω : ℂ, ω ^ P = 1 ∧ ∀ᶠ z in 𝓝 0, T z = S (ω * z) := by
  have hm (a : ℂ) : Tendsto (fun z => a * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul a).tendsto 0
  refine ⟨fun h' => ?_, fun ⟨ω, hω, e⟩ => ?_⟩
  · obtain ⟨κ, hκ0, hκ, hS⟩ := h.exists_scale h.1
    obtain ⟨κ', -, hκ', hT⟩ := h'.exists_scale h.1
    refine ⟨κ' / κ, by rw [div_pow, hκ, hκ', div_self (zpow_ne_zero _ l.ne_zero)], ?_⟩
    have hS0 : Tendsto S (𝓝 0) (𝓝 0) := by simpa [h.2.2.1] using h.2.1.continuousAt.tendsto
    have hT0 : Tendsto T (𝓝 0) (𝓝 0) := by simpa [h'.2.2.1] using h'.2.1.continuousAt.tendsto
    have inv := ((analyticAt_zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2)).hasStrictDerivAt
      |>.hasStrictFDerivAt_equiv (by simp [deriv_zetaCoord_zero])).eventually_left_inverse
    filter_upwards [hT0.eventually inv, (hm _).eventually (hS0.eventually inv), hT,
      (hm (κ' / κ)).eventually hS] with z h1 h2 h3 h4
    rw [← h1, h3, ← h2, h4, ← mul_assoc, mul_div_cancel₀ κ' hκ0]
  · have hω0 : ω ≠ 0 := fun h0 => by simp [h0, h.1.ne'] at hω
    have e' : T =ᶠ[𝓝 0] fun z => S (ω * z) := e
    have ha : AnalyticAt ℂ S (ω * 0) := by rw [mul_zero]; exact h.2.1
    refine ⟨h.1, (ha.fun_comp (by fun_prop : AnalyticAt ℂ (fun z => ω * z) 0)).congr e'.symm,
      by rw [e'.eq_of_nhds, mul_zero, h.2.2.1], ?_, ?_⟩
    · rw [e'.deriv_eq, deriv_comp_mul_left]
      simpa [hω0] using h.2.2.2.1
    · filter_upwards [e, (hm ω).eventually h.2.2.2.2] with z h1 h2
      rw [h1, h2, mul_pow, hω, one_mul]

end ComplementaryLemmas.TorusKnotCurveSanity
