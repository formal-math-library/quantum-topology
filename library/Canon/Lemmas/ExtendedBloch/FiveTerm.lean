import Canon.Lemmas.ExtendedBloch.Sheets
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The lifted five-term equation of the Rogers dilogarithm

If the logarithms of five points of the curve `exp a + exp b = 1` satisfy the linear identities of
a lifted five-term relation, the alternating sum of the values of the Rogers dilogarithm is zero
in `ℂ / 4π²ℤ`.

The sum depends only on the two cross ratios `x`, `y`, because the bilinear form of the periods
against the logarithms vanishes on the relation. It is locally constant, because so does the form
of the logarithms against their differentials. Its value is the limit at `x = t`, `y = t²`,
`t ↓ 0`.

## Main results

* `RogersSheets.fiveSum_eq_zero`
-/

noncomputable section

open Filter Topology Set Complex
open scoped Real

namespace RogersSheets

/-- The alternating sum over the lifted five-term relation with free logarithms `a, b, c, d, e`. -/
def fiveSum (a b c d e : ℂ) : ℂ ⧸ periods :=
  value (a, b) - value (c, d) + value (c - a, e) - value (c - a + b - d, e - d) +
    value (b - d, e - d + a)

/-- The fourth point of a lifted relation lies on the curve. -/
theorem fourth_mem_curve {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
    (h2 : exp (c - a) + exp e = 1) : exp (c - a + b - d) + exp (e - d) = 1 := by
  simp only [exp_add, exp_sub] at h2 ⊢
  have := exp_ne_zero a
  have := exp_ne_zero d
  field_simp at h2 ⊢
  linear_combination exp c * h0 + h2 - exp a * h1

/-- The last point of a lifted relation lies on the curve. -/
theorem fifth_mem_curve {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
    (h2 : exp (c - a) + exp e = 1) : exp (b - d) + exp (e - d + a) = 1 := by
  simp only [exp_add, exp_sub] at h2 ⊢
  have := exp_ne_zero a
  have := exp_ne_zero d
  field_simp at h2 ⊢
  linear_combination h2 + h0 - h1

/-- The sum does not change when the free logarithms change by periods. -/
theorem fiveSum_eq_of_exp_eq {a b c d e a' b' c' d' e' : ℂ} (h0 : exp a + exp b = 1)
    (h1 : exp c + exp d = 1) (h2 : exp (c - a) + exp e = 1) (ha : exp a' = exp a)
    (hb : exp b' = exp b) (hc : exp c' = exp c) (hd : exp d' = exp d) (he : exp e' = exp e) :
    fiveSum a' b' c' d' e' = fiveSum a b c d e := by
  obtain ⟨i, rfl⟩ := exp_eq_exp_iff_exists_int.1 ha
  obtain ⟨j, rfl⟩ := exp_eq_exp_iff_exists_int.1 hb
  obtain ⟨k, rfl⟩ := exp_eq_exp_iff_exists_int.1 hc
  obtain ⟨l, rfl⟩ := exp_eq_exp_iff_exists_int.1 hd
  obtain ⟨m, rfl⟩ := exp_eq_exp_iff_exists_int.1 he
  have e0 := value_add_periods (w := (a, b)) h0 i j
  have e1 := value_add_periods (w := (c, d)) h1 k l
  have e2 := value_add_periods (w := (c - a, e)) h2 (k - i) m
  have e3 := value_add_periods (w := (c - a + b - d, e - d)) (fourth_mem_curve h0 h1 h2)
    (k - i + j - l) (m - l)
  have e4 := value_add_periods (w := (b - d, e - d + a)) (fifth_mem_curve h0 h1 h2)
    (j - l) (m - l + i)
  push_cast at e2 e3 e4
  simp only at e0 e1 e2 e3 e4
  set P : ℂ := 2 * (π : ℂ) * I
  rw [fiveSum, fiveSum, e0, e1,
    show c + (k : ℂ) * P - (a + i * P) = c - a + (k - i) * P by ring, e2,
    show c - a + ((k : ℂ) - i) * P + (b + j * P) - (d + l * P) =
      c - a + b - d + (k - i + j - l) * P by ring,
    show e + (m : ℂ) * P - (d + l * P) = e - d + (m - l) * P by ring, e3,
    show b + (j : ℂ) * P - (d + l * P) = b - d + (j - l) * P by ring,
    show e - d + ((m : ℂ) - l) * P + (a + i * P) = e - d + a + (m - l + i) * P by ring, e4]
  set V0 := value (a, b)
  set V1 := value (c, d)
  set V2 := value (c - a, e)
  set V3 := value (c - a + b - d, e - d)
  set V4 := value (b - d, e - d + a)
  have hz : (((π * I * (i * b - j * a) + 2 * (i * j) * π ^ 2) -
      (π * I * (k * d - l * c) + 2 * (k * l) * π ^ 2) +
      (π * I * ((k - i) * e - m * (c - a)) + 2 * ((k - i) * m) * π ^ 2) -
      (π * I * ((k - i + j - l) * (e - d) - (m - l) * (c - a + b - d)) +
        2 * ((k - i + j - l) * (m - l)) * π ^ 2) +
      (π * I * ((j - l) * (e - d + a) - (m - l + i) * (b - d)) +
        2 * ((j - l) * (m - l + i)) * π ^ 2) : ℂ) : ℂ ⧸ periods) = 0 := by
    rw [← QuotientAddGroup.mk_zero periods]
    refine mk_eq_mk (i * j - i * l) ?_
    push_cast
    ring
  simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add] at hz
  rw [← sub_eq_zero, ← hz]
  simp only [QuotientAddGroup.mk_add]
  abel

/-- Along differentiable families of logarithms the sum is locally constant. -/
theorem eventually_fiveSum_eq {a b c d e : ℂ → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hs : s ∈ U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U) (hd : DifferentiableOn ℂ d U) (he : DifferentiableOn ℂ e U)
    (h : ∀ t ∈ U, exp (a t) + exp (b t) = 1 ∧ exp (c t) + exp (d t) = 1 ∧
      exp (c t - a t) + exp (e t) = 1) :
    ∀ᶠ t in 𝓝 s, fiveSum (a t) (b t) (c t) (d t) (e t) =
      fiveSum (a s) (b s) (c s) (d s) (e s) := by
  obtain ⟨f0, hf0⟩ := exists_hasDerivAt_lift hU hs ha hb fun t ht => (h t ht).1
  obtain ⟨f1, hf1⟩ := exists_hasDerivAt_lift hU hs hc hd fun t ht => (h t ht).2.1
  obtain ⟨f2, hf2⟩ := exists_hasDerivAt_lift (a := c - a) hU hs (hc.sub ha) he
    fun t ht => (h t ht).2.2
  obtain ⟨f3, hf3⟩ := exists_hasDerivAt_lift (a := c - a + b - d) (b := e - d) hU hs
    (((hc.sub ha).add hb).sub hd) (he.sub hd)
    fun t ht => fourth_mem_curve (h t ht).1 (h t ht).2.1 (h t ht).2.2
  obtain ⟨f4, hf4⟩ := exists_hasDerivAt_lift (a := b - d) (b := e - d + a) hU hs (hb.sub hd)
    ((he.sub hd).add ha)
    fun t ht => fifth_mem_curve (h t ht).1 (h t ht).2.1 (h t ht).2.2
  set F : ℂ → ℂ := f0 - f1 + f2 - f3 + f4 with hF
  have key : ∀ᶠ t in 𝓝 s, fiveSum (a t) (b t) (c t) (d t) (e t) = (F t : ℂ ⧸ periods) ∧
      HasDerivAt F 0 t := by
    filter_upwards [hf0, hf1, hf2, hf3, hf4, hU.mem_nhds hs] with t g0 g1 g2 g3 g4 ht
    have dA := (ha.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have dB := (hb.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have dC := (hc.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have dD := (hd.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have dE := (he.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    refine ⟨?_, ((((g0.2.sub g1.2).add g2.2).sub g3.2).add g4.2).congr_deriv ?_⟩
    · simp only [fiveSum, hF, Pi.add_apply, Pi.sub_apply, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_sub, g0.1, g1.1]
      rw [← g2.1, ← g3.1, ← g4.1]
      rfl
    · rw [(dC.sub dA).deriv, (((dC.sub dA).add dB).sub dD).deriv, (dE.sub dD).deriv,
        (dB.sub dD).deriv, ((dE.sub dD).add dA).deriv]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  filter_upwards [Metric.ball_mem_nhds s hr] with t ht
  rw [(hball t ht).1, (hball s (Metric.mem_ball_self hr)).1,
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
      (fun u hu => (hball u hu).2.differentiableAt.differentiableWithinAt)
      (fun u hu => (hball u hu).2.deriv) ht (Metric.mem_ball_self hr)]

/-- The sum as a function of the two cross ratios, computed with principal logarithms. -/
def fiveSumAt (x y : ℂ) : ℂ ⧸ periods :=
  fiveSum (log x) (log (1 - x)) (log y) (log (1 - y)) (log (1 - y / x))

/-- The sum is a function of `x = exp a` and `y = exp c` alone. -/
theorem fiveSum_eq_fiveSumAt {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
    (h2 : exp (c - a) + exp e = 1) : fiveSum a b c d e = fiveSumAt (exp a) (exp c) := by
  have hb : exp b = 1 - exp a := eq_sub_of_add_eq' h0
  have hd : exp d = 1 - exp c := eq_sub_of_add_eq' h1
  have he : exp e = 1 - exp c / exp a := by rw [← exp_sub]; exact eq_sub_of_add_eq' h2
  exact (fiveSum_eq_of_exp_eq h0 h1 h2 (exp_log (exp_ne_zero a))
    (by rw [← hb, exp_log (exp_ne_zero b)]) (exp_log (exp_ne_zero c))
    (by rw [← hd, exp_log (exp_ne_zero d)]) (by rw [← he, exp_log (exp_ne_zero e)])).symm

/-- The pairs of cross ratios of a five-term relation. -/
def Generic (x y : ℂ) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y

/-- A continuous choice of a logarithm of `g` near a point where `g` is not zero. -/
theorem exists_log_near {g : ℂ → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : s ∈ U)
    (hg : DifferentiableOn ℂ g U) (h0 : g s ≠ 0) :
    ∃ (V : Set ℂ) (L : ℂ → ℂ), IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧ DifferentiableOn ℂ L V ∧
      ∀ t ∈ V, exp (L t) = g t := by
  refine ⟨U ∩ (fun t => g t / g s) ⁻¹' slitPlane, fun t => log (g s) + log (g t / g s),
    (hg.continuousOn.div_const _).isOpen_inter_preimage hU isOpen_slitPlane,
    ⟨hs, by simp [div_self h0]⟩, inter_subset_left, ?_, ?_⟩
  · exact ((differentiableOn_const _).add
      (((hg.mono inter_subset_left).div_const (g s)).clog fun t ht => ht.2))
  · intro t ht
    rw [exp_add, exp_log h0, exp_log (slitPlane_ne_zero ht.2), mul_div_cancel₀ _ h0]

/-- With the second cross ratio fixed, the sum is locally constant in the first. -/
theorem eventually_fiveSumAt_left {x y : ℂ} (h : Generic x y) :
    ∀ᶠ t in 𝓝 x, fiveSumAt t y = fiveSumAt x y := by
  obtain ⟨hx0, hx1, hy0, hy1, hxy⟩ := h
  set U : Set ℂ := {t | t ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne
  obtain ⟨V, A, hV, hxV, hVU, hA, hAe⟩ :=
    exists_log_near (g := fun t => t) hU hx0 differentiableOn_id hx0
  obtain ⟨W, B, hW, hxW, hWV, hB, hBe⟩ :=
    exists_log_near (g := fun t => 1 - t) hV hxV (by fun_prop) (sub_ne_zero.2 hx1.symm)
  obtain ⟨Z, E, hZ, hxZ, hZW, hE, hEe⟩ := exists_log_near (g := fun t => 1 - y / t) hW hxW
    ((differentiableOn_const _).sub ((differentiableOn_const y).div differentiableOn_id
      fun t ht => hVU (hWV ht)))
    (sub_ne_zero.2 fun h => hxy ((div_eq_one_iff_eq hx0).1 h.symm).symm)
  have hcon : ∀ t ∈ Z, exp (A t) + exp (B t) = 1 ∧ exp (log y) + exp (log (1 - y)) = 1 ∧
      exp (log y - A t) + exp (E t) = 1 := fun t ht => by
    rw [exp_sub, hAe t (hWV (hZW ht)), hBe t (hZW ht), hEe t ht, exp_log hy0,
      exp_log (sub_ne_zero.2 hy1.symm)]
    exact ⟨by ring, by ring, by ring⟩
  have hval : ∀ t ∈ Z, fiveSum (A t) (B t) (log y) (log (1 - y)) (E t) = fiveSumAt t y :=
    fun t ht => by
      rw [fiveSum_eq_fiveSumAt (hcon t ht).1 (hcon t ht).2.1 (hcon t ht).2.2,
        hAe t (hWV (hZW ht)), exp_log hy0]
  filter_upwards [eventually_fiveSum_eq hZ hxZ (hA.mono (hZW.trans hWV)) (hB.mono hZW)
    (differentiableOn_const (log y)) (differentiableOn_const (log (1 - y))) hE hcon,
    hZ.mem_nhds hxZ] with t ht htZ
  rwa [hval t htZ, hval x hxZ] at ht

/-- With the first cross ratio fixed, the sum is locally constant in the second. -/
theorem eventually_fiveSumAt_right {x y : ℂ} (h : Generic x y) :
    ∀ᶠ t in 𝓝 y, fiveSumAt x t = fiveSumAt x y := by
  obtain ⟨hx0, hx1, hy0, hy1, hxy⟩ := h
  obtain ⟨V, C, hV, hyV, -, hC, hCe⟩ :=
    exists_log_near (g := fun t => t) isOpen_univ (mem_univ y) differentiableOn_id hy0
  obtain ⟨W, D, hW, hyW, hWV, hD, hDe⟩ :=
    exists_log_near (g := fun t => 1 - t) hV hyV (by fun_prop) (sub_ne_zero.2 hy1.symm)
  obtain ⟨Z, E, hZ, hyZ, hZW, hE, hEe⟩ := exists_log_near (g := fun t => 1 - t / x) hW hyW
    (by fun_prop) (sub_ne_zero.2 fun h => hxy ((div_eq_one_iff_eq hx0).1 h.symm).symm)
  have hcon : ∀ t ∈ Z, exp (log x) + exp (log (1 - x)) = 1 ∧ exp (C t) + exp (D t) = 1 ∧
      exp (C t - log x) + exp (E t) = 1 := fun t ht => by
    rw [exp_sub, hCe t (hWV (hZW ht)), hDe t (hZW ht), hEe t ht, exp_log hx0,
      exp_log (sub_ne_zero.2 hx1.symm)]
    exact ⟨by ring, by ring, by ring⟩
  have hval : ∀ t ∈ Z, fiveSum (log x) (log (1 - x)) (C t) (D t) (E t) = fiveSumAt x t :=
    fun t ht => by
      rw [fiveSum_eq_fiveSumAt (hcon t ht).1 (hcon t ht).2.1 (hcon t ht).2.2,
        hCe t (hWV (hZW ht)), exp_log hx0]
  filter_upwards [eventually_fiveSum_eq hZ hyZ (differentiableOn_const (log x))
    (differentiableOn_const (log (1 - x))) (hC.mono (hZW.trans hWV)) (hD.mono hZW) hE hcon,
    hZ.mem_nhds hyZ] with t ht htZ
  rwa [hval t htZ, hval y hyZ] at ht

/-- A function locally constant off a finite subset of the plane is constant there. -/
theorem eq_of_eventually_eq {α : Type*} {f : ℂ → α} {S : Set ℂ} (hS : S.Finite)
    (h : ∀ x ∉ S, ∀ᶠ t in 𝓝 x, f t = f x) {u v : ℂ} (hu : u ∉ S) (hv : v ∉ S) : f u = f v := by
  have hc : IsPreconnected (Sᶜ : Set ℂ) :=
    (hS.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      ).isPreconnected
  have : PreconnectedSpace (Sᶜ : Set ℂ) := Subtype.preconnectedSpace hc
  have hl : IsLocallyConstant fun x : (Sᶜ : Set ℂ) => f x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      continuous_subtype_val.continuousAt.eventually (h x x.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨v, hv⟩

/-- The sum takes the same value at every pair of cross ratios. -/
theorem fiveSumAt_eq {x y x' y' : ℂ} (h : Generic x y) (h' : Generic x' y') :
    fiveSumAt x y = fiveSumAt x' y' := by
  obtain ⟨m, hm⟩ := ((Set.toFinite {0, 1, y, y'} : ({0, 1, y, y'} : Set ℂ).Finite)).exists_notMem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hm
  have hrow : ∀ {y a b : ℂ}, Generic a y → Generic b y → fiveSumAt a y = fiveSumAt b y := by
    intro y a b ha hb
    refine eq_of_eventually_eq (f := fun t => fiveSumAt t y) (S := {0, 1, y}) (toFinite _)
      (fun t ht => ?_) ?_ ?_
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      exact eventually_fiveSumAt_left ⟨ht.1, ht.2.1, ha.2.2.1, ha.2.2.2.1, ht.2.2⟩
    · simpa using ⟨ha.1, ha.2.1, ha.2.2.2.2⟩
    · simpa using ⟨hb.1, hb.2.1, hb.2.2.2.2⟩
  have hcol : ∀ {x a b : ℂ}, Generic x a → Generic x b → fiveSumAt x a = fiveSumAt x b := by
    intro x a b ha hb
    refine eq_of_eventually_eq (f := fun t => fiveSumAt x t) (S := {0, 1, x}) (toFinite _)
      (fun t ht => ?_) ?_ ?_
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      exact eventually_fiveSumAt_right ⟨ha.1, ha.2.1, ht.1, ht.2.1, fun h => ht.2.2 h.symm⟩
    · simpa using ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.symm⟩
    · simpa using ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.symm⟩
  obtain ⟨g1, g2, g3, g4⟩ := hm
  have hm1 : Generic m y := ⟨g1, g2, h.2.2.1, h.2.2.2.1, g3⟩
  have hm2 : Generic m y' := ⟨g1, g2, h'.2.2.1, h'.2.2.2.1, g4⟩
  exact (hrow h hm1).trans ((hcol hm1 hm2).trans (hrow hm2 h'))

/-- The value at the principal logarithms between `0` and `1`. -/
theorem value_principal {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    value ((Real.log t : ℂ), (Real.log (1 - t) : ℂ)) = (principal t : ℂ ⧸ periods) := by
  have he : exp (Real.log t : ℂ) = t := by rw [← ofReal_exp, Real.exp_log h0]
  have hs : 1 - exp (Real.log t : ℂ) ∈ slitPlane := by
    rw [he, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 h1)
  rw [value_eq_sheet (w := ((Real.log t : ℂ), (Real.log (1 - t) : ℂ))) hs]
  congr 1
  simp only [sheet, principal, he]
  rw [ofReal_log h0.le, ofReal_log (by linarith), ofReal_sub, ofReal_one]
  ring

/-- The sum at `x = t`, `y = t²` for `0 < t < 1`. -/
theorem fiveSumAt_sq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    fiveSumAt t ((t ^ 2 : ℝ) : ℂ) = ((principal (t : ℝ) - principal ((t ^ 2 : ℝ) : ℂ) +
      principal (t : ℝ) - principal ((t / (1 + t) : ℝ) : ℂ) +
      principal (((1 + t)⁻¹ : ℝ) : ℂ) : ℂ) : ℂ ⧸ periods) := by
  have hq0 : (0 : ℝ) < t ^ 2 := pow_pos h0 2
  have hq1 : t ^ 2 < 1 := by nlinarith
  have hp : (0 : ℝ) < 1 + t := by linarith
  have hA : log (t : ℂ) = (Real.log t : ℂ) := (ofReal_log h0.le).symm
  have hB : log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_log (by linarith)]
  have hC : log ((t ^ 2 : ℝ) : ℂ) = (Real.log (t ^ 2) : ℂ) := (ofReal_log hq0.le).symm
  have hD : log (1 - ((t ^ 2 : ℝ) : ℂ)) = (Real.log (1 - t ^ 2) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_log (by linarith)]
  have hE : log (1 - ((t ^ 2 : ℝ) : ℂ) / t) = (Real.log (1 - t) : ℂ) := by
    rw [← hB, ← ofReal_div, show t ^ 2 / t = t by field_simp]
  have hl : Real.log (1 - t ^ 2) = Real.log (1 - t) + Real.log (1 + t) := by
    rw [← Real.log_mul (by linarith) hp.ne']
    ring_nf
  have hl2 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have v0 := value_principal h0 h1
  have v1 := value_principal hq0 hq1
  have v3 := value_principal (t := t / (1 + t)) (div_pos h0 hp)
    ((div_lt_one hp).2 (by linarith))
  have v4 := value_principal (t := (1 + t)⁻¹) (inv_pos.2 hp) (inv_lt_one_of_one_lt₀ (by linarith))
  have e3 : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
  have e4 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  rw [e3, Real.log_div h0.ne' hp.ne', Real.log_inv] at v3
  rw [e4, Real.log_div h0.ne' hp.ne', Real.log_inv] at v4
  have k2 : (Real.log (t ^ 2) : ℂ) - Real.log t = Real.log t := by rw [hl2]; push_cast; ring
  have k3 : (Real.log (1 - t) : ℂ) - Real.log (1 - t ^ 2) = ((-Real.log (1 + t) : ℝ) : ℂ) := by
    rw [hl]; push_cast; ring
  have k4 : (Real.log t : ℂ) + Real.log (1 - t) - Real.log (1 - t ^ 2) =
      ((Real.log t - Real.log (1 + t) : ℝ) : ℂ) := by
    rw [hl]; push_cast; ring
  have k5 : ((-Real.log (1 + t) : ℝ) : ℂ) + Real.log t =
      ((Real.log t - Real.log (1 + t) : ℝ) : ℂ) := by push_cast; ring
  rw [fiveSumAt, hA, hB, hC, hD, hE, fiveSum, k2, k4, k3, k5, v0, v1, v3, v4]
  simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]

/-- **The lifted five-term equation**: the alternating sum vanishes modulo `4π²`. -/
theorem fiveSum_eq_zero {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
    (h2 : exp (c - a) + exp e = 1) : fiveSum a b c d e = 0 := by
  have hg : Generic (exp a) (exp c) := by
    refine ⟨exp_ne_zero a, fun h => exp_ne_zero b (by linear_combination h0 - h), exp_ne_zero c,
      fun h => exp_ne_zero d (by linear_combination h1 - h), fun h => exp_ne_zero e ?_⟩
    rw [exp_sub, h, div_self (exp_ne_zero c)] at h2
    linear_combination h2
  rw [fiveSum_eq_fiveSumAt h0 h1 h2]
  have hpos : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hzero : ∀ g : ℝ → ℝ, ContinuousAt g 0 → g 0 = 0 →
      (∀ᶠ t in 𝓝[>] 0, 0 < g t) → Tendsto g (𝓝[>] 0) (𝓝[>] 0) := fun g hg hg0 hg' =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hg0] using hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) hg'
  have hq : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine hzero _ (by fun_prop) (by simp) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  have hd : Tendsto (fun t : ℝ => t / (1 + t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine hzero _ (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  have hi : Tendsto (fun t : ℝ => (1 + t)⁻¹) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ => (1 + t)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) (by norm_num)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 ht)
  have hlim := ((((tendsto_principal_zero.comp hpos).sub (tendsto_principal_zero.comp hq)).add
    (tendsto_principal_zero.comp hpos)).sub (tendsto_principal_zero.comp hd)).add
    (tendsto_principal_one.comp hi)
  simp only [sub_self, zero_add, add_zero, Function.comp_apply] at hlim
  have hq' := ((continuous_quotient_mk' (s := QuotientAddGroup.leftRel periods)).tendsto
    (0 : ℂ)).comp hlim
  have := t2Space_quotient
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hq'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  refine (fiveSumAt_eq hg ⟨ofReal_ne_zero.2 ht.1.ne', ?_, ?_, ?_, ?_⟩).trans
    (fiveSumAt_sq ht.1 ht.2)
  · exact_mod_cast ht.2.ne
  · exact ofReal_ne_zero.2 (pow_pos ht.1 2).ne'
  · have h : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    exact_mod_cast h.ne
  · have h : t ^ 2 < t := by nlinarith [ht.1, ht.2]
    exact_mod_cast h.ne'

end RogersSheets

end
