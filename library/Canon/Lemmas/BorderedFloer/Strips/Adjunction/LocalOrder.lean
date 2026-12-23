/-
The order of a function at an isolated zero, read from a logarithm round it.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.ArgChange
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# The order at an isolated zero

A function of the plane has order `m` at `a` when in the coordinate `w` with `z = a + exp w` it
has, far to the left, a continuous logarithm that grows by `2 π i m` when `w` goes up by `2 π i`.
Orders add in products and multiply under substitutions.  A function that is turned into `± ` itself
by the rotation through the angle `2 π / M` has twice its order a multiple of `M`, of the parity of
the sign.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder`: the order.
* `BorderedFloer.Strips.Adjunction.HasOrder.comp`: substitution.
* `BorderedFloer.Strips.Adjunction.HasOrder.exists_rotation`: equivariant functions.
* `BorderedFloer.Strips.Adjunction.hasOrder_of_hasFDerivAt`: orientation preserving zeros.
* `BorderedFloer.Strips.Adjunction.HasOrder.eventually_hasWinding`: the winding on small circles.
-/

open Set Filter Metric HeegaardFloer.ModelDisk
open Complex
open scoped Topology Real ComplexConjugate

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The function `G` has the order `m` at `a`. -/
def HasOrder (G : ℂ → ℂ) (a : ℂ) (m : ℤ) : Prop :=
  ∃ (R : ℝ) (L : ℂ → ℂ), ContinuousOn L {w | w.re < R} ∧
    ∀ w : ℂ, w.re < R → G (a + exp w) = exp (L w) ∧ L (w + 2 * π * I) = L w + m * (2 * π * I)

/-- A property of the points near `a` other than `a` holds at `a + exp w` far to the left. -/
theorem exists_forall_exp {a : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] a, P z) :
    ∃ R : ℝ, ∀ w : ℂ, w.re < R → P (a + exp w) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  refine ⟨Real.log ε, fun w hw => hP ?_ (by simp)⟩
  rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hε).1 hw

/-- Two logarithms of one function on a half-plane differ by a constant. -/
theorem eq_add_of_exp_eq {R : ℝ} {L L' : ℂ → ℂ} (hL : ContinuousOn L {w | w.re < R})
    (hL' : ContinuousOn L' {w | w.re < R}) (he : ∀ w : ℂ, w.re < R → exp (L w) = exp (L' w)) :
    ∃ n : ℤ, ∀ w : ℂ, w.re < R → L w = L' w + n * (2 * π * I) :=
  ContinuousLog.exists_int_of_exp_eq (convex_halfSpace_re_lt (r := R)).isPreconnected hL hL'
    he (x₀ := ((R - 1 : ℝ) : ℂ)) (show ((R - 1 : ℝ) : ℂ).re < R by simp)

variable {G F : ℂ → ℂ} {a b : ℂ} {m n : ℤ}

/-- A property that holds near `a` outside `a` holds there along the logarithm. -/
theorem HasOrder.exists_log (h : HasOrder G a m) {P : ℂ → Prop} (hP : ∀ᶠ z in 𝓝[≠] a, P z) :
    ∃ (R : ℝ) (L : ℂ → ℂ), ContinuousOn L {w | w.re < R} ∧ ∀ w : ℂ, w.re < R →
      G (a + exp w) = exp (L w) ∧ L (w + 2 * π * I) = L w + m * (2 * π * I) ∧ P (a + exp w) := by
  obtain ⟨R, L, hL, he⟩ := h
  obtain ⟨R', hR'⟩ := exists_forall_exp hP
  exact ⟨min R R', L, hL.mono fun w (hw : w.re < min R R') => hw.trans_le (min_le_left _ _),
    fun w hw => ⟨(he w (hw.trans_le (min_le_left _ _))).1, (he w (hw.trans_le (min_le_left _ _))).2,
      hR' w (hw.trans_le (min_le_right _ _))⟩⟩

/-- The order is unique. -/
theorem HasOrder.unique (h : HasOrder G a m) (h' : HasOrder G a n) : m = n := by
  obtain ⟨R, L, hL, he⟩ := h
  obtain ⟨R', L', hL', he'⟩ := h'
  obtain ⟨j, hj⟩ := eq_add_of_exp_eq (R := min R R')
    (hL.mono fun w (hw : w.re < min R R') => hw.trans_le (min_le_left _ _))
    (hL'.mono fun w (hw : w.re < min R R') => hw.trans_le (min_le_right _ _))
    fun w hw => by
      rw [← (he w (hw.trans_le (min_le_left _ _))).1, (he' w (hw.trans_le (min_le_right _ _))).1]
  set w₀ : ℂ := ((min R R' - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < min R R' := show ((min R R' - 1 : ℝ) : ℂ).re < _ by
    rw [ofReal_re]; linarith
  have h1 := hj (w₀ + 2 * π * I) (by simpa using hw₀)
  rw [(he w₀ (hw₀.trans_le (min_le_left _ _))).2, (he' w₀ (hw₀.trans_le (min_le_right _ _))).2,
    hj w₀ hw₀] at h1
  have : ((m : ℂ) - n) * (2 * π * I) = 0 := by linear_combination h1
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right two_pi_I_ne_zero)

/-- The order depends on the values near the point alone. -/
theorem HasOrder.congr (h : HasOrder G a m) (he : ∀ᶠ z in 𝓝[≠] a, F z = G z) :
    HasOrder F a m := by
  obtain ⟨R, L, hL, hLe⟩ := h.exists_log he
  exact ⟨R, L, hL, fun w hw => ⟨(hLe w hw).2.2.trans (hLe w hw).1, (hLe w hw).2.1⟩⟩

/-- Near the point and outside it a function with an order has no zero. -/
theorem HasOrder.eventually_ne_zero (h : HasOrder G a m) : ∀ᶠ z in 𝓝[≠] a, G z ≠ 0 := by
  obtain ⟨R, L, -, he⟩ := h
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds a (Real.exp_pos R)), self_mem_nhdsWithin]
    with z hz hne
  have hd : z - a ≠ 0 := sub_ne_zero.2 hne
  have hre : (log (z - a)).re < R := by
    rw [log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hd), ← dist_eq_norm]
    exact hz
  have h1 := (he _ hre).1
  rw [exp_log hd, add_sub_cancel] at h1
  rw [h1]
  exact exp_ne_zero _

/-- Orders add in products. -/
theorem HasOrder.mul (h : HasOrder G a m) (h' : HasOrder F a n) :
    HasOrder (fun z => G z * F z) a (m + n) := by
  obtain ⟨R, L, hL, he⟩ := h
  obtain ⟨R', L', hL', he'⟩ := h'
  refine ⟨min R R', fun w => L w + L' w,
    (hL.mono fun w (hw : w.re < min R R') => hw.trans_le (min_le_left _ _)).add
      (hL'.mono fun w (hw : w.re < min R R') => hw.trans_le (min_le_right _ _)), fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := he w (hw.trans_le (min_le_left _ _))
  obtain ⟨h3, h4⟩ := he' w (hw.trans_le (min_le_right _ _))
  refine ⟨by simp only [h1, h3, exp_add], ?_⟩
  simp only [h2, h4]
  push_cast
  ring

/-- A constant other than zero has order zero. -/
theorem hasOrder_const {c : ℂ} (hc : c ≠ 0) (a : ℂ) : HasOrder (fun _ => c) a 0 :=
  ⟨0, fun _ => log c, continuousOn_const, fun w _ => ⟨(exp_log hc).symm, by simp⟩⟩

/-- A constant factor other than zero does not change the order. -/
theorem HasOrder.const_mul (h : HasOrder G a m) {c : ℂ} (hc : c ≠ 0) :
    HasOrder (fun z => c * G z) a m := by
  simpa using (hasOrder_const hc a).mul h

/-- Orders add in finite products. -/
theorem hasOrder_prod {ι : Type*} (s : Finset ι) {G : ι → ℂ → ℂ} {m : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (G i) a (m i)) :
    HasOrder (fun z => ∏ i ∈ s, G i z) a (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrder_const one_ne_zero a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr (Eventually.of_forall fun z => ?_)
    exact Finset.prod_insert (f := fun i => G i z) hi

/-- A continuous function without zero at the point has order zero. -/
theorem hasOrder_zero_of_ne (hG : ∀ᶠ z in 𝓝 a, ContinuousAt G z) (h0 : G a ≠ 0) :
    HasOrder G a 0 := by
  have hev : ∀ᶠ z in 𝓝 a, G z / G a ∈ slitPlane ∧ ContinuousAt G z :=
    (((hG.self_of_nhds.div_const (G a)).eventually (eventually_mem_set.2
      (isOpen_slitPlane.mem_nhds (show G a / G a ∈
        slitPlane by rw [div_self h0]; exact one_mem_slitPlane))))).and hG
  obtain ⟨R, hR⟩ := exists_forall_exp (eventually_nhdsWithin_of_eventually_nhds hev)
  refine ⟨R, fun w => log (G (a + exp w) / G a) + log (G a), fun w hw => ?_, fun w hw => ⟨?_, ?_⟩⟩
  · exact (((((hR w hw).2.comp (x := w) (f := fun w => a + exp w) (by fun_prop)).div_const
      (G a)).clog (hR w hw).1).add continuousAt_const).continuousWithinAt
  · rw [exp_add, exp_log (slitPlane_ne_zero (hR w hw).1), exp_log h0, div_mul_cancel₀ _ h0]
  · simp [exp_add, exp_two_pi_mul_I]

/-- The difference to the point has order one, and its powers their exponents. -/
theorem hasOrder_sub_pow (a : ℂ) (k : ℕ) : HasOrder (fun z => (z - a) ^ k) a k :=
  ⟨0, fun w => k * w, by fun_prop, fun w _ =>
    ⟨by simp [← exp_nat_mul], by push_cast; ring⟩⟩

/-- A function in the same half-plane as one with an order has the same order. -/
theorem HasOrder.of_re_div_pos (h : HasOrder G a m) (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z)
    (hre : ∀ᶠ z in 𝓝[≠] a, 0 < (F z / G z).re) : HasOrder F a m := by
  obtain ⟨R, L, hL, he⟩ := h.exists_log (hF.and hre)
  refine ⟨R, fun w => L w + log (F (a + exp w) / exp (L w)), fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, -, h2, h3⟩ := he w hw
    rw [h1] at h3
    exact (hL w hw).add (((h2.comp (x := w) (f := fun w => a + exp w)
      (by fun_prop)).continuousWithinAt.div ((hL w hw).cexp) (exp_ne_zero _)).clog
        (mem_slitPlane_iff.2 (Or.inl h3)))
  · obtain ⟨h1, h2, -, h3⟩ := he w hw
    rw [h1] at h3
    refine ⟨?_, ?_⟩
    · rw [exp_add, exp_log fun e => by rw [e, zero_re] at h3; exact lt_irrefl _ h3,
        mul_div_cancel₀ _ (exp_ne_zero _)]
    · simp only [h2, exp_add, exp_two_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one]
      ring

/-- A continuous function without zeros near the point has an order. -/
theorem exists_hasOrder (hG : ∀ᶠ z in 𝓝[≠] a, ContinuousAt G z ∧ G z ≠ 0) :
    ∃ m, HasOrder G a m := by
  obtain ⟨R, hR⟩ := exists_forall_exp hG
  have hsimple : IsSimplyConnected {w : ℂ | w.re < R} := by
    have := (convex_halfSpace_re_lt R).contractibleSpace
      ⟨((R - 1 : ℝ) : ℂ), by simp⟩
    exact SimplyConnectedSpace.ofContractible _
  have hc : ContinuousOn (fun w => G (a + exp w)) {w | w.re < R} := fun w hw =>
    ((hR w hw).1.comp (x := w) (f := fun w => a + exp w) (by fun_prop)).continuousWithinAt
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp hsimple
    (isOpen_lt continuous_re continuous_const) hc
    (by rintro ⟨w, hw, h'⟩; exact (hR w hw).2 h')
  have hper : ∀ w : ℂ, w.re < R → (w + 2 * π * I).re < R := fun w hw => by simpa using hw
  obtain ⟨m, hm⟩ := eq_add_of_exp_eq (L := fun w => L (w + 2 * π * I))
    (hL.comp (by fun_prop) hper) hL fun w hw => by
      have e1 : exp (L (w + 2 * π * I)) = G (a + exp (w + 2 * π * I)) := he (hper w hw)
      have e2 : exp (L w) = G (a + exp w) := he hw
      rw [e1, e2, exp_add, exp_two_pi_mul_I, mul_one]
  exact ⟨m, R, L, hL, fun w hw => ⟨(he hw).symm, hm w hw⟩⟩

/-- **Substitution.**  The order of a composite is the product of the orders. -/
theorem HasOrder.comp {f : ℂ → ℂ} {d l : ℤ} (hG : HasOrder G b d)
    (hf : HasOrder (fun z => f z - b) a l) (ht : Tendsto f (𝓝[≠] a) (𝓝 b)) :
    HasOrder (fun z => G (f z)) a (d * l) := by
  obtain ⟨R, Λ, hΛ, hΛe⟩ := hG
  obtain ⟨R', L, hL, hLe⟩ :=
    hf.exists_log (ht.eventually (ball_mem_nhds b (Real.exp_pos R)))
  have hre : ∀ w : ℂ, w.re < R' → (L w).re < R := fun w hw => by
    obtain ⟨h1, -, h2⟩ := hLe w hw
    rw [dist_eq_norm, h1, norm_exp] at h2
    exact Real.exp_lt_exp.1 h2
  have hshift : ∀ (j : ℤ) (w : ℂ), w.re < R →
      Λ (w + j * (2 * π * I)) = Λ w + j * (d * (2 * π * I)) := by
    intro j w hw
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := (hΛe (w + (i : ℤ) * (2 * π * I)) (by simpa using hw)).2
      rw [show w + ((i : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        w + (((i : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring] at this
      rw [this, ih]
      push_cast
      ring
    | pred i ih =>
      have := (hΛe (w + ((-i : ℤ) - 1 : ℤ) * (2 * π * I)) (by simpa using hw)).2
      rw [show w + (((-i : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        w + ((-i : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linear_combination -this
  refine ⟨R', fun w => Λ (L w), hΛ.comp hL hre, fun w hw => ⟨?_, ?_⟩⟩
  · rw [← (hΛe _ (hre w hw)).1, ← (hLe w hw).1, add_sub_cancel]
  · simp only [(hLe w hw).2.1, hshift l _ (hre w hw)]
    push_cast
    ring

/-- **Equivariant functions.**  If a rotation through `2 π / M` changes `G` by the sign `(-1) ^ e`
then twice the order is a multiple of `M` with the parity of `e`. -/
theorem HasOrder.exists_rotation {K : ℤ} (hG : HasOrder G a K) {M : ℕ} (hM : 0 < M) (e : ℕ)
    (heq : ∀ᶠ z in 𝓝[≠] a, G (a + exp (2 * π * I / M) * (z - a)) = (-1) ^ e * G z) :
    ∃ s : ℤ, 2 * K = M * s ∧ (2 : ℤ) ∣ s - e := by
  obtain ⟨R, L, hL, hLe⟩ := hG.exists_log heq
  set τ : ℂ := 2 * π * I / M
  have hτ : τ.re = 0 := by simp [τ, Complex.div_natCast_re]
  have hre : ∀ (j : ℕ) (w : ℂ), w.re < R → (w + j * τ).re < R := fun j w hw => by simpa [hτ]
  obtain ⟨N, hN⟩ := eq_add_of_exp_eq (L := fun w => L (w + τ))
    (L' := fun w => L w + e * (π * I)) (hL.comp (by fun_prop) fun w hw => by simpa using hre 1 w hw)
    (hL.add continuousOn_const) fun w hw => by
      obtain ⟨h1, -, h2⟩ := hLe w hw
      obtain ⟨h3, -, -⟩ := hLe (w + τ) (by simpa using hre 1 w hw)
      rw [add_sub_cancel_left, ← exp_add, add_comm τ w, h3, h1] at h2
      rw [h2, exp_add, exp_nat_mul, exp_pi_mul_I, mul_comm]
  set s : ℤ := e + 2 * N
  set w₀ : ℂ := ((R - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < R := by simp [w₀]
  have hsum : ∀ j : ℕ, L (w₀ + j * τ) = L w₀ + j * (s * (π * I)) := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      have := hN _ (hre i w₀ hw₀)
      rw [Nat.cast_succ, show w₀ + ((i : ℂ) + 1) * τ = w₀ + i * τ + τ by ring, this, ih]
      simp only [s]
      push_cast
      ring
  refine ⟨s, ?_, ⟨N, by ring⟩⟩
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := hsum M
  rw [show (M : ℂ) * τ = 2 * π * I by simp only [τ]; field_simp, (hLe w₀ hw₀).2.1] at h1
  have h2 : ((2 * K : ℤ) : ℂ) * (π * I) = ((M * s : ℤ) : ℂ) * (π * I) := by
    push_cast
    linear_combination h1
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) h2

/-- **Orientation preserving zeros.**  At such a zero the order is one. -/
theorem hasOrder_of_hasFDerivAt {L : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt G L a) (h0 : G a = 0)
    (hdet : 0 < L.det) (hc : ∀ᶠ z in 𝓝[≠] a, ContinuousAt G z) : HasOrder G a 1 := by
  rw [clm_det, normSq_eq_norm_sq, normSq_eq_norm_sq] at hdet
  set α := clmHol L
  set β := clmAnti L
  have hαβ : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
  refine ((hasOrder_sub_pow a 1).const_mul hα).of_re_div_pos hc ?_
  have ho := hd.isLittleO.bound (show 0 < (‖α‖ - ‖β‖) / 2 by linarith)
  filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with z hz hne
  rw [h0, sub_zero] at hz
  have hz0 : α * (z - a) ^ 1 ≠ 0 := by
    rw [pow_one]
    exact mul_ne_zero hα (sub_ne_zero.2 hne)
  have hlt : ‖G z - α * (z - a) ^ 1‖ < ‖α * (z - a) ^ 1‖ := by
    have hpos : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [pow_one, norm_mul, show G z - α * (z - a) = (G z - L (z - a)) + β * conj (z - a) by
      rw [clm_apply L (z - a)]; ring]
    refine (norm_add_le _ _).trans_lt ((add_le_add hz le_rfl).trans_lt ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith
  have h3 : ‖G z / (α * (z - a) ^ 1) - 1‖ < 1 := by
    rw [div_sub_one hz0, norm_div, div_lt_one (norm_pos_iff.2 hz0)]
    exact hlt
  have h4 := (abs_re_le_norm _).trans_lt h3
  rw [sub_re, one_re] at h4
  linarith [(abs_lt.1 h4).1]

/-- **The winding on small circles.** -/
theorem HasOrder.eventually_hasWinding (h : HasOrder G a m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, HasWinding (fun z => G (a + ε * z)) m := by
  obtain ⟨R, L, hL, he⟩ := h
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos R)] with ε hε
  set γ : ℝ → ℂ := fun t => (Real.log ε : ℂ) + t * I
  have hγ : ∀ t, γ t ∈ {w : ℂ | w.re < R} := fun t => by
    simpa [γ] using (Real.log_lt_iff_lt_exp hε.1).2 hε.2
  have hγe : ∀ t, exp (γ t) = ε * exp (t * I) := fun t => by
    simp only [γ]
    rw [exp_add, ← ofReal_exp, Real.exp_log hε.1]
  have key : ∀ s t : ℝ, HasArgChange (fun r => (fun z => G (a + ε * z)) (exp (r * I))) s t
      ((L (γ t)).im - (L (γ s)).im) := fun s t => by
    refine (argChange_of_log (F := fun w => G (a + exp w)) (γ := γ) hL (fun w hw => (he w hw).1)
      (by fun_prop) fun r _ => hγ r).congr fun r _ => ?_
    simp only [hγe]
  refine hasWinding_of_argChange (key _ _) (key _ _) ?_
  have h1 : γ (3 * π / 2) = γ (-(π / 2)) + 2 * π * I := by
    simp only [γ]
    push_cast
    ring
  rw [h1, (he _ (hγ _)).2, add_im, show ((m : ℂ) * (2 * π * I)).im = m * (2 * π) by simp]
  ring

/-- A winding on small circles gives back the order. -/
theorem HasOrder.eq_of_eventually_hasWinding (h : HasOrder G a m) {d : ℤ}
    (hd : ∀ᶠ ε : ℝ in 𝓝[>] 0, HasWinding (fun z => G (a + ε * z)) d) : m = d :=
  (h.eventually_hasWinding.and hd).exists.elim fun _ h' => h'.1.unique h'.2

end BorderedFloer.Strips.Adjunction
