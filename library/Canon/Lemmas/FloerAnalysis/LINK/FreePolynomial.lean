/-
The polynomials of the discs in the small disc of a free stabilisation.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomials with weighted real coefficients

In the small disc of a free stabilisation the new point of a holomorphic disc moves as the
quotient `N (-ζ) / N ζ` on the first quadrant, where `N` is monic, its coefficients are real in
the degrees of the parity of the leading one and real multiples of a fixed number `γ` in the
others, and its zeros in the quadrant are the times at which the disc of the old diagram passes
the point of the stabilisation.  For `γ = 1` this is a Blaschke quotient.  For `γ` near one and
prescribed zeros there is exactly one such polynomial, and the quotient stays away from zero and
is bounded away from the zeros.

## Main definitions

* `FloerAnalysis.Link.freePoly`: the polynomial with given weighted coefficients.
* `FloerAnalysis.Link.quadrant`, `FloerAnalysis.Link.closedQuadrant`.

## Main results

* `FloerAnalysis.Link.exists_continuousAt_freePoly`: existence, uniqueness, continuity.
* `FloerAnalysis.Link.eventually_norm_freePoly_lt`: the quotient is bounded away from zero.
* `FloerAnalysis.Link.exists_eventually_norm_freePoly_neg_lt`: it is bounded off the zeros.
-/

open Filter Topology Set Metric

noncomputable section

namespace FloerAnalysis.Link

/-- The open first quadrant of the plane. -/
def quadrant : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

/-- The closed first quadrant of the plane. -/
def closedQuadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

/-- The closed quadrant is closed. -/
theorem isClosed_closedQuadrant : IsClosed closedQuadrant :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)

/-- The weight of the coefficient of degree `j` in degree `m`: one in the parity of `m`, else
`γ`. -/
def freeWeight (γ : ℂ) (m j : ℕ) : ℂ := if Even (m + j) then 1 else γ

/-- The monic polynomial of degree `m` with weighted coefficients `x`. -/
def freePoly {m : ℕ} (γ : ℂ) (x : Fin m → ℝ) (z : ℂ) : ℂ :=
  z ^ m + ∑ j, (x j : ℂ) * freeWeight γ m j * z ^ (j : ℕ)

/-- The polynomial depends continuously on the weight, the coefficients and the variable. -/
theorem continuous_freePoly {m : ℕ} :
    Continuous fun p : (ℂ × (Fin m → ℝ)) × ℂ => freePoly p.1.1 p.1.2 p.2 := by
  refine (continuous_snd.pow m).add (continuous_finsetSum _ fun j _ => ?_)
  refine ((Complex.continuous_ofReal.comp ((continuous_apply j).comp
    (continuous_snd.comp continuous_fst))).mul ?_).mul (continuous_snd.pow _)
  unfold freeWeight
  split_ifs <;> fun_prop

/-- The polynomial in a fixed weight and coefficients is continuous. -/
theorem continuous_freePoly_eval {m : ℕ} (γ : ℂ) (x : Fin m → ℝ) :
    Continuous (freePoly γ x) :=
  continuous_freePoly.comp (f := fun z => ((γ, x), z)) (by fun_prop)

/-- The values at prescribed points of the part below the leading term, linear in the
coefficients. -/
def freeEval {m c : ℕ} (γ : ℂ) (p : Fin c → ℂ) : (Fin m → ℝ) →L[ℝ] (Fin c → ℂ) :=
  ContinuousLinearMap.pi fun i => ∑ j,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
      (freeWeight γ m j * p i ^ (j : ℕ))

/-- The values of the lower part. -/
theorem freeEval_apply {m c : ℕ} (γ : ℂ) (p : Fin c → ℂ) (x : Fin m → ℝ) (i : Fin c) :
    freeEval γ p x i = ∑ j, (x j : ℂ) * freeWeight γ m j * p i ^ (j : ℕ) := by
  simp [freeEval, mul_assoc]

/-- A polynomial has the prescribed zeros when its lower part has the values `-p i ^ m`. -/
theorem freePoly_eq_zero_iff {m c : ℕ} (γ : ℂ) (p : Fin c → ℂ) (x : Fin m → ℝ) :
    (∀ i, freePoly γ x (p i) = 0) ↔ freeEval γ p x = fun i => -p i ^ m := by
  refine ⟨fun h => funext fun i => ?_, fun h i => ?_⟩
  · have := h i
    rw [freeEval_apply]
    rw [freePoly] at this
    linear_combination this
  · have := congrFun h i
    rw [freeEval_apply] at this
    rw [freePoly]
    linear_combination this

/-- The lower part depends continuously on the weight and the points. -/
theorem continuous_freeEval {m c : ℕ} :
    Continuous fun q : ℂ × (Fin c → ℂ) => (freeEval q.1 q.2 : (Fin m → ℝ) →L[ℝ] _) := by
  refine continuous_clm_apply.2 fun x => continuous_pi fun i => ?_
  simp only [freeEval_apply]
  refine continuous_finsetSum _ fun j _ => (continuous_const.mul ?_).mul ?_
  · unfold freeWeight
    split_ifs <;> fun_prop
  · fun_prop

/-- **Two real polynomials with the same zeros in the upper half plane.**  With the weight one, a
polynomial of degree below `2 c` with `c` distinct zeros in the upper half plane vanishes. -/
theorem injective_freeEval_one {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (him : ∀ i, 0 < (p i).im) :
    Function.Injective (freeEval 1 p : (Fin (2 * c) → ℝ) →L[ℝ] _) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  set Q : Polynomial ℂ := ∑ j : Fin (2 * c), Polynomial.C (x j : ℂ) * Polynomial.X ^ (j : ℕ)
  have hev : ∀ z, Q.eval z = ∑ j : Fin (2 * c), (x j : ℂ) * z ^ (j : ℕ) := fun z => by
    simp [Q, Polynomial.eval_finsetSum]
  have h0 : ∀ i, Q.eval (p i) = 0 := fun i => by
    rw [hev]
    have := congrFun hx i
    simpa [freeEval_apply, freeWeight] using this
  have h1 : ∀ i, Q.eval ((starRingEnd ℂ) (p i)) = 0 := fun i => by
    have := congrArg (starRingEnd ℂ) (h0 i)
    rw [hev] at this ⊢
    simpa using this
  let f : Fin c ⊕ Fin c → ℂ := Sum.elim p fun i => (starRingEnd ℂ) (p i)
  have hf : Function.Injective f :=
    hp.sumElim ((starRingEnd ℂ).injective.comp hp) fun i j h => by
      have := congrArg Complex.im h
      rw [Complex.conj_im] at this
      linarith [him i, him j]
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ) hf.injOn ?_
      (fun i _ => by cases i <;> simp [f, h0, h1])
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff ?_).2 fun j _ => ?_)
    · exact WithBot.bot_lt_coe _
    · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 ?_)
      have := j.isLt
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Nat.cast_id]
      omega
  funext j
  have := congrArg (fun R : Polynomial ℂ => R.coeff (j : ℕ)) hQ
  simpa [Q, Polynomial.coeff_X_pow, Fin.val_inj] using this

/-- **Existence, uniqueness and continuity.**  Near the weight one and `c` distinct points of the
upper half plane exactly one polynomial of degree `2 c` vanishes at the points, and it depends
continuously on them. -/
theorem exists_continuousAt_freePoly {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (him : ∀ i, 0 < (p i).im) :
    ∃ X : ℂ × (Fin c → ℂ) → Fin (2 * c) → ℝ, ContinuousAt X (1, p) ∧
      ∀ᶠ q in 𝓝 (1, p), ∀ x : Fin (2 * c) → ℝ,
        (∀ i, freePoly q.1 x (q.2 i) = 0) ↔ x = X q := by
  classical
  have hsurj : Function.Surjective (freeEval 1 p : (Fin (2 * c) → ℝ) →L[ℝ] _) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (injective_freeEval_one hp him)
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let e : (Fin (2 * c) → ℝ) ≃L[ℝ] (Fin c → ℂ) :=
    (LinearEquiv.ofBijective (freeEval 1 p : (Fin (2 * c) → ℝ) →L[ℝ] _).toLinearMap
      ⟨injective_freeEval_one hp him, hsurj⟩).toContinuousLinearEquiv
  have he : (e : (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) = freeEval 1 p :=
    ContinuousLinearMap.ext fun x => rfl
  let L : ℂ × (Fin c → ℂ) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ) := fun q => freeEval q.1 q.2
  have hL : Continuous L := continuous_freeEval
  have hinv : ContinuousAt ContinuousLinearMap.inverse (L (1, p)) := by
    rw [show L (1, p) = (e : (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) from he.symm]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  refine ⟨fun q => (L q).inverse fun i => -q.2 i ^ (2 * c), ?_, ?_⟩
  · refine ContinuousAt.clm_apply (hinv.comp hL.continuousAt) ?_
    exact (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).pow _ |>.neg).continuousAt
  · have hmem : ∀ᶠ q in 𝓝 (1, p), L q ∈ range ((↑) :
        ((Fin (2 * c) → ℝ) ≃L[ℝ] (Fin c → ℂ)) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) :=
      hL.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)
    filter_upwards [hmem] with q ⟨g, hg⟩ x
    rw [freePoly_eq_zero_iff]
    show L q x = _ ↔ x = (L q).inverse _
    rw [← hg, ContinuousLinearMap.inverse_equiv]
    exact ⟨fun h => g.eq_symm_apply.2 h, fun h => g.eq_symm_apply.1 h⟩

/-- For the weight one the polynomial with the zeros `p` is the product over them and their
conjugates. -/
theorem freePoly_one_eq_prod {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (him : ∀ i, 0 < (p i).im) {x : Fin (2 * c) → ℝ} (hx : ∀ i, freePoly 1 x (p i) = 0) (z : ℂ) :
    freePoly 1 x z = ∏ i, (z - p i) * (z - (starRingEnd ℂ) (p i)) := by
  classical
  let f : Fin c ⊕ Fin c → ℂ := Sum.elim p fun i => (starRingEnd ℂ) (p i)
  set L : Polynomial ℂ := ∑ j : Fin (2 * c), Polynomial.C (x j : ℂ) * Polynomial.X ^ (j : ℕ)
  set P : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (f i))
  have hdegL : L.degree < (2 * c : ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff ?_).2 fun j _ => ?_)
    · exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 j.isLt)
  have hev : ∀ w, (Polynomial.X ^ (2 * c) + L).eval w = freePoly 1 x w := fun w => by
    simp [L, freePoly, freeWeight, Polynomial.eval_finsetSum]
  have hconj : ∀ i, freePoly 1 x ((starRingEnd ℂ) (p i)) = 0 := fun i => by
    have := congrArg (starRingEnd ℂ) (hx i)
    simpa [freePoly, freeWeight] using this
  have hf : Function.Injective f :=
    hp.sumElim ((starRingEnd ℂ).injective.comp hp) fun i j h => by
      have := congrArg Complex.im h
      rw [Complex.conj_im] at this
      linarith [him i, him j]
  have hcard : (Finset.univ : Finset (Fin c ⊕ Fin c)).card = 2 * c := by simp [two_mul]
  have hP : Polynomial.X ^ (2 * c) + L = P := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) hf.injOn ?_
      fun i _ => ?_
    · rw [hcard]
      have h1 : (Polynomial.X ^ (2 * c) + L).Monic := Polynomial.monic_X_pow_add hdegL
      have h2 : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hX : L.degree < (Polynomial.X ^ (2 * c) : Polynomial ℂ).degree := by
        rwa [Polynomial.degree_X_pow]
      have d1 : (Polynomial.X ^ (2 * c) + L).degree = ((2 * c : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt hX, Polynomial.degree_X_pow]
      have d2 : P.degree = ((2 * c : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree h2.ne_zero,
          Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        simp [two_mul]
      exact d1 ▸ Polynomial.degree_sub_lt_left (d1.trans d2.symm) h1.ne_zero
        (h1.leadingCoeff.trans h2.leadingCoeff.symm)
    · rw [hev, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
      cases i <;> simp [f, hx, hconj]
  rw [← hev, hP, Polynomial.eval_prod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp [f]

/-- In the closed quadrant the polynomial of weight one with zeros `p` in the quadrant has no
other zeros, has none at the opposite points and is not larger than there. -/
theorem freePoly_one_facts {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) {x : Fin (2 * c) → ℝ} (hx : ∀ i, freePoly 1 x (p i) = 0) {z : ℂ}
    (hz : z ∈ closedQuadrant) :
    freePoly 1 x (-z) ≠ 0 ∧ ‖freePoly 1 x z‖ ≤ ‖freePoly 1 x (-z)‖ ∧
      (freePoly 1 x z = 0 → ∃ i, z = p i) := by
  obtain ⟨hzr, hzi⟩ := hz
  simp only [freePoly_one_eq_prod hp (fun i => (hq i).2) hx, norm_prod, norm_mul]
  have hpair : ∀ i, ‖z - p i‖ * ‖z - (starRingEnd ℂ) (p i)‖ ≤
      ‖-z - p i‖ * ‖-z - (starRingEnd ℂ) (p i)‖ := fun i => by
    obtain ⟨hpr, -⟩ := hq i
    simp only [Complex.norm_def, ← Real.sqrt_mul (Complex.normSq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg (mul_nonneg hzr hpr.le)
      (add_nonneg (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))
        (add_nonneg (sq_nonneg (p i).re) (sq_nonneg (p i).im)))]
  refine ⟨fun h => ?_, Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hpair i,
    fun h => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
    rcases mul_eq_zero.1 hi with hi | hi <;>
    · have := congrArg Complex.re hi
      simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.zero_re] at this
      linarith [(hq i).1]
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
    refine ⟨i, ?_⟩
    rcases mul_eq_zero.1 hi with hi | hi
    · exact sub_eq_zero.1 hi
    · have := congrArg Complex.im hi
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
      linarith [(hq i).2]

/-- A monic polynomial of degree `m` is close to its leading term far out. -/
theorem abs_norm_freePoly_sub_le {m : ℕ} (γ : ℂ) (x : Fin m → ℝ) {R : ℝ} {z : ℂ} (hR : 1 ≤ R)
    (hz : R ≤ ‖z‖) :
    |‖freePoly γ x z‖ - ‖z‖ ^ m| ≤
      (∑ j, |x j| * ‖freeWeight γ m j‖) / R * ‖z‖ ^ m := by
  have hz1 : 1 ≤ ‖z‖ := hR.trans hz
  have h := abs_norm_sub_norm_le (freePoly γ x z) (z ^ m)
  rw [norm_pow] at h
  refine h.trans ?_
  rw [show freePoly γ x z - z ^ m = ∑ j, (x j : ℂ) * freeWeight γ m j * z ^ (j : ℕ) by
    rw [freePoly]; ring, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by linarith)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc, mul_assoc,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (abs_nonneg _)
  calc ‖z‖ ^ (j : ℕ) * R ≤ ‖z‖ ^ (j : ℕ) * ‖z‖ := by gcongr
    _ = ‖z‖ ^ ((j : ℕ) + 1) := (pow_succ _ _).symm
    _ ≤ ‖z‖ ^ m := pow_le_pow_right₀ hz1 j.isLt

/-- Far out the values at `± z` of polynomials near a given one compare with every constant above
one. -/
theorem exists_eventually_norm_lt {m : ℕ} (y : ℂ × (Fin m → ℝ)) {M : ℝ} (hM : 1 < M) :
    ∃ R, ∀ᶠ y' in 𝓝 y, ∀ z w : ℂ, R ≤ ‖z‖ → ‖w‖ = ‖z‖ →
      ‖freePoly y'.1 y'.2 z‖ < M * ‖freePoly y'.1 y'.2 w‖ := by
  set S : ℂ × (Fin m → ℝ) → ℝ := fun y => ∑ j, |y.2 j| * ‖freeWeight y.1 m j‖
  have hS : Continuous S := by
    refine continuous_finsetSum _ fun j _ => (by fun_prop : Continuous fun y : ℂ × (Fin m → ℝ) =>
      |y.2 j|).mul ?_
    unfold freeWeight
    split_ifs <;> fun_prop
  set C := S y + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (by positivity) one_pos
  refine ⟨max 1 (C * (M + 2) / (M - 1)), ?_⟩
  filter_upwards [hS.continuousAt.eventually (gt_mem_nhds (lt_add_one (S y)))] with y' hy' z w hz hw
  have hy : S y' ≤ C := le_of_lt hy'
  set R := max 1 (C * (M + 2) / (M - 1))
  have hR : 1 ≤ R := le_max_left _ _
  have hRC : C / R * (M + 2) ≤ M - 1 := by
    have := le_max_right 1 (C * (M + 2) / (M - 1))
    rw [div_le_iff₀ (by linarith)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have h1 := abs_norm_freePoly_sub_le y'.1 y'.2 hR hz
  have h2 := abs_norm_freePoly_sub_le y'.1 y'.2 hR (hw ▸ hz : R ≤ ‖w‖)
  rw [hw] at h2
  have hpos : 0 < ‖z‖ ^ m := pow_pos (by linarith) m
  have hle : S y' / R * ‖z‖ ^ m ≤ C / R * ‖z‖ ^ m := by gcongr
  have := mul_le_mul_of_nonneg_right hRC hpos.le
  have hCR : 0 < C / R * ‖z‖ ^ m := by positivity
  nlinarith [abs_le.1 (h1.trans hle), abs_le.1 (h2.trans hle)]

/-- A strict comparison of the values at `s z` and `s' z` on a closed set holds near given
coefficients when it holds at them. -/
theorem eventually_forall_norm_lt {m : ℕ} (y : ℂ × (Fin m → ℝ)) {M : ℝ} (hM : 1 < M) {K : Set ℂ}
    (hK : IsClosed K) {s s' : ℂ} (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (h : ∀ z ∈ K, ‖freePoly y.1 y.2 (s * z)‖ < M * ‖freePoly y.1 y.2 (s' * z)‖) :
    ∀ᶠ y' in 𝓝 y, ∀ z ∈ K,
      ‖freePoly y'.1 y'.2 (s * z)‖ < M * ‖freePoly y'.1 y'.2 (s' * z)‖ := by
  obtain ⟨R, hR⟩ := exists_eventually_norm_lt y hM
  have hc : ∀ t : ℂ, Continuous fun q : (ℂ × (Fin m → ℝ)) × ℂ =>
      ‖freePoly q.1.1 q.1.2 (t * q.2)‖ := fun t =>
    (continuous_freePoly.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).norm
  have hin := ((isCompact_closedBall (0 : ℂ) R).inter_right hK).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun y' z =>
      ‖freePoly y'.1 y'.2 (s * z)‖ < M * ‖freePoly y'.1 y'.2 (s' * z)‖) fun z hz =>
    (hc s).continuousAt.eventually_lt (continuous_const.mul (hc s')).continuousAt (h z hz.2)
  filter_upwards [hR, hin] with y' h1 h2 z hz
  rcases le_total ‖z‖ R with hzR | hzR
  · exact h2 z ⟨mem_closedBall_zero_iff.2 hzR, hz⟩
  · exact h1 _ _ (by rwa [norm_mul, hs, one_mul]) (by simp [hs, hs'])

/-- **The quotient stays away from zero.**  Near the weight one and coefficients with distinct
zeros in the quadrant the value is less than twice that at the opposite point. -/
theorem eventually_norm_freePoly_lt {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) {x : Fin (2 * c) → ℝ} (hx : ∀ i, freePoly 1 x (p i) = 0) :
    ∀ᶠ y in 𝓝 ((1 : ℂ), x), ∀ z ∈ closedQuadrant,
      ‖freePoly y.1 y.2 z‖ < 2 * ‖freePoly y.1 y.2 (-z)‖ := by
  have := eventually_forall_norm_lt ((1 : ℂ), x) one_lt_two isClosed_closedQuadrant
    (s := 1) (s' := -1) (by simp) (by simp) fun z hz => by
      obtain ⟨h0, hle, -⟩ := freePoly_one_facts hp hq hx hz
      have := norm_pos_iff.2 h0
      simp only [one_mul, neg_one_mul]
      linarith
  simpa using this

/-- **The quotient is bounded off the zeros.**  On the closed quadrant without neighbourhoods of
the zeros the value at the opposite point is bounded by that at the point, uniformly near the
weight one. -/
theorem exists_eventually_norm_freePoly_neg_lt {c : ℕ} {p : Fin c → ℂ}
    (hp : Function.Injective p) (hq : ∀ i, p i ∈ quadrant) {x : Fin (2 * c) → ℝ}
    (hx : ∀ i, freePoly 1 x (p i) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ᶠ y in 𝓝 ((1 : ℂ), x), ∀ z ∈ closedQuadrant, (∀ i, ε ≤ dist z (p i)) →
      ‖freePoly y.1 y.2 (-z)‖ < M * ‖freePoly y.1 y.2 z‖ := by
  set K : Set ℂ := closedQuadrant ∩ ⋂ i, {z | ε ≤ dist z (p i)}
  have hK : IsClosed K := isClosed_closedQuadrant.inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨R, hR⟩ := exists_eventually_norm_lt ((1 : ℂ), x) one_lt_two
  have hne : ∀ z ∈ K, freePoly 1 x z ≠ 0 := fun z hz h => by
    obtain ⟨i, rfl⟩ := (freePoly_one_facts hp hq hx hz.1).2.2 h
    exact absurd (mem_iInter.1 hz.2 i) (by simp [hε])
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right hK).exists_bound_of_continuousOn
    (f := fun z => ‖freePoly 1 x (-z)‖ / ‖freePoly 1 x z‖)
    ((((continuous_freePoly_eval 1 x).comp continuous_neg).norm.continuousOn).div
      (continuous_freePoly_eval 1 x).norm.continuousOn fun z hz => norm_ne_zero_iff.2 (hne z hz.2))
  refine ⟨max 2 (B + 1), ?_⟩
  have := eventually_forall_norm_lt ((1 : ℂ), x) (M := max 2 (B + 1))
    (one_lt_two.trans_le (le_max_left _ _)) hK (s := -1) (s' := 1) (by simp) (by simp) fun z hz => by
      have hpos := norm_pos_iff.2 (hne z hz)
      simp only [neg_one_mul, one_mul]
      rcases le_total ‖z‖ R with hzR | hzR
      · have := hB z ⟨mem_closedBall_zero_iff.2 hzR, hz⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hpos] at this
        calc ‖freePoly 1 x (-z)‖ ≤ B * ‖freePoly 1 x z‖ := this
          _ < max 2 (B + 1) * ‖freePoly 1 x z‖ := by
            gcongr
            exact (lt_add_one B).trans_le (le_max_right _ _)
      · refine (hR.self_of_nhds (-z) z (by simpa using hzR) (by simp)).trans_le ?_
        gcongr
        exact le_max_left _ _
  filter_upwards [this] with y hy z hz hfar
  simpa using hy z ⟨hz, mem_iInter.2 hfar⟩

end FloerAnalysis.Link
