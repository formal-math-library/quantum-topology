import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Engine
import Canon.Lemmas.CobordismLow.Generic.AffineFamily
import Canon.Lemmas.CobordismLow.Generic.FiniteOrder

/-!
# Changes of the slope along a sheet

A continuous family of smooth functions of one variable with labels is made valid on an interval
by a change which is the derivative of a small family of compact support.  The derivative of a
small polynomial, cut off near the ends and chosen continuously in the parameters, first makes
the zero sets finite and keeps the given valid points valid; the engine does the rest.

## Main results

* `CobordismLow.DimensionTwo.exists_polynomialFamily`: small polynomials making zeros finite.
* `CobordismLow.DimensionTwo.exists_windowChange`: the change by the engine, zeros being finite.
* `CobordismLow.DimensionTwo.exists_sheetChange`: the change.
-/

open Canon.Bordism MeasureTheory Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The polynomial with coefficients `c`. -/
def coeffPolynomial {r : ℕ} (c : Fin (r + 1) → ℝ) (X : ℝ) : ℝ := ∑ j, c j * X ^ (j : ℕ)

/-- The derivatives of a polynomial in its coefficients. -/
theorem iteratedDeriv_coeffPolynomial {r : ℕ} (c : Fin (r + 1) → ℝ) (i : ℕ) (X : ℝ) :
    iteratedDeriv i (coeffPolynomial c) X =
      ∑ j, c j * (((j : ℕ).descFactorial i : ℝ) * X ^ ((j : ℕ) - i)) := by
  unfold coeffPolynomial
  rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]

/-- The derivatives of polynomials at a point take all values up to their degree. -/
theorem surjective_derivatives_coeffPolynomial (r : ℕ) (X : ℝ) :
    Function.Surjective fun (c : Fin (r + 1) → ℝ) (i : Fin (r + 1)) ↦
      ∑ j, c j * (((j : ℕ).descFactorial i : ℝ) * X ^ ((j : ℕ) - i)) := by
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) := Matrix.mulVecLin
    (Matrix.of fun i j : Fin (r + 1) ↦ ((j : ℕ).descFactorial i : ℝ) * X ^ ((j : ℕ) - i))
  have hL : ⇑L = fun (c : Fin (r + 1) → ℝ) (i : Fin (r + 1)) ↦
      ∑ j, c j * (((j : ℕ).descFactorial i : ℝ) * X ^ ((j : ℕ) - i)) :=
    funext fun c ↦ funext fun i ↦
    by simp [L, Matrix.mulVec, dotProduct, mul_comm]
  rw [← hL]
  have hdet : (Matrix.of fun i j : Fin (r + 1) ↦
      ((j : ℕ).descFactorial i : ℝ) * X ^ ((j : ℕ) - i)).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
      simp [Nat.descFactorial_of_lt (show (j : ℕ) < i from hij)]]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by simp
  exact (Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit))

variable {d : ℕ}

/-- Parameters are read in a simplex: a map of all parameters to tuples of positive barycentric
coordinates has, on a given compact set, a continuous left inverse from the whole simplex. -/
theorem exists_simplex_coordinates {O : Set (Fin d → ℝ)} (hO : IsCompact O) :
    ∃ (ψ : stdSimplex ℝ (Fin (d + 1)) → (Fin d → ℝ))
      (φ : C(Fin d → ℝ, stdSimplex ℝ (Fin (d + 1)))),
      Continuous ψ ∧ (∀ p i, 0 < (φ p).1 i) ∧ ∀ p ∈ O, ψ (φ p) = p := by
  obtain ⟨M, hM⟩ := hO.exists_bound_of_continuousOn (f := fun p : Fin d → ℝ ↦ p) continuousOn_id
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((d : ℝ) + 1) ^ 2 * (|M| + 1) := ⟨_, rfl⟩
  have hN₀ : 0 < N := by rw [hN]; positivity
  have hd₁ : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ψ : stdSimplex ℝ (Fin (d + 1)) → (Fin d → ℝ) := fun t i ↦ (t i.succ - 1 / (d + 1)) * N
  have hψ : Continuous ψ := continuous_pi fun i ↦
    (((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const).mul
      continuous_const
  let clamp : (Fin d → ℝ) → Fin d → ℝ := fun p i ↦ max (-|M|) (min (p i) |M|)
  have hclamp : ∀ p i, |clamp p i| ≤ |M| := fun p i ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg M]) (min_le_right _ _)⟩
  let t₀ : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun p ↦
    Fin.cons (1 - ∑ i : Fin d, (1 / ((d : ℝ) + 1) + clamp p i / N))
      fun i ↦ 1 / ((d : ℝ) + 1) + clamp p i / N
  have hsmall : ∀ p i, |clamp p i / N| < 1 / ((d : ℝ) + 1) ^ 2 := fun p i ↦ by
    rw [abs_div, abs_of_pos hN₀, div_lt_div_iff₀ hN₀ (by positivity), hN]
    nlinarith [hclamp p i]
  have hpos : ∀ p i, 0 < t₀ p i := fun p i ↦ by
    cases i using Fin.cases with
    | zero =>
      have hle : ∑ i : Fin d, (1 / ((d : ℝ) + 1) + clamp p i / N) ≤
          ∑ _i : Fin d, (1 / ((d : ℝ) + 1) + 1 / ((d : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [(abs_lt.1 (hsmall p i)).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have : (d : ℝ) * (1 / ((d : ℝ) + 1) + 1 / ((d : ℝ) + 1) ^ 2) < 1 := by
        rw [div_add_div _ _ hd₁.ne' (by positivity), mul_div, div_lt_one (by positivity)]
        ring_nf
        nlinarith [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]
      simp only [t₀, Fin.cons_zero]
      linarith
    | succ i =>
      have : 1 / ((d : ℝ) + 1) ^ 2 ≤ 1 / ((d : ℝ) + 1) :=
        one_div_le_one_div_of_le hd₁ (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
      simp only [t₀, Fin.cons_succ]
      linarith [(abs_lt.1 (hsmall p i)).1]
  have hmem : ∀ p, t₀ p ∈ stdSimplex ℝ (Fin (d + 1)) := fun p ↦
    ⟨fun i ↦ (hpos p i).le, by simp [t₀, Fin.sum_univ_succ]⟩
  let φ : C(Fin d → ℝ, stdSimplex ℝ (Fin (d + 1))) := ⟨fun p ↦ ⟨t₀ p, hmem p⟩,
    Continuous.subtype_mk (continuous_pi fun i ↦ by
      cases i using Fin.cases <;> simp only [t₀, clamp, Fin.cons_zero, Fin.cons_succ] <;>
        fun_prop) _⟩
  have hψφ : ∀ p ∈ O, ψ (φ p) = p := fun p hp ↦ funext fun i ↦ by
    have h := abs_le.1 (((norm_le_pi_norm p i).trans (hM p hp)).trans (le_abs_self M))
    show (t₀ p i.succ - 1 / ((d : ℝ) + 1)) * N = p i
    simp only [t₀, clamp, Fin.cons_succ, min_eq_left h.2, max_eq_right h.1]
    field_simp
    ring
  exact ⟨ψ, φ, hψ, hpos, hψφ⟩

/-- **Finitely many zeros.** Small polynomials, continuous in the parameters, added to a family of
functions make its zeros in an interval finitely many over a compact set of parameters. -/
theorem exists_polynomialFamily {F : ℝ × (Fin d → ℝ) → ℝ} (hF : IsSmoothAlongFibres F univ)
    (a b : ℝ) {O : Set (Fin d → ℝ)} (hO : IsCompact O) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : C(Fin d → ℝ, Fin (d + 3) → ℝ), (∀ p, ‖c p‖ < ε) ∧ ∀ p ∈ O,
      {X | X ∈ Icc a b ∧ F (X, p) + coeffPolynomial (c p) X = 0}.Finite := by
  classical
  obtain ⟨ψ, φ, hψ, hpos, hψφ⟩ := exists_simplex_coordinates hO
  -- the derivatives and their change
  have hF' : IsSmoothAlongFibres (fun q : ℝ × stdSimplex ℝ (Fin (d + 1)) ↦ F (q.1, ψ q.2)) univ :=
    hF.pullback hψ
  have hsl : ∀ p, ContDiff ℝ ∞ fun X ↦ F (X, p) := fun p ↦
    contDiff_iff_contDiffAt.2 fun X ↦ hF.1 (X, p) (mem_univ _)
  let D : ℝ × stdSimplex ℝ (Fin (d + 1)) → Fin (d + 3) → ℝ := fun q i ↦
    iteratedDeriv i (fun X ↦ F (X, ψ q.2)) q.1
  let L : ℝ × stdSimplex ℝ (Fin (d + 1)) → (Fin (d + 3) → ℝ) →L[ℝ] Fin (d + 3) → ℝ := fun q ↦
    ∑ j, ContinuousLinearMap.smulRightL ℝ (Fin (d + 3) → ℝ) (Fin (d + 3) → ℝ)
      (ContinuousLinearMap.proj j) fun i ↦ ((j : ℕ).descFactorial i : ℝ) * q.1 ^ ((j : ℕ) - i)
  have hL : ∀ q c, L q c = fun i : Fin (d + 3) ↦
      ∑ j, c j * (((j : ℕ).descFactorial i : ℝ) * q.1 ^ ((j : ℕ) - i)) := fun q c ↦ by
    ext i
    simp [L]
  obtain ⟨c, -, hc, hne⟩ := exists_forall_add_apply_ne_zero (U := univ) isOpen_univ
    (d := D) (L := L)
    (continuousOn_pi.2 fun i ↦ ((continuous_eval_const fun _ ↦ (1 : ℝ)).comp_continuousOn
      (hF'.2 i)).congr fun q _ ↦ iteratedDeriv_eq_iteratedFDeriv)
    (continuousOn_finsetSum _ fun j _ ↦ ((ContinuousLinearMap.continuous _).comp
      (continuous_pi fun i ↦ by fun_prop)).continuousOn)
    (fun q _ ↦ contDiffAt_pi.2 fun i ↦
      (iteratedDeriv_eq_iterate (f := fun X ↦ F (X, ψ q.2)) (n := (i : ℕ)) ▸
        ContDiff.iterate_deriv' 1 i ((hsl (ψ q.2)).of_le (mod_cast le_top))).contDiffAt)
    (fun q _ ↦ ContDiffAt.sum fun j _ ↦
      (ContinuousLinearMap.contDiff _).contDiffAt.comp q.1
        (contDiff_pi.2 fun i ↦ by fun_prop).contDiffAt)
    (C := Icc a b ×ˢ (φ '' O)) (isCompact_Icc.prod (hO.image φ.continuous)) (subset_univ _)
    (fun q _ w ↦ by
      obtain ⟨c, hc⟩ := surjective_derivatives_coeffPolynomial (d + 2) q.1 w
      exact ⟨c, (hL q c).trans hc⟩)
    (by simp; omega) hε
    (fun q hq ⟨i, hi⟩ _ ↦ by
      obtain ⟨p, -, hp⟩ := hq.2
      exact (hpos p i).ne' (by rw [← hi, ← hp]; rfl))
  refine ⟨c.comp φ, fun p ↦ hc _, fun p hp ↦ ?_⟩
  refine finite_zeros_of_exists_iteratedDeriv_ne_zero (r := d + 2)
    (((hsl p).of_le (WithTop.coe_le_coe.2 le_top)).add (by unfold coeffPolynomial; fun_prop))
    isCompact_Icc fun X hX _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne (X, φ p) ⟨hX, mem_image_of_mem _ hp⟩)
  refine ⟨i, by omega, ?_⟩
  rw [iteratedDeriv_fun_add ((hsl p).of_le (mod_cast le_top)).contDiffAt
    (by unfold coeffPolynomial; fun_prop), iteratedDeriv_coeffPolynomial]
  simpa [D, hψφ p hp, hL] using hi

/-- The primitive of the polynomial with coefficients `c`, zero at zero. -/
def coeffPrimitive {r : ℕ} (c : Fin (r + 1) → ℝ) (X : ℝ) : ℝ :=
  ∑ j, c j / ((j : ℕ) + 1) * X ^ ((j : ℕ) + 1)

/-- The derivative of the primitive is the polynomial. -/
theorem deriv_coeffPrimitive {r : ℕ} (c : Fin (r + 1) → ℝ) :
    deriv (coeffPrimitive c) = coeffPolynomial c := funext fun X ↦ by
  unfold coeffPrimitive coeffPolynomial
  rw [deriv_fun_sum fun j _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_const_mul_field, deriv_pow_field]
  push_cast
  field_simp

/-- Primitives of polynomials cut off near the ends of an interval, with their derivatives: they
vanish outside the interval and are the primitives themselves away from the ends. -/
theorem exists_cutPrimitive (r : ℕ) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ Δ Δ' : ℝ × (Fin (r + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Δ ∧ ContDiff ℝ ∞ Δ' ∧
      (∀ c X, HasDerivAt (fun Y ↦ Δ (Y, c)) (Δ' (X, c)) X) ∧
      (∀ X, Δ (X, 0) = 0 ∧ Δ' (X, 0) = 0) ∧
      (∀ X c, X ∉ Icc a b → Δ (X, c) = 0 ∧ Δ' (X, c) = 0) ∧
      ∀ X ∈ Icc (a + η) (b - η), ∀ c, Δ (X, c) = coeffPrimitive c X := by
  let φ : ℝ → ℝ := fun X ↦
    Real.smoothTransition ((X - a) / η) * Real.smoothTransition ((b - X) / η)
  have hφ : ContDiff ℝ ∞ φ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hφ₀ : ∀ X, X ∉ Ioo a b → φ X = 0 := fun X hX ↦ by
    rcases not_and_or.1 hX with h | h
    · simp [φ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) hη.le)]
    · simp [φ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) hη.le)]
  let Δ : ℝ × (Fin (r + 1) → ℝ) → ℝ := fun z ↦ φ z.1 * coeffPrimitive z.2 z.1
  have hΔ : ContDiff ℝ ∞ Δ := (hφ.comp contDiff_fst).mul (by unfold coeffPrimitive; fun_prop)
  let Δ' : ℝ × (Fin (r + 1) → ℝ) → ℝ := fun z ↦ fderiv ℝ Δ z (1, 0)
  have hΔ' : ContDiff ℝ ∞ Δ' := (hΔ.fderiv_right (by simp)).clm_apply contDiff_const
  have hΔd : ∀ c X, HasDerivAt (fun Y ↦ Δ (Y, c)) (Δ' (X, c)) X := fun c X ↦
    (hΔ.differentiable (by simp) (X, c)).hasFDerivAt.comp_hasDerivAt (f := fun Y ↦ (Y, c)) X
      ((hasDerivAt_id' X).prodMk (hasDerivAt_const X c))
  have hΔ₀ : ∀ X, Δ (X, 0) = 0 := fun X ↦ by simp [Δ, coeffPrimitive]
  refine ⟨Δ, Δ', hΔ, hΔ', hΔd, fun X ↦ ⟨hΔ₀ X,
    (hΔd 0 X).unique (by simp only [hΔ₀]; exact hasDerivAt_const X (0 : ℝ))⟩,
    fun X c hX ↦ ?_, fun X hX c ↦ ?_⟩
  · refine ⟨by simp [Δ, hφ₀ X fun h ↦ hX (Ioo_subset_Icc_self h)], (hΔd c X).unique ?_⟩
    refine (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hX] with Y hY
    simp [Δ, hφ₀ Y fun h ↦ hY (Ioo_subset_Icc_self h)]
  · simp only [Δ, φ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith [hX.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith [hX.2])), one_mul,
      one_mul]

/-- A small change of a valid family keeps it valid over a compact set and is small on an
interval. -/
theorem exists_pos_forall_isValidAt_add {E : Type*} [NormedAddCommGroup E]
    {F e : ℝ × (Fin d → ℝ) → ℝ} {Δ Δ' : ℝ × E → ℝ}
    (hG : IsSmoothAlongFibres
      (fun z : ℝ × ((Fin d → ℝ) × E) ↦ F (z.1, z.2.1) + Δ' (z.1, z.2.2)) univ)
    (he : Continuous e) (hΔ : Continuous Δ) (hΔ' : Continuous Δ')
    (h0 : ∀ X, Δ (X, 0) = 0 ∧ Δ' (X, 0) = 0) {W : Set (ℝ × (Fin d → ℝ))} (hW : IsCompact W)
    (hWv : ∀ z ∈ W, IsValidAt (fun X ↦ F (X, z.2)) (fun X ↦ e (X, z.2)) z.1)
    (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ ⦃c : E⦄, dist c 0 < ρ →
      (∀ z ∈ W, IsValidAt (fun X ↦ F (X, z.2) + Δ' (X, c)) (fun X ↦ e (X, z.2)) z.1) ∧
      ∀ X ∈ Icc a b, |Δ (X, c)| < ε ∧ |Δ' (X, c)| < ε := by
  refine Metric.eventually_nhds_iff.1
    ((hW.eventually_forall_of_forall_eventually fun z hz ↦ ?_).and
      (isCompact_Icc.eventually_forall_of_forall_eventually fun X _ ↦ ?_))
  · have h : IsValidAt (fun X ↦ F (X, z.2) + Δ' (X, 0)) (fun X ↦ e (X, z.2)) z.1 :=
      (hWv z hz).congr (.of_eq (funext fun X ↦ by simp [(h0 X).2])) rfl
    exact (((isOpen_setOf_isValidAt (G := fun w : ℝ × ((Fin d → ℝ) × E) ↦ e (w.1, w.2.1))
      (hG.contDiffAlongFibres 2) (by fun_prop)).preimage
        (f := fun w : E × ℝ × (Fin d → ℝ) ↦ (w.2.1, w.2.2, w.1))
        (by fun_prop)).eventually_mem (show (0, z) ∈ _ from h))
  · exact (Filter.Tendsto.eventually_lt_const hε ((hΔ.comp continuous_swap).abs.tendsto' (0, X) 0
      (by simp [(h0 X).1]))).and (Filter.Tendsto.eventually_lt_const hε
        ((hΔ'.comp continuous_swap).abs.tendsto' (0, X) 0 (by simp [(h0 X).2])))

/-- A small change by the derivative of cut-off primitives of polynomials, zero outside a compact
set, keeps given valid points and makes the zeros in an interval finitely many over a compact set
of parameters. -/
theorem exists_smallFiniteChange {F e : ℝ × (Fin d → ℝ) → ℝ} (hF : IsSmoothAlongFibres F univ)
    (he : Continuous e) (a b : ℝ) {η : ℝ} (hη : 0 < η) {O O₁ : Set (Fin d → ℝ)}
    (hO₁ : IsCompact O₁) (hO₁O : O₁ ⊆ interior O)
    {W : Set (ℝ × (Fin d → ℝ))} (hW : IsCompact W)
    (hWv : ∀ z ∈ W, IsValidAt (fun X ↦ F (X, z.2)) (fun X ↦ e (X, z.2)) z.1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ D : ℝ × (Fin d → ℝ) → ℝ, IsSmoothAlongFibres δ univ ∧ IsSmoothAlongFibres D univ ∧
      (∀ X p, HasDerivAt (fun Y ↦ δ (Y, p)) (D (X, p)) X) ∧
      (∀ X p, ¬(X ∈ Icc a b ∧ p ∈ O) → δ (X, p) = 0) ∧
      (∀ X p, |δ (X, p)| ≤ ε ∧ |D (X, p)| ≤ ε) ∧
      (∀ z ∈ W, IsValidAt (fun X ↦ F (X, z.2) + D (X, z.2)) (fun X ↦ e (X, z.2)) z.1) ∧
      ∀ p ∈ O₁, {X | X ∈ Icc (a + η) (b - η) ∧ F (X, p) + D (X, p) = 0}.Finite := by
  obtain ⟨O₀, hO₀, hO₁O₀, hO₀O⟩ := exists_compact_between hO₁ isOpen_interior hO₁O
  obtain ⟨κ, hκ₁, hκ₀, -, hκ⟩ := exists_continuous_one_zero_of_isCompact hO₁
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hO₁O₀)
  obtain ⟨Δ, Δ', hΔ, hΔ', hΔd, hΔ₀, hΔout, hΔin⟩ := exists_cutPrimitive (d + 2) a b hη
  obtain ⟨ρ, hρ, hρc⟩ := exists_pos_forall_isValidAt_add
    (IsSmoothAlongFibres.add (f := fun z : ℝ × ((Fin d → ℝ) × (Fin (d + 3) → ℝ)) ↦ F (z.1, z.2.1))
      (g := fun z ↦ Δ' (z.1, z.2.2)) (hF.pullback continuous_fst)
      (IsSmoothAlongFibres.of_contDiff_param hΔ' continuous_snd univ))
    he hΔ.continuous hΔ'.continuous hΔ₀ hW hWv a b hε
  obtain ⟨c, hc, hfin⟩ := exists_polynomialFamily hF (a + η) (b - η) hO₁ hρ
  let γ : (Fin d → ℝ) → Fin (d + 3) → ℝ := fun p ↦ κ p • c p
  have hγ : Continuous γ := κ.continuous.smul c.continuous
  have hγn : ∀ p, dist (γ p) 0 < ρ := fun p ↦ by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκ p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hκ p).2).trans_lt (hc p)
  have hγ₀ : ∀ p ∉ O, γ p = 0 := fun p hp ↦ by
    simp [γ, hκ₀ fun h ↦ hp (interior_subset (hO₀O (interior_subset h)))]
  refine ⟨fun z ↦ Δ (z.1, γ z.2), fun z ↦ Δ' (z.1, γ z.2),
    IsSmoothAlongFibres.of_contDiff_param hΔ hγ univ,
    IsSmoothAlongFibres.of_contDiff_param hΔ' hγ univ, fun X p ↦ hΔd (γ p) X,
    fun X p hXp ↦ ?_, fun X p ↦ ?_, fun z hz ↦ (hρc (hγn z.2)).1 z hz, fun p hp ↦ ?_⟩
  · by_cases hX : X ∈ Icc a b
    · show Δ (X, γ p) = 0
      rw [hγ₀ p fun h ↦ hXp ⟨hX, h⟩, (hΔ₀ X).1]
    · exact (hΔout X _ hX).1
  · by_cases hX : X ∈ Icc a b
    · exact ((hρc (hγn p)).2 X hX).imp le_of_lt le_of_lt
    · constructor <;> simp [hΔout X _ hX] <;> linarith
  · -- between the cut-offs the change is the polynomial
    have hmid : ∀ X ∈ Ioo (a + η) (b - η), Δ' (X, γ p) = coeffPolynomial (c p) X := fun X hX ↦ by
      have hev : (fun Y ↦ Δ (Y, γ p)) =ᶠ[𝓝 X] coeffPrimitive (c p) := by
        filter_upwards [Ioo_mem_nhds hX.1 hX.2] with Y hY
        simp [hΔin Y (Ioo_subset_Icc_self hY), γ, hκ₁ hp]
      rw [← congrFun (deriv_coeffPrimitive (c p)) X, ← hev.deriv_eq, (hΔd _ _).deriv]
    refine ((Set.toFinite {a + η, b - η}).union (hfin p hp)).subset fun X hX ↦ ?_
    by_cases h : X ∈ Ioo (a + η) (b - η)
    · refine .inr ⟨hX.1, ?_⟩
      rw [← hmid X h]
      exact hX.2
    · rcases eq_or_lt_of_le hX.1.1 with e | e
      · exact .inl (.inl e.symm)
      · exact .inl (.inr (le_antisymm hX.1.2 (not_lt.1 fun h' ↦ h ⟨e, h'⟩)))

/-- A labelled family with finitely many zeros on the lines over a compact set of parameters is
made valid on a smaller interval by a small change of compact support, by the engine. -/
theorem exists_windowChange {F e : ℝ × (Fin d → ℝ) → ℝ} (hF : IsSmoothAlongFibres F univ)
    (he : Continuous e) {a a₁ b₁ b : ℝ} (ha : a < a₁) (hab : a₁ ≤ b₁) (hb : b₁ < b)
    {O K : Set (Fin d → ℝ)} (hO : IsCompact O) (hK : IsCompact K) (hKO : K ⊆ interior O)
    {V : Set (ℝ × (Fin d → ℝ))} (hV : IsCompact V)
    (hVv : ∀ z ∈ V, IsValidAt (fun X ↦ F (X, z.2)) (fun X ↦ e (X, z.2)) z.1)
    (hfin : ∀ p ∈ O, {X | X ∈ Icc a b ∧ F (X, p) = 0}.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ c : ℝ × (Fin d → ℝ) → ℝ, IsSmoothAlongFibres δ univ ∧ Continuous c ∧
      (∀ X p, ¬(X ∈ Icc a b ∧ p ∈ interior O) → δ (X, p) = 0 ∧ c (X, p) = 0) ∧
      (∀ X p, |δ (X, p)| ≤ ε ∧ |deriv (fun Y ↦ δ (Y, p)) X| ≤ ε) ∧
      ∀ z, z ∈ V ∨ (z.1 ∈ Icc a₁ b₁ ∧ z.2 ∈ K) →
        IsValidAt (fun X ↦ F (X, z.2) + deriv (fun Y ↦ δ (Y, z.2)) X)
          (fun X ↦ e (X, z.2) + c (X, z.2)) z.1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (a₁ + b₁) / 2 := ⟨_, rfl⟩
  obtain ⟨R, hrR, hRa, hRb⟩ : ∃ R, (b₁ - a₁) / 2 < R ∧ a ≤ m - R ∧ m + R ≤ b :=
    ⟨(b₁ - a₁) / 2 + min (a₁ - a) (b - b₁), by linarith [lt_min (sub_pos.2 ha) (sub_pos.2 hb)],
      by linarith [min_le_left (a₁ - a) (b - b₁)], by linarith [min_le_right (a₁ - a) (b - b₁)]⟩
  let f : (ℝ × ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ F (q.1.1 + m, q.2)
  have hf : IsSmoothAlongFibres f univ :=
    IsSmoothAlongFibres.comp (h := F) hF
      (IsSmoothAlongFibres.of_contDiff (g := fun w : ℝ × ℝ ↦ w.1 + m) (by fun_prop))
      isOpen_univ (by simp) fun _ _ ↦ by simp
  have hline : ∀ p : Fin d → ℝ, ContDiff ℝ 2 fun u ↦ F (u, p) := fun p ↦
    contDiff_iff_contDiffAt.2 fun u ↦
      (hF.1 (u, p) (mem_univ _)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, g', Z, hh, hg', -, hZmem, hZout, hbound, hval⟩ :=
    exists_engine hf (g := fun q ↦ e (q.1.1 + m, q.2)) (by fun_prop)
      (V := (fun z ↦ ((z.1 - m, 0), z.2)) '' V) (hV.image (by fun_prop)) (fun q ⟨z, hz, hq⟩ ↦ by
        subst hq
        have := IsValidAt.comp_affine (a := 1) (b := m) (u := z.1 - m)
          (f := fun u ↦ F (u, z.2)) (g := fun u ↦ e (u, z.2)) (by simpa using hVv z hz) one_pos
          (hline z.2)
        simpa [IsValidPoint, f] using this)
      (O := Icc (-1 : ℝ) 1 ×ˢ O) (K := {0} ×ˢ K) (isCompact_Icc.prod hO)
      (isCompact_singleton.prod hK)
      (by
        rw [interior_prod_eq, interior_Icc]
        exact prod_mono (by simp) hKO)
      (r := (b₁ - a₁) / 2) (R := R) (by linarith) hrR (fun z hz ↦
        (((hfin z.2 hz.2).image fun X ↦ X - m).subset fun s hs ↦
          ⟨s + m, ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩, by ring⟩).measure_zero _)
      hε
  let δ : ℝ × (Fin d → ℝ) → ℝ := fun z ↦ h ((z.1 - m, 0), z.2)
  have hδd : ∀ X p, deriv (fun Y ↦ δ (Y, p)) X = fibreDeriv h ((X - m, 0), p) (1, 0) :=
    fun X p ↦ ((hh.hasFDerivAt (q := ((X - m, 0), p)) (mem_univ _)).comp_hasDerivAt
      (f := fun Y ↦ (Y - m, (0 : ℝ))) X
      (((hasDerivAt_id' X).sub_const m).prodMk (hasDerivAt_const X (0 : ℝ)))).deriv
  refine ⟨δ, fun z ↦ g' ((z.1 - m, 0), z.2) - e z, IsSmoothAlongFibres.comp (h := h) hh
      (IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ (X - m, (0 : ℝ))) (by fun_prop))
      isOpen_univ isOpen_univ fun _ _ ↦ mem_univ _,
    by fun_prop, fun X p hXp ↦ ?_, fun X p ↦ ⟨(hbound _).1, ?_⟩, fun z hz ↦ ?_⟩
  · have hq : ((X - m, (0 : ℝ)), p) ∉ Z := fun hq ↦ by
      obtain ⟨hX, hp⟩ := hZmem _ hq
      rw [interior_prod_eq] at hp
      exact hXp ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, hp.2⟩
    simp [δ, (hZout _ hq).1, (hZout _ hq).2]
  · rw [hδd]
    exact ((fibreDeriv h ((X - m, 0), p)).le_opNorm (1, 0)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans (hbound _).2)
  · have hv : IsValidPoint (fun q ↦ f q + fibreDeriv h q (1, 0)) g' ((z.1 - m, 0), z.2) := by
      refine hval _ ?_
      rcases hz with hz | ⟨hX, hp⟩
      exacts [.inl ⟨z, hz, rfl⟩, .inr ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, rfl, hp⟩]
    have hc2 : ContDiff ℝ 2 fun u ↦
        f ((u, 0), z.2) + fibreDeriv h ((u, 0), z.2) (1, 0) :=
      ((hline z.2).comp (by fun_prop : ContDiff ℝ 2 fun u : ℝ ↦ u + m)).add
        (contDiff_iff_contDiffAt.2 fun u ↦ ((((hh.fibreDeriv isOpen_univ).1 ((u, 0), z.2)
          (mem_univ _)).clm_apply contDiffAt_const).comp u
            (contDiffAt_id.prodMk contDiffAt_const)).of_le (WithTop.coe_le_coe.2 le_top))
    have := IsValidAt.comp_affine (a := 1) (b := -m) (u := z.1)
      (g := fun u ↦ g' ((u, 0), z.2)) (by rwa [one_mul, ← sub_eq_add_neg]) one_pos hc2
    refine this.congr (.of_eq (funext fun X ↦ ?_)) (by simp [sub_eq_add_neg])
    simp [hδd, f, sub_eq_add_neg, add_assoc]

/-- **The change along a sheet.** A labelled family valid at the points of a compact set `V` is
made valid on a smaller interval over a compact set of parameters, keeping `V`, by adding the
derivative of a small family zero outside a compact set, and changing the label there. -/
theorem exists_sheetChange
    {F e : ℝ × (Fin d → ℝ) → ℝ} (hF : IsSmoothAlongFibres F univ) (he : Continuous e)
    {a a₁ b₁ b : ℝ} (ha : a < a₁) (hab : a₁ ≤ b₁) (hb : b₁ < b) {O K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKO : K ⊆ interior O) {V : Set (ℝ × (Fin d → ℝ))} (hV : IsCompact V)
    (hVv : ∀ z ∈ V, IsValidAt (fun X ↦ F (X, z.2)) (fun X ↦ e (X, z.2)) z.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ c : ℝ × (Fin d → ℝ) → ℝ, IsSmoothAlongFibres δ univ ∧ Continuous c ∧
      (∀ X p, ¬(X ∈ Icc a b ∧ p ∈ O) → δ (X, p) = 0 ∧ c (X, p) = 0) ∧
      (∀ X p, |δ (X, p)| ≤ ε ∧ |deriv (fun Y ↦ δ (Y, p)) X| ≤ ε) ∧
      ∀ z, z ∈ V ∨ (z.1 ∈ Icc a₁ b₁ ∧ z.2 ∈ K) →
        IsValidAt (fun X ↦ F (X, z.2) + deriv (fun Y ↦ δ (Y, z.2)) X)
          (fun X ↦ e (X, z.2) + c (X, z.2)) z.1 := by
  obtain ⟨O₁, hO₁, hKO₁, hO₁O⟩ := exists_compact_between hK isOpen_interior hKO
  obtain ⟨η, hη, hηa, hηb⟩ : ∃ η > 0, a + η < a₁ ∧ b₁ < b - η :=
    ⟨min (a₁ - a) (b - b₁) / 2, by have := sub_pos.2 ha; have := sub_pos.2 hb; positivity,
      by linarith [min_le_left (a₁ - a) (b - b₁)], by linarith [min_le_right (a₁ - a) (b - b₁)]⟩
  -- first finitely many zeros, then the engine
  obtain ⟨δ₁, D, hδ₁, hD, hδ₁d, hzero₁, hsmall₁, hWv, hfin⟩ := exists_smallFiniteChange hF he a b
    hη hO₁ hO₁O hV hVv (half_pos hε)
  obtain ⟨δ₂, c, hδ₂, hc, hzero₂, hsmall₂, hnew⟩ := exists_windowChange
    (F := fun z ↦ F z + D z) (IsSmoothAlongFibres.add hF hD) he hηa hab hηb hO₁ hK hKO₁
    hV hWv hfin (half_pos hε)
  have hd : ∀ X p, deriv (fun Y ↦ δ₁ (Y, p) + δ₂ (Y, p)) X =
      D (X, p) + deriv (fun Y ↦ δ₂ (Y, p)) X := fun X p ↦
    ((hδ₁d X p).add (((hδ₂.1 (X, p) (mem_univ _)).differentiableAt
      (by simp)).hasDerivAt)).deriv
  refine ⟨fun z ↦ δ₁ z + δ₂ z, c, IsSmoothAlongFibres.add hδ₁ hδ₂, hc, fun X p hXp ↦ ?_,
    fun X p ↦ ⟨(abs_add_le _ _).trans ((add_le_add (hsmall₁ X p).1 (hsmall₂ X p).1).trans_eq
      (add_halves ε)), ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ := hzero₂ X p fun h ↦ by
      exact hXp ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
        interior_subset (hO₁O (interior_subset h.2))⟩
    simp [hzero₁ X p hXp, h₀, h₁]
  · rw [hd]
    exact (abs_add_le _ _).trans ((add_le_add (hsmall₁ X p).2 (hsmall₂ X p).2).trans_eq
      (add_halves ε))
  · refine (hnew z hz).congr (.of_eq (funext fun X ↦ ?_)) rfl
    simp [hd, add_assoc]

end CobordismLow.DimensionTwo
