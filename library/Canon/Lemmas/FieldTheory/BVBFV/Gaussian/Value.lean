/-
The closed form of the fibre integral of the exponential of a quadratic functional.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward

/-!
# The value of a fibre integral

The fibre integral may be computed in any adapted basis.  For `T exp S` with `S` quadratic it is
`T` times the Gaussian normalisation times the exponential of a quadratic functional on the
remaining fields: the restriction of `S` and the exchange of two entries through the inverse of
the matrix on the Lagrangian, with its factor `iħ`.

## Main results

* `BVBFV.IsPushforward.apply_eq_of_isAdapted`
* `BVBFV.IsPushforward.apply_exp`
* `BVBFV.add_sourceSquare_pair`
-/

open Module Matrix

noncomputable section

namespace BVBFV

section Pair

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {W : GradedSpace.{0}}
  {f : List (W.prod (lineSpace deg)).Point → ℂ}

/-- The inverse of a graded symmetric matrix which keeps parity is graded symmetric. -/
theorem inv_apply_symm (hdet : q.det ≠ 0) (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsym : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (r s : Fin m) :
    q⁻¹ s r = koszulSign ℝ (deg r) (deg s) * q⁻¹ r s := by
  set σ : Fin m → ℝ := fun r => ((deg r).negOnePow : ℤˣ)
  have hσ : ∀ r, σ r * σ r = 1 := fun r => by
    rcases Int.units_eq_one_or (deg r).negOnePow with h | h <;> simp only [σ, h] <;> norm_num
  have hσpar : ∀ {r s}, Even (deg r + deg s) → koszulSign ℝ (deg r) (deg s) = σ s := by
    intro r s h
    have hh : (deg r * deg s).negOnePow = (deg s).negOnePow := by
      rcases Int.even_or_odd (deg s) with hs | hs
      · rw [Int.negOnePow_even _ hs, Int.negOnePow_even _ (hs.mul_left _)]
      · rw [Int.negOnePow_odd _ hs,
          Int.negOnePow_odd _ (((Int.even_add'.1 h).2 hs).mul hs)]
    simp [koszulSign, σ, hh]
  have hT : qᵀ = Matrix.diagonal σ * q := by
    ext r s
    rw [Matrix.transpose_apply, Matrix.diagonal_mul]
    by_cases h : q r s = 0
    · rw [h, mul_zero, hsym s r, h, mul_zero]
    · rw [hsym s r, hσpar (show Even (deg s + deg r) by rw [add_comm]; exact hpar r s h)]
  have hD : (Matrix.diagonal σ)⁻¹ = Matrix.diagonal σ :=
    Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal, hσ])
  have h1 : qᵀ⁻¹ r s = (Matrix.diagonal σ * q)⁻¹ r s := by rw [hT]
  rw [← Matrix.transpose_nonsing_inv, Matrix.mul_inv_rev, hD, Matrix.transpose_apply,
    Matrix.mul_diagonal] at h1
  rw [h1]
  by_cases h : q⁻¹ r s = 0
  · simp [h]
  · rw [hσpar (even_of_inv_apply_ne_zero hdet hpar h), mul_comm]

variable (hlen : ∀ l, l.length ≠ 2 → f l = 0)
  (hdeg : HasDegree 0 f) (hdet : q.det ≠ 0) (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
  (hsym : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r)

include hlen in
/-- The square of the sources on two entries. -/
theorem mul_sources_pair (r s : Fin m) (x y : (W.prod (lineSpace deg)).Point) :
    mul (twist (deg s) (insertion (linePoint deg W r) f)) (insertion (linePoint deg W s) f)
        [x, y] =
      koszulSign ℂ (deg s) ((W.prod (lineSpace deg)).degree x.1) *
          (f [linePoint deg W r, x] * f [linePoint deg W s, y]) +
        koszulSign ℂ ((W.prod (lineSpace deg)).degree x.1) ((W.prod (lineSpace deg)).degree y.1) *
          koszulSign ℂ (deg s) ((W.prod (lineSpace deg)).degree y.1) *
          (f [linePoint deg W r, y] * f [linePoint deg W s, x]) := by
  have h1 : ∀ t, f [linePoint deg W t] = 0 := fun t => hlen _ (by simp)
  have h3 : ∀ t z z', f [linePoint deg W t, z, z'] = 0 := fun t z z' => hlen _ (by simp)
  simp only [mul_cons, mul_nil, twist, insertion, GradedSpace.listDegree, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h3, mul_zero, zero_add,
    koszulSign_zero_right, one_mul]
  ring

include hlen hdeg hdet hpar hsym in
/-- **The exponent of the fibre integral on two parameters.** -/
theorem add_sourceSquare_pair (ħ : ℝ) (x y : W.Point) :
    (f + (Complex.I * ħ / 2) • sourceSquare q f) [parameterPoint deg W x, parameterPoint deg W y] =
      f [parameterPoint deg W x, parameterPoint deg W y] + Complex.I * ħ *
        ∑ r, ∑ s, (q⁻¹ r s : ℂ) * koszulSign ℂ (deg s) (W.degree x.1) *
          (f [linePoint deg W r, parameterPoint deg W x] *
            f [linePoint deg W s, parameterPoint deg W y]) := by
  set px := parameterPoint deg W x
  set py := parameterPoint deg W y
  have hzero : ∀ t (z : W.Point), f [linePoint deg W t, parameterPoint deg W z] ≠ 0 →
      W.degree z.1 = -deg t := fun t z hne => by
    by_contra h
    refine hne (hdeg _ fun h0 => h ?_)
    have : deg t + (W.degree z.1 + 0) = 0 := h0
    omega
  have hswap : ∀ r s, (q⁻¹ s r : ℂ) * (koszulSign ℂ (W.degree x.1) (W.degree y.1) *
      koszulSign ℂ (deg r) (W.degree y.1) *
        (f [linePoint deg W s, py] * f [linePoint deg W r, px])) =
      (q⁻¹ r s : ℂ) * koszulSign ℂ (deg s) (W.degree x.1) *
        (f [linePoint deg W r, px] * f [linePoint deg W s, py]) := fun r s => by
    by_cases hr : f [linePoint deg W r, px] = 0
    · simp [hr]
    by_cases hs : f [linePoint deg W s, py] = 0
    · simp [hs]
    rw [inv_apply_symm hdet hpar hsym r s, hzero r x hr, hzero s y hs, Complex.ofReal_mul]
    simp only [koszulSign, neg_mul, mul_neg, Int.negOnePow_neg]
    have hc : (deg s * deg r).negOnePow = (deg r * deg s).negOnePow := by rw [mul_comm]
    rw [hc]
    push_cast
    rcases Int.units_eq_one_or (deg r * deg s).negOnePow with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring
  have hsum : sourceSquare q f [px, py] = 2 * ∑ r, ∑ s, (q⁻¹ r s : ℂ) *
      koszulSign ℂ (deg s) (W.degree x.1) *
        (f [linePoint deg W r, px] * f [linePoint deg W s, py]) := by
    simp only [sourceSquare, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sources_pair hlen, mul_add, Finset.sum_add_distrib]
    rw [two_mul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_comm.trans ?_) <;>
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    · exact (mul_assoc _ _ _).symm
    · exact hswap r s
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
  ring

end Pair

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Q : ∀ g h, V g → V h → ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
  {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}

/-- **The fibre integral may be computed in any adapted basis.** -/
theorem IsPushforward.apply_eq_of_isAdapted
    (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) {m : ℕ} {u : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {v : GradedBasis V} (had : IsAdapted b Φ L u e f v)
    (hdet : (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0)
    {g : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → ℂ}
    (hg : g ∈ formalFunctionals _ ℂ)
    (heq : comap (fibreInclusion Φ e) (Ψ v) = mul (exp (lineQuadratic (fun r => (e r).1)
      (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) (Complex.I / ħ) _)) g)
    (hfin : ∀ l, Summable (wickTerm (fun r => (e r).1)
      (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ _ g l)) :
    Ψ₀ u = gaussianNormalisation (fun r => (e r).1)
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ •
      gaussianExpectation (fun r => (e r).1)
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ _ g := by
  classical
  set val := gaussianNormalisation (fun r => (e r).1)
      (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ •
    gaussianExpectation (fun r => (e r).1)
      (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ _ g with hval
  have h' : IsPushforward b Φ L Q ħ Ψ (Function.update Ψ₀ u val) := by
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun u' => ?_⟩
    by_cases hu : u' = u
    · subst hu
      rw [Function.update_self]
      exact ⟨m, e, f, v, g, had.mem, had.span_eq, had.orth, had.dual, had.range_iff, hdet, hg,
        heq, hfin, hval⟩
    · rw [Function.update_of_ne hu]
      exact h.2.2.2.2.2.2 u'
  have := congrFun (h.unique h') u
  rwa [Function.update_self, eq_comm] at this

/-- **The fibre integral of `T exp S` in closed form.** -/
theorem IsPushforward.apply_exp (hħ : ħ ≠ 0)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : S ∈ formalFunctionals _ ℂ)
    (hSdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0)
    (T : GradedBasis V → ℂ) (hΨT : ∀ v, Ψ v = T v • exp S)
    (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) {m : ℕ} {u : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {v : GradedBasis V} (had : IsAdapted b Φ L u e f v) :
    Ψ₀ u = (gaussianNormalisation (fun r => (e r).1)
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v) •
      exp fun l : List ((GradedSpace.ofDegrees V₀).prod B).Point =>
        let f := comap (fibreInclusion Φ e) S - lineQuadratic (fun r => (e r).1)
          (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) (Complex.I / ħ) _
        (f + (Complex.I * ħ / 2) • sourceSquare (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) f)
          (l.map (parameterPoint _ _)) := by
  have hdet : (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0 :=
    had.det_ne_zero hħ hS hSdeg hQS hnd fun _ _ => rfl
  obtain ⟨g, hg, heq, hfin, hval⟩ := had.exists_cofactor hħ hS hSdeg h2 hQS
    (q := fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) (fun _ _ => rfl) hdet (T v)
  rw [← hΨT] at heq
  rw [h.apply_eq_of_isAdapted had hdet hg heq hfin, hval, smul_smul]

end BVBFV
