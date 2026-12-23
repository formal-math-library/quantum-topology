import Canon.Lemmas.CobordismLow.Generic.JetTaylor

/-!
# Rules for mixed derivatives and jets on the plane

The mixed derivatives of multiples, sums and products of functions of the two coordinates, and
their dependence only on the function near a point; nonzero multiples of finite jets are finite,
and the jets of a function moved by a polynomial are affine in its coefficients.  Small
combinations of functions with compact support have small mixed derivatives.

## Main results

* `CobordismLow.mixedPartial_add`, `mixedPartial_const_mul`, `mixedPartial_mul_separable`: the
  rules.
* `CobordismLow.mixedPartial_eventuallyEq`: locality.
* `CobordismLow.exists_abs_mixedPartial_sum_le`: small combinations.
* `CobordismLow.isFiniteJet_smul`, `jetAt_add_jetPolynomial`: multiples and moves of jets.
-/

open Filter Topology Function
open scoped ContDiff Nat

noncomputable section

namespace CobordismLow

/-- Mixed derivatives of a constant multiple. -/
theorem mixedPartial_const_mul (r : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    mixedPartial i j (fun z => r * f z) = fun z => r * mixedPartial i j f z := by
  have key : ∀ (b : Bool) {u : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ u →
      planePartial b (fun z => r * u z) = fun z => r * planePartial b u z :=
    fun b u hu => funext fun z => by
      simp [planePartial, fderiv_const_mul (hu.differentiable (by simp) z) r]
  have h1 : ∀ j, (planePartial true)^[j] (fun z => r * f z) =
      fun z => r * (planePartial true)^[j] f z := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact key true (contDiff_planePartial_iterate hf true j)
  induction i with
  | zero => exact h1 j
  | succ i ih =>
    simp only [← planePartial_false_mixedPartial, ih]
    exact key false (contDiff_mixedPartial hf i j)

/-- Mixed derivatives of a sum of two functions. -/
theorem mixedPartial_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : ℕ)
    (z : ℝ × ℝ) :
    mixedPartial i j (fun e => f e + g e) z = mixedPartial i j f z + mixedPartial i j g z := by
  have := congrFun (mixedPartial_sub (hf.add hg) hg i j) z
  simp only [add_sub_cancel_right] at this
  linarith

/-- Functions equal near a point have the same mixed derivatives near it. -/
theorem mixedPartial_eventuallyEq {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : f =ᶠ[𝓝 z] g) (i j : ℕ) :
    mixedPartial i j f =ᶠ[𝓝 z] mixedPartial i j g := by
  have key : ∀ (b : Bool) {u w : ℝ × ℝ → ℝ}, u =ᶠ[𝓝 z] w →
      planePartial b u =ᶠ[𝓝 z] planePartial b w := fun b u w huw => by
    filter_upwards [huw.fderiv (𝕜 := ℝ)] with y hy
    simp only [planePartial, hy]
  have hj : ∀ j, (planePartial true)^[j] f =ᶠ[𝓝 z] (planePartial true)^[j] g := fun j => by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact key true ih
  induction i with
  | zero => exact hj j
  | succ i ih =>
    rw [← planePartial_false_mixedPartial, ← planePartial_false_mixedPartial]
    exact key false ih

/-- The mixed derivatives of a product of functions of the two coordinates. -/
theorem mixedPartial_mul_separable {G H : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (i j : ℕ) : mixedPartial i j (fun z : ℝ × ℝ => G z.1 * H z.2) =
      fun z => iteratedDeriv i G z.1 * iteratedDeriv j H z.2 := by
  have key : ∀ (b : Bool) (G H : ℝ → ℝ), Differentiable ℝ G → Differentiable ℝ H →
      planePartial b (fun z : ℝ × ℝ => G z.1 * H z.2) = fun z =>
        bif b then G z.1 * deriv H z.2 else deriv G z.1 * H z.2 := by
    intro b G H hG hH
    funext z
    have hd : HasFDerivAt (fun z : ℝ × ℝ => G z.1 * H z.2) _ z :=
      ((hG z.1).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst).mul
        ((hH z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd)
    simp only [planePartial, hd.fderiv]
    cases b <;> simp [planeVector, mul_comm]
  have hd : ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → ∀ k, Differentiable ℝ (iteratedDeriv k F) :=
    fun F hF k => hF.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
  have hj : ∀ j, (planePartial true)^[j] (fun z : ℝ × ℝ => G z.1 * H z.2) =
      fun z => G z.1 * iteratedDeriv j H z.2 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, key true G _ (hG.differentiable (by simp)) (hd H hH j),
        iteratedDeriv_succ]
      rfl
  induction i with
  | zero =>
    show (planePartial true)^[j] _ = _
    rw [hj, iteratedDeriv_zero]
  | succ i ih =>
    rw [← planePartial_false_mixedPartial, ih, key false _ _ (hd G hG i) (hd H hH j),
      iteratedDeriv_succ]
    rfl

/-- The mixed derivatives up to given orders of a smooth function with compact support are
bounded. -/
theorem exists_abs_mixedPartial_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (r s : ℕ) : ∃ C, 0 ≤ C ∧ ∀ z i j, i ≤ r → j ≤ s → |mixedPartial i j f z| ≤ C := by
  have hsupp : ∀ i j, HasCompactSupport (mixedPartial i j f) := fun i j => by
    refine HasCompactSupport.intro hc fun z hz => ?_
    have h0 : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.1 hz
    have h := (mixedPartial_eventuallyEq h0 i j).eq_of_nhds
    have hzero := congrFun (mixedPartial_const_mul 0 (contDiff_const (c := (0 : ℝ))) i j) z
    simp only [mul_zero, zero_mul] at hzero
    exact h.trans hzero
  choose B hB using fun ij : Fin (r + 1) × Fin (s + 1) =>
    (hsupp ij.1 ij.2).exists_bound_of_continuous (contDiff_mixedPartial hf ij.1 ij.2).continuous
  refine ⟨∑ ij, |B ij|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z i j hi hj => ?_⟩
  exact ((hB (⟨i, by omega⟩, ⟨j, by omega⟩) z).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun ij => |B ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

/-- Mixed derivatives of a combination. -/
theorem mixedPartial_sum_const_mul {ι : Type*} (s : Finset ι) (w : ι → ℝ) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (i j : ℕ) (z : ℝ × ℝ) :
    mixedPartial i j (fun e => ∑ a ∈ s, w a * f a e) z = ∑ a ∈ s, w a * mixedPartial i j (f a) z :=
  (congrFun (mixedPartial_sum s (h := fun a e => w a * f a e)
    (fun a => contDiff_const.mul (hf a)) i j) z).trans
    (Finset.sum_congr rfl fun a _ => congrFun (mixedPartial_const_mul _ (hf a) i j) z)

/-- Combinations of functions with compact support with small coefficients have small mixed
derivatives up to given orders. -/
theorem exists_abs_mixedPartial_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (hc : ∀ a, HasCompactSupport (f a)) (r s : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ τ > 0, ∀ w : ι → ℝ, (∀ a, |w a| ≤ τ) → ∀ z i j, i ≤ r → j ≤ s →
      |mixedPartial i j (fun e => ∑ a, w a * f a e) z| ≤ ε := by
  choose C hC0 hC using fun a => exists_abs_mixedPartial_le (hf a) (hc a) r s
  have hsum : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun a _ => hC0 a
  refine ⟨ε / ((∑ a, C a) + 1), div_pos hε (by linarith), fun w hw z i j hi hj => ?_⟩
  rw [mixedPartial_sum_const_mul Finset.univ w hf]
  calc _ ≤ ∑ a, ε / ((∑ b, C b) + 1) * C a := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul (hw a) (hC a z i j hi hj) (abs_nonneg _)
            (div_nonneg hε.le (by linarith)))
    _ ≤ ε := by
      rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- A nonzero multiple of a finite jet is finite. -/
theorem isFiniteJet_smul {K : ℕ} {c : ℕ × ℕ → ℝ} (h : IsFiniteJet K c) {a : ℝ} (ha : a ≠ 0) :
    IsFiniteJet K (a • c) := by
  have hcol : jetColumn K c = fun b => a⁻¹ • jetColumn K (a • c) b := funext fun b => by
    refine PiLp.ext fun β => ?_
    rw [PiLp.smul_apply, jetColumn_apply, jetColumn_apply]
    split_ifs
    · cases b.1 <;> simp [gradCoeff] <;> field_simp
    · simp
  have hle : gradientSpan K c ≤ gradientSpan K (a • c) := by
    rw [gradientSpan, hcol, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  exact h.trans (Nat.add_le_add_right (Submodule.finrank_mono hle) K)

/-- The jet of a function moved by a polynomial, in the coefficients of the polynomial. -/
theorem jetAt_add_jetPolynomial {r : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : JetSpace r)
    (z : ℝ × ℝ) (q : ℕ × ℕ) :
    jetAt (fun e => f e + jetPolynomial (jetOrder r + 1) (jetCoeff p) e) z q =
      jetAt f z q + ∑ a : JetIndex (jetOrder r + 1),
        p a * jetAt (fun e => 1 * monomialValue e a.exponents) z q := by
  have hp : ∀ a : JetIndex (jetOrder r + 1),
      ContDiff ℝ ∞ fun e => jetCoeff p a.exponents * monomialValue e a.exponents := fun a =>
    contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))
  have h1 : mixedPartial q.1 q.2 (fun e => f e + jetPolynomial (jetOrder r + 1) (jetCoeff p) e) =
      fun e => mixedPartial q.1 q.2 f e + mixedPartial q.1 q.2
        (fun e => jetPolynomial (jetOrder r + 1) (jetCoeff p) e) e :=
    funext fun e => mixedPartial_add hf (contDiff_jetPolynomial _ _) q.1 q.2 e
  simp only [jetAt, h1, add_div]
  rw [show (fun e => jetPolynomial (jetOrder r + 1) (jetCoeff p) e) = fun e =>
      ∑ a : JetIndex (jetOrder r + 1), jetCoeff p a.exponents * monomialValue e a.exponents
    from rfl, mixedPartial_sum (h := fun (a : JetIndex (jetOrder r + 1)) e =>
      jetCoeff p a.exponents * monomialValue e a.exponents) _ hp, Finset.sum_div]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
  have ha : jetCoeff p a.exponents = p a := by
    rw [jetCoeff, dif_pos (show a.exponents.1 + a.exponents.2 ≤ jetOrder r + 1 from a.2)]
    rfl
  rw [ha, mixedPartial_monomialValue, mixedPartial_monomialValue]
  ring

end CobordismLow
