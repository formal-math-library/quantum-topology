/-
The fibre BV integral in every frame agrees with that in one frame.
-/
import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Oscillatory
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Value
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap

/-!
# The fibre BV integral in every frame

The Gaussian integral over a graded space has the value of the stationary phase formula, which is
its value at one times a power of the root of `ħ`.  The cofactor of the quadratic weight in one
frame gives that in every other frame, with finitely many contractions again.  So a half-density
computed by Wick's rule in one frame for each basis is the fibre integral, which is unique.

## Main results

* `BVBFV.gaussianIntegral_eq`: the value of the Gaussian integral.
* `BVBFV.IsPushforward.exists_cofactor`: the cofactor of the weight in an arbitrary frame.
* `BVBFV.IsPushforward.isBVPushforward`: the fibre integral in one frame is that in every frame.
* `BVBFV.IsBVPushforward.unique`: there is at most one fibre integral.
-/

open Module Matrix

noncomputable section

namespace BVBFV

section Wick

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}

/-- **The value of the Gaussian integral** for `ħ > 0`, when the block of the coordinates of even
degree is symmetric and invertible. -/
theorem gaussianIntegral_eq (hħ : 0 < ħ)
    (hs : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).IsSymm)
    (hdet : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).det ≠ 0) :
    gaussianIntegral deg q ħ = gaussianNormalisation deg q ħ := by
  rw [gaussianIntegral, (tendsto_integral_exp_quadratic hs hdet hħ).limUnder_eq,
    gaussianNormalisation, ← mul_assoc]

/-- The value of the Gaussian integral of a graded symmetric invertible matrix of even degree. -/
theorem gaussianIntegral_eq_of_det_ne_zero (hħ : 0 < ħ)
    (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (hdet : q.det ≠ 0) :
    gaussianIntegral deg q ħ = gaussianNormalisation deg q ħ := by
  refine gaussianIntegral_eq hħ (Matrix.IsSymm.ext fun i j => ?_) ?_
  · show q j.1 i.1 = q i.1 j.1
    rw [hsymm i.1 j.1, koszulSign, Int.negOnePow_even _ (i.2.mul_right _)]
    simp
  · rw [twoBlockTriangular_det q (fun r => Even (deg r)) fun i hi j hj => by_contra fun h =>
      hi ((Int.even_add.1 (hpar i j h)).2 hj)] at hdet
    exact left_ne_zero_of_mul hdet

/-- A nondegenerate graded symmetric matrix of even degree has evenly many odd lines. -/
theorem even_card_odd_of_det_ne_zero (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (hdet : q.det ≠ 0) :
    Even (Fintype.card {r // Odd (deg r)}) := by
  rw [twoBlockTriangular_det q (fun r => Odd (deg r)) fun i hi j hj => by_contra fun h =>
    hi ((Int.even_add'.1 (hpar i j h)).2 hj)] at hdet
  set A := q.toSquareBlockProp fun r => Odd (deg r)
  have hA : Aᵀ = -A := by
    ext r s
    show q s.1 r.1 = -q r.1 s.1
    rw [hsymm s.1 r.1, koszulSign, Int.negOnePow_odd _ (s.2.mul r.2)]
    simp
  by_contra hne
  have h := congrArg Matrix.det hA
  rw [Matrix.det_transpose, Matrix.det_neg, (Nat.not_even_iff_odd.1 hne).neg_one_pow] at h
  exact left_ne_zero_of_mul hdet (by linarith)

/-- **The Gaussian integral as a function of `ħ`** is its value at one times the root of `ħ` to the
number of even lines minus that of odd ones. -/
theorem gaussianNormalisation_eq_mul_zpow (hħ : 0 < ħ)
    (hodd : Even (Fintype.card {r // Odd (deg r)})) :
    gaussianNormalisation deg q ħ = gaussianNormalisation deg q 1 *
      (√ħ : ℂ) ^ ∑ r, ((deg r).negOnePow : ℤ) := by
  have hs : (√ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  have hsum : ∑ r, ((deg r).negOnePow : ℤ) =
      Fintype.card {r // Even (deg r)} - Fintype.card {r // Odd (deg r)} := by
    have h0 (r : {r // Even (deg r)}) : ((deg r).negOnePow : ℤ) = 1 := by
      rw [Int.negOnePow_even _ r.2, Units.val_one]
    have h1 (r : {r // ¬Even (deg r)}) : ((deg r).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.1 r.2), Units.val_neg, Units.val_one]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun r => Even (deg r)), sub_eq_add_neg,
      ← Fintype.card_congr (Equiv.subtypeEquivRight fun r => Int.not_even_iff_odd (n := deg r))]
    simp only [h0, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_neg]
  have heven : ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (deg r)} : ℂ) / 2) =
      ((2 * Real.pi * 1 : ℝ) : ℂ) ^ ((Fintype.card {r // Even (deg r)} : ℂ) / 2) *
        (√ħ : ℂ) ^ Fintype.card {r // Even (deg r)} := by
    rw [mul_one, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hħ.le,
      ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ hħ.le,
      Complex.ofReal_cpow hħ.le]
    push_cast
    rfl
  obtain ⟨k, hk⟩ := hodd.two_dvd
  rw [gaussianNormalisation, gaussianNormalisation, heven, hsum, zpow_sub₀ hs, zpow_natCast,
    zpow_natCast, hk, Nat.mul_div_cancel_left k two_pos, pow_mul, ← Complex.ofReal_pow _ 2,
    Real.sq_sqrt hħ.le, div_pow, Complex.ofReal_one, div_one]
  ring

variable {W : GradedSpace.{0}} {g : List (W.prod (lineSpace deg)).Point → ℂ} {l : List W.Point}

/-- The coefficients of the expectation value of a complex function. -/
theorem coeff_expectationValue (Q : GL (Fin m) ℝ) (k : ℕ) :
    (expectationValue deg Q W g l).coeff k = (Complex.I / 2) ^ k / (k.factorial : ℂ) *
      (contraction deg Q W)^[k] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) :=
  PowerSeries.coeff_mk _ _

/-- **The series of a Gaussian average**, where it converges. -/
theorem hasSum_gaussianExpectation {Q : GL (Fin m) ℝ}
    (hs : Summable (wickTerm deg Q ħ W g l)) :
    HasSum (fun k => (ħ : ℂ) ^ k * (expectationValue deg Q W g l).coeff k)
      (gaussianExpectation deg Q ħ W g l) := by
  refine hs.hasSum.congr_fun fun k => ?_
  rw [wickTerm, coeff_expectationValue, mul_div_right_comm, mul_pow]
  ring

end Wick

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {Q : ∀ g h, V g → V h → ℝ} {ħ : ℝ}
  {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
  {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}

/-- The frames of the two descriptions of the fibre integral are the same. -/
theorem isFibreFrame_iff_isAdapted {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
    {v : GradedBasis V} : IsFibreFrame b Φ L u e f v ↔ IsAdapted b Φ L u e f v :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun h => ⟨h.mem, h.span_eq, h.orth, h.dual, h.range_iff⟩⟩

/-- The restriction of a formal function to a fibre, by components and by a linear map. -/
theorem comap_fibreMap {m : ℕ} (e : Fin m → Σ g, V g)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hF : F ∈ formalFunctions _ ℂ) :
    (fibreMap Φ e).comap F = comap (fibreInclusion Φ e) F := by
  rw [← GradedMap.comap_linear _ hF]
  refine congrArg (GradedLinearMap.comap · F) (congrArg GradedLinearMap.mk (funext fun i => ?_))
  rcases i with (g | i) | r <;> exact (add_zero _).symm

/-- **The cofactor of the quadratic weight in an arbitrary frame**, with a convergent series of
contractions. -/
theorem IsPushforward.exists_cofactor (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) {m' : ℕ}
    {u' : GradedBasis V₀} {e' f' : Fin m' → Σ g, V g} {v' : GradedBasis V}
    (ha' : IsAdapted b Φ L u' e' f' v') {q' : Matrix (Fin m') (Fin m') ℝ}
    (hq : ∀ r s, q' r s = Q (e' r).1 (e' s).1 (e' r).2 (e' s).2) :
    q'.det ≠ 0 ∧ ∃ g ∈ formalFunctionals (((GradedSpace.ofDegrees V₀).prod B).prod
        (lineSpace fun r => (e' r).1)) ℂ,
      comap (fibreInclusion Φ e') (Ψ v') =
        mul (exp (lineQuadratic (fun r => (e' r).1) q' (Complex.I / ħ) _)) g ∧
      ∀ l, Summable (wickTerm (fun r => (e' r).1) q' ħ _ g l) := by
  classical
  obtain ⟨hb, -, -, ⟨Q, hQ', hQ⟩, hΨ, hΨv, h⟩ := h
  obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
  obtain rfl : q' = Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2 :=
    Matrix.ext hq
  obtain ⟨m, e, f, v, g, h1, h2, h3, h4, h5, hdet, hgmem, hgeq, hfin, -⟩ := h u'
  have ha : IsAdapted b Φ L u' e f v := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨-, -, hdeg, -, -⟩ := hb
  set q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
  set q' : Matrix (Fin m') (Fin m') ℝ :=
    Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2
  set A : Matrix (Fin m) (Fin m') ℝ := Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2
  set A' : Matrix (Fin m') (Fin m) ℝ := Matrix.of fun r s => b (e s).1 (f' r).1 (e s).2 (f' r).2
  have hA : ∀ t r, A t r ≠ 0 → (e t).1 = (e' r).1 := fun t r hne => ha.degree_change hdeg hne
  have hAA' : A * A' = 1 := ha.change_mul_change ha'
  have hA'A : A' * A = 1 := ha'.change_mul_change ha
  replace hdet : q.det ≠ 0 := hdet
  have hq' : q' = Aᵀ * q * A := ha.pairing_change ha'
  have hr : q' * (A' * q⁻¹ * A'ᵀ) = 1 := by
    rw [hq', show Aᵀ * q * A * (A' * q⁻¹ * A'ᵀ) = Aᵀ * (q * (A * A') * q⁻¹) * A'ᵀ by
      simp only [Matrix.mul_assoc], hAA', Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.mul_one, ← Matrix.transpose_mul, hA'A,
      Matrix.transpose_one]
  have hinv : A * q'⁻¹ * Aᵀ = q⁻¹ := by
    rw [Matrix.inv_eq_right_inv hr, show A * (A' * q⁻¹ * A'ᵀ) * Aᵀ = A * A' * q⁻¹ * (A'ᵀ * Aᵀ) by
      simp only [Matrix.mul_assoc], hAA', ← Matrix.transpose_mul, hAA', Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul]
  have hpar : ∀ r s, Q (e r).1 (e s).1 (e r).2 (e s).2 ≠ 0 → Even ((e r).1 + (e s).1) :=
    fun r s => (hQ _ _ _ _).2
  set c : ℝ := |berezinian v v'| ^ (1 / 2 : ℝ) with hc
  refine ⟨Matrix.det_ne_zero_of_right_inverse hr,
    (c : ℂ) • comap (lineChange _ (fun r => (e r).1) (fun r => (e' r).1) A) g,
    Submodule.smul_mem _ _ (comap_mem _ hgmem), ?_, fun l => ?_⟩
  · have hv : Ψ v' = (c : ℂ) • Ψ v := by
      rw [hΨ v v', ← hc]
      funext l
      simp [Complex.real_smul]
    rw [mul_smul', hv, comap_smul, ← comap_lineChange_fibreInclusion ha ha' hdeg (hΨv v)]
    refine congrArg _ ((congrArg (comap _) hgeq).trans ((comap_mul _ _ _).trans ?_))
    refine congrArg (mul · _) ?_
    rw [comap_exp _ (twist_lineQuadratic hpar (Complex.I / ħ))]
    exact congrArg exp ((comap_lineChange_lineQuadratic hA _).trans
      (congrArg (lineQuadratic _ · _ _) hq'.symm))
  · refine ((hfin l).mul_left (c : ℂ)).congr fun k => ?_
    rw [wickTerm, contraction_iterate_comap hA hinv _ hgmem k, Pi.smul_apply,
      comap_lineChange_map_param]
    exact mul_left_comm _ _ _

/-- Another name of `IsPushforward`: the fibre integral computed in one frame for each basis. -/
abbrev IsFixedFrameIntegral := @IsPushforward

/-- **The fibre integral computed in one frame** for each basis is the fibre integral. -/
theorem IsPushforward.isBVPushforward (hħ : 0 < ħ) (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) :
    IsBVPushforward b Φ L Q (√ħ : ℂ) Ψ Ψ₀ := by
  have hs : (√ħ : ℂ) ^ 2 = ħ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hħ.le]
  have hs₀ : (√ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  refine ⟨hs₀, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun u =>
    let ⟨m, e, f, v, _, h1, h2, h3, h4, h5, _⟩ := h.2.2.2.2.2.2 u
    ⟨m, e, f, v, h1, h2, h3, h4, h5⟩, fun u m e f v hf => ?_⟩
  have ha := isFibreFrame_iff_isAdapted.1 hf
  obtain ⟨hdet, g, hg, hgeq, hfin⟩ := h.exists_cofactor ha
    (q' := Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) fun _ _ => rfl
  set q := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  refine ⟨q, fun _ _ => rfl, g, hg, (comap_fibreMap e (h.2.2.2.2.2.1 v)).trans
    (hgeq.trans (congrArg (mul · g) ?_)), fun l => ?_⟩
  · refine ((exponential_eq_exp _).trans (congrArg exp (funext fun k => ?_))).symm
    rw [hs, smul_eq_mul]
    unfold lineQuadratic
    split
    · exact mul_right_comm _ _ _
    · exact zero_mul _
  · obtain ⟨Q', hQ', hQ⟩ := h.2.2.2.1
    have hpar (r s : Fin m) (hrs : q r s ≠ 0) : Even ((e r).1 + (e s).1) :=
      (hQ _ _ _ _).2 (by rwa [← hQ'])
    have hsymm (r s : Fin m) : q r s = koszulSign ℝ (e r).1 (e s).1 * q s r :=
      (hQ' _ _ _ _).trans ((hQ _ _ _ _).1.trans (congrArg _ (hQ' _ _ _ _).symm))
    rw [h.apply_eq_of_isAdapted ha hdet hg hgeq hfin]
    refine ((hasSum_gaussianExpectation (Q := q) (hfin l)).mul_left
      (gaussianNormalisation (fun r => (e r).1) q ħ)).congr_fun fun k => ?_
    rw [gaussianIntegral_eq_of_det_ne_zero one_pos hpar hsymm q.det_ne_zero,
      gaussianNormalisation_eq_mul_zpow hħ
        (even_card_odd_of_det_ne_zero hpar hsymm q.det_ne_zero), zpow_add₀ hs₀, _root_.zpow_mul,
      zpow_ofNat, hs, zpow_natCast, smul_eq_mul]
    ring

/-- **There is at most one fibre integral.** -/
theorem IsBVPushforward.unique {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K]
    {sqrtħ : K} {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    {Ψ₀ Ψ₀' : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsBVPushforward b Φ L Q sqrtħ Ψ Ψ₀) (h' : IsBVPushforward b Φ L Q sqrtħ Ψ Ψ₀') :
    Ψ₀ = Ψ₀' := by
  obtain ⟨-, -, -, -, ⟨Q', hQ', hQ⟩, -, -, hframe, h⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, h'⟩ := h'
  funext u l
  obtain ⟨m, e, f, v, hf⟩ := hframe u
  obtain ⟨q, hq, g, -, hg, hs⟩ := h u m e f v hf
  obtain ⟨q', hq', g', -, hg', hs'⟩ := h' u m e f v hf
  obtain rfl : q = q' := Units.ext (Matrix.ext fun r s => (hq r s).trans (hq' r s).symm)
  obtain rfl : g = g' := by
    refine eq_of_exp_mul_eq (fun c => ?_) ((congrArg (mul · g) (exponential_eq_exp _)).symm.trans
      ((hg.symm.trans hg').trans (congrArg (mul · g') (exponential_eq_exp _))))
    funext k
    have hk := congrFun (twist_lineQuadratic (deg := fun r => (e r).1) (q := q)
      (W := (GradedSpace.ofDegrees V₀).prod B)
      (fun r s hrs => (hQ _ _ _ _).2 (by rwa [hq, hQ'] at hrs)) Complex.I c) k
    simp only [twist, koszulSign] at hk ⊢
    conv_rhs => rw [← hk, ← smul_smul, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  exact (hs l).unique (hs' l)

end BVBFV
