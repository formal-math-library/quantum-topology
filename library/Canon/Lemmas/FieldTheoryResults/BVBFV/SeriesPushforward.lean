/-
The BV pushforward of a series in the words of fibre integrals and their constants.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Torsion
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction
import Canon.Lemmas.FieldTheoryResults.BVBFV.UnitFunctional
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction

/-!
# BV pushforwards of series as fibre integrals

The pushforward of a series is its fibre integral times the Gaussian constant of this integral, a
monomial in `ħ`.  Reductions of residual fields are symplectic embeddings.  The exponential of the
residual action is pushed forward to that of the smaller space.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesPushforward_iff`: pushforwards are fibre integrals times their constants.
* `FieldTheoryResults.BVBFV.isSymplecticEmbedding_componentMatrix`: reductions are symplectic embeddings.
* `FieldTheoryResults.BVBFV.isPushforward_iff`: pushforwards between spaces of residual fields.
* `FieldTheoryResults.BVBFV.eq_exp_of_isFibreIntegral_exp`: that of the exponential of the residual action.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section Constant

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- The Gaussian integral is a power of `ħ` times its value at one. -/
theorem gaussianNormalisation_eq_mul_rpow {ħ : ℝ} (hħ : 0 < ħ) :
    gaussianNormalisation de q ħ = gaussianNormalisation de q 1 *
      ((ħ ^ ((Fintype.card {r // Even (de r)} : ℝ) / 2 -
        (Fintype.card {r // Odd (de r)} / 2 : ℕ)) : ℝ) : ℂ) := by
  have h1 : ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (de r)} : ℂ) / 2) =
      ((2 * Real.pi * 1 : ℝ) : ℂ) ^ ((Fintype.card {r // Even (de r)} : ℂ) / 2) *
        (ħ : ℂ) ^ ((Fintype.card {r // Even (de r)} : ℂ) / 2) := by
    rw [mul_one, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hħ.le]
  have h2 : (Complex.I / ħ) ^ (Fintype.card {r // Odd (de r)} / 2) =
      (Complex.I / (1 : ℝ)) ^ (Fintype.card {r // Odd (de r)} / 2) *
        ((ħ : ℂ) ^ (Fintype.card {r // Odd (de r)} / 2))⁻¹ := by
    rw [Complex.ofReal_one, div_one, div_pow, div_eq_mul_inv]
  have h3 : ((ħ ^ ((Fintype.card {r // Even (de r)} : ℝ) / 2 -
      (Fintype.card {r // Odd (de r)} / 2 : ℕ)) : ℝ) : ℂ) =
        (ħ : ℂ) ^ ((Fintype.card {r // Even (de r)} : ℂ) / 2) *
          ((ħ : ℂ) ^ (Fintype.card {r // Odd (de r)} / 2))⁻¹ := by
    rw [Real.rpow_sub hħ, Real.rpow_natCast, Complex.ofReal_div, Complex.ofReal_cpow hħ.le,
      div_eq_mul_inv]
    push_cast
    rfl
  rw [gaussianNormalisation, gaussianNormalisation, h1, h2, h3]
  ring

/-- The Gaussian integral of a nondegenerate matrix does not vanish. -/
theorem gaussianNormalisation_ne_zero (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hdet : q.det ≠ 0) : gaussianNormalisation de q 1 ≠ 0 := by
  rw [det_eq_mul_parity de q fun r s hrs => hq r s fun h0 => hrs (by
    rw [show de s = -de r by omega, even_neg])] at hdet
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_)
    (pow_ne_zero _ (by simp [Complex.I_ne_zero]))) ?_
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero
      (Real.sqrt_pos.2 (abs_pos.2 (left_ne_zero_of_mul hdet))).ne')
  · exact Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (abs_pos.2 (right_ne_zero_of_mul hdet))).ne'

/-- Monomials in `ħ` determine their exponent and coefficient. -/
theorem single_eq_single_iff {d d' : ℤ} {z z' : ℂ} (hz : z' ≠ 0) :
    HahnSeries.single d z = HahnSeries.single d' z' ↔ d = d' ∧ z = z' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' := congrArg (HahnSeries.coeff · d') h
  simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single] at h'
  split_ifs at h' with hd
  · exact ⟨hd.symm, h'⟩
  · exact absurd h'.symm hz

/-- **The constant of a pushforward** is a monomial in `√ħ` whose exponent has the parity of the
number of lines of even degree, and up to a power of `ħ` it is the constant of the fibre
integral. -/
theorem gaussianIntegral_mul_eq_iff
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hdet : q.det ≠ 0) {B : ℝ} (hB : 0 < B) {z : ℂ} {d : ℤ} {p : ℕ} :
    (∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ * Real.sqrt B =
      z * (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p) ↔
      (Even (Fintype.card {r // Even (de r)}) ↔ Even p) ∧
        HahnSeries.single (d + (p / 2 : ℕ)) z = gaussianFactor de q B := by
  have h0 := gaussianNormalisation_ne_zero (fun r s => (hq r s).2) hdet
  have hs : (Real.sqrt B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB).ne'
  have hG : ∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ = gaussianNormalisation de q 1 *
      ((ħ ^ ((Fintype.card {r // Even (de r)} : ℝ) / 2 -
        (Fintype.card {r // Odd (de r)} / 2 : ℕ)) : ℝ) : ℂ) := fun ħ hħ => by
    rw [gaussianIntegral_eq_of_det_ne_zero hħ (fun r s h => ?_) (fun r s => (hq r s).1) hdet,
      gaussianNormalisation_eq_mul_rpow hħ]
    rw [by_contra fun h' => h ((hq r s).2 h')]
    exact Even.zero
  have hp : ∀ ħ : ℝ, 0 < ħ → (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p =
      ((ħ ^ ((d : ℝ) + p / 2) : ℝ) : ℂ) := fun ħ hħ => by
    rw [Real.rpow_add hħ, Real.rpow_intCast, Real.sqrt_eq_rpow, ← Complex.ofReal_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hħ.le, one_div_mul_eq_div]
    push_cast
    rfl
  rw [gaussianFactor, single_eq_single_iff (mul_ne_zero h0 hs)]
  constructor
  · intro h
    have hz : z = gaussianNormalisation de q 1 * (Real.sqrt B : ℂ) := by
      have := h 1 one_pos
      rwa [mul_assoc, hp 1 one_pos, hG 1 one_pos, Real.one_rpow, Real.one_rpow, Complex.ofReal_one,
        mul_one, mul_one, eq_comm] at this
    have h2 := h 2 two_pos
    rw [mul_assoc, hp 2 two_pos, hG 2 two_pos, hz, mul_right_comm] at h2
    have h3 := mul_left_cancel₀ (mul_ne_zero h0 hs) h2
    have h4 := (Real.rpow_right_inj two_pos (by norm_num)).1 (Complex.ofReal_inj.1 h3)
    generalize Fintype.card {r // Odd (de r)} / 2 = k at h4 ⊢
    have h5 : (Fintype.card {r // Even (de r)} : ℤ) = 2 * (d + k) + p := by
      have : (Fintype.card {r // Even (de r)} : ℝ) = 2 * (d + k) + p := by linarith
      exact_mod_cast this
    refine ⟨?_, by omega, hz⟩
    rw [Nat.even_iff, Nat.even_iff]
    omega
  · rintro ⟨heven, hd, rfl⟩ ħ hħ
    rw [mul_assoc, hp ħ hħ, hG ħ hħ, mul_right_comm]
    congr 4
    generalize Fintype.card {r // Odd (de r)} / 2 = k at hd ⊢
    rw [Nat.even_iff, Nat.even_iff] at heven
    have h5 : (Fintype.card {r // Even (de r)} : ℤ) = 2 * (d + k) + p := by omega
    have : (Fintype.card {r // Even (de r)} : ℝ) = 2 * (d + k) + p := by exact_mod_cast h5
    linarith

end Constant

section Coordinates

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {m : ℕ} {de : Fin m → ℤ}

/-- The two forms of the quadratic weight. -/
theorem exponential_quadraticExponent (q : Matrix (Fin m) (Fin m) ℝ) (B : GradedSpace.{0}) :
    exponential _ (quadraticExponent_nil de q B) = exp (seriesQuadratic de q B) :=
  exponential_eq_exp _

/-- The two forms of a contraction. -/
theorem wickContraction_eq (q : Matrix (Fin m) (Fin m) ℝ) (B : GradedSpace.{0}) :
    wickContraction (R := StateRing) de q B = seriesContraction de q B := by
  funext g l
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact Complex.coe_smul _ _

/-- **The expectation value at a formal `ħ`.** -/
theorem isSeriesExpectation_iff {q : GL (Fin m) ℝ} {B : GradedSpace.{0}}
    {g : List (B.prod (lineSpace de)).Point → StateRing} {Ψ : List B.Point → StateRing} :
    (∀ l, IsValueAtHbar (expectationValue de q B g l) (Ψ l)) ↔ IsSeriesExpectation de q B g Ψ := by
  have hc (l : List B.Point) (K j : ℕ) :
      PowerSeries.coeff K (PowerSeries.coeff j (expectationValue de q B g l)) =
        ((Complex.I / 2) ^ j / (j.factorial : ℂ)) • PowerSeries.coeff K
          ((seriesContraction de q B)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) := by
    rw [expectationValue, PowerSeries.coeff_mk, wickContraction_eq]
    rfl
  have hne (j : ℕ) : (Complex.I / 2) ^ j / (j.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by simp)) (by exact_mod_cast j.factorial_ne_zero)
  refine forall_congr' fun l => forall_congr' fun K => and_congr ?_ ?_
  · simp only [hc, ne_eq, smul_eq_zero, hne, false_or]
  · refine iff_of_eq (congrArg (_ = ·) (finsum_congr fun j => ?_))
    rw [hc, mul_smul_comm, ← smul_mul_assoc, smul_hbarMonomial, mul_one]

/-- **The pushforward of a series** is its fibre integral times the constant of this integral. -/
theorem isSeriesPushforward_iff {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} :
    IsSeriesPushforward n aPart deg deg' M L F Φ ↔
      F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing ∧
      IsSymplecticEmbedding n deg deg' M ∧ ∃ Ψ₀ z d,
        IsFibreIntegral n aPart deg deg' M L F Ψ₀ (HahnSeries.single d z) ∧
          Φ = PowerSeries.C (hbarMonomial z d) • Ψ₀ := by
  refine and_congr_right fun hF => and_congr_right fun hM => ⟨?_, ?_⟩
  · rintro ⟨m, de, e, f, σ, q, g, z, d, Ψ, ⟨hL, hdeg, horth, hdual, hspan⟩, hpar, hq, hg, hg2,
      hgeq, hc, hΨ, hΦ⟩
    obtain ⟨heven, hκ⟩ := (gaussianIntegral_mul_eq_iff (p := 0) hq q.det_ne_zero
      (frameBerezinian_pos hM.1 hdeg hspan hpar)).1 fun ħ hħ => by simpa using hc ħ hħ
    exact ⟨Ψ, z, d, ⟨m, de, e, f, σ, q, g, hL, hdeg, horth, hdual, hspan, hpar, heven.2 Even.zero,
      hq, q.det_ne_zero, hg, hg2, ((comap_frameMap M de e hF).symm.trans hgeq).trans
        (congrArg (mul · g) (exponential_quadraticExponent _ _)), isSeriesExpectation_iff.1 hΨ,
      by simpa using hκ⟩, hΦ⟩
  · rintro ⟨Ψ, z, d, ⟨m, de, e, f, σ, q, g, hL, hdeg, horth, hdual, hspan, hpar, heven, hq, hdet,
      hg, hg2, hgeq, hΨ, hκ⟩, hΦ⟩
    have hc := (gaussianIntegral_mul_eq_iff (z := z) (d := d) (p := 0) hq hdet
      (frameBerezinian_pos hM.1 hdeg hspan hpar)).2
        ⟨iff_of_true heven Even.zero, by simpa using hκ⟩
    exact ⟨m, de, e, f, σ, Matrix.GeneralLinearGroup.mkOfDetNeZero q hdet, g, z, d, Ψ,
      ⟨hL, hdeg, horth, hdual, hspan⟩, hpar, hq, hg, hg2, ((comap_frameMap M de e hF).trans
        hgeq).trans (congrArg (mul · g) (exponential_quadraticExponent _ _).symm),
      fun ħ hħ => by simpa using hc ħ hħ, isSeriesExpectation_iff.2 hΨ, hΦ⟩

end Coordinates

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]

/-- **A reduction is a symplectic embedding.** -/
theorem isSymplecticEmbedding_componentMatrix (hM : IsResidualReduction W W' M) :
    IsSymplecticEmbedding n W.deg W'.deg (componentMatrix ι M) := by
  classical
  refine ⟨fun x y h => ?_, fun v w => ?_⟩
  · rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y h
  · have h (u : Bool × ι × W'.Res → ℝ) :
        u = ∑ x, u x • componentVector x.1 x.2.1 (Pi.single x.2.2 1) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_eq_single y (fun x _ hx => ?_) fun h =>
        absurd (Finset.mem_univ y) h]
      · simp [componentVector_apply]
      · rw [Pi.smul_apply, componentVector_apply]
        split_ifs with e
        · rw [Pi.single_eq_of_ne fun e' => hx (Prod.ext e.1.symm (Prod.ext e.2.symm e'.symm)),
            smul_zero]
        · exact smul_zero _
    conv_rhs => rw [h v, h w]
    show pairingForm W.deg n _ _ = pairingForm W'.deg n _ _
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun x _ => congrArg (w x • ·) (Finset.sum_congr rfl fun y _ =>
      congrArg (v y • ·) (coordinatePairing_reduction hM y x))

/-- **The pushforward between spaces of residual fields** is the fibre integral times its
constant. -/
theorem isPushforward_iff {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ : List (W.fields ι).Point → StateRing} {Φ : List (W'.fields ι).Point → StateRing} :
    W.IsPushforward W' M L Ψ Φ ↔ IsResidualReduction W W' M ∧
      Ψ ∈ formalFunctions (W.fields ι) StateRing ∧ ∃ Ψ₀ z d,
        IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L Ψ Ψ₀
          (HahnSeries.single d z) ∧
        Φ = PowerSeries.C (hbarMonomial z d) • Ψ₀ :=
  and_congr_right fun hM => isSeriesPushforward_iff.trans (and_congr_right fun _ =>
    and_iff_right (isSymplecticEmbedding_componentMatrix hM))

section Monomials

variable {G : GradedSpace.{0}}

/-- Two monomial factors of a series. -/
theorem monomial_smul_smul (a b : ℂ) (j k : ℤ) (F : List G.Point → StateRing) :
    (PowerSeries.C (hbarMonomial a j) : StateRing) •
      (PowerSeries.C (hbarMonomial b k) : StateRing) • F =
        (PowerSeries.C (hbarMonomial (b * a) (k + j)) : StateRing) • F := by
  rw [smul_smul, ← map_mul, hbarMonomial_mul, mul_comm a, add_comm j]

/-- A monomial factor and its inverse. -/
theorem monomial_smul_cancel {z : ℂ} (hz : z ≠ 0) (e : ℤ) (F : List G.Point → StateRing) :
    (PowerSeries.C (hbarMonomial z⁻¹ (-e)) : StateRing) •
      (PowerSeries.C (hbarMonomial z e) : StateRing) • F = F := by
  rw [monomial_smul_smul, mul_inv_cancel₀ hz, add_neg_cancel]
  simp [hbarMonomial]

end Monomials

section Exponential

variable [hd : DecidableEq ι]

omit [Fintype ι] in
/-- The residual action has no constant term. -/
theorem residualAction_nil (W : ResidualSpace P) :
    (W.residualAction : List (W.fields ι).Point → StateRing) [] = 0 := rfl

/-- **The fibre integral of the exponential of the residual action** is that of the smaller
space. -/
theorem eq_exp_of_isFibreIntegral_exp (hM : IsResidualReduction W W' M)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Ψ₀ : List (W'.fields ι).Point → StateRing}
    {κ : LaurentSeries ℂ} (h : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ₀ κ) : Ψ₀ = exp W'.residualAction := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨m, de, e, f, σ, q, g, -, hdeg, horth, -, -, -, -, hq, -, -, hg2, hgeq, hΨ, -⟩ := h
  rw [← mul_one' (exp W.residualAction)] at hgeq
  have hact : ∀ r s, actionValue W (e r) (e s) = q r s :=
    actionValue_eq_exponent_of_factor (fun r y => (hdeg r y).1) (fun r s => (hq r s).2) hg2
      (fun res _ => by cases res <;> simp [one]) hgeq
  funext l
  refine PowerSeries.ext fun K => ?_
  obtain ⟨N, hN, hN'⟩ := ((eventually_coeff_eq_contractionExp hM (fun r y => (hdeg r y).1)
    (fun r x => (horth r x).1) (fun r s => (hq r s).2) hact one_mem hgeq hΨ l K).and
      (Filter.eventually_ge_atTop 1)).exists
  have hC : contractionExp (contractionTensor e q) N one = one := by
    have h0 : scaledContraction (contractionTensor e q) one = 0 := by
      funext k
      simp [scaledContraction, secondOrder, one]
    have h1 : ∀ j, (scaledContraction (contractionTensor e q))^[j] 0 = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        funext k
        simp [scaledContraction, secondOrder]
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN'
    rw [contractionExp, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
      rw [Function.iterate_succ_apply, h0, h1, smul_zero]]
    simp
  rw [hN, hC, IntervalWitness.comap_one, mul_one']

end Exponential

end FieldTheoryResults.BVBFV
