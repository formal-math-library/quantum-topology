/-
The series of an algebraically split link and the Århus integral under the weight system of `sl_2`.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Radial
import Canon.Aarhus.Integral
import Canon.Lemmas.Aarhus.UnitIntegral
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.LieSuper.SlTwoMultiplicative

/-!
# The perturbative series of an algebraically split link and its Århus integral

When the coloured brackets of an algebraically split framed link are the traces of spins of the
weights of `σ Ž` of a string link, its series in `q = exp ħ` is the weight system of `sl_2` on
the Århus integral, divided by the product of the absolute values of the framings.

Route: at odd dimensions the integrand of the cyclotomic expansion is the Gaussian factor times
the traces, so both have the same formal moments; alternating shifts turn these into Wick
pairings; the unknots framed by the signs are the case of one straight strand.

## Main results

* `OhtsukiGauss.moments_eq_slWeightSeries`
* `OhtsukiGauss.map_toHbar_expansionLimit_eq_slWeightSeries`
-/

noncomputable section

open Finset MvPolynomial Jacobi FormalGauss SlTwoTrace OhtsukiLaplace Canon Canon.SpatialFramedLink
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace OhtsukiGauss

variable {m : ℕ}

/-- `exp ħ - 1` is `ħ` times the quotient series. -/
theorem exp_sub_one_eq :
    PowerSeries.exp ℂ - 1 = PowerSeries.X * PowerSeries.map (algebraMap ℚ ℂ) expQuotient := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) X_mul_expQuotient
  rw [map_mul, PowerSeries.map_X, map_sub, map_one, PowerSeries.map_exp] at h
  exact h.symm

/-- The weight system of `sl_2` respects powers of series. -/
theorem slWeightSeries_two_pow (x : Space.Completed ℂ) (n : ℕ) :
    slWeightSeries ℂ 2 (x ^ n) = slWeightSeries ℂ 2 x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, slWeightSeries_two_one]
  | succ n ih => rw [pow_succ, pow_succ, slWeightSeries_two_mul, ih]

/-- **The formal moments of traces of a Gaussian series of diagrams.** A series whose values at
the odd dimensions are those of the traces, with the Gaussian and a factor `exp ħ - 1` for each
variable, has the weight system of `sl_2` on the Gaussian integral for its moments. -/
theorem moments_eq_slWeightSeries (g : Colour m → ℂ) (hg : ∀ x, g x ≠ 0)
    {G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}
    (hG : IsGaussian (Matrix.diagonal g) G) {R : PowerSeries (MvPolynomial (Colour m) ℂ)}
    (hR : IsSummable R)
    (heval : ∀ N : Colour m → ℕ, (∀ x, Even (N x)) →
      PowerSeries.map (MvPolynomial.eval fun x => ((N x + 1 : ℕ) : ℂ)) R =
        (PowerSeries.exp ℂ - 1) ^ m *
          PowerSeries.rescale (-(∑ x, g x * ((N x + 1 : ℕ) : ℂ) ^ 2) / 4) (PowerSeries.exp ℂ) *
          (PowerSeries.C (∏ x, ((N x + 1 : ℕ) : ℂ)) *
            PowerSeries.map (MvPolynomial.eval fun x => ((N x + 1 : ℕ) : ℂ)) (traceSeries G))) :
    moments (fun x => -2 / g x) R =
      PowerSeries.map (algebraMap ℚ ℂ) expQuotient ^ m * PowerSeries.C (∏ x, -2 / g x) *
        slWeightSeries ℂ 2 (gaussianIntegral (Matrix.diagonal g) G) := by
  classical
  set c : Colour m → ℂ := fun x => -2 / g x with hcdef
  have hc : ∀ x, c x ≠ 0 := fun x => div_ne_zero (by norm_num) (hg x)
  set u := PowerSeries.map (algebraMap ℚ ℂ) expQuotient ^ m with hu
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [hu, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expQuotient, map_one, one_pow]
    exact one_ne_zero
  set F := PowerSeries.X ^ m * traceSeries G with hF
  set Q := PowerSeries.X ^ m * averageSeries G with hQ
  have hRF : R = PowerSeries.map MvPolynomial.C u *
      (PowerSeries.C (∏ x, X x) * expQuadratic c * F) := by
    ext1 d
    refine MvPolynomial.funext_set (fun _ => Set.range fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ))
      (fun _ => Set.infinite_range_of_injective fun a b h => by
        have := Nat.cast_injective (R := ℂ) h
        omega) fun v hv => ?_
    choose k hk using fun x => hv x (Set.mem_univ x)
    obtain rfl : (fun x => ((2 * k x + 1 : ℕ) : ℂ)) = v := funext hk
    have h := heval (fun x => 2 * k x) fun x => even_two_mul _
    rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, h]
    congr 1
    have hC : PowerSeries.map (MvPolynomial.eval fun x => ((2 * k x + 1 : ℕ) : ℂ))
        (PowerSeries.map MvPolynomial.C u) = u := by
      ext n
      simp
    have hgauss : PowerSeries.map (MvPolynomial.eval fun x => ((2 * k x + 1 : ℕ) : ℂ))
        (expQuadratic c) = PowerSeries.rescale
          (-(∑ x, g x * ((2 * k x + 1 : ℕ) : ℂ) ^ 2) / 4) (PowerSeries.exp ℂ) := by
      rw [expQuadratic, ← PowerSeries.rescale_map, PowerSeries.map_exp]
      congr 2
      rw [map_sum, ← sum_neg_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      have := hg x
      simp only [map_mul, map_pow, eval_C, eval_X, hcdef]
      field_simp
      ring
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hF, hC, hgauss, map_prod,
      eval_X, exp_sub_one_eq, mul_pow, ← hu]
    ring
  have hu1 : PowerSeries.map MvPolynomial.C u⁻¹ * R =
      PowerSeries.C (∏ x, X x) * expQuadratic c * F := by
    rw [hRF, ← mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ hu0, map_one, one_mul]
  have hFs : IsSummable (PowerSeries.C (∏ x, X x) * expQuadratic c * F) := hu1 ▸ hR.map_C_mul _
  obtain ⟨hS, hM⟩ := coeff_moments_radial g hg hG
  have hQeq : PowerSeries.C (∏ x, X x ^ 2) * expQuadratic c * Q =
      PowerSeries.X ^ m * (PowerSeries.C (∏ x, X x ^ 2) *
        averageSeries (gaussianPerturbation (Matrix.diagonal g) G)) := by
    rw [← expQuadratic_mul_averageSeries, hQ]
    ring
  have hFQ : ∀ d, alternatingShift (PowerSeries.coeff d F) =
      (2 : ℂ) ^ Fintype.card (Colour m) • radialDerivative (PowerSeries.coeff d Q) := fun d => by
    rw [hF, hQ, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs
    · simp only [traceSeries, averageSeries, PowerSeries.coeff_mk, ← smul_eq_C_mul, map_smul]
      rw [alternatingShift_spinTracePolynomial, smul_comm]
    · simp
  conv_lhs => rw [hRF]
  rw [moments_map_C_mul hFs, moments_prod_X_mul_exp_eq hc hFs (hQeq.symm ▸ hS) hFQ, hQeq, hM,
    mul_assoc]

/-- The integral of the straight strand begins with the empty graph. -/
theorem isUnit_unknotIntegral (ε : ℤ) : IsUnit (Aarhus.unknotIntegral ε) := by
  refine Aarhus.UnitIntegral.isUnit_gaussianIntegral _ Aarhus.straightStrand (fun _ => ε) ?_
  rw [Aarhus.symmetrizedIntegral, GradedCompletion.component_mk]
  exact (Aarhus.UnitIntegral.pbw 1).apply_symm_apply _

/-- The basis element of index zero is the quantum integer. -/
theorem cyclotomicBasis_zero (v : ℤ[T;T⁻¹]ˣ) (n : ℕ) :
    cyclotomicBasis v 0 n = qNat v (n + 1) := by
  simpa [cyclotomicBasis, qNat_one] using qNat_mul_qBinom v (n + 1) 0

variable {D : LinkDiagram}

/-- The series of the unknot framed by `ε`, from the weights of the straight strand. -/
theorem map_toHbar_termSeries_eq (ε : ℤ) (hε : ε ≠ 0)
    (hG : IsGaussian (Matrix.of fun _ _ => (ε : ℂ))
      (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε))
    (hA : ∀ N : ℕ, Even N →
      PowerSeries.map (algebraMap ℚ ℂ)
          (PowerSeries.rescale ((ε : ℚ) * (N * (N + 2)) / 4) (PowerSeries.exp ℚ) *
            hbarSeries (qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N + 1)) ^ 2) =
        PowerSeries.C ((N + 1 : ℕ) : ℂ) * PowerSeries.mk fun d => (-2 : ℂ) ^ d *
          spinTrace (fun _ => N + 1) (so3Polynomial ℂ 1 (GradedCompletion.component _ d
            (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε)))) :
    PowerSeries.map (algebraMap ℚ ℂ) (toHbar (termSeries ε 0)) =
      PowerSeries.map (algebraMap ℚ ℂ) expQuotient * PowerSeries.C (-2 / (ε : ℂ)) *
        slWeightSeries ℂ 2 (Aarhus.unknotIntegral ε) := by
  classical
  set q₀ : Colour 1 → ℕ := fun _ => 0 with hq0
  set g : Colour 1 → ℤ := fun _ => ε with hgdef
  set c₁ : (Colour 1 → ℕ) → ℤ[T;T⁻¹] := fun q => if q = q₀ then 1 else 0 with hc1
  have hdiv : ∀ q x, qBraceProd (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
      (2 * q x + 1 : ℕ) (q x) *
        qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c₁ q := fun q x => by
    rw [hc1]
    by_cases h : q = q₀
    · subst h
      simp [hq0, qBraceProd, qNat_one]
    · simp [h]
  have hdiag : Matrix.diagonal (fun x : Colour 1 => (g x : ℂ)) =
      Matrix.of fun _ _ => (ε : ℂ) := by
    ext i j
    simp [Subsingleton.elim i j, hgdef]
  have hs := ((isSummable_termIntegrand (g := g) hdiv q₀).map (algebraMap ℚ ℂ))
  have h := moments_eq_slWeightSeries (fun x => (g x : ℂ)) (fun _ => by exact_mod_cast hε)
    (hdiag ▸ hG) hs fun N hN => ?_
  · rw [show (fun x => -2 / (g x : ℂ)) = (algebraMap ℚ ℂ) ∘ fun x => -2 / (g x : ℚ) by
      funext x; simp, moments_map, moments_termIntegrand hdiv, hdiag, pow_one] at h
    simpa [hc1, hgdef, hq0, Aarhus.unknotIntegral] using h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (fun _ => n) = N :=
      ⟨N 0, funext fun x => by rw [Subsingleton.elim x 0]⟩
    have heval : ∀ (v : Colour 1 → ℚ) (S : PowerSeries (MvPolynomial (Colour 1) ℚ)),
        PowerSeries.map (MvPolynomial.eval (algebraMap ℚ ℂ ∘ v))
          (PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) S) =
        PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.map (MvPolynomial.eval v) S) := fun v S => by
      ext d
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_map]
      exact (MvPolynomial.map_eval (algebraMap ℚ ℂ) v (PowerSeries.coeff d S)).symm
    rw [show (fun _ : Colour 1 => ((n + 1 : ℕ) : ℂ)) =
      algebraMap ℚ ℂ ∘ fun _ => ((n + 1 : ℕ) : ℚ) by funext x; simp, heval, eval_termIntegrand]
    have hA' := hA n (hN 0)
    have htr : PowerSeries.map (MvPolynomial.eval (algebraMap ℚ ℂ ∘ fun _ : Colour 1 =>
        ((n + 1 : ℕ) : ℚ))) (traceSeries
          (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε)) =
        PowerSeries.mk fun d => (-2 : ℂ) ^ d * spinTrace (fun _ => n + 1) (so3Polynomial ℂ 1
          (GradedCompletion.component _ d
            (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε))) := by
      ext d
      simp [traceSeries, ← eval_spinTracePolynomial, Function.comp_def]
    simp only [Function.comp_apply, map_natCast, Fin.prod_univ_one, Fin.sum_univ_one,
      Fintype.card_fin, pow_one, hgdef, hq0, hc1, if_true, one_mul] at *
    rw [htr, ← hA']
    simp only [map_mul, map_sub, map_one, ← PowerSeries.rescale_map, PowerSeries.map_exp,
      toHbar_qPow,
      toHbar_apply PowerSeries.X, PowerSeries.subst_X hasSubst_expSubOne, sq]
    simp only [cyclotomicBasis_zero, ← mul_assoc]
    rw [show algebraMap ℚ ℂ (-(ε : ℚ) / 4) =
        -((ε : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) / 4 + algebraMap ℚ ℂ ((ε : ℚ) * (n * (n + 2)) / 4) by
      simp only [map_div₀, map_neg, map_mul, map_intCast, map_natCast, map_add, map_ofNat]
      push_cast
      ring, ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring_nf

/-- **The series of an algebraically split link is the weight system of its Århus integral.** -/
theorem map_toHbar_expansionLimit_eq_slWeightSeries {g : Fin m → ℤ} (hg : ∀ i, g i ≠ 0)
    {L : Knot.IntFramedLink (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) m}
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g) {T₀ : TangleB m 0}
    (hG : IsGaussian (Aarhus.matrixOf L) (Aarhus.symmetrizedIntegral T₀ L.framing))
    (hGU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IsGaussian (Matrix.of fun _ _ => (ε : ℂ))
      (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε))
    (hAU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ N : ℕ, Even N →
      PowerSeries.map (algebraMap ℚ ℂ)
          (PowerSeries.rescale ((ε : ℚ) * (N * (N + 2)) / 4) (PowerSeries.exp ℚ) *
            hbarSeries (qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N + 1)) ^ 2) =
        PowerSeries.C ((N + 1 : ℕ) : ℂ) * PowerSeries.mk fun d => (-2 : ℂ) ^ d *
          spinTrace (fun _ => N + 1) (so3Polynomial ℂ 1 (GradedCompletion.component _ d
            (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε))))
    (κ : D.Component ≃ Fin m) {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hdiv : ∀ q x, qBraceProd (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
        (2 * q x + 1 : ℕ) (q x) *
      qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q)
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g (κ x) * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H))
    (hA : ∀ N : Fin m → ℕ, (∀ i, Even (N i)) →
      PowerSeries.map (algebraMap ℚ ℂ)
          (hbarSeries (∏ i, qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N i + 1)) *
            KnotPolynomial.expSubst (1 / 4) (D.coloredBracket fun x => (N (κ x) : ℤ))) =
        PowerSeries.C (∏ i, ((N i + 1 : ℕ) : ℂ)) * PowerSeries.mk fun d => (-2 : ℂ) ^ d *
          spinTrace (fun i => N i + 1) (so3Polynomial ℂ m (GradedCompletion.component _ d
            (Aarhus.symmetrizedIntegral T₀ L.framing)))) :
    PowerSeries.map (algebraMap ℚ ℂ) (toHbar (expansionLimit (g ∘ κ) c)) =
      PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ))⁻¹ *
        slWeightSeries ℂ 2 (Aarhus.integral T₀ L) := by
  classical
  have hΛ : Aarhus.matrixOf L = Matrix.diagonal fun i => (g i : ℂ) := by
    rw [Aarhus.matrixOf, hmat, Matrix.diagonal_map (by simp)]
  have hs := (((coeff_moments_integrand (g := g ∘ κ) hdiv 0).1.map (algebraMap ℚ ℂ)).rename κ)
  have h := moments_eq_slWeightSeries (fun i => (g i : ℂ)) (fun i => by exact_mod_cast hg i)
    (hΛ ▸ hG) hs fun N hN => ?_
  rotate_left
  · ext d
    have he := eval_coeff_integrand (g := g ∘ ⇑κ) hdiv hexp (fun x => N (κ x)) (fun x => hN _) d
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    show MvPolynomial.eval _ (rename κ (MvPolynomial.map (algebraMap ℚ ℂ) _)) = _
    rw [eval_rename, show ((fun i => ((N i + 1 : ℕ) : ℂ)) ∘ κ) =
        algebraMap ℚ ℂ ∘ fun x => ((N (κ x) + 1 : ℕ) : ℚ) by funext x; simp,
      ← MvPolynomial.map_eval, he, ← PowerSeries.coeff_map]
    congr 1
    have htr : PowerSeries.map (MvPolynomial.eval fun i => ((N i + 1 : ℕ) : ℂ))
        (traceSeries (Aarhus.symmetrizedIntegral T₀ L.framing)) =
        PowerSeries.mk fun d => (-2 : ℂ) ^ d * spinTrace (fun i => N i + 1)
          (so3Polynomial ℂ m (GradedCompletion.component _ d
            (Aarhus.symmetrizedIntegral T₀ L.framing))) := by
      ext d
      simp [traceSeries, ← eval_spinTracePolynomial]
    have hprod : ∏ x, qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N (κ x) + 1) =
        ∏ i, qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N i + 1) :=
      κ.prod_comp fun i => qNat (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (N i + 1)
    rw [htr, ← hA N hN, hprod, Fintype.card_congr κ, Fintype.card_fin]
    simp only [map_mul, map_pow, map_sub, map_one, ← PowerSeries.rescale_map, PowerSeries.map_exp,
      Function.comp_apply]
    rw [← κ.sum_comp fun i => (g i : ℂ) * ((N i + 1 : ℕ) : ℂ) ^ 2]
    simp only [map_div₀, map_neg, map_sum, map_mul, map_pow, map_intCast, map_natCast, map_ofNat]
    ring
  rw [moments_rename, show (fun i => -2 / (g i : ℂ)) ∘ κ =
      algebraMap ℚ ℂ ∘ fun x => -2 / ((g ∘ κ) x : ℚ) by funext x; simp, moments_map,
    ← toHbar_expansionLimit_mul_eq_moments (g := g ∘ ⇑κ) (fun x => hg _) hdiv, map_mul,
    map_prod] at h
  have hsign : ∀ i, (g i).sign = 1 ∨ (g i).sign = -1 := fun i => by
    rcases lt_or_gt_of_ne (hg i) with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  simp only [Function.comp_apply] at h
  rw [κ.prod_comp fun i => PowerSeries.map (algebraMap ℚ ℂ) (toHbar (termSeries (g i).sign 0)),
    prod_congr rfl fun i _ => map_toHbar_termSeries_eq (g i).sign
      (by rcases hsign i with h | h <;> simp [h]) (hGU _ (hsign i)) (hAU _ (hsign i)),
    prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← map_prod,
    ← hΛ] at h
  set w : ℤ → PowerSeries ℂ := fun ε => slWeightSeries ℂ 2 (Aarhus.unknotIntegral ε)
  set v : ℤ → Space.Completed ℂ := fun ε => Ring.inverse (Aarhus.unknotIntegral ε)
  have hvw : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → slWeightSeries ℂ 2 (v ε) * w ε = 1 := fun ε hε => by
    rw [← slWeightSeries_two_mul, Ring.inverse_mul_cancel _ (isUnit_unknotIntegral ε),
      slWeightSeries_two_one]
  have hint : slWeightSeries ℂ 2 (Aarhus.integral T₀ L) *
      ∏ i, w (g i).sign = slWeightSeries ℂ 2 (Aarhus.preIntegral T₀ L) := by
    have hp : ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          #{i | 0 < g i} ∧
        ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          #{i | ¬0 < g i} := by
      rw [hmat, Matrix.diagonal_map (by simp), Matrix.posInertia_diagonal,
        Matrix.negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
      constructor
      · congr 1
        ext i
        simp
      · congr 1
        ext i
        have := hg i
        simp only [mem_filter, mem_univ, true_and, Int.cast_lt_zero]
        omega
    rw [Aarhus.integral, slWeightSeries_two_mul, slWeightSeries_two_mul, slWeightSeries_two_pow,
      slWeightSeries_two_pow, hp.1, hp.2, ← prod_filter_mul_prod_filter_not univ fun i => 0 < g i,
      prod_congr rfl fun i hi => show w (g i).sign = w 1 by
        rw [Int.sign_eq_one_of_pos (mem_filter.1 hi).2],
      prod_congr rfl fun i hi => show w (g i).sign = w (-1) by
        rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 (mem_filter.1 hi).2) (hg i))],
      prod_const, prod_const]
    calc _ = (slWeightSeries ℂ 2 (v 1) * w 1) ^ #{i | 0 < g i} *
          (slWeightSeries ℂ 2 (v (-1)) * w (-1)) ^ #{i | ¬0 < g i} *
            slWeightSeries ℂ 2 (Aarhus.preIntegral T₀ L) := by rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [hvw _ (Or.inl rfl), hvw _ (Or.inr rfl), one_pow, one_pow, one_mul, one_mul]
  have hcst : PowerSeries.C (∏ i, -2 / (g i : ℂ)) =
      PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ))⁻¹ *
        PowerSeries.C (∏ i, -2 / ((g i).sign : ℂ)) := by
    rw [← map_mul, show (∏ i, g i).natAbs = ∏ i, (g i).natAbs from map_prod Int.natAbsHom _ _,
      Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    have h1 : ((g i).sign : ℂ) * ((g i).natAbs : ℂ) = (g i : ℂ) := by
      rw [← Int.cast_natCast (g i).natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
    rw [← h1]
    field_simp
  have hne : PowerSeries.map (algebraMap ℚ ℂ) expQuotient ^ m *
      PowerSeries.C (∏ i, -2 / ((g i).sign : ℂ)) * ∏ i, w (g i).sign ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) ?_) (prod_ne_zero_iff.2 fun i _ => ?_)
    · intro h0
      simpa [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_expQuotient] using congrArg (PowerSeries.coeff 0) h0
    · rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective, prod_eq_zero_iff]
      simp [hg]
    · intro h0
      simpa [h0] using hvw _ (hsign i)
  refine mul_right_cancel₀ hne (h.trans ?_)
  rw [Aarhus.preIntegral] at hint
  rw [hcst, ← hint]
  ring

end OhtsukiGauss

end
