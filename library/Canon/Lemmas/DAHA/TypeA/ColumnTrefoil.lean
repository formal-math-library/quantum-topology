/-
The values of the trefoil at the colour of one column with two boxes, in the first two ranks.
-/
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.TauKernel
import Canon.Lemmas.DAHA.TypeA.WeightLattice
import Mathlib.Algebra.DualNumber

/-!
# A superpolynomial that is not a polynomial in `t`

For the trefoil `(r, s) = (3, 2)` and the colour `ω_2` of one column with two boxes the normalised
DAHA-Jones values are `1` for `N = 2` and `1 + q t - q t³` for `N = 3`.  They differ in the degree
one in `t`, and two values `HD(q, t, -t²)`, `HD(q, t, -t³)` of a polynomial `HD` in `ℤ[q, t, a]`
agree there.  So no `HD` in `ℤ[q, t, a]` with constant term `1` gives the values of all ranks.

## Main results

* `DAHA.TypeA.jonesValue_column_two_variables`, `DAHA.TypeA.jonesValue_column_three_variables`:
  the two values.
* `DAHA.TypeA.not_exists_polynomial_superpolynomial`: no polynomial superpolynomial.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The word `τ₊ τ₋²` of the trefoil. -/
def trefoilWord : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1

/-- The colour `ω_2`: one column with two boxes. -/
def twoBoxColumn : YoungDiagram :=
  YoungDiagram.ofRowLens [1, 1]
    (List.sortedGE_iff_pairwise.mpr (by simp))

/-- The matrix of the word of the trefoil. -/
theorem modularImage_trefoilWord : (modularImage trefoilWord).1 = !![3, 1; 2, 1] := by
  decide

/-- The row and column lengths of the colour `ω_2`. -/
theorem twoBoxColumn_lens :
    twoBoxColumn.rowLen 0 = 1 ∧ twoBoxColumn.rowLen 1 = 1 ∧ twoBoxColumn.rowLen 2 = 0 ∧
      twoBoxColumn.colLen 0 = 2 := by
  refine ⟨YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩, YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩,
    ?_, ?_⟩
  · simp only [twoBoxColumn, YoungDiagram.rowLen, Nat.find_eq_zero]
    exact fun h => absurd (YoungDiagram.mem_ofRowLens.1 h).1 (by simp)
  · simp only [twoBoxColumn, YoungDiagram.colLen, Nat.find_eq_iff]
    refine ⟨fun h => absurd (YoungDiagram.mem_ofRowLens.1 h).1 (by simp),
      fun m hm h => h (YoungDiagram.mem_ofRowLens.2 ⟨hm, ?_⟩)⟩
    interval_cases m <;> simp

/-- The stable value of the word of the trefoil. -/
theorem stableWord_trefoil :
    stableWord [true, false, true, false] = 1 + X 0 * X 1 - X 0 * X 2 := by
  have h1 : ∀ f g : PowerSeries StableRing, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g +
        PowerSeries.constantCoeff f * PowerSeries.coeff 1 g := fun f g => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  have hg := fun y => (stableSeries_coeff_le_one y).1
  have hR := fun a => (stableSeries_coeff_le_one a).2
  have hY : stableY (Polynomial.X * 1) = PowerSeries.coeff 1 blockSeries := by
    rw [mul_one, show (Polynomial.X : StableRing) = Polynomial.monomial 1 1 from
      Polynomial.X.eq_1 .., stableY_monomial, map_one, mul_one]
  show stableValue (Polynomial.X * stableY (Polynomial.X * stableY 1)) = _
  rw [stableY_one, hY]
  simp [blockSeries, shiftedSeries, ratioSeries, ratioInvSeries, h1, (hg _).1, (hg _).2,
    (hR _).1, (hR _).2, stableCoef, stableValue]
  ring

section Values

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- The word of the trefoil at `X_1`. -/
theorem scalarTauWord_trefoil_xUnit :
    scalarTauWord n q e v c trefoilWord ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
      letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
        ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) [true, false, true, false, true] := by
  have hone := scalarTauWord_letterProd (n := n) (q := q) (e := e) (v := v) (c := c) [true]
  have htwo := scalarTauWord_letterProd (n := n) (q := q) (e := e) (v := v) (c := c) [false, true]
  have hthree :=
    scalarTauWord_letterProd (n := n) (q := q) (e := e) (v := v) (c := c) [false, false, true]
  simp only [minusLetters, plusLetters, letterProd] at hone htwo hthree
  simp only [trefoilWord, map_mul, AlgEquiv.mul_apply]
  have hx : ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
      ([true].map fun l => if l then ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
        else ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)).prod := by simp
  conv_lhs => rw [hx]
  rw [hone.2, map_smul, htwo.2, map_smul, map_smul, hthree.1, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, letterProd]
  simp
  rw [show (c : K) * c * ((c : K) ^ 2)⁻¹ = 1 by field_simp, one_smul]

/-- The value of the word of the trefoil at `X_1`. -/
theorem evaluation_trefoil_xUnit :
    scaledEvaluation n q e v (scalarTauWord n q e v c trefoilWord
        ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) =
      (((e * q⁻¹) ^ 3 * v ^ (-(5 * n : ℤ)) : Kˣ) : K) *
        (1 + (q : K) * (v : K) ^ 2 - (q : K) * ((v : K) ^ 2) ^ (n + 1)) := by
  rw [scalarTauWord_trefoil_xUnit,
    show [true, false, true, false, true] = [true, false, true, false] ++ [true] from rfl,
    evaluation_letterProd, stableWord_trefoil]
  simp [pairCount]
  ring_nf
  norm_num

/-- The value of the word of the trefoil at the sum of the variables. -/
theorem evaluation_trefoil_variableSum (hv : (v : K) ^ 2 ≠ 1) :
    scaledEvaluation n q e v (scalarTauWord n q e v c trefoilWord (scaledOfLaurent (variableSum K n))) =
      evalRho v (variableSum K n) * (((e * q⁻¹) ^ 3 * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
        (1 + (q : K) * (v : K) ^ 2 - (q : K) * ((v : K) ^ 2) ^ (n + 1)) := by
  simp only [variableSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, evaluation_word_x hv (Nat.le_of_lt_succ j.2), evaluation_trefoil_xUnit,
    show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply],
    ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_left_comm, mul_left_comm (v ^ (2 * (j : ℤ) - n)), ← zpow_natCast v (2 * (j : ℕ)),
    ← zpow_add, ← zpow_add]
  congr 2
  push_cast
  ring

/-- The exponent `(k, …, k)` carried to the left of the image of an element. -/
theorem polynomialRep_constMon_mul (k : ℤ) (H : ScaledAlgebra n q e v) (g : Laurent K n) :
    scaledRep n q e v H (mon (fun _ => k) * g) = mon (fun _ => k) *
      scaledRep n q e v (scaleHom 1 ((e ^ (n + 1) * q⁻¹) ^ k) H) g := by
  set b : Kˣ := (e ^ (n + 1) * q⁻¹) ^ k
  let C : (Module.End K (Laurent K n))ˣ := monUnit fun _ => k
  obtain ⟨hX, hP, hT⟩ := polynomialRep_units n q e v
  obtain ⟨sX, sP, sT⟩ := scaleHom_apply (n := n) (q := q) (e := e) (v := v) 1 b
  have key : ∀ w : (ScaledAlgebra n q e v)ˣ,
      Units.map (((conj C).comp ((scaledRep n q e v).comp (scaleHom 1 b))) :
        ScaledAlgebra n q e v →* _) w =
      C * (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
        (Units.map ((scaleHom 1 b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
          ScaledAlgebra n q e v →* ScaledAlgebra n q e v) w)) * C⁻¹ := fun w => Units.ext rfl
  have h : (conj C).comp ((scaledRep n q e v).comp (scaleHom 1 b)) = scaledRep n q e v := by
    refine hom_ext_units ?_ ?_ fun i => ?_
    · rw [key, sX, map_mul, map_scalar, hX, mul_inv_eq_iff_eq_mul]
      refine Units.ext (LinearMap.ext fun f => ?_)
      simp [C, scalar, monUnit_apply, mul_left_comm]
    · rw [key, sP, map_mul, map_scalar, hP, mul_inv_eq_iff_eq_mul]
      refine Units.ext (LinearMap.ext fun f => ?_)
      have hs : shiftScalar q e (fun _ : Fin (n + 1) => k) = b := by
        simp only [shiftScalar, b, mul_zpow, inv_zpow', ← zpow_natCast e, ← zpow_mul]
        simp
      simp only [C, scalar, Units.val_mul, Module.End.mul_apply, monUnit_apply, shiftUnit_apply,
        Units.coe_map, map_mul, shift_mon, hs]
      rw [show rotate n (fun _ : Fin (n + 1) => k) = fun _ => k from rfl]
      simp
    · rw [key, sT, hT, mul_inv_eq_iff_eq_mul]
      refine Units.ext (LinearMap.ext fun f => ?_)
      by_cases hi : i < n
      · simp only [C, Units.val_mul, Module.End.mul_apply, monUnit_apply, heckeUnit_apply v hi]
        exact (demazureLusztig_mul v _ (by rw [simpleSwap_mon]; rfl) f).symm
      · simp [heckeUnit, hi]
  have h' := LinearMap.congr_fun (AlgHom.congr_fun h H) (C.val g)
  show scaledRep n q e v H (C.val g) = C.val _
  rw [← h']
  show C.val (scaledRep n q e v (scaleHom 1 b H) ((C⁻¹).val (C.val g))) = _
  rw [← Module.End.mul_apply (C⁻¹).val, Units.inv_mul, Module.End.one_apply]

/-- A scaling of the inverse variables. -/
theorem scaleHom_invertVars_variableSum (a b : Kˣ) :
    scaleHom a b (scaledOfLaurent (invertVars (variableSum K n)) : ScaledAlgebra n q e v) =
      (↑a⁻¹ : K) • scaledOfLaurent (invertVars (variableSum K n)) := by
  simp only [variableSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [algHom_invertVars_mon_eps _ (ofLaurent_mon_eps j), Algebra.smul_def]
  obtain ⟨sX, -, sT⟩ := scaleHom_apply (n := n) (q := q) (e := e) (v := v) a b
  have hx : Units.map ((scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (x (j : ℕ))⁻¹ = scalar _ a⁻¹ * (x (j : ℕ))⁻¹ := by
    rw [map_inv, x, Words.map_lift, sX, scalar_inv,
      show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext sT,
      Words.lift_central_mul (scalar_central a), mul_inv_rev]
    exact (scalar_central a _).inv_left.eq.symm
  exact congrArg Units.val hx

end Values

section Column

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- The product of all variables under the word of the trefoil, applied to `1`. -/
theorem polynomialRep_trefoil_product :
    scaledRep n (r ^ 2) 1 v
        (scalarTauWord n (r ^ 2) 1 v r trefoilWord (scaledOfLaurent (mon fun _ => 1))) 1 =
      (((r ^ 2) ^ (-(3 * (n + 1) : ℤ)) : Kˣ) : K) • mon (fun _ => 3) := by
  set A := ScaledAlgebra n (r ^ 2) 1 v
  set D : Aˣ := Words.liftProd tUnit xUnit (n + 1) with hD
  set P : Aˣ := piUnit ^ (n + 1) with hP
  have R := rels (n := n) (q := r ^ 2) (e := 1) (v := v)
  let f : A →* A := (piHom r⁻¹ : A →ₐ[K] A)
  let g : A →* A := (xHom r : A →ₐ[K] A)
  obtain ⟨fx, fp, ft⟩ := piHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) r⁻¹
  obtain ⟨gx, gp, gt⟩ := xHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) r
  have hfD : Units.map f D = D := by
    rw [hD, Words.map_liftProd, show Units.map f xUnit = xUnit from fx]
    exact congrArg (Words.liftProd · xUnit (n + 1)) (funext ft)
  have hgP : Units.map g P = P := by
    rw [hP, map_pow, show Units.map g piUnit = piUnit from gp]
  set κ : Kˣ := (r * (r ^ 2)⁻¹) ^ (n + 1)
  have hs : scalar A r * scalar A (1 * (r ^ 2)⁻¹) = scalar A (r * (r ^ 2)⁻¹) := by
    rw [one_mul, scalar_mul]
  have hgD : Units.map g D = scalar A κ * (D * P) := by
    rw [hD, Words.map_liftProd, show Units.map g xUnit = _ from gx,
      show (_ ∘ tUnit) = (tUnit : ℕ → Aˣ) from funext gt, y,
      R.liftProd_minus (scalar_central r), hs]
    simp [κ, scalar, map_pow, hP]
  have hfP : Units.map f P = scalar A (r⁻¹ ^ (n + 1)) * (D * P) := by
    rw [hP, map_pow, show Units.map f piUnit = _ from fp, R.pow_plus (scalar_central r⁻¹)]
    simp [scalar, map_pow, hD]
    rfl
  have hw : scalarTauWord n (r ^ 2) 1 v r trefoilWord (scaledOfLaurent (mon fun _ => 1)) =
      (Units.map f (Units.map g (Units.map g D))).val := by
    rw [show (fun _ : Fin (n + 1) => (1 : ℤ)) = fun j : Fin (n + 1) =>
      if (j : ℕ) < n + 1 then (1 : ℤ) else 0 from funext fun j => (if_pos j.2).symm,
      ofLaurent_indicator le_rfl, trefoilWord, map_mul, map_mul]
    rfl
  obtain ⟨-, hp, -⟩ := polynomialRep_units n (r ^ 2) 1 v
  have hDk : ∀ (k : ℤ) (s : K), scaledRep n (r ^ 2) 1 v (D : A) (s • mon fun _ => k) =
      s • mon fun _ => k + 1 := fun k s => by
    rw [map_smul, hD, ← ofLaurent_indicator le_rfl, polynomialRep_ofLaurent, mon_mul]
    congr 2
    funext j
    simp [add_comm]
    omega
  have hpow : ∀ (m : ℕ) (k : ℤ), scaledRep n (r ^ 2) 1 v ((piUnit ^ m : Aˣ) : A)
      (mon fun _ => k) = ((((r ^ 2) ^ (-k)) ^ m : Kˣ) : K) • mon fun _ => k := fun m k => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' piUnit, Units.val_mul, map_mul, Module.End.mul_apply, ih, map_smul,
        show scaledRep n (r ^ 2) 1 v (piUnit : Aˣ) (mon fun _ => k) =
          scaledShift (r ^ 2) 1 (mon fun _ => k) from
          LinearMap.congr_fun (congrArg Units.val hp) _, shift_mon, smul_smul, ← Units.val_mul,
        pow_succ ((r ^ 2) ^ (-k))]
      simp [shiftScalar]
      rfl
  have hPk : ∀ (k : ℤ) (s : K), scaledRep n (r ^ 2) 1 v (P : A) (s • mon fun _ => k) =
      (s * (((r ^ 2) ^ (-k)) ^ (n + 1) : Kˣ)) • mon fun _ => k := fun k s => by
    rw [map_smul, hP, hpow, smul_smul]
  have hscal : ∀ (a : Kˣ) (z : Laurent K n),
      scaledRep n (r ^ 2) 1 v ((scalar A a : Aˣ) : A) z = (a : K) • z := fun a z =>
    LinearMap.congr_fun ((scaledRep n (r ^ 2) 1 v).commutes (a : K)) z
  have hfs : ∀ a, Units.map f (scalar A a) = scalar A a := fun a => map_scalar _ a
  have hgs : ∀ a, Units.map g (scalar A a) = scalar A a := fun a => map_scalar _ a
  rw [hw, show (1 : Laurent K n) = (1 : K) • mon (fun _ => 0) by
    rw [one_smul, ← Pi.zero_def, mon_zero]]
  simp only [hgD, map_mul, hgs, hgP, hfs, hfD, hfP]
  simp only [Units.val_mul, map_mul, Module.End.mul_apply]
  simp only [hscal]
  simp only [hDk, hPk]
  simp only [smul_smul, hDk, hPk]
  rw [one_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul]
  congr 2
  simp only [κ, ← zpow_natCast, ← zpow_neg, ← zpow_neg_one r, ← zpow_mul, mul_zpow, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The values at `t^(-ρ)` of a constant exponent. -/
theorem evalRho_constMon (k : ℤ) : evalRho v (mon fun _ : Fin (n + 1) => k : Laurent K n) = 1 := by
  have h : ∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * k = 0 := by
    rw [← Finset.sum_mul]
    have h0 : ∀ m : ℕ, ∑ j : Fin (m + 1), (2 * (j : ℤ) - m) = 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Finset.sum_sub_distrib, Fin.val_castSucc, Fin.val_last, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ih ⊢
        push_cast at ih ⊢
        linear_combination ih
    rw [h0, zero_mul]
  simp [evalRho, mon, rhoScalar, h]

/-- In two variables the value of the trefoil at `X_1 X_2` is a monomial. -/
theorem jonesValue_column_two_variables :
    (evaluation 1 (r ^ 2) v
        (tauWord 1 r v trefoilWord (ofLaurent (mon (fun _ => 1) : Laurent K 1))) /
        evalRho v (mon (fun _ => 1) : Laurent K 1)) =
      ((r ^ (-12 : ℤ) : Kˣ) : K) := by
  rw [evalRho_constMon, div_one]
  show evalRho v (scaledRep 1 (r ^ 2) 1 v
    (scalarTauWord 1 (r ^ 2) 1 v r trefoilWord (scaledOfLaurent (mon fun _ => 1))) 1) = _
  rw [polynomialRep_trefoil_product, map_smul, evalRho_constMon, smul_eq_mul, mul_one]
  congr 1
  rw [← zpow_natCast r 2, ← zpow_mul]
  norm_num

/-- In three variables the value of the trefoil at the second elementary symmetric polynomial. -/
theorem jonesValue_column_three_variables (hv : (v : K) ^ 2 ≠ 1)
    (hs : evalRho v (variableSum K 2) ≠ 0) :
    (evaluation 2 (r ^ 2) v
        (tauWord 2 r v trefoilWord (ofLaurent (invertVars (variableSum K 2) * mon fun _ => 1))) /
        evalRho v (invertVars (variableSum K 2) * mon fun _ => 1)) =
      ((r ^ (-12 : ℤ) * v ^ (-8 : ℤ) : Kˣ) : K) *
        (1 + (r : K) ^ 2 * (v : K) ^ 2 - (r : K) ^ 2 * ((v : K) ^ 2) ^ 3) := by
  have hq : r * r * (1 : Kˣ) = r ^ 2 := by rw [mul_one, pow_two]
  have hsym := simpleSwap_variableSum (K := K) (n := 2)
  have hrho : evalRho v (invertVars (variableSum K 2)) = evalRho v (variableSum K 2) := by
    simp only [variableSum, map_sum, invertVars_mon]
    simp [evalRho, mon, rhoScalar, eps, Fin.sum_univ_three]
    ring
  rw [map_mul (evalRho v), evalRho_constMon, mul_one, hrho, map_mul]
  set F := scalarTauWord 2 (r ^ 2) 1 v r trefoilWord
  show evalRho v (scaledRep 2 (r ^ 2) 1 v (F (scaledOfLaurent (invertVars (variableSum K 2)) *
    scaledOfLaurent (mon fun _ => 1))) 1) / _ = _
  rw [map_mul F, map_mul, Module.End.mul_apply, polynomialRep_trefoil_product, map_smul,
    ← mul_one (mon (fun _ : Fin 3 => (3 : ℤ)) : Laurent K 2), polynomialRep_constMon_mul,
    scaleHom_comp_scalarTauWord, scaleHom_invertVars_variableSum, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, map_mul (evalRho v) (mon _)]
  rw [evalRho_constMon, one_mul, map_smul (evalRho v)]
  rw [show evalRho v (scaledRep 2 (r ^ 2) 1 v (scalarTauWord 2 (r ^ 2) 1 v r trefoilWord
      (scaledOfLaurent (invertVars (variableSum K 2)))) 1) =
    scaledEvaluation 2 (r ^ 2) 1 v (scalarTauWord 2 (r ^ 2) 1 v r trefoilWord
      (scaledOfLaurent (invertVars (variableSum K 2)))) from rfl,
    ← reflectHom_ofLaurent hsym, scalarTauWord_reflectHom hq, evaluation_reflectHom hv,
    evaluation_trefoil_variableSum hv]
  rw [smul_eq_mul, smul_eq_mul, div_eq_iff hs, modularImage_trefoilWord]
  norm_num
  field_simp

/-- A Macdonald polynomial of `ω_2` in three variables. -/
theorem eq_of_isMacdonaldPolynomial_column_three {q : Kˣ} {P : Laurent K 2}
    (h : IsMacdonaldPolynomial q v twoBoxColumn P) :
    P = invertVars (variableSum K 2) * mon fun _ => 1 := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  have hlam : partitionExponent 2 twoBoxColumn = ![1, 1, 0] := by
    funext j
    fin_cases j <;> simp [partitionExponent, twoBoxColumn_lens.1, twoBoxColumn_lens.2.1,
      twoBoxColumn_lens.2.2.1]
  have hG : invertVars (variableSum K 2) * mon (fun _ => 1) =
      (mon ![0, 1, 1] + mon ![1, 0, 1] + mon ![1, 1, 0] : Laurent K 2) := by
    simp only [variableSum, map_sum, invertVars_mon]
    rw [show (∑ x : Fin (2 + 1), (mon (-eps x) : Laurent K 2)) =
      mon (-eps 0) + mon (-eps 1) + mon (-eps 2) from Fin.sum_univ_three _, add_mul, add_mul,
      mon_mul, mon_mul, mon_mul]
    congr 3 <;> funext j <;> fin_cases j <;> simp [eps]
  have hP : ∀ σ : Equiv.Perm (Fin 3), P.coeff (![1, 1, 0] ∘ σ) = 1 := fun σ => by
    rw [coeff_comp_perm h.symmetric, ← hlam, h.monic]
  have h1 : P.coeff ![0, 1, 1] = 1 := by
    rw [← hP (Equiv.swap 0 2)]; congr 1; funext j; fin_cases j <;> decide
  have h2 : P.coeff ![1, 0, 1] = 1 := by
    rw [← hP (Equiv.swap 1 2)]; congr 1; funext j; fin_cases j <;> decide
  have h3 : P.coeff ![1, 1, 0] = 1 := by rw [← hlam, h.monic]
  rw [hG]
  simp only [mon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases ha : P.coeff a = 0
  · rw [ha, if_neg (fun e => ?_), if_neg (fun e => ?_), if_neg (fun e => ?_), add_zero, add_zero]
    all_goals rw [← e] at ha; simp_all
  · obtain ⟨hnn, hle, hsum⟩ := h.triangular a ha
    have hb : ∀ j, a j ≤ 1 := fun j => by
      simpa [partialSum, twoBoxColumn_lens.1] using hle {j}
    rw [Fin.sum_univ_three, show partialSum twoBoxColumn (2 + 1) = 2 by
      simp [partialSum, Finset.sum_range_succ, twoBoxColumn_lens.1,
        twoBoxColumn_lens.2.1, twoBoxColumn_lens.2.2.1]]
      at hsum
    have := hnn 0; have := hnn 1; have := hnn 2; have := hb 0; have := hb 1; have := hb 2
    have hcase : ∀ x y z : ℤ, a 0 = x → a 1 = y → a 2 = z → a = ![x, y, z] :=
      fun x y z ex ey ez => by funext j; fin_cases j <;> simpa
    rcases (show (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 1) ∨
        (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 0) by omega) with
      ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      (rw [hcase _ _ _ e0 e1 e2]; simp [h1, h2, h3])

/-- A Macdonald polynomial of `ω_2` in two variables. -/
theorem eq_of_isMacdonaldPolynomial_column_two {q : Kˣ} {P : Laurent K 1}
    (h : IsMacdonaldPolynomial q v twoBoxColumn P) : P = mon fun _ => 1 := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  have hlam : partitionExponent 1 twoBoxColumn = fun _ => 1 := by
    funext j
    fin_cases j <;> simp [partitionExponent, twoBoxColumn_lens.1, twoBoxColumn_lens.2.1]
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases ha : P.coeff a = 0
  · rw [ha, if_neg]
    intro e
    rw [← e, ← hlam, h.monic] at ha
    exact one_ne_zero ha
  · obtain ⟨hnn, hle, hsum⟩ := h.triangular a ha
    have hb : ∀ j, a j ≤ 1 := fun j => by
      simpa [partialSum, twoBoxColumn_lens.1] using hle {j}
    rw [Fin.sum_univ_two, show partialSum twoBoxColumn (1 + 1) = 2 by
      simp [partialSum, Finset.sum_range_succ, twoBoxColumn_lens.1,
        twoBoxColumn_lens.2.1]] at hsum
    obtain rfl : a = fun _ => 1 := funext fun j => by
      have := hb 0; have := hb 1; fin_cases j <;> simp <;> omega
    rw [if_pos rfl, ← hlam, h.monic]

end Column

/-- **No polynomial superpolynomial for the trefoil and `ω_2`.**  There is no `HD` in `ℤ[q, t, a]`
with constant term `1` that gives, up to monomials in `q^(1/2)` and `t^(1/2)`, the DAHA-Jones
values of the column `(3, 2)` at `a = -t^N` in every rank. -/
theorem not_exists_polynomial_superpolynomial
    {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) :
    ¬ ∃ HD : MvPolynomial (Fin 3) ℤ, coeff 0 HD = 1 ∧
      ∀ n, twoBoxColumn.colLen 0 ≤ n + 1 →
        ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v twoBoxColumn P →
          ∃ c d : ℤ, ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = 3 → (modularImage g).1 1 0 = 2 →
              (evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) /
        evalRho v P) =
                ((r ^ c * v ^ d : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
                    FractionRing (MvPolynomial (Fin 2) ℚ)) *
                  eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
                    ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
                      (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
                      -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (n + 1)] HD := by
  rintro ⟨HD, h0, h⟩
  obtain ⟨D, -⟩ := exists_integral_macdonaldData (independentParameters_sq_variables hr hv)
  have hlen : twoBoxColumn.colLen 0 = 2 := twoBoxColumn_lens.2.2.2
  have hg0 : (modularImage trefoilWord).1 0 0 = 3 ∧ (modularImage trefoilWord).1 1 0 = 2 := by
    rw [modularImage_trefoilWord]; exact ⟨rfl, rfl⟩
  set S : ℕ → MvPolynomial (Fin 2) ℤ := fun m =>
    aeval ![X 0, X 1, -(X 1 : MvPolynomial (Fin 2) ℤ) ^ m] HD with hS
  have hS0 : ∀ m, coeff 0 (S (m + 1)) = 1 := fun m => by
    rw [← constantCoeff_eq, hS]
    refine Eq.trans ?_ h0
    rw [← constantCoeff_eq]
    refine RingHom.congr_fun (f := constantCoeff.comp (aeval
      ![X 0, X 1, -(X 1 : MvPolynomial (Fin 2) ℤ) ^ (m + 1)]).toRingHom) (g := constantCoeff) ?_ HD
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
    fin_cases i <;> simp
  have hSe : ∀ m, eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
      ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ m] HD =
      eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
        ![((r ^ 2 : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)),
          (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2] (S m) := fun m => by
    refine RingHom.congr_fun
      (f := eval₂Hom (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ))) _)
      (g := (eval₂Hom (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ))) _).comp
      (aeval ![X 0, X 1, -(X 1 : MvPolynomial (Fin 2) ℤ) ^ m]).toRingHom) ?_ HD
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
    fin_cases i <;> simp
  have h2 : S 2 = 1 := by
    have hP := D.isMacdonald twoBoxColumn 1 (by omega)
    obtain ⟨c, d, hg⟩ := h 1 (by omega) _ hP
    have e := hg trefoilWord hg0.1 hg0.2
    rw [eq_of_isMacdonaldPolynomial_column_two hP, jonesValue_column_two_variables, hSe] at e
    exact (monomial_factor_unique hr hv two_pos (a := c) (b := d) (a' := -12) (b' := 0) (hS0 1)
      (by simp) (by rw [← e]; simp)).2.2
  have h3 : S 3 = 1 + X 0 * X 1 - X 0 * X 1 ^ 3 := by
    have hP := D.isMacdonald twoBoxColumn 2 (by omega)
    obtain ⟨c, d, hg⟩ := h 2 (by omega) _ hP
    have e := hg trefoilWord hg0.1 hg0.2
    have hs : evalRho v (variableSum (FractionRing (MvPolynomial (Fin 2) ℚ)) 2) ≠ 0 := by
      have := sum_sq_pow_ne_zero hv 2
      intro h0
      refine this ?_
      simp [variableSum, evalRho, mon, rhoScalar, eps, Fin.sum_univ_three] at h0 ⊢
      field_simp at h0
      linear_combination h0
    rw [eq_of_isMacdonaldPolynomial_column_three hP,
      jonesValue_column_three_variables (sq_ne_one hv) hs, hSe] at e
    refine (monomial_factor_unique hr hv two_pos (a := c) (b := d) (a' := -12) (b' := -8) (hS0 2)
      ?_ ?_).2.2
    · simp [← constantCoeff_eq]
    · rw [← e]; simp
  set ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] DualNumber ℤ := aeval ![1, DualNumber.eps]
  have hψ : ψ (S 2) = ψ (S 3) := by
    rw [hS]
    simp only [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [ψ, pow_succ]
  rw [h2, h3] at hψ
  have := congrArg TrivSqZeroExt.snd hψ
  simp [ψ, pow_succ] at this

end DAHA.TypeA
