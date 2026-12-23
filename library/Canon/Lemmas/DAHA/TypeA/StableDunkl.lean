/-
Stabilisation in the rank of the evaluations of positive words in `X_1` and `Y_1`.
-/
import Canon.DAHA.TypeA.PrincipalEvaluation
import Canon.Lemmas.DAHA.TypeA.StableSeries
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Bool.Count

/-!
# The stable space

The operator `v^n π (T_1 ⋯ T_n)⁻¹` acts on the polynomials in `X_1` and in the symmetric
coefficients `h_l` of `∏ (1 - t X_j z) / (1 - X_j z)` by formulas without `n`.

## Main definitions

* `DAHA.TypeA.StableRing`: polynomials in `x` and `h_1, h_2, …` with coefficients in `ℤ[q, t]`.
* `DAHA.TypeA.stableY`: the operator of `Y_1` on the stable space.
* `DAHA.TypeA.stableValue`: the value at `x = 1`, `h_l = 1 - a`.
* `DAHA.TypeA.stableWord`: the stable value of a word.

## Main results

* `DAHA.TypeA.evaluation_letterProd`: evaluations of positive words in `X_1`, `Y_1` that end in
  `X_1`, as values of a polynomial in `q`, `t`, `a` at `a = t^N`.
* `DAHA.TypeA.constantCoeff_stableWord`: that polynomial has constant term `1`.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

/-- The polynomials in `x` and `h_1, h_2, …` with coefficients in `ℤ[q, t]`. -/
abbrev StableRing : Type := Polynomial (MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ))

/-- A coefficient as an element of the stable space. -/
def stableCoef : MvPolynomial (Fin 2) ℤ →+* StableRing := Polynomial.C.comp MvPolynomial.C

/-- The series `1 + h_1 z + h_2 z² + ⋯`. -/
def stableSeries : (MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ))⟦X⟧ :=
  PowerSeries.mk fun l => if l = 0 then 1 else MvPolynomial.X (l - 1)

/-- The image of the series of the `h_l` under `π` with `e = q`. -/
def shiftedSeries : StableRing⟦X⟧ :=
  rescale (stableCoef (MvPolynomial.X 0)) (PowerSeries.map Polynomial.C stableSeries) *
    ratioSeries (stableCoef (MvPolynomial.X 1)) Polynomial.X *
      ratioInvSeries (stableCoef (MvPolynomial.X 1))
        (stableCoef (MvPolynomial.X 0) * Polynomial.X)

/-- The substitution of `π` in the `h_l`. -/
def stableShift : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ) →+* StableRing :=
  MvPolynomial.eval₂Hom stableCoef fun l => coeff (l + 1) shiftedSeries

/-- The series whose coefficients are the images of the powers of `x`. -/
def blockSeries : StableRing⟦X⟧ :=
  shiftedSeries * geomSeries (stableCoef (MvPolynomial.X 1) * Polynomial.X)

/-- The operator `v^n π (T_1 ⋯ T_n)⁻¹` on the stable space. -/
def stableY (f : StableRing) : StableRing :=
  f.sum fun i p => coeff i blockSeries * stableShift p

/-- The operator on the stable space is additive. -/
theorem stableY_add (f g : StableRing) : stableY (f + g) = stableY f + stableY g :=
  Polynomial.sum_add_index f g _ (fun _ => by simp) fun _ _ _ => by rw [map_add, mul_add]

/-- The operator on a monomial. -/
theorem stableY_monomial (i : ℕ) (p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ)) :
    stableY (Polynomial.monomial i p) = coeff i blockSeries * stableShift p :=
  Polynomial.sum_monomial_index p _ (by simp)

/-- The element of the stable space of a word: `true` is `X_1` and `false` is `Y_1`. -/
def stableRun : List Bool → StableRing
  | [] => 1
  | true :: w => Polynomial.X * stableRun w
  | false :: w => stableY (stableRun w)

/-- The number of pairs of a letter `Y_1` and a later letter `X_1` in a word. -/
def pairCount : List Bool → ℕ
  | [] => 0
  | true :: w => pairCount w
  | false :: w => w.count true + pairCount w

/-- The product of a word in two elements. -/
def letterProd {M : Type*} [Monoid M] (a b : M) (w : List Bool) : M :=
  (w.map fun l => if l then a else b).prod

/-- The value at `x = 1` and `h_l = 1 - a`, in `ℤ[q, t, a]`. -/
def stableValue : StableRing →+* MvPolynomial (Fin 3) ℤ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (Int.castRingHom _) ![MvPolynomial.X 0, MvPolynomial.X 1])
      fun _ => 1 - MvPolynomial.X 2) 1

/-- The stable value of a word. -/
def stableWord (w : List Bool) : MvPolynomial (Fin 3) ℤ := stableValue (stableRun w)

/-- The first two coefficients of a geometric series and of the rescaled series of the `h_l`. -/
theorem stableSeries_coeff_le_one (y : StableRing) :
    (PowerSeries.constantCoeff (geomSeries y) = 1 ∧ PowerSeries.coeff 1 (geomSeries y) = y) ∧
      PowerSeries.constantCoeff (PowerSeries.rescale y
          (PowerSeries.map Polynomial.C stableSeries)) = 1 ∧
        PowerSeries.coeff 1 (PowerSeries.rescale y
          (PowerSeries.map Polynomial.C stableSeries)) =
          y * Polynomial.C (MvPolynomial.X 0) := by
  refine ⟨?_, ?_⟩
  · simp only [geomSeries, PowerSeries.constantCoeff_mk, PowerSeries.coeff_mk]
    exact ⟨pow_zero y, pow_one y⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp [stableSeries, -PowerSeries.coeff_zero_eq_constantCoeff]

/-- The operator of `Y_1` fixes the constant `1` of the stable space. -/
theorem stableY_one : stableY 1 = 1 := by
  rw [show (1 : StableRing) = Polynomial.monomial 0 1 by simp, stableY_monomial, map_one,
    mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
  simp [blockSeries, shiftedSeries, ratioSeries, ratioInvSeries, (stableSeries_coeff_le_one _).1.1,
    (stableSeries_coeff_le_one _).2.1]
  norm_num

/-- The stable value of a word without the letter `X_1` is `1`. -/
theorem stableWord_eq_one {w : List Bool} (hw : w.count true = 0) : stableWord w = 1 := by
  suffices h : stableRun w = 1 by rw [stableWord, h, map_one]
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | true => simp at hw
    | false => rw [stableRun, ih (by simpa using hw), stableY_one]

/-- The stable value of a word has constant term `1`. -/
theorem constantCoeff_stableWord (w : List Bool) :
    MvPolynomial.constantCoeff (stableWord w) = 1 := by
  set θ : StableRing →+* Polynomial (MvPolynomial ℕ ℤ) :=
    Polynomial.mapRingHom (MvPolynomial.map MvPolynomial.constantCoeff)
  set g : MvPolynomial ℕ ℤ →+* Polynomial (MvPolynomial ℕ ℤ) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun l => θ (coeff (l + 1) shiftedSeries)
  have hc : ∀ r, θ (stableCoef r) = Polynomial.C (MvPolynomial.C
      (MvPolynomial.constantCoeff r)) := fun r => by simp [θ, stableCoef]
  have hsub : θ.comp stableShift = g.comp (MvPolynomial.map MvPolynomial.constantCoeff) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun l => by simp [stableShift, g]
    simp [stableShift, g, hc]
    rw [← MvPolynomial.coe_eval₂Hom, map_intCast]
  have hblock : PowerSeries.map θ blockSeries = geomSeries (Polynomial.X) := by
    have h1 : PowerSeries.map θ
        (rescale (stableCoef (MvPolynomial.X 0)) (PowerSeries.map Polynomial.C stableSeries)) =
          1 := by
      ext l : 1
      rw [coeff_map, coeff_rescale, map_mul, map_pow, hc]
      cases l <;> simp [stableSeries, θ]
    rw [blockSeries, shiftedSeries, map_mul, map_mul, map_mul, h1,
      map_ratioSeries (A := StableRing) θ, map_ratioInvSeries (A := StableRing) θ,
      map_geomSeries (A := StableRing) θ, map_mul, map_mul, hc, hc]
    have h0 : geomSeries (0 : Polynomial (MvPolynomial ℕ ℤ)) = 1 := by
      ext l : 1; cases l <;> simp [geomSeries]
    simp [ratioSeries, ratioInvSeries, θ, h0]
  have hY : ∀ f, θ (stableY f) = Polynomial.eval₂RingHom g Polynomial.X (θ f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [stableY_add, map_add, map_add, map_add, ha, hb]
    | monomial i p =>
      rw [stableY_monomial, map_mul, ← coeff_map, hblock, coeff_geomSeries,
        show θ (stableShift p) = g (MvPolynomial.map MvPolynomial.constantCoeff p) from
          RingHom.congr_fun hsub p]
      simp [θ, mul_comm]
  have hrun : ∀ w, θ (stableRun w) = Polynomial.X ^ w.count true := fun w => by
    induction w with
    | nil => simp [stableRun]
    | cons l w ih =>
      cases l with
      | true => simp [stableRun, ih, pow_succ', show θ Polynomial.X = Polynomial.X by simp [θ]]
      | false => simp [stableRun, hY, ih]
  have hfac : MvPolynomial.constantCoeff.comp stableValue =
      (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (RingHom.id ℤ) fun _ => 1) 1).comp θ := by
    refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext
      (fun r => ?_) fun i => ?_) fun l => ?_) ?_
    · simp [stableValue, θ]
    · fin_cases i <;> simp [stableValue, θ]
    · simp [stableValue, θ]
    · simp [stableValue, θ]
  refine (RingHom.congr_fun hfac (stableRun w)).trans ?_
  rw [RingHom.comp_apply, hrun]
  simp

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The product `∏_j (1 - t X_j z) / (1 - X_j z)`, with `t = v²`. -/
def symmetricSeries (n : ℕ) (v : Kˣ) : (Laurent K n)⟦X⟧ :=
  ∏ j : Fin (n + 1), ratioSeries (algebraMap K _ ((v : K) ^ 2)) (mon (eps j))

/-- The stable space in `N = n + 1` variables. -/
def realize (n : ℕ) (q v : Kˣ) : StableRing →+* Laurent K n :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (Int.castRingHom _)
        ![algebraMap K _ (q : K), algebraMap K _ ((v : K) ^ 2)])
      fun l => coeff (l + 1) (symmetricSeries n v))
    (laurentVar K n 0)

/-- The coefficients of the stable space in `N` variables. -/
theorem realize_coef (n : ℕ) (q v : Kˣ) :
    realize n q v (stableCoef (MvPolynomial.X 0)) = algebraMap K _ (q : K) ∧
      realize n q v (stableCoef (MvPolynomial.X 1)) = algebraMap K _ ((v : K) ^ 2) ∧
      realize n q v Polynomial.X = laurentVar K n 0 := by
  simp [realize, stableCoef]

/-- The series of the `h_l` in `N` variables. -/
theorem map_realize_stableSeries (n : ℕ) (q v : Kˣ) :
    PowerSeries.map (realize n q v) (PowerSeries.map Polynomial.C stableSeries) =
      symmetricSeries n v := by
  ext l : 1
  cases l with
  | zero =>
    simp [stableSeries, coeff_zero_eq_constantCoeff, symmetricSeries, map_prod, ratioSeries,
      geomSeries]
  | succ l => simp [stableSeries, realize]

/-- The image of a coefficient of the stable space is symmetric. -/
theorem simpleSwap_realize_C (i : Fin n) (p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ)) :
    simpleSwap i (realize n q v (Polynomial.C p)) = realize n q v (Polynomial.C p) := by
  refine RingHom.congr_fun (f := ((simpleSwap (K := K) i).toRingEquiv.toRingHom.comp
    ((realize n q v).comp Polynomial.C))) (g := (realize n q v).comp Polynomial.C) ?_ p
  refine MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => by simp [realize])
    fun j => ?_) fun l => ?_
  · fin_cases j <;> simp [realize] <;> exact (simpleSwap i).commutes _
  · show simpleSwap i (realize n q v (Polynomial.C (MvPolynomial.X l))) = _
    simp only [realize, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    refine ((PowerSeries.coeff_map (simpleSwap (K := K) i).toRingEquiv.toRingHom _ _).symm).trans ?_
    congr 1
    rw [symmetricSeries, map_prod,
      ← Equiv.prod_comp (Equiv.swap i.castSucc i.succ) fun j => ratioSeries _ (mon (eps j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_ratioSeries]
    congr 1
    · exact (simpleSwap i).commutes _
    · exact (simpleSwap_mon i _).trans (congrArg mon (swapExponent_eps i j))

/-- The shift with `e = q` on the series of the `h_l`. -/
theorem map_shift_symmetricSeries (n : ℕ) (q v : Kˣ) :
    PowerSeries.map (scaledShift (n := n) q q).toRingEquiv.toRingHom (symmetricSeries n v) =
      PowerSeries.map (realize n q v) shiftedSeries := by
  obtain ⟨hq, ht, hx⟩ := realize_coef n q v
  have hr : ∀ (a : StableRing) (φ : StableRing⟦X⟧), PowerSeries.map (realize n q v) (rescale a φ) =
      rescale (realize n q v a) (PowerSeries.map (realize n q v) φ) := fun a φ => by
    ext l : 1; simp [coeff_rescale]
  rw [shiftedSeries, map_mul, map_mul, hr, map_realize_stableSeries,
    map_ratioSeries (A := StableRing), map_ratioInvSeries (A := StableRing), map_mul, hq, ht,
    hx, symmetricSeries, map_prod, map_prod]
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  set Q : Laurent K n := algebraMap K _ (q : K)
  have hs : ∀ j : Fin (n + 1), PowerSeries.map (scaledShift (n := n) q q).toRingEquiv.toRingHom
      (ratioSeries t (mon (eps j))) =
      ratioSeries t (if j = Fin.last n then laurentVar K n 0
        else Q * mon (eps (finRotate (n + 1) j))) := fun j => by
    rw [map_ratioSeries]
    congr 1
    · exact (scaledShift q q).commutes _
    · show scaledShift q q (mon (eps j)) = _
      rw [shift_mon, rotate_eps, shiftScalar_eps]
      split_ifs with h
      · subst h
        rw [mul_inv_cancel, Units.val_one, one_smul, finRotate_last]
        exact (laurentVar_val (0 : Fin (n + 1))).symm
      · exact Algebra.smul_def _ _
  rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun j _ => hs j.castSucc, hs,
    if_pos rfl, Finset.prod_congr rfl fun j _ => rescale_ratioSeries Q t _,
    Fin.prod_univ_succ]
  have hprod : (∏ j : Fin n, ratioSeries t (if j.castSucc = Fin.last n then laurentVar K n 0
      else Q * mon (eps (finRotate (n + 1) j.castSucc)))) =
      ∏ j : Fin n, ratioSeries t (Q * mon (eps j.succ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg (Fin.castSucc_lt_last j).ne]
    congr 4
    apply Fin.ext
    rw [coe_finRotate, if_neg (Fin.castSucc_lt_last j).ne]
    rfl
  rw [hprod, show (mon (eps 0) : Laurent K n) = laurentVar K n 0 from
    (laurentVar_val (0 : Fin (n + 1))).symm]
  linear_combination -(∏ j : Fin n, ratioSeries t (Q * mon (eps j.succ))) *
    ratioSeries t (laurentVar K n 0) * ratioSeries_mul_inv t (Q * laurentVar K n 0)

/-- The shift with `e = q` carries the series of the powers of `X_1` to that of the stable
operator. -/
theorem shift_blockSeries (n : ℕ) (q v : Kˣ) (i : ℕ) :
    scaledShift q q (coeff i ((∏ j ∈ Finset.range n,
        ratioSeries (algebraMap K (Laurent K n) ((v : K) ^ 2)) (laurentVar K n j)) *
      geomSeries (laurentVar K n n))) = realize n q v (coeff i blockSeries) := by
  obtain ⟨-, ht, hx⟩ := realize_coef n q v
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  have hlast : laurentVar K n n = mon (eps (Fin.last n)) := laurentVar_val (Fin.last n)
  have hH : (∏ j ∈ Finset.range n, ratioSeries t (laurentVar K n j)) *
      geomSeries (laurentVar K n n) =
        symmetricSeries n v * geomSeries (t * laurentVar K n n) := by
    rw [symmetricSeries, Fin.prod_univ_castSucc, mul_assoc, hlast, ratioSeries_mul_geomSeries,
      ← Fin.prod_univ_eq_prod_range,
      Finset.prod_congr rfl fun (j : Fin n) _ =>
        show ratioSeries t (laurentVar K n j) = ratioSeries t (mon (eps j.castSucc)) from
          congrArg _ (laurentVar_val j.castSucc)]
  have hshift : scaledShift q q (t * laurentVar K n n) = t * laurentVar K n 0 := by
    rw [map_mul (scaledShift (n := n) q q), hlast, shift_mon, rotate_eps, shiftScalar_eps, if_pos rfl,
      mul_inv_cancel, Units.val_one, one_smul, finRotate_last]
    exact congrArg₂ (· * ·) ((scaledShift q q).commutes _) (laurentVar_val (0 : Fin (n + 1))).symm
  rw [hH]
  refine (PowerSeries.coeff_map (scaledShift (n := n) q q).toRingEquiv.toRingHom i _).symm.trans ?_
  refine Eq.trans ?_ (PowerSeries.coeff_map (realize n q v) i blockSeries)
  refine congrArg (coeff i) ?_
  rw [blockSeries, map_mul, map_mul, map_shift_symmetricSeries, map_geomSeries,
    map_geomSeries (A := StableRing), map_mul (realize n q v), ht, hx]
  exact congrArg (fun y => _ * geomSeries y) hshift

/-- The shift with `e = q` on the coefficients of the stable space. -/
theorem shift_realize_C (n : ℕ) (q v : Kˣ) (p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ)) :
    scaledShift q q (realize n q v (Polynomial.C p)) = realize n q v (stableShift p) := by
  refine RingHom.congr_fun (f := ((scaledShift (n := n) q q).toRingEquiv.toRingHom.comp
    ((realize n q v).comp Polynomial.C))) (g := (realize n q v).comp stableShift) ?_ p
  refine MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => by
    simp [realize, stableShift, stableCoef]) fun j => ?_) fun l => ?_
  · fin_cases j <;> simp [realize, stableShift, stableCoef] <;> exact (scaledShift q q).commutes _
  · have h := congrArg (coeff (l + 1)) (map_shift_symmetricSeries n q v)
    rw [coeff_map, coeff_map] at h
    simp only [RingHom.comp_apply, stableShift, MvPolynomial.eval₂Hom_X', ← h]
    simp [realize]

/-- The operator of the stable space is `v^n π (T_1 ⋯ T_n)⁻¹` with `e = q` in `N` variables. -/
theorem realize_stableY (n : ℕ) (q v : Kˣ) (f : StableRing) :
    ((v ^ n : Kˣ) : K) • scaledShift q q
        (((Words.up (heckeUnit (n := n) v) n)⁻¹).val (realize n q v f)) =
      realize n q v (stableY f) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [stableY_add, map_add, map_add, map_add, smul_add, ha, hb, map_add]
  | monomial i p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (realize n q v), map_pow,
      (realize_coef n q v).2.2, upInv_mul v le_rfl (fun j => simpleSwap_realize_C j p),
      ← map_smul, ← mul_smul_comm, smul_upInv_apply_pow v le_rfl, map_mul (scaledShift (n := n) q q),
      Polynomial.C_mul_X_pow_eq_monomial, stableY_monomial, map_mul (realize n q v),
      shift_blockSeries, shift_realize_C, mul_comm]

/-- The word of the stable space and the polynomial representation. -/
theorem polynomialRep_letterProd (n : ℕ) (q e v : Kˣ) (w : List Bool) :
    scaledRep n q e v (letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
        ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) w) 1 =
        ((((e * q⁻¹) ^ pairCount w * (v ^ (n * w.count false))⁻¹ : Kˣ)) : K) •
          realize n q v (stableRun w) ∧
      realize n q v (stableRun w) ∈ degreePart K n (w.count true) := by
  obtain ⟨hux, hup, hut⟩ := polynomialRep_units n q e v
  induction w with
  | nil =>
    refine ⟨by simp [letterProd, stableRun, pairCount], ?_⟩
    rw [stableRun, map_one, ← mon_zero]
    exact mon_mem_degreePart (by simp)
  | cons l w ih =>
    obtain ⟨ih, hd⟩ := ih
    cases l with
    | true =>
      have hX : realize n q v (stableRun (true :: w)) =
          mon (eps 0) * realize n q v (stableRun w) := by
        rw [stableRun, map_mul, (realize_coef n q v).2.2]
        rw [← laurentVar_val]
        rfl
      refine ⟨?_, ?_⟩
      · rw [letterProd, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, if_pos rfl,
          ← letterProd, ih, map_smul,
          show scaledRep n q e v ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
              (realize n q v (stableRun w)) = mon (eps 0) * realize n q v (stableRun w) from
            LinearMap.congr_fun (congrArg Units.val hux) _, hX]
        simp [pairCount]
      · rw [hX]
        convert mon_mul_mem_degreePart (eps 0) hd using 2
        simp [eps, add_comm]
    | false =>
      set F := realize n q v (stableRun w)
      have hB : ∀ f : Laurent K n, scaledRep n q e v
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) f =
          scaledShift q e (((Words.up (heckeUnit (n := n) v) n)⁻¹).val f) := fun f => by
        have h : Units.map ((scaledRep n q e v) : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
            (piUnit * (Words.up tUnit n)⁻¹) =
              shiftUnit q e * (Words.up (heckeUnit (n := n) v) n)⁻¹ := by
          rw [map_mul, map_inv, Words.map_up, hup]
          exact congrArg (fun g => shiftUnit q e * (Words.up g n)⁻¹) (funext hut)
        exact LinearMap.congr_fun (congrArg Units.val h) f
      have hU := upInv_mem_degreePart v (le_refl n) hd
      have hY := realize_stableY n q v (stableRun w)
      refine ⟨?_, ?_⟩
      · rw [letterProd, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
          if_neg (by decide), ← letterProd, ih, map_smul, hB, shift_eq_smul q e hU, stableRun,
          ← hY, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
        congr 2
        simp [pairCount, pow_add, mul_add, zpow_natCast, mul_comm, mul_left_comm]
        rw [mul_assoc (v ^ n)⁻¹, mul_inv_cancel_left]
      · rw [stableRun, ← hY]
        simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, if_false, add_zero]
        exact Submodule.smul_mem _ _ (shift_mem_degreePart q q hU)

/-- A monomial has at `X_(j+1) = t^j` the value `v^(∑ 2 j a_j)`. -/
theorem evalPow_single (v : Kˣ) (a : Exponent n) (c : K) :
    evalPow v (AddMonoidAlgebra.single a c : Laurent K n) =
      c * ((v ^ (∑ j : Fin (n + 1), 2 * (j : ℤ) * a j) : Kˣ) : K) := by
  simp only [evalPow, evalRho, mon, AlgHom.comp_apply, AddMonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, rhoScalar, map_smul, smul_eq_mul, ← zpow_add,
    ← Units.val_mul, one_mul]
  congr 3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- On a degree part the evaluation is a multiple of that at `X_(j+1) = t^j`. -/
theorem evalRho_eq_smul_evalPow (v : Kˣ) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) :
    evalRho v f = ((v ^ (-((n : ℤ) * d)) : Kˣ) : K) * evalPow v f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    simp only [mon, evalPow_single, one_mul]
    simp only [evalRho, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, rhoScalar, ← Units.val_mul, ← zpow_add]
    congr 2
    rw [← ha, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The value of the stable space at `X_(j+1) = t^j`. -/
theorem evalPow_realize (n : ℕ) (q v : Kˣ) (f : StableRing) :
    evalPow v (realize n q v f) =
      MvPolynomial.eval₂ (Int.castRingHom K) ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)]
        (stableValue f) := by
  have hvar : ∀ j : Fin (n + 1), evalPow v (mon (eps j) : Laurent K n) = ((v : K) ^ 2) ^ (j : ℕ) :=
    fun j => by
      simp [evalPow_single, mon, eps, Pi.single_apply, mul_comm, ← pow_mul, zpow_mul]
  have hprod : ∀ (t : K) (N : ℕ), (∏ j ∈ Finset.range N, ratioSeries t (t ^ j)) =
      (1 - PowerSeries.C (t ^ N) * PowerSeries.X) * geomSeries 1 := by
    intro t N
    induction N with
    | zero => simpa using (one_sub_mul_geomSeries (1 : K)).symm
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, ratioSeries, mul_comm t, ← pow_succ]
      linear_combination ((1 - PowerSeries.C (t ^ (N + 1)) * PowerSeries.X) * geomSeries 1) *
        one_sub_mul_geomSeries (t ^ N)
  refine RingHom.congr_fun (f := (evalPow (n := n) v).toRingHom.comp (realize n q v))
    (g := (MvPolynomial.eval₂Hom (Int.castRingHom K)
      ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)]).comp stableValue) ?_ f
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext
    (fun r => by simp [realize, stableValue]) fun i => ?_) fun l => ?_) ?_
  · fin_cases i <;> simp [realize, stableValue] <;> exact (evalPow v).commutes _
  · simp only [RingHom.comp_apply, realize, stableValue, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, MvPolynomial.eval₂Hom_X', map_sub, map_one]
    rw [← coeff_map, symmetricSeries, map_prod]
    rw [Finset.prod_congr rfl fun j _ => map_ratioSeries (evalPow (n := n) v).toRingHom _ _]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, hvar,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [Fin.prod_univ_eq_prod_range fun j => ratioSeries ((v : K) ^ 2) (((v : K) ^ 2) ^ j), hprod,
      coeff_succ_one_sub_mul, coeff_geomSeries, coeff_geomSeries]
    simp
  · simp only [RingHom.comp_apply, realize, stableValue, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, map_one]
    rw [← Fin.val_zero (n + 1), laurentVar_val]
    simp [hvar]

/-- A positive word in `X_1`, `Y_1` that ends in `X_1` is a multiple of `X_1` times the word in
`X_1` and `π (T_1 ⋯ T_n)⁻¹`. -/
theorem letterProd_append_true (n : ℕ) (q e v : Kˣ) (w : List Bool) :
    letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
        ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (w ++ [true]) =
      ((((e * q⁻¹ : Kˣ) : K)) ^ w.count false) •
        (((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) *
          letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
            ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) w) := by
  set X : ScaledAlgebra n q e v := ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set Y : ScaledAlgebra n q e v := ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set B : ScaledAlgebra n q e v :=
    ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set z : Kˣ := e * q⁻¹
  have hyx : Y * X = (z : K) • (X * B) := by
    have h : (y 0 : (ScaledAlgebra n q e v)ˣ) * xUnit =
        scalar _ z * (xUnit * (piUnit * (Words.up tUnit n)⁻¹)) := by
      rw [← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact (rels (n := n) (q := q) (e := e) (v := v)).y_x_up
    rw [Algebra.smul_def]
    exact congrArg Units.val h
  induction w with
  | nil => simp [letterProd]
  | cons l w ih =>
    rw [List.cons_append, letterProd, List.map_cons, List.prod_cons, ← letterProd, ih,
      mul_smul_comm]
    cases l with
    | true => simp [letterProd]
    | false =>
      rw [if_neg (by decide), ← mul_assoc, hyx, smul_mul_assoc, smul_smul]
      simp [letterProd, pow_succ, mul_assoc]

/-- The evaluation of a word in `X_1` and `Y_1` followed by `X_1`. -/
theorem evaluation_letterProd (n : ℕ) (q e v : Kˣ) (w : List Bool) :
    scaledEvaluation n q e v (letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
        ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (w ++ [true])) =
      (((e * q⁻¹) ^ (pairCount w + w.count false) *
          v ^ (-((n : ℤ) * (w.length + 1))) : Kˣ) : K) *
        MvPolynomial.eval₂ (Int.castRingHom K) ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)]
          (stableWord w) := by
  set X : ScaledAlgebra n q e v := ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set Y : ScaledAlgebra n q e v := ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set B : ScaledAlgebra n q e v :=
    ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
  set z : Kˣ := e * q⁻¹
  have hpush := letterProd_append_true n q e v w
  obtain ⟨h1, hd⟩ := polynomialRep_letterProd n q e v w
  rw [hpush, map_smul, evaluation_xUnit_mul,
    show scaledEvaluation n q e v (letterProd X B w) = evalRho v (scaledRep n q e v _ 1) from rfl,
    h1, map_smul, evalRho_eq_smul_evalPow v hd, evalPow_realize, smul_eq_mul, smul_eq_mul,
    stableWord, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have hlen : (w.length : ℤ) = w.count true + w.count false := by
    exact_mod_cast (List.count_true_add_count_false w).symm
  rw [hlen, ← zpow_natCast v (n * _), ← zpow_neg, pow_add, mul_comm (z ^ _) (z ^ _)]
  rw [show -((n : ℤ) * (w.count true + w.count false + 1)) =
    -(n : ℤ) + -((n * w.count false : ℕ) : ℤ) + -((n : ℤ) * w.count true) by push_cast; ring,
    zpow_add, zpow_add]
  simp only [z, mul_assoc]
  rw [mul_left_comm (v ^ (-(n : ℤ)))]

end DAHA.TypeA
