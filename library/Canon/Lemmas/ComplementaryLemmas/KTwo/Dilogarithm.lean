/-
Two functions on the sphere whose symbol is torsion.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Symbol
import Canon.Lemmas.StatementNotions.EynardOrantin.Parabola
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# The functions `c (1 + s ^ 2)` and `((1 + i s) / 2) ^ 3` on the sphere

In the coordinate `u = (1 + i s) / 2` the functions are `4 c u (1 - u)` and `u ^ 3`.  For
`c = ± 1 / 4` their symbol in the second K-group of the function field is torsion, since
`{1 - u, u} = 0`.

## Main definitions

* `ComplementaryLemmas.DilogarithmCurve.x`, `ComplementaryLemmas.DilogarithmCurve.ℓ`: the functions.
* `ComplementaryLemmas.DilogarithmCurve.point`: the point `s = √3`.

## Main results

* `ComplementaryLemmas.DilogarithmCurve.mem_ramification_iff`: the only ramification point is `0`.
* `ComplementaryLemmas.DilogarithmCurve.isASpectralPoint_two`,
  `ComplementaryLemmas.DilogarithmCurve.isASpectralPoint_one`: with the point `√3` marked, the curves of
  `(1 + s ^ 2) / 4 = m ^ 2` and of `-(1 + s ^ 2) / 4 = m` are A-spectral curves.
* `ComplementaryLemmas.DilogarithmCurve.not_isASpectralPoint_two`: the curve of `-(1 + s ^ 2) / 4 = m ^ 2`
  is none.
-/

noncomputable section

open Complex Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint

namespace ComplementaryLemmas.DilogarithmCurve

open Canon.Models.RiemannSphereOnePoint EynardOrantin FurtherTheory FurtherTheory.SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The function `c (1 + s ^ 2)`. -/
def x (c : ℂ) (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => c * (1 + s ^ 2)

/-- The function `((1 + i s) / 2) ^ 3`. -/
def ℓ (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => ((1 + I * s) / 2) ^ 3

/-- The functions are meromorphic. -/
theorem meromorphic (c : ℂ) (p : OnePoint ℂ) :
    MeromorphicAt (x c ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine ⟨Parabola.meromorphicAt_of (fun a => ?_) ?_ p,
    Parabola.meromorphicAt_of (fun a => ?_) ?_ p⟩
  · show MeromorphicAt (fun s : ℂ => c * (1 + s ^ 2)) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => c * (1 + s⁻¹ ^ 2)) 0
    fun_prop
  · show MeromorphicAt (fun s : ℂ => ((1 + I * s) / 2) ^ 3) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => ((1 + I * s⁻¹) / 2) ^ 3) 0
    fun_prop

/-- The differential of the logarithm of `x` does not depend on the factor. -/
theorem dlog_x {c : ℂ} (hc : c ≠ 0) : dlog (x c) = dlog (Parabola.x 2) := funext fun p => by
  have h : x c = fun p => c * Parabola.x 2 p := funext fun p => by
    induction p using OnePoint.rec with
    | infty => exact (mul_zero c).symm
    | coe s => rfl
  rw [h]
  exact logDeriv_const_mul _ _ hc

/-- They separate all but two points. -/
theorem exists_finite_injOn {c : ℂ} (hc : c ≠ 0) :
    ∃ s : Set (OnePoint ℂ), s.Finite ∧ InjOn (fun p => (x c p, ℓ p)) sᶜ := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨{∞, (((√3 : ℝ) : ℂ) : OnePoint ℂ)}, by simp, fun p hp q hq h => ?_⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hp hq
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp.1
  | coe s =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq.1
    | coe t =>
      rw [OnePoint.coe_eq_coe] at hp hq ⊢
      have h1 : c * (1 + s ^ 2) = c * (1 + t ^ 2) := congrArg Prod.fst h
      have h2 : ((1 + I * s) / 2) ^ 3 = ((1 + I * t) / 2) ^ 3 := congrArg Prod.snd h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel (mul_left_cancel₀ hc h1)) with h4 | rfl
      · exact h4
      · have h5 : t * ((t - (√3 : ℝ)) * (t + (√3 : ℝ))) = 0 := by
          linear_combination -4 * I * h2 - (3 * t + t ^ 3 * (I ^ 2 - 1)) * I_sq - t * h3
        rcases mul_eq_zero.1 h5 with h6 | h6
        · rw [h6, neg_zero]
        · rcases mul_eq_zero.1 h6 with h6 | h6
          · exact absurd (sub_eq_zero.1 h6) hq.2
          · exact absurd (neg_eq_of_add_eq_zero_right h6) hp.2

/-- The ramification point of `log x`. -/
def ramification : Finset (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}

/-- Another factor of the function and of its logarithm is a factor of the differential. -/
theorem chartCoeff_dlog_x {c : ℂ} (hc : c ≠ 0) (d : ℂ) (p : OnePoint ℂ) :
    chartCoeff (fun p => dlog (x c) p / d) p =
      fun z => 2 / d * chartCoeff (fun p => dlog (Parabola.x 2) p / 2) p z := by
  rw [dlog_x hc]
  funext z
  simp only [chartCoeff]
  ring

/-- A constant factor does not change the order. -/
theorem meromorphicOrderAt_const_mul {e : ℂ} (he : e ≠ 0) (f : ℂ → ℂ) (a : ℂ) :
    meromorphicOrderAt (fun z => e * f z) a = meromorphicOrderAt f a := by
  by_cases hf : MeromorphicAt f a
  · have h := meromorphicOrderAt_mul (.const e a) hf
    rwa [meromorphicOrderAt_const, if_neg he, zero_add] at h
  · have h : ¬ MeromorphicAt (fun z => e * f z) a := fun h => hf (by
      have h1 := (MeromorphicAt.const e⁻¹ a).mul h
      refine h1.congr (Eventually.of_forall fun z => ?_)
      exact inv_mul_cancel_left₀ he _)
    rw [meromorphicOrderAt_of_not_meromorphicAt hf, meromorphicOrderAt_of_not_meromorphicAt h]

/-- It is the zero of the differential of `(log x) / d`. -/
theorem mem_ramification_iff {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (p : OnePoint ℂ) :
    p ∈ ramification ↔ 0 < meromorphicOrderAt (chartCoeff (fun p => dlog (x c) p / d) p)
      (extChartAt 𝓘(ℂ) p p) := by
  rw [chartCoeff_dlog_x hc, meromorphicOrderAt_const_mul (div_ne_zero two_ne_zero hd),
    Parabola.pos_iff two_ne_zero, ramification, Finset.mem_singleton]
  exact (and_iff_left one_lt_two).symm

/-- There the local involution is `z ↦ -z`. -/
theorem isDeckInvolution {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) {p : OnePoint ℂ}
    (hp : p ∈ ramification) :
    IsDeckInvolution (chartCoeff (fun p => dlog (x c) p / d) p) (extChartAt 𝓘(ℂ) p p)
      fun z => -z := by
  obtain rfl := Finset.mem_singleton.1 hp
  rw [chartCoeff_dlog_x hc]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Parabola.isDeckInvolution
  refine ⟨h1, h2, h3, h4.mono fun z hz => ?_, analyticAt_const.mul h5,
    (congrArg _ h6).trans (mul_zero _), ?_⟩
  · rw [mul_assoc, hz]
  · rw [deriv_const_mul_field]
    exact mul_ne_zero (div_ne_zero two_ne_zero hd) h7

/-- There `ℓ` has neither a zero nor a pole. -/
theorem regular {p : OnePoint ℂ} (hp : p ∈ ramification) :
    AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ ℓ p ≠ 0 := by
  obtain rfl := Finset.mem_singleton.1 hp
  refine ⟨?_, by simp [ℓ]⟩
  show AnalyticAt ℂ (fun s : ℂ => ((1 + I * s) / 2) ^ 3) _
  fun_prop

/-- There the differential of `ℓ` is not zero. -/
theorem deriv_ℓ_ne_zero {p : OnePoint ℂ} (hp : p ∈ ramification) :
    deriv (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0 := by
  obtain rfl := Finset.mem_singleton.1 hp
  rw [SphereForms.extChartAt_coe]
  have h : HasDerivAt (fun s : ℂ => ((1 + I * s) / 2) ^ 3) (3 / 8 * I) 0 :=
    (((((hasDerivAt_id (0 : ℂ)).const_mul I).const_add 1).div_const 2).fun_pow 3).congr_deriv (by
      simp
      ring)
  exact h.deriv.trans_ne (by simp)

/-! ### The symbol -/

/-- The value of the coordinate `u = (1 + i s) / 2` in which `x` is `4 c u (1 - u)` and `ℓ` is
`u ^ 3`. -/
def coord (s : ℂ) : ℂ := (1 + I * s) / 2

/-- The function `x` as a polynomial in the coordinate. -/
def xPoly (e : ℂ) : Polynomial ℂ := .C e * .X * (1 - .X)

/-- The values of the two functions. -/
theorem values_eq (e s : ℂ) : ![x (e / 4) s, ℓ s] =
    fun i => Polynomial.aeval (coord s) (![xPoly e, .X ^ 3] i) := funext fun i => by
  fin_cases i
  · show e / 4 * (1 + s ^ 2) = Polynomial.aeval (coord s) (xPoly e)
    simp only [xPoly, coord, map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination e / 4 * s ^ 2 * I_sq
  · show ((1 + I * s) / 2) ^ 3 = Polynomial.aeval (coord s) (.X ^ 3)
    simp [coord]

/-- The value of a polynomial in the two functions. -/
theorem eval_eq (e s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![x (e / 4) s, ℓ s] P =
      (MvPolynomial.aeval ![xPoly e, .X ^ 3] P : Polynomial ℂ).eval (coord s) := by
  have h := MvPolynomial.comp_aeval_apply ![xPoly e, .X ^ 3] (Polynomial.aeval (coord s)) P
  rw [← values_eq] at h
  exact h.symm

/-- The coordinate determines the point. -/
theorem coord_injective : Function.Injective coord := fun s t h => by
  have h1 : (1 + I * s) / 2 = (1 + I * t) / 2 := h
  exact mul_left_cancel₀ I_ne_zero (by linear_combination 2 * h1)

/-- A polynomial vanishes if it vanishes in the two functions outside a finite set. -/
theorem aeval_eq_zero_iff (e : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.aeval ![xPoly e, .X ^ 3] P : Polynomial ℂ) = 0 ↔
      {p | MvPolynomial.eval ![x (e / 4) p, ℓ p] P ≠ 0}.Finite := by
  refine ⟨fun h => (finite_singleton ∞).subset fun p hp => ?_, fun h => ?_⟩
  · induction p using OnePoint.rec with
    | infty => rfl
    | coe s => exact absurd (by rw [eval_eq, h, Polynomial.eval_zero]) hp
  · by_contra h0
    have h1 := (h.preimage OnePoint.coe_injective.injOn).union
      ((Polynomial.finite_setOfPred_isRoot h0).preimage coord_injective.injOn)
    refine infinite_univ (h1.subset fun s _ => ?_)
    rw [mem_union, mem_preimage, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, eval_eq]
    exact (em _).symm

/-- The two functions generate the rational functions. -/
theorem isFunctionField {e : ℂ} (he : e ≠ 0) {a b : (RatFunc ℂ)ˣ}
    (ha : (a : RatFunc ℂ) = algebraMap _ _ (xPoly e)) (hb : (b : RatFunc ℂ) = RatFunc.X ^ 3) :
    IsFunctionField (x (e / 4)) ℓ a b := by
  refine ⟨?_, fun P => ?_⟩
  · set E := IntermediateField.adjoin ℂ {(a : RatFunc ℂ), (b : RatFunc ℂ)}
    have hE : (a : RatFunc ℂ) ∈ E ∧ (b : RatFunc ℂ) ∈ E :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inl rfl),
        IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩
    have h1 : (algebraMap ℂ (RatFunc ℂ) e)⁻¹ * (a : RatFunc ℂ) =
        RatFunc.X * (1 - RatFunc.X) := by
      rw [ha, xPoly, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero _).2 he)]
      simp [mul_assoc]
    have h2 : RatFunc.X * (1 - RatFunc.X) ∈ E :=
      h1 ▸ mul_mem (inv_mem (algebraMap_mem E e)) hE.1
    have h3 : (1 - RatFunc.X * (1 - RatFunc.X) : RatFunc ℂ) ≠ 0 := fun h => by
      have h4 : (1 - .X * (1 - .X) : Polynomial ℂ) = 0 := RatFunc.algebraMap_injective ℂ (by
        simpa using h)
      simpa using congrArg (Polynomial.eval 0) h4
    have h4 : (RatFunc.X : RatFunc ℂ) ∈ E := by
      have h5 : (RatFunc.X : RatFunc ℂ) =
          ((b : RatFunc ℂ) + RatFunc.X * (1 - RatFunc.X)) / (1 - RatFunc.X * (1 - RatFunc.X)) := by
        rw [eq_div_iff h3, hb]
        ring
      rw [h5]
      exact div_mem (add_mem hE.2 h2) (sub_mem (one_mem E) h2)
    rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact h4
  · rw [← aeval_eq_zero_iff]
    have h1 := MvPolynomial.comp_aeval_apply ![xPoly e, .X ^ 3]
      (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) P
    have h2 : (fun i => IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)
        (![xPoly e, .X ^ 3] i)) = ![(a : RatFunc ℂ), (b : RatFunc ℂ)] := funext fun i => by
      fin_cases i
      · exact ha.symm
      · simp [hb]
    rw [← h2, ← h1]
    exact map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)

/-- If `e ^ 2 = 1`, then the symbol of the two functions is torsion. -/
theorem exists_isOfFinAddOrder {e : ℂ} (he : e ^ 2 = 1) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (a b : Fˣ),
      IsFunctionField (x (e / 4)) ℓ a b ∧ IsOfFinAddOrder (KTwo.symbol a b) := by
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have h1 : (1 - RatFunc.X : RatFunc ℂ) ≠ 0 := fun h => by
    have h2 : (1 - .X : Polynomial ℂ) = 0 := RatFunc.algebraMap_injective ℂ (by simpa using h)
    simpa using congrArg (Polynomial.eval 0) h2
  let E : (RatFunc ℂ)ˣ := Units.mk0 (algebraMap ℂ _ e) ((map_ne_zero _).2 he0)
  let u : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let v : (RatFunc ℂ)ˣ := Units.mk0 _ h1
  have hE : E * E = 1 := Units.ext (by
    show algebraMap ℂ (RatFunc ℂ) e * algebraMap ℂ _ e = 1
    rw [← map_mul, ← sq, he, map_one])
  have hz : 2 • KTwo.symbol (E * u * v) u = 0 := by
    rw [KTwo.symbol_mul_left, KTwo.symbol_mul_left, KTwo.symbol_of_add_eq_one (a := v) (b := u)
      (sub_add_cancel _ _), add_zero, nsmul_add, KTwo.symbol_self, KTwo.two_nsmul_symbol_neg_one,
      add_zero, two_nsmul, ← KTwo.symbol_mul_left, hE, KTwo.symbol_one_left]
  refine ⟨RatFunc ℂ, inferInstance, inferInstance, E * u * v, u ^ 3, isFunctionField he0 ?_ rfl,
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, ?_⟩⟩
  · show algebraMap ℂ _ e * RatFunc.X * (1 - RatFunc.X) = algebraMap _ _ (xPoly e)
    simp [xPoly]
  · rw [pow_succ, sq, KTwo.symbol_mul_right, KTwo.symbol_mul_right, nsmul_add, nsmul_add, hz,
      add_zero, add_zero]

/-- No power of `n + 3` is a power of its product with `n + 2`. -/
theorem pow_mul_zpow_ne_one (n : ℕ) {d : ℕ} (hd : d ≠ 0) (k : ℤ) :
    (n + 3 : ℂ) ^ d * ((n + 3) * (n + 2)) ^ k ≠ 1 := fun h => by
  have h1 : (n + 3) ^ d ≠ 1 := (Nat.one_lt_pow hd (by omega)).ne'
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast] at h
    have h2 : (n + 3) ^ d * ((n + 3) * (n + 2)) ^ j = 1 := by exact_mod_cast h
    exact h1 (Nat.eq_one_of_mul_eq_one_right h2)
  · have h2 : ((n + 3) * (n + 2) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (n + 3) * (n + 2) ≠ 0)
    rw [zpow_neg, zpow_natCast, mul_inv_eq_one₀ (pow_ne_zero _ h2)] at h
    have h3 : (n + 3) ^ d = ((n + 3) * (n + 2)) ^ j := by exact_mod_cast h
    rcases j with _ | j
    · exact h1 h3
    · have h4 : n + 2 ∣ (n + 3) ^ d := h3 ▸ (dvd_mul_left _ _).trans (dvd_pow_self _ j.succ_ne_zero)
      have h5 : Nat.Coprime (n + 2) ((n + 3) ^ d) :=
        Nat.Coprime.pow_right d (Nat.coprime_self_add_right.2 (Nat.coprime_one_right (n + 2)))
      have h6 := Nat.Coprime.eq_one_of_dvd h5 h4
      omega

/-- The function `ℓ` is not a power of a root `m` of `x` up to a sign. -/
theorem infinite_ne {e : ℂ} (he : e ^ 2 = 1) {d : ℕ} (hd : d ≠ 0) (k : ℤ) :
    {p | ∃ m : ℂ, m ^ d = x (e / 4) p ∧ (ℓ p * m ^ k) ^ 2 ≠ 1}.Infinite := by
  let f (n : ℕ) : OnePoint ℂ := ((-I * (2 * n + 5) : ℂ) : OnePoint ℂ)
  have hf : Function.Injective f := fun n m h => by
    have h1 := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (OnePoint.coe_injective h)
    exact_mod_cast mul_left_cancel₀ two_ne_zero (add_right_cancel h1)
  refine infinite_of_injective_forall_mem hf fun n => ?_
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (x (e / 4) (f n)) (Nat.pos_of_ne_zero hd)
  refine ⟨m, hm, fun h => pow_mul_zpow_ne_one n (d := 6 * d) (by simp [hd]) (2 * k) ?_⟩
  have hx : x (e / 4) (f n) = -(e * ((n + 3) * (n + 2))) := by
    show e / 4 * (1 + (-I * (2 * n + 5)) ^ 2) = _
    linear_combination e / 4 * (2 * n + 5) ^ 2 * I_sq
  have hℓ : ℓ (f n) = (n + 3) ^ 3 := by
    show ((1 + I * (-I * (2 * n + 5))) / 2) ^ 3 = _
    congr 1
    linear_combination -(2 * n + 5) / 2 * I_sq
  have h1 : ((m ^ d) ^ 2) ^ k = ((m ^ k) ^ 2) ^ d := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  refine Eq.trans ?_ ((congrArg (· ^ d) h).trans (one_pow d))
  rw [zpow_mul, pow_mul, zpow_ofNat, mul_pow (ℓ _), mul_pow (ℓ _ ^ 2), ← h1, hm, hx, neg_sq,
    mul_pow e, he, one_mul, hℓ, ← pow_mul _ 3 2]

/-- The marked point. -/
def point : OnePoint ℂ := (((√3 : ℝ) : ℂ) : OnePoint ℂ)

/-- The value of `x` at the marked point. -/
theorem x_point (e : ℂ) : x (e / 4) point = e := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  show e / 4 * (1 + ((√3 : ℝ) : ℂ) ^ 2) = e
  rw [h3]
  ring

/-- The value of `ℓ` at the marked point. -/
theorem ℓ_point : ℓ point = -1 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  show ((1 + I * (√3 : ℝ)) / 2) ^ 3 = -1
  generalize ((√3 : ℝ) : ℂ) = r at *
  linear_combination (I ^ 2 * 3 + r * I ^ 3) / 8 * h3 + (9 + 3 * r * I) / 8 * I_sq

/-- For `d = 2` the curve of `(1 + s ^ 2) / 4` is an A-spectral curve. -/
theorem isASpectralPoint_two : IsASpectralPoint (x (1 / 4)) ℓ 2 point :=
  ⟨⟨1, by rw [x_point, one_pow], one_pow 2⟩, by rw [ℓ_point]; norm_num,
    infinite_ne (one_pow 2) two_ne_zero, exists_isOfFinAddOrder (one_pow 2)⟩

/-- For `d = 1` the curve of `-(1 + s ^ 2) / 4` is an A-spectral curve. -/
theorem isASpectralPoint_one : IsASpectralPoint (x (-1 / 4)) ℓ 1 point :=
  ⟨⟨-1, by rw [x_point, pow_one], by norm_num⟩, by rw [ℓ_point]; norm_num,
    infinite_ne (by norm_num) one_ne_zero, exists_isOfFinAddOrder (by norm_num)⟩

/-- For `d = 2` it is not, whatever point is marked. -/
theorem not_isASpectralPoint_two (p : OnePoint ℂ) : ¬ IsASpectralPoint (x (-1 / 4)) ℓ 2 p := by
  rintro ⟨⟨m, hm, hm'⟩, hℓ, -⟩
  rw [hm'] at hm
  induction p using OnePoint.rec with
  | infty => exact one_ne_zero hm
  | coe s =>
    have h1 : (1 : ℂ) = -1 / 4 * (1 + s ^ 2) := hm
    have h2 : (((1 + I * s) / 2) ^ 3) ^ 2 = 1 := hℓ
    have h3 : ((1 + I * s) / 2) ^ 2 = (1 + I * s) / 2 + 1 := by
      linear_combination -h1 + s ^ 2 / 4 * I_sq
    generalize (1 + I * s) / 2 = u at *
    have h4 : 8 * u + 4 = 0 := by
      linear_combination h2 - (u ^ 4 + u ^ 3 + 2 * u ^ 2 + 3 * u + 5) * h3
    exact one_ne_zero (α := ℂ) (by linear_combination (2 * u - 3) / 4 * h4 - 4 * h3)

end ComplementaryLemmas.DilogarithmCurve
