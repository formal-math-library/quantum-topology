/-
Tests for motivic Donaldson–Thomas invariants.
-/
import Canon.KnotsQuivers.DonaldsonThomas
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponentialCoeff
import Canon.Lemmas.FoamCategories.KnotsQuivers.ProductDecomposition
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Canon.Lemmas.KnotsQuivers.UniqueFamily
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for motivic Donaldson–Thomas invariants

* one vertex without loops has the single invariant `1`, one loop the single invariant `-q`;
* a vertex with `c` loops has first invariant `(-q) ^ c`: in the source's coefficients both are `1`;
* two loops have `-q ^ 5` in dimension two, two vertices joined both ways `-q` at `(1, 1)`;
* every symmetric quiver has exactly one family of invariants;
* the product decomposition of the series;
* the zero family fails, and so does any family for a matrix that is not symmetric or has a
  negative entry.
-/

noncomputable section

namespace KnotsQuivers.DonaldsonThomasSanity

open scoped LaurentPolynomial
open LaurentPolynomial (T)

/-- The operation `ψ_s` raises `q` to the power `s`. -/
theorem qAdams_X {s : ℕ} (hs : s ≠ 0) : qAdams s RatFunc.X = RatFunc.X ^ s := qAdams_ratFuncX hs

/-- The operation `ψ_1` is the identity. -/
lemma qAdams_one : qAdams 1 = RingHom.id (RatFunc ℚ) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) (Polynomial.ringHom_ext
    (fun a => ?_) ?_)
  · exact DFunLike.congr_fun (Subsingleton.elim
      (((qAdams 1).comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
      ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp Polynomial.C)) a
  · simpa using qAdams_X one_ne_zero

/-- The denominator is not zero. -/
lemma qdiff_ne_zero : (RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X ≠ 0 := fun h0 =>
  ratFuncX_pow_ne_one two_ne_zero (by
    linear_combination (-(RatFunc.X : RatFunc ℚ)) * h0 +
      mul_inv_cancel₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0))

/-- The same for the invariants. -/
theorem dt_iff {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (Ω : (σ →₀ ℕ) → ℤ[T;T⁻¹]) :
    IsMotivicDT C Ω ↔ C.IsSymm ∧ (∀ i j, 0 ≤ C i j) ∧ Ω 0 = 0 ∧ motivicSeries C =
      plethysticExp qAdams RatFunc.X (fun _ => qAdams_ratFuncX)
        fun d => laurentToRatFunc (Ω d) := by
  rw [IsMotivicDT, adamsExp_div algebraicIndependent_ratFuncX closure_range_ratFuncX qAdams
    (fun _ hs _ => qAdams_ratFuncX hs) RatFunc.X fun _ => qAdams_ratFuncX]

/-- A monomial goes to the power of `q`. -/
theorem laurentToRatFunc_T (n : ℤ) : laurentToRatFunc (T n) = RatFunc.X ^ n := by
  simp [laurentToRatFunc]

/-- The family that is `p` at the first dimension vector and zero elsewhere. -/
def firstOnly (p : ℤ[T;T⁻¹]) : (Unit →₀ ℕ) → ℤ[T;T⁻¹] := fun d => if d () = 1 then p else 0

/-- Its image in `ℚ(q)`. -/
lemma map_firstOnly (p : ℤ[T;T⁻¹]) : (fun d => laurentToRatFunc (firstOnly p d)) =
    degreeOneFamily (laurentToRatFunc p) := by
  funext d
  simp only [firstOnly, degreeOneFamily]
  split <;> simp

/-- One vertex and no loops: the only invariant is `1`, in dimension one. -/
theorem point : IsMotivicDT (0 : Matrix Unit Unit ℤ) (firstOnly 1) := by
  refine (dt_iff _ _).2 ⟨by simp [Matrix.IsSymm], by simp, by simp [firstOnly], ?_⟩
  rw [map_firstOnly, map_one]
  ext n
  have h := coeff_plethysticExp_degreeOne (ψ := qAdams) (q := (RatFunc.X : RatFunc ℚ))
    (c := 1) (fun _ => qAdams_ratFuncX) (fun m _ => by simp)
    (fun m hm => ratFuncX_pow_ne_one hm) RatFunc.X_ne_zero n
  refine Eq.trans ?_ h.symm
  change MvPowerSeries.coeff (Finsupp.single () n) (motivicSeries _) = _
  rw [coeff_motivicSeries]
  simp [quadraticForm, qPochhammerSelf, ← pow_mul]
  ring

/-- One loop: the only invariant is `-q`, in dimension one, so `Ω_{1,1} = 1`. -/
theorem loop : IsMotivicDT (1 : Matrix Unit Unit ℤ) (firstOnly (-T 1)) := by
  refine (dt_iff _ _).2 ⟨by simp [Matrix.IsSymm],
    fun _ _ => by simp, by simp [firstOnly], ?_⟩
  rw [map_firstOnly, map_neg, laurentToRatFunc_T, zpow_one]
  ext n
  have h := coeff_plethysticExp_degreeOne_neg (ψ := qAdams) (q := (RatFunc.X : RatFunc ℚ))
    (c := RatFunc.X) (fun _ => qAdams_ratFuncX) (fun _ => qAdams_ratFuncX)
    (fun m hm => ratFuncX_pow_ne_one hm) RatFunc.X_ne_zero n
  refine Eq.trans ?_ h.symm
  change MvPowerSeries.coeff (Finsupp.single () n) (motivicSeries _) = _
  rw [coeff_motivicSeries]
  simp only [quadraticForm, qPochhammerSelf,
    Finset.univ_unique, Finset.prod_singleton, Matrix.one_mulVec, dotProduct,
    Finset.sum_singleton, PUnit.default_eq_unit, Finsupp.single_eq_same]
  rw [← Nat.cast_mul, zpow_natCast, div_mul_eq_mul_div]
  congr 1
  rcases n with _ | m
  · simp
  · rw [show (m + 1) * (m + 1) = (m + 1) + (m + 1) * (m + 1 - 1) by simp; ring, pow_add,
      Even.neg_pow (show Even ((m + 1) * (m + 1 - 1)) by
        simpa [mul_comm] using Nat.even_mul_succ_self m), ← neg_mul, mul_pow]
    ring

/-- At a vertex with `c` loops the first invariant is `(-q) ^ c`, so `Ω_{d,c} = 1`. -/
theorem first_invariant {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ)
    (Ω : (σ →₀ ℕ) → ℤ[T;T⁻¹]) (h : IsMotivicDT C Ω) (i : σ) :
    laurentToRatFunc (Ω (Finsupp.single i 1)) = (-RatFunc.X : RatFunc ℚ) ^ C i i := by
  classical
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) ((dt_iff C Ω).1 h).2.2.2
  rw [plethysticExp, PowerSeries.coeff_subst
    (hasSubst_plethysticSum qAdams (RatFunc.X : RatFunc ℚ) _), finsum_eq_single _ 1] at hc
  · rw [coeff_motivicSeries] at hc
    simp only [MvPowerSeries.coeff_apply, plethysticSum, pow_one,
      Finsupp.degree_single, Finset.Icc_self, Finset.filter_singleton] at hc
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h2 : (1 - RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 :=
      sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one two_ne_zero))
    rw [if_pos (fun j => one_dvd _), Finset.sum_singleton, Finset.prod_eq_single i] at hc
    · simp [qPochhammerSelf, qAdams_one, quadraticForm, dotProduct, Matrix.mulVec,
        Finsupp.mapRange_single, PowerSeries.coeff_exp, Finsupp.single_apply,
        ] at hc
      field_simp at hc ⊢
      linear_combination -hc
    · intro j _ hj
      simp [qPochhammerSelf, Finsupp.single_eq_of_ne hj]
    · simp
  · intro d hd
    rcases d with _ | _ | d
    · simp [MvPowerSeries.coeff_one]
    · exact absurd rfl hd
    · rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1)
        (by simp [constantCoeff_plethysticSum]) (by simp), smul_zero]

/-- The coefficient of a motivic series in one variable. -/
lemma coeff_motivicSeries_unit (C : Matrix Unit Unit ℤ) (n : ℕ) :
    PowerSeries.coeff n (motivicSeries C : PowerSeries (RatFunc ℚ)) =
      MvPowerSeries.coeff (Finsupp.single () n) (motivicSeries C) := rfl

/-- Two loops: the invariant in dimension two is `-q ^ 5`, so `Ω_{2,5} = 1`. -/
theorem two_loops (Ω : (Unit →₀ ℕ) → ℤ[T;T⁻¹])
    (h : IsMotivicDT (2 : Matrix Unit Unit ℤ) Ω) :
    laurentToRatFunc (Ω (Finsupp.single () 2)) = -(RatFunc.X : RatFunc ℚ) ^ 5 := by
  have h1 := first_invariant _ _ h ()
  have hc := congrArg (PowerSeries.coeff 2 : PowerSeries (RatFunc ℚ) →ₗ[RatFunc ℚ] _) h.2.2.2
  replace hc := hc.trans (coeff_two_adamsExp algebraicIndependent_ratFuncX closure_range_ratFuncX
    qAdams (fun _ hs _ => qAdams_ratFuncX hs) _)
  rw [coeff_motivicSeries_unit, coeff_motivicSeries] at hc
  have hf : ∀ (f : (Unit →₀ ℕ) → RatFunc ℚ) (n : ℕ),
      PowerSeries.coeff n (f : PowerSeries (RatFunc ℚ)) = f (Finsupp.single () n) :=
    fun f n => rfl
  erw [hf, hf] at hc
  have hpos : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h22 : (2 : Matrix Unit Unit ℤ) () () = 2 := by simp [Matrix.ofNat_apply]
  rw [h22, zpow_two] at h1
  simp only [qAdams_one, RingHom.id_apply, h1, map_div₀, map_mul, map_neg, map_sub, map_inv₀,
    qAdams_ratFuncX two_ne_zero] at hc
  simp [quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec, h22,
    Finset.prod_Icc_succ_top] at hc
  have hne : ∀ n, n ≠ 0 → (1 - RatFunc.X ^ n : RatFunc ℚ) ≠ 0 := fun n hn =>
    sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one hn))
  have e2 := hne 2 two_ne_zero
  have e4 := hne 4 four_ne_zero
  generalize laurentToRatFunc (Ω (Finsupp.single () 2)) = w at hc ⊢
  generalize (RatFunc.X : RatFunc ℚ) = q at hc hpos e2 e4 ⊢
  have e22 : 1 - (q ^ 2) ^ 2 ≠ 0 := by rwa [← pow_mul]
  rw [show q⁻¹ - q = (1 - q ^ 2) / q by field_simp,
    show (q ^ 2)⁻¹ - q ^ 2 = (1 - q ^ 4) / q ^ 2 by field_simp] at hc
  field_simp at hc
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero e2) e4) ?_
  linear_combination -hc

/-- One arrow each way between two vertices: the invariant at `(1, 1)` is `-q`, so
`Ω_{(1,1),1} = 1`. -/
theorem two_vertices (Ω : (Fin 2 →₀ ℕ) → ℤ[T;T⁻¹])
    (h : IsMotivicDT !![(0 : ℤ), 1; 1, 0] Ω) :
    laurentToRatFunc (Ω (Finsupp.single 0 1 + Finsupp.single 1 1)) =
      -(RatFunc.X : RatFunc ℚ) := by
  classical
  have h0 := first_invariant _ _ h 0
  have h1 := first_invariant _ _ h 1
  simp at h0 h1
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 with hedef
  have hc := congrArg (MvPowerSeries.coeff e) ((dt_iff _ Ω).1 h).2.2.2
  set g := plethysticSum qAdams (RatFunc.X : RatFunc ℚ)
    (fun d : Fin 2 →₀ ℕ => laurentToRatFunc (Ω d)) with hg
  have hed : e.degree = 2 := by simp [hedef, Finsupp.degree_single]
  rw [plethysticExp, ← hg, PowerSeries.coeff_subst (hasSubst_plethysticSum _ _ _),
    finsum_eq_sum_of_support_subset _ (s := Finset.range 3)] at hc
  swap
  · intro d hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hd ?_
    show _ • MvPowerSeries.coeff e (g ^ d) = 0
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (f := g) (m := 1)
      (by simp [hg, constantCoeff_plethysticSum]) (by omega), smul_zero]
  have hsingle : ∀ i : Fin 2, MvPowerSeries.coeff (Finsupp.single i 1) g =
      1 / (RatFunc.X⁻¹ - RatFunc.X) := fun i => by
    fin_cases i <;> simp [MvPowerSeries.coeff_apply, hg, plethysticSum, Finset.filter_singleton,
      Finsupp.mapRange_single, qAdams_one, h0, h1]
  have hsum : MvPowerSeries.coeff e g =
      laurentToRatFunc (Ω e) / (RatFunc.X⁻¹ - RatFunc.X) := by
    simp [MvPowerSeries.coeff_apply, hg, plethysticSum, hed, Finset.sum_filter,
      Finset.sum_Icc_succ_top, qAdams_one,
      show e.mapRange (fun x => x) rfl = e from Finsupp.mapRange_id e]
    intro h2
    simp [hedef] at h2
  have hsq : MvPowerSeries.coeff e (g ^ 2) = 2 * (1 / (RatFunc.X⁻¹ - RatFunc.X)) ^ 2 := by
    have he : Finset.antidiagonal e = {(0, e), (e, 0),
        (Finsupp.single 0 1, Finsupp.single 1 1), (Finsupp.single 1 1, Finsupp.single 0 1)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Finsupp.ext_iff, Fin.forall_fin_two, hedef, Finsupp.add_apply]
      simp
      omega
    have hg0 : MvPowerSeries.coeff 0 g = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg, constantCoeff_plethysticSum]
    rw [pow_two g, MvPowerSeries.coeff_mul, he, Finset.sum_insert (by simp [hedef, Finsupp.ext_iff,
      Fin.forall_fin_two]), Finset.sum_insert (by simp [hedef, Finsupp.ext_iff,
      Fin.forall_fin_two]), Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton, hg0, hsingle, hsingle]
    ring
  rw [coeff_motivicSeries, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, hsum, hsq, MvPowerSeries.coeff_one,
    if_neg (by simp [hedef, Finsupp.ext_iff])] at hc
  simp [quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec, hedef, Fin.sum_univ_two,
    Fin.prod_univ_two, PowerSeries.coeff_exp] at hc
  rw [hedef]
  have hpos : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have e2 : (1 - RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one two_ne_zero))
  generalize laurentToRatFunc (Ω (Finsupp.single 0 1 + Finsupp.single 1 1)) = w at hc ⊢
  generalize (RatFunc.X : RatFunc ℚ) = q at hc hpos e2 ⊢
  rw [show q⁻¹ - q = (1 - q ^ 2) / q by field_simp] at hc
  field_simp at hc
  refine mul_left_cancel₀ e2 ?_
  linear_combination -hc

/-- The zero family is not that of a vertex. -/
theorem not_zero : ¬ IsMotivicDT (0 : Matrix Unit Unit ℤ) 0 := fun h => by
  have := first_invariant _ _ h ()
  simp at this

/-- A value at the zero dimension vector is not allowed. -/
theorem not_of_value_at_zero :
    ¬ IsMotivicDT (0 : Matrix Unit Unit ℤ)
      (fun d => if d () = 0 then 1 else if d () = 1 then 1 else 0) :=
  fun h => by simpa using h.2.2.1

/-- A matrix with a negative entry is not a quiver and has no invariants. -/
theorem not_of_negative (Ω : (Unit →₀ ℕ) → ℤ[T;T⁻¹]) :
    ¬ IsMotivicDT (-1 : Matrix Unit Unit ℤ) Ω := fun h => by
  have := h.2.1 () ()
  simp at this

/-- For a matrix of numbers of arrows the nonnegativity is automatic: the invariants of a
symmetric quiver are those of its series. -/
theorem quiver_iff {σ : Type*} [Fintype σ] (C : Matrix σ σ ℕ) (Ω : (σ →₀ ℕ) → ℤ[T;T⁻¹]) :
    IsMotivicDT (C.map Nat.cast : Matrix σ σ ℤ) Ω ↔
      C.IsSymm ∧ Ω 0 = 0 ∧ motivicSeries (C.map Nat.cast : Matrix σ σ ℤ) =
        plethysticExp qAdams RatFunc.X (fun _ => qAdams_ratFuncX)
          fun d => laurentToRatFunc (Ω d) := by
  rw [dt_iff]
  refine ⟨fun h => ⟨Matrix.ext fun i j => ?_, h.2.2⟩, fun h => ⟨h.1.map _, fun i j => ?_, h.2⟩⟩
  · have e := h.1.apply i j
    simpa using e
  · exact Int.natCast_nonneg _

/-- Every symmetric quiver has exactly one family of invariants. -/
theorem existsUnique {σ : Type*} [Fintype σ] {C : Matrix σ σ ℤ} (hC : C.IsSymm)
    (h0 : ∀ i j, 0 ≤ C i j) : ∃! Ω, IsMotivicDT C Ω := by
  simp only [dt_iff, hC, h0, implies_true, true_and]
  exact existsUnique_laurent_motivicSeries_eq_plethysticExp hC qAdams fun _ => qAdams_ratFuncX

/-- The product form, one factor: the term `q ^ j x ^ d / (q⁻¹ - q)` gives the factors
`1 / (1 - q ^ (j + 2 k + 1) x ^ d)`, `k < M`, and leaves the term with `j + 2 M` in place of `j`. -/
theorem product_factor {σ : Type*} {d : σ →₀ ℕ} (hd : d ≠ 0) (j : ℤ) (M : ℕ) :
    adamsExp (fun _ : Unit => RatFunc.X) algebraicIndependent_ratFuncX closure_range_ratFuncX
        (MvPowerSeries.monomial d (RatFunc.X ^ j / (RatFunc.X⁻¹ - RatFunc.X) : RatFunc ℚ)) *
      ∏ k ∈ Finset.range M,
        (1 - MvPowerSeries.monomial d (RatFunc.X ^ j * RatFunc.X ^ (2 * k + 1) : RatFunc ℚ)) =
      adamsExp (fun _ : Unit => RatFunc.X) algebraicIndependent_ratFuncX closure_range_ratFuncX
        (MvPowerSeries.monomial d
          (RatFunc.X ^ j * RatFunc.X ^ (2 * M) / (RatFunc.X⁻¹ - RatFunc.X) : RatFunc ℚ)) :=
  adamsExp_monomial_div_mul_prod algebraicIndependent_ratFuncX closure_range_ratFuncX qAdams
    (fun _ hs _ => qAdams_ratFuncX hs)
    (fun _ hs => qAdams_ratFuncX hs) (fun s hs => by
      rw [map_zpow₀, qAdams_ratFuncX hs, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        mul_comm])
    (ratFuncX_pow_ne_one two_ne_zero) RatFunc.X_ne_zero hd M

open scoped Classical in
/-- The product decomposition, up to any exponent: for every quiver and every family of
invariants the series is, at the exponents below `n`, the product over `d` and `j` of the
`q`-exponentials `∑ (q ^ (j + 1) x ^ d) ^ k / (q²; q²)_k = ∏_k 1 / (1 - q ^ (j + 2 k + 1) x ^ d)`,
each raised to the coefficient of `q ^ j` in `Ω_d`, negative powers cleared. -/
theorem product_decomposition {σ : Type} [Fintype σ] (C : Matrix σ σ ℤ)
    (Ω : (σ →₀ ℕ) → ℤ[T;T⁻¹]) (h : IsMotivicDT C Ω) {n e : σ →₀ ℕ} (he : e ≤ n) :
    MvPowerSeries.coeff e (motivicSeries C *
      ∏ d ∈ (Finset.Iic n).erase 0, ∏ j ∈ (Ω d).coeff.support,
        ((PowerSeries.mk fun k => ((RatFunc.X : RatFunc ℚ) ^ j * RatFunc.X) ^ k /
            qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) k).subst
          (MvPowerSeries.monomial d (1 : RatFunc ℚ))) ^ (-(Ω d).coeff j).toNat) =
    MvPowerSeries.coeff e (∏ d ∈ (Finset.Iic n).erase 0, ∏ j ∈ (Ω d).coeff.support,
        ((PowerSeries.mk fun k => ((RatFunc.X : RatFunc ℚ) ^ j * RatFunc.X) ^ k /
            qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) k).subst
          (MvPowerSeries.monomial d (1 : RatFunc ℚ))) ^ ((Ω d).coeff j).toNat) := by
  have key := coeff_adamsExp_laurent_mul_prod (K := RatFunc ℚ) algebraicIndependent_ratFuncX
    closure_range_ratFuncX qAdams (fun _ hs _ => qAdams_ratFuncX hs)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
    (fun _ hs => qAdams_ratFuncX hs) (fun m hm => ratFuncX_pow_ne_one hm) Ω
    (f := fun d => laurentToRatFunc (Ω d) / (RatFunc.X⁻¹ - RatFunc.X)) (fun d _ => rfl) he
  rw [h.2.2.2]
  simpa only [Units.val_mk0] using key

/-- A matrix that is not symmetric has no invariants, even where a symmetric one has the same
series. -/
theorem not_of_not_symm (Ω : (Fin 2 →₀ ℕ) → ℤ[T;T⁻¹]) :
    ¬ IsMotivicDT !![(0 : ℤ), 2; 0, 0] Ω := fun h => by
  have := h.1.apply 0 1
  simp at this

end KnotsQuivers.DonaldsonThomasSanity

end
