import Canon.AlgebraicGeometry.FarguesFontaine.Construction.PseudouniformizerIndependence
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.DualNumber

universe u

namespace FarguesFontaine.PseudouniformizerSanity

open FarguesFontaine

/-- Elements of `O_C` have norm at most `1`. -/
theorem norm_coe_le_one {C : Type u} [NormedField C] [IsUltrametricDist C]
    (a : (NormedField.valuation (K := C)).valuationSubring) :
    ‖(a : C)‖ ≤ 1 := by
  have : NormedField.valuation (K := C) (a : C) ≤ 1 := a.2
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at this
  exact this

/-- `∑ ‖aₙ cⁿ‖` converges for `aₙ ∈ O_C`, `‖c‖ < 1`. -/
theorem summable_norm_coeff_mul_pow {C : Type u} [NormedField C] [IsUltrametricDist C] (c : C)
    (hc : ‖c‖ < 1)
    (f : PowerSeries (NormedField.valuation (K := C)).valuationSubring) :
    Summable fun n => ‖((PowerSeries.coeff n f : _) : C) * c ^ n‖ :=
  (summable_geometric_of_lt_one (norm_nonneg c) hc).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg c) n) (norm_coe_le_one _)

/-- Evaluation `t ↦ c` of `O_C⟦t⟧` in `C` (`‖c‖ < 1`): `f ↦ ∑ aₙ cⁿ`. -/
noncomputable def evalAt {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1) :
    PowerSeries (NormedField.valuation (K := C)).valuationSubring →+* C where
  toFun f := ∑' n, ((PowerSeries.coeff n f : _) : C) * c ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn => by
      rw [PowerSeries.coeff_one, if_neg hn]; simp]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_coeff_mul_pow c hc f) (summable_norm_coeff_mul_pow c hc g)]
    refine tsum_congr fun n => ?_
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summable_norm_coeff_mul_pow c hc f).of_norm.tsum_add
      (summable_norm_coeff_mul_pow c hc g).of_norm]
    refine tsum_congr fun n => ?_
    rw [map_add]
    push_cast
    rw [add_mul]

/-- `‖f(c)‖ ≤ 1` for `f ∈ O_C⟦t⟧`. -/
theorem norm_evalAt_le_one {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1)
    (f : PowerSeries (NormedField.valuation (K := C)).valuationSubring) :
    ‖evalAt c hc f‖ ≤ 1 := by
  have hs := (summable_norm_coeff_mul_pow c hc f).of_norm.hasSum.tendsto_sum_nat
  refine le_of_tendsto' (continuous_norm.tendsto _ |>.comp hs) fun N => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coe_le_one _) (pow_nonneg (norm_nonneg c) n)
    (pow_le_one₀ (norm_nonneg c) hc.le)

/-- Constants evaluate to themselves. -/
theorem evalAt_C {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1)
    (a : (NormedField.valuation (K := C)).valuationSubring) :
    evalAt c hc (PowerSeries.C a) = a := by
  change ∑' n, _ = _
  rw [tsum_eq_single 0 fun n hn => by rw [PowerSeries.coeff_C, if_neg hn]; simp]
  simp

/-- `t ↦ c`. -/
theorem evalAt_X {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1) :
    evalAt c hc PowerSeries.X = c := by
  change ∑' n, _ = _
  rw [tsum_eq_single 1 fun n hn => by rw [PowerSeries.coeff_X, if_neg hn]; simp]
  simp

/-- The pullback of the norm along `g` is continuous for the `I`-adic topology when
`g` is bounded by `1` and `‖g y‖ ≤ ρ < 1` on `I`. -/
theorem isContinuous_comap_of_le {A K : Type*} [CommRing A] [NormedField K]
    [IsUltrametricDist K]
    (g : A →+* K) (hg : ∀ a, ‖g a‖ ≤ 1) (I : Ideal A) (ρ : ℝ) (hρ : ρ < 1)
    (hI : ∀ y ∈ I, ‖g y‖ ≤ ρ) :
    @ValuativeRel.IsContinuous _ _ I.adicTopology
      ((ValuativeRel.ofValuation (NormedField.valuation (K := K))).comap g) := by
  let _ := I.adicTopology
  have hpow : ∀ n : ℕ, ∀ y ∈ I ^ n, ‖g y‖ ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => intro y _; rw [pow_zero]; exact hg y
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih a ha) (hI b hb) (norm_nonneg _)
          ((norm_nonneg _).trans (ih a ha))
      · rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  intro b
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : ‖g a‖ < ‖g b‖ := by
    have : ¬ (‖g b‖₊ ≤ ‖g a‖₊) := ha
    rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm] at this
    exact this
  have hρ0 : 0 ≤ ρ := by
    have := hI 0 I.zero_mem
    rw [map_zero, norm_zero] at this
    exact this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt ha') hρ
  rw [(Ideal.hasBasis_nhds_adic _ a).mem_iff]
  refine ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ¬ (‖g b‖₊ ≤ ‖g (a + y)‖₊)
  rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ha' ((hpow n y hy).trans_lt hn))

/-- On the ideal `(t, ϖ)` evaluation at `c` has norm at most `max ‖c‖ ‖ϖ‖`. -/
theorem norm_evalAt_of_mem_span {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (c : C) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) :
    ∀ y ∈ Ideal.span {PowerSeries.X, PowerSeries.C ϖ}, ‖evalAt c hc y‖ ≤ max ‖c‖ ‖(ϖ : C)‖ := by
  let J : Ideal (PowerSeries (NormedField.valuation (K := C)).valuationSubring) :=
    { carrier := {y | ‖evalAt c hc y‖ ≤ max ‖c‖ ‖(ϖ : C)‖}
      add_mem' := fun {a b} ha hb => by
        change ‖evalAt c hc (a + b)‖ ≤ _
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by
        change ‖evalAt c hc 0‖ ≤ _
        rw [map_zero, norm_zero]
        exact (norm_nonneg c).trans (le_max_left _ _)
      smul_mem' := fun a b hb => by
        change ‖evalAt c hc (a * b)‖ ≤ _
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_evalAt_le_one c hc a)).trans hb }
  have : Ideal.span {PowerSeries.X, PowerSeries.C ϖ} ≤ J := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change ‖evalAt c hc PowerSeries.X‖ ≤ _
      rw [evalAt_X]; exact le_max_left _ _
    · change ‖evalAt c hc (PowerSeries.C ϖ)‖ ≤ _
      rw [evalAt_C]; exact le_max_right _ _
  exact fun y hy => this hy

/-- The point `t ↦ c` of `D*_C ⊆ Spa O_C⟦t⟧` (`0 < ‖c‖ < 1`, `0 < ‖ϖ‖ < 1`): the pullback
`f ↦ ‖f(c)‖` of the norm along evaluation at `c`. -/
noncomputable def puncturedDiscEvalPoint {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (c : C) (h0 : 0 < ‖c‖) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ0 : 0 < ‖(ϖ : C)‖)
    (hϖ : ‖(ϖ : C)‖ < 1) : SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.X * PowerSeries.C ϖ) :=
  ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := C))).comap (evalAt c hc),
    isContinuous_comap_of_le _ (norm_evalAt_le_one c hc) _ _ (max_lt hc hϖ)
      (norm_evalAt_of_mem_span c hc ϖ),
    fun a => by
      change ‖evalAt c hc a‖₊ ≤ ‖evalAt c hc 1‖₊
      rw [map_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact norm_evalAt_le_one c hc a,
    by
      change ¬ (‖evalAt c hc _‖₊ ≤ ‖evalAt c hc 0‖₊)
      rw [map_zero, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero, map_mul, evalAt_X, evalAt_C]
      exact mul_ne_zero (norm_pos_iff.1 h0) (norm_pos_iff.1 hϖ0)⟩

/-- `‖2‖ = 1/2` in `ℚ_[2]`. -/
theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  simpa using Padic.norm_p (p := 2)

/-- The valuation ring `O_{ℚ_[2]} = {‖x‖ ≤ 1}` of `ℚ_[2]`. -/
abbrev O₂ : Type := (NormedField.valuation (K := ℚ_[2])).valuationSubring

/-- The element `2` of `O_{ℚ_[2]}` is `2` in `ℚ_[2]`. -/
theorem coe_two : ((2 : O₂) : ℚ_[2]) = 2 := by
  norm_cast

/-- The element `4` of `O_{ℚ_[2]}` is `2 * 2` in `ℚ_[2]`. -/
theorem coe_four : ((4 : O₂) : ℚ_[2]) = 2 * 2 := by
  rw [show (4 : O₂) = 2 * 2 by norm_num]
  show ((2 : O₂) : ℚ_[2]) * ((2 : O₂) : ℚ_[2]) = 2 * 2
  rw [coe_two]

/-- The point `t ↦ 2` of `D*` over `O_{ℚ_[2]}` for the pseudouniformizer `ϖ = 2`. -/
noncomputable def twoPoint :
    SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (2 : O₂)})
      (PowerSeries.X * PowerSeries.C (2 : O₂)) :=
  puncturedDiscEvalPoint (2 : ℚ_[2]) (by rw [norm_two]; norm_num) (by rw [norm_two]; norm_num)
    2 (by rw [coe_two, norm_two]; norm_num) (by rw [coe_two, norm_two]; norm_num)

/-- `2 ∣ 4¹` in `O_{ℚ_[2]}`. -/
theorem two_dvd_four : (2 : (NormedField.valuation (K := ℚ_[2])).valuationSubring) ∣ 4 ^ 1 :=
  ⟨2, by norm_num⟩

/-- `4 ∣ 2²` in `O_{ℚ_[2]}`. -/
theorem four_dvd_two_sq : (4 : (NormedField.valuation (K := ℚ_[2])).valuationSubring) ∣ 2 ^ 2 :=
  ⟨1, by norm_num⟩

/-- At `ϖ = 2`, `ϖ' = 4` over `O_{ℚ_[2]}` (p. 12): the point `t ↦ 2` goes to a point of the
disc for `ϖ' = 4` at which `|t| = |2|` and `|t| > |4|`, so the coordinate `t` is not
rescaled. -/
theorem puncturedDisc_homeomorphOfDvd_twoPoint :
    (powerSeriesHomeomorphOfDvd _ two_dvd_four four_dvd_two_sq twoPoint).1.vle
        PowerSeries.X (PowerSeries.C 2) ∧
      (powerSeriesHomeomorphOfDvd _ two_dvd_four four_dvd_two_sq twoPoint).1.vle
        (PowerSeries.C 2) PowerSeries.X ∧
      ¬ (powerSeriesHomeomorphOfDvd _ two_dvd_four four_dvd_two_sq twoPoint).1.vle
        PowerSeries.X (PowerSeries.C 4) := by
  rw [powerSeriesHomeomorphOfDvd_val]
  refine ⟨?_, ?_, ?_⟩
  · change ‖evalAt (2 : ℚ_[2]) _ PowerSeries.X‖₊ ≤
      ‖evalAt (2 : ℚ_[2]) _ (PowerSeries.C (2 : O₂))‖₊
    rw [evalAt_X, evalAt_C, coe_two]
  · change ‖evalAt (2 : ℚ_[2]) _ (PowerSeries.C (2 : O₂))‖₊ ≤
      ‖evalAt (2 : ℚ_[2]) _ PowerSeries.X‖₊
    rw [evalAt_X, evalAt_C, coe_two]
  · change ¬ (‖evalAt (2 : ℚ_[2]) _ PowerSeries.X‖₊ ≤
      ‖evalAt (2 : ℚ_[2]) _ (PowerSeries.C (4 : O₂))‖₊)
    rw [evalAt_X, evalAt_C, coe_four, not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm,
      norm_mul, norm_two]
    norm_num

/-- `t ∈ O⟦t⟧`, `O = O_{ℚ_[2]}`. -/
local notation "tO" => (PowerSeries.X : PowerSeries O₂)

/-- `ϖ = 2` as a constant of `O⟦t⟧`. -/
local notation "c2" => (PowerSeries.C (2 : O₂) : PowerSeries O₂)

/-- `C 2 ∣ (C 2 ^ 3)¹`. -/
theorem c2_dvd : c2 ∣ (c2 ^ 3) ^ 1 := ⟨c2 ^ 2, by ring⟩

/-- The same move through the general `SpaLocus.homeomorphOfDvd` with `a = t`, `y = ϖ = 2`,
`y' = 2³ = 8`: at the image `|t| > |8|` and `|8| ≤ |t|³`. -/
theorem spaLocus_homeomorphOfDvd_twoPoint :
    ¬ (SpaLocus.homeomorphOfDvd tO c2_dvd (dvd_refl (c2 ^ 3)) twoPoint).1.vle tO (c2 ^ 3) ∧
      (SpaLocus.homeomorphOfDvd tO c2_dvd (dvd_refl (c2 ^ 3)) twoPoint).1.vle
        (c2 ^ 3) (tO ^ 3) := by
  rw [SpaLocus.homeomorphOfDvd_val]
  refine ⟨?_, ?_⟩
  · change ¬ (‖evalAt (2 : ℚ_[2]) _ tO‖₊ ≤ ‖evalAt (2 : ℚ_[2]) _ (c2 ^ 3)‖₊)
    rw [map_pow, evalAt_X, evalAt_C, coe_two, not_le, ← NNReal.coe_lt_coe, coe_nnnorm,
      coe_nnnorm, norm_pow, norm_two]
    norm_num
  · change ‖evalAt (2 : ℚ_[2]) _ (c2 ^ 3)‖₊ ≤ ‖evalAt (2 : ℚ_[2]) _ (tO ^ 3)‖₊
    rw [map_pow, map_pow, evalAt_X, evalAt_C, coe_two]

/-- The disc for `ϖ = 0` is empty (`|t · 0| = 0`). -/
theorem isEmpty_puncturedDisc_zero (O : Type u) [CommRing O] : IsEmpty (SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (0 : O)}) (PowerSeries.X * PowerSeries.C (0 : O))) :=
  ⟨fun x => by
    have h : (PowerSeries.X * PowerSeries.C (0 : O) : PowerSeries O) = 0 := by
      rw [map_zero, mul_zero]
    exact x.2.2.2 ((congrArg (fun f => x.1.vle f 0) h).mpr ((x.1.vle_total 0 0).elim id id))⟩

/-- Non-example: one divisibility alone does not make the disc independent of `ϖ`. Here
`2 ∣ 0¹`, but the disc for `ϖ = 2` has the point `t ↦ 2` and the disc for `ϖ' = 0` is empty,
so no homeomorphism (indeed no map) joins them. -/
theorem not_nonempty_homeomorph_two_zero :
    (2 : (NormedField.valuation (K := ℚ_[2])).valuationSubring) ∣ 0 ^ 1 ∧
      IsEmpty (SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (2 : O₂)})
      (PowerSeries.X * PowerSeries.C (2 : O₂)) ≃ₜ
        SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (0 : O₂)})
      (PowerSeries.X * PowerSeries.C (0 : O₂))) :=
  ⟨by rw [pow_one]; exact dvd_zero _,
    ⟨fun e => (isEmpty_puncturedDisc_zero _).false (e twoPoint)⟩⟩

/-- The `2`-adic valuation on `ℤ` (with the `2`-adic topology), a point of `Spa ℤ ∖ V(1)`. -/
noncomputable def zTwoAdicPoint : SpaLocus (Ideal.span {(2 : ℤ)}) 1 :=
  ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := ℚ_[2]))).comap (Int.castRingHom ℚ_[2]),
    isContinuous_comap_of_le _ (fun a => Padic.norm_int_le_one a) _ ‖((2 : ℤ) : ℚ_[2])‖
      (Padic.norm_intCast_lt_one_iff.2 (by norm_num)) fun y hy => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        rw [map_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one c),
    fun a => by
      change ‖(a : ℚ_[2])‖₊ ≤ ‖((1 : ℤ) : ℚ_[2])‖₊
      rw [Int.cast_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact Padic.norm_int_le_one a,
    by
      change ¬ (‖((1 : ℤ) : ℚ_[2])‖₊ ≤ ‖((0 : ℤ) : ℚ_[2])‖₊)
      simp⟩

/-- A principal ideal of `ℤ` is finitely generated. -/
theorem fg_span_singleton_int (a : ℤ) : (Ideal.span {a}).FG :=
  Submodule.fg_span (Set.toFinite _)

/-- `√(2) = √(4)` in `ℤ`. -/
theorem radical_two_eq_radical_four :
    (Ideal.span {(2 : ℤ)}).radical = (Ideal.span {(4 : ℤ)}).radical := by
  refine le_antisymm (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 ?_))
    (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 ?_))
  · rintro _ rfl
    exact mem_radical_of_dvd_pow (m := 2) ⟨1, by norm_num⟩ (Ideal.mem_span_singleton_self _)
  · rintro _ rfl
    exact Ideal.le_radical (Ideal.mem_span_singleton.2 ⟨2, by norm_num⟩)

/-- `√(1) = √(-1)` in `ℤ`. -/
theorem radical_one_eq_radical_neg_one :
    (Ideal.span {(1 : ℤ)}).radical = (Ideal.span {(-1 : ℤ)}).radical := by
  rw [Ideal.span_singleton_neg]

/-- The `2`-adic point moved to the locus for `(4)` (`4`-adic topology, `g = -1`): at the image
`|4| < |2| < 1`. -/
theorem homeomorphOfRadical_zTwoAdicPoint :
    ¬ (SpaLocus.homeomorphOfRadical (fg_span_singleton_int _)
        (fg_span_singleton_int _) radical_two_eq_radical_four
        radical_one_eq_radical_neg_one zTwoAdicPoint).1.vle 1 2 ∧
      ¬ (SpaLocus.homeomorphOfRadical (fg_span_singleton_int _)
        (fg_span_singleton_int _) radical_two_eq_radical_four
        radical_one_eq_radical_neg_one zTwoAdicPoint).1.vle 2 4 := by
  rw [SpaLocus.homeomorphOfRadical_val]
  refine ⟨?_, ?_⟩
  · change ¬ (‖((1 : ℤ) : ℚ_[2])‖₊ ≤ ‖((2 : ℤ) : ℚ_[2])‖₊)
    rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, Int.cast_one, norm_one,
      Int.cast_ofNat, norm_two]
    norm_num
  · change ¬ (‖((2 : ℤ) : ℚ_[2])‖₊ ≤ ‖((4 : ℤ) : ℚ_[2])‖₊)
    rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, Int.cast_ofNat, Int.cast_ofNat,
      show (4 : ℚ_[2]) = 2 * 2 by norm_num, norm_mul, norm_two]
    norm_num

/-- `(8) ⊆ √(2)` in `ℤ`. -/
theorem span_eight_le_radical_two :
    Ideal.span {(8 : ℤ)} ≤ (Ideal.span {(2 : ℤ)}).radical :=
  Ideal.span_le.2 fun _ h => Ideal.le_radical
    (Ideal.mem_span_singleton.2 ⟨4, by rw [Set.mem_singleton_iff.1 h]; norm_num⟩)

/-- `1 ∈ √(-1)` in `ℤ`. -/
theorem one_mem_radical_neg_one : (1 : ℤ) ∈ (Ideal.span {(-1 : ℤ)}).radical :=
  Ideal.le_radical (by rw [Ideal.span_singleton_neg, Ideal.span_singleton_one]; trivial)

/-- The `2`-adic point is continuous for the coarser `8`-adic topology: `SpaLocus.ofRadical`
sends it into the locus for `(8)`, where `|8| < |4|`. -/
theorem ofRadical_zTwoAdicPoint :
    ¬ (SpaLocus.ofRadical (fg_span_singleton_int _) span_eight_le_radical_two
        one_mem_radical_neg_one zTwoAdicPoint).1.vle 4 8 := by
  rw [SpaLocus.ofRadical_val]
  change ¬ (‖((4 : ℤ) : ℚ_[2])‖₊ ≤ ‖((8 : ℤ) : ℚ_[2])‖₊)
  rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, Int.cast_ofNat, Int.cast_ofNat,
    show (4 : ℚ_[2]) = 2 * 2 by norm_num, show (8 : ℚ_[2]) = 2 * 2 * 2 by norm_num,
    norm_mul, norm_mul, norm_two]
  norm_num

/-- The Teichmüller representative of `0` is `0`. -/
theorem ramifiedTeichmuller_zero (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] (O : Type)
    [CommRing O] [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R] [Algebra k₀ R] :
    WittVector.RamifiedWittVector.teichmuller p k₀ O π R 0 = 0 := by
  simp [WittVector.RamifiedWittVector.teichmuller]

/-- The mixed-characteristic disc for `ϖ = 0` is empty (`|π [0]| = 0`). -/
theorem isEmpty_yOverE_zero (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] [Fintype k₀]
    (O : Type) [CommRing O] [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R]
    [Algebra k₀ R] : IsEmpty (YOverE p k₀ O π R 0) :=
  ⟨fun x => by
    have h : ∀ z : WittVector.RamifiedWittVector p k₀ O π R,
        z * WittVector.RamifiedWittVector.teichmuller p k₀ O π R 0 = 0 := fun z => by
      rw [ramifiedTeichmuller_zero, mul_zero]
    exact x.2.2.2 ((congrArg (fun f => x.1.vle f 0) (h _)).mpr
      ((x.1.vle_total 0 0).elim id id))⟩

/-- Over the dual numbers `R = 𝔽₂[ε]` (`k₀ = 𝔽₂`, `O_E = W(𝔽₂)`, `π = 2`) the nonzero element
`ε` has `ε ∣ 0` and `0 ∣ ε²`, so the mixed-characteristic disc for `ϖ = ε` is the disc for
`ϖ = 0`, which is empty: `[ε]` is nilpotent, never invertible. -/
theorem isEmpty_yOverE_eps :
    IsEmpty (YOverE 2 (ZMod 2) (WittVector 2 (ZMod 2)) 2 (DualNumber (ZMod 2))
      DualNumber.eps) :=
  (YOverE.homeomorphOfDvd 2 (ZMod 2) (WittVector 2 (ZMod 2)) 2 (DualNumber (ZMod 2))
    (ϖ := DualNumber.eps) (ϖ' := 0) (n := 1) (m := 2) (by rw [pow_one]; exact dvd_zero _)
    (by rw [zero_dvd_iff, pow_two, DualNumber.eps_mul_eps])).toEquiv.isEmpty_congr.2
    (isEmpty_yOverE_zero _ _ _ _ _)

/-- `ε ≠ 0` in `𝔽₂[ε]`: the emptiness above is not the trivial case `ϖ = 0`. -/
theorem eps_ne_zero : (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

end FarguesFontaine.PseudouniformizerSanity
