/-
The Euler characteristics of coloured complexes approach the Kauffman–Lins evaluation.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClassBound
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Expansion
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.InverseExpansion
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Euler characteristics against the Kauffman–Lins evaluation

Let a sequence of complexes of finite length be put into the boxes of a coloured diagram, the
`m`th equivalent to one with the unshifted identity and turnbacks, and sent by every turnback to
one with shift plus circles at most `c - m`.  The Euler characteristics of the coloured homology
then agree with the coefficients of the expansion in `q⁻¹` of the Kauffman–Lins evaluation in all
quantum degrees from a bound that falls with `m`; so a Laurent polynomial to which they tend is
the evaluation.

## Main results

* `Diagram.PD.eulerChar_colouredHomology`: the Euler characteristics as coefficients of a series.
* `Diagram.PD.exists_eulerChar_eq_coeff_kauffmanLins`: the agreement.
* `Diagram.PD.kauffmanLins_eq_of_eventually_eulerChar`: the limit is the evaluation.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries

namespace BarNatan

/-- Two products are as deep off each other as their factors, up to the bound of the factors. -/
theorem le_addVal_prod_sub_prod {ι : Type*} (S : Finset ι) (y a : ι → ℚ⸨X⸩) {b M : ℤ} (hb : b ≤ 0)
    (hy : ∀ i ∈ S, (b : WithTop ℤ) ≤ addVal ℤ ℚ (y i))
    (ha : ∀ i ∈ S, (b : WithTop ℤ) ≤ addVal ℤ ℚ (a i))
    (h : ∀ i ∈ S, (M : WithTop ℤ) ≤ addVal ℤ ℚ (y i - a i)) :
    ((M + S.card * b : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ (∏ i ∈ S, y i - ∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.forall_mem_insert] at hy ha h
    have hprod : ((S.card * b : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ (∏ i ∈ S, y i) := by
      clear ih hi h ha
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.forall_mem_insert] at hy
        rw [Finset.prod_insert hj, AddValuation.map_mul, Finset.card_insert_of_notMem hj,
          Nat.cast_succ, add_mul, one_mul, add_comm, WithTop.coe_add]
        exact add_le_add hy.2.1 (ih ⟨hy.1, hy.2.2⟩)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      show y i * ∏ i ∈ S, y i - a i * ∏ i ∈ S, a i =
        (y i - a i) * ∏ i ∈ S, y i + a i * (∏ i ∈ S, y i - ∏ i ∈ S, a i) by ring]
    refine AddValuation.map_le_add _ ?_ ?_
    · rw [AddValuation.map_mul]
      refine le_trans ?_ (add_le_add h.1 hprod)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      push_cast
      linarith
    · rw [AddValuation.map_mul]
      refine le_trans ?_ (add_le_add ha.1 (ih hy.2 ha.2 h.2))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      push_cast
      linarith

end BarNatan

namespace Diagram

namespace PD

open BarNatan TemperleyLiebB

variable {P : PD} {k : ℕ} {o : P.Orientation} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- **The Euler characteristics of coloured homology** are the coefficients of the series of the
classes in the boxes, signed and shifted. -/
theorem eulerChar_colouredHomology
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) (hfin : ∀ j, ShiftedDotted.HasFiniteType (-1) (C j)) (q : ℤ) :
    ((∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ (boxedHomology e n hn cut C hC i q) : ℤ) :
        ℚ) =
      ((-1) ^ cableNumNegative P o (colourMult e n) *
        single (-((cableNumPositive P o (colourMult e n) : ℤ) -
          2 * cableNumNegative P o (colourMult e n))) 1 *
        colouredSeries e n hn cut C hfin).coeff (-q) := by
  set a := cableNumNegative P o (colourMult e n) with ha
  set J := q - cableNumPositive P o (colourMult e n) + 2 * (a : ℤ) with hJ
  set f : ℤ → ℤ := fun i => (i.negOnePow : ℤ) * Module.finrank ℚ
    ((ShiftedDotted.degreeComplex (cutCableComplex e n hn cut C hC) J).homology i) with hf
  have hterm : ∀ i : ℤ, (i.negOnePow : ℤ) *
      Module.finrank ℚ (boxedHomology e n hn cut C hC i q) = (-1) ^ a * f (i + a) := fun i => by
    rw [hf]
    simp only
    rw [Int.negOnePow_add, Int.negOnePow_def (a : ℤ), zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, ← mul_assoc, mul_left_comm ((-1 : ℤ) ^ a), ← mul_pow]
    norm_num
    rfl
  have hsign : ((-1) ^ a : ℚ⸨X⸩) = HahnSeries.C ((-1 : ℚ) ^ a) := by simp
  rw [finsum_congr hterm, ← mul_finsum, Int.cast_mul,
    show ∑ᶠ i : ℤ, f (i + a) = ∑ᶠ i, f i from finsum_comp_equiv (Equiv.addRight (a : ℤ)) (f := f),
    hf, eulerChar_cutCableComplex e n hn cut hC hfin J, hsign, HahnSeries.C_apply,
    single_mul_single, ShiftedDotted.coeff_single_mul', zero_add, mul_one, hJ]
  push_cast
  congr 2
  ring

/-- The expansion in `q⁻¹` of the Kauffman–Lins evaluation, as a state sum. -/
theorem inverseExpand_kauffmanLins :
    inverseExpand (kauffmanLins e n hn cut) =
      (-1) ^ cableNumNegative P o (colourMult e n) *
        single (-((cableNumPositive P o (colourMult e n) : ℤ) -
          2 * cableNumNegative P o (colourMult e n))) 1 *
        ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (n j) (n j),
          single (-(oneCount e n s : ℤ)) ((-1 : ℚ) ^ oneCount e n s) *
            BarNatan.loopSeries ^ stateLoops e n hn cut s E *
            ∏ j, (TL.basis ℚ⸨X⸩ BarNatan.loopSeries (n j)).repr (laurentExpand
              (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j))) (E j) := by
  rw [kauffmanLins, map_mul, map_mul, map_pow, map_neg, map_one, inverseExpand_X_zpow, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_pow, map_prod, inverseExpand_X,
    inverseExpand_loopValue, ← single_neg, single_pow, mul_right_comm]
  simp only [inverseExpand_repr_jonesWenzl, nsmul_eq_mul, mul_neg, mul_one]

variable (Y : ℕ → ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
  (hY : ∀ m j, boundedAbove (Y m j)) (hfinite : ∀ m j, {i | Nonempty ((Y m j).X i).ι}.Finite)
  (hid : ∀ m j, ∃ K, Nonempty (HomotopyEquiv (Y m j) K) ∧ {i | Nonempty (K.X i).ι}.Finite ∧
    ∃ x : Σ p, (K.X p).ι, x.1 = 0 ∧ ((K.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((K.X x.1).X x.2) ∧
      ∀ y, y ≠ x → HasTurnback ((K.X y.1).X y.2).smoothing.toDiagram)
  (c : ℤ) (hdeep : ∀ (m : ℕ) j i (hi : i + 1 < n j),
    HasModel (fun _ X => X.shift + X.smoothing.loopCount ≤ c - m)
      (stackComplex (Or.inl rfl) (turnbackComplex ℚ _ i hi) (Y m j)
        (boundedAbove_turnbackComplex _ i hi) (hY m j)))

include hfinite hid hdeep

/-- **Euler characteristics against the evaluation**: in the quantum degrees from a bound falling
with `m` on they are the coefficients of the expansion in `q⁻¹` of the evaluation. -/
theorem exists_eulerChar_eq_coeff_kauffmanLins :
    ∃ d : ℤ, ∀ (m : ℕ) (q : ℤ), d - m ≤ q →
      ((∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
          Module.finrank ℚ (boxedHomology e n hn cut (Y m) (hY m) i q) : ℤ) : ℚ) =
        (inverseExpand (kauffmanLins e n hn cut)).coeff (-q) := by
  classical
  choose δ hδ using fun j => exists_addVal_signedClass_sub_laurentExpand
    (c := ComplexShape.up ℤ) (Or.inl rfl) (-1) (n j)
  let a : (Σ j, TemperleyLiebB.Diagram (n j) (n j)) → ℚ⸨X⸩ := fun x =>
    (TL.basis ℚ⸨X⸩ BarNatan.loopSeries (n x.1)).repr
      (laurentExpand (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n x.1))) x.2
  let y : ℕ → (Σ j, TemperleyLiebB.Diagram (n j) (n j)) → ℚ⸨X⸩ := fun m x =>
    ShiftedDotted.classSeries (hasFiniteType_of_finite_support (σ := -1) (hfinite m x.1))
      (diagramPairing x.2)
  let w : (P.cable (colourMult e n)).State × (∀ j, TemperleyLiebB.Diagram (n j) (n j)) → ℚ⸨X⸩ :=
    fun x => (-1) ^ cableNumNegative P o (colourMult e n) *
      single (-((cableNumPositive P o (colourMult e n) : ℤ) -
        2 * cableNumNegative P o (colourMult e n))) 1 *
      (single (-(oneCount e n x.1 : ℤ)) ((-1 : ℚ) ^ oneCount e n x.1) *
        BarNatan.loopSeries ^ stateLoops e n hn cut x.1 x.2)
  obtain ⟨b₁, hb₁, hba⟩ := exists_le_addVal a
  obtain ⟨b₂, -, hbw⟩ := exists_le_addVal w
  obtain ⟨D, hD⟩ := (Set.finite_range δ).bddBelow
  set b := min b₁ (D - c) with hb
  refine ⟨c - D - k * b - b₂ + 1, fun m q hq => ?_⟩
  have hdiff : ∀ x, (((m : ℤ) - c + D : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ (y m x - a x) := fun x => by
    refine le_trans (WithTop.coe_le_coe.2 ?_) (hδ x.1 ((m : ℤ) - c) (Y m x.1) _ (hY m x.1)
      (hid m x.1) (fun i hi => (hdeep m x.1 i hi).mono fun _ X hX => ?_) x.2)
    · have := hD ⟨x.1, rfl⟩
      omega
    · rw [ShiftedDotted.leastExponent_eq, Units.val_neg, Units.val_one]
      omega
  have hbound : ∀ x, (b : WithTop ℤ) ≤ addVal ℤ ℚ (y m x) ∧ (b : WithTop ℤ) ≤ addVal ℤ ℚ (a x) :=
    fun x => by
      have h1 : (b : WithTop ℤ) ≤ addVal ℤ ℚ (a x) :=
        (WithTop.coe_le_coe.2 (min_le_left _ _)).trans (hba x)
      refine ⟨?_, h1⟩
      rw [← sub_add_cancel (y m x) (a x)]
      exact AddValuation.map_le_add _
        ((WithTop.coe_le_coe.2 (by omega)).trans (hdiff x)) h1
  have key : ((((m : ℤ) - c + D + k * b) + b₂ : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ
      (∑ x, w x * (∏ j, y m ⟨j, x.2 j⟩ - ∏ j, a ⟨j, x.2 j⟩)) := by
    refine AddValuation.map_le_sum _ fun x _ => ?_
    rw [AddValuation.map_mul, add_comm, WithTop.coe_add]
    refine add_le_add (hbw x) ?_
    have h := le_addVal_prod_sub_prod Finset.univ (fun j => y m ⟨j, x.2 j⟩)
      (fun j => a ⟨j, x.2 j⟩) (b := b) (M := (m : ℤ) - c + D) ((min_le_left _ _).trans hb₁)
      (fun j _ => (hbound _).1) (fun j _ => (hbound _).2) (fun j _ => hdiff _)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [addVal_apply] at key
  rw [eulerChar_colouredHomology e n hn cut (Y m) (hY m)
      (fun j => hasFiniteType_of_finite_support (hfinite m j)) q,
    inverseExpand_kauffmanLins, ← sub_eq_zero, ← coeff_sub, ← mul_sub]
  refine Eq.trans (congrArg (fun f : ℚ⸨X⸩ => f.coeff (-q)) ?_)
    (coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) key))
  · rw [colouredSeries, ← Finset.sum_sub_distrib, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by rw [← mul_sub, ← mul_assoc]
  · omega

/-- **A Laurent polynomial to which the Euler characteristics tend is the evaluation.** -/
theorem kauffmanLins_eq_of_eventually_eulerChar (p : LaurentPolynomial ℤ)
    (hp : ∀ q : ℤ, ∃ N : ℕ, ∀ m, N ≤ m → p.coeff q = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      Module.finrank ℚ (boxedHomology e n hn cut (Y m) (hY m) i q)) :
    (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut := by
  refine inverseExpand.injective ?_
  ext j
  obtain ⟨d, hd⟩ :=
    exists_eulerChar_eq_coeff_kauffmanLins e n hn cut Y hY hfinite hid c hdeep
  obtain ⟨N, hN⟩ := hp (-j)
  have h := hd (max N (d + j).toNat) (-j) (by omega)
  rw [neg_neg, ← hN _ (le_max_left _ _)] at h
  rw [← h, ← neg_neg j, coeff_inverseExpand_sum]
  simp only [neg_neg]

end PD

end Diagram
