/-
The class of a complex of finite type, read in `q` or in `q⁻¹`.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.StackSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.JonesWenzlCharacterisation
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The class of a complex of finite type, read in `q` or in `q⁻¹`

For a sign `σ` and a complex of shifted crossingless `(n, n)`-tangles with finitely many summands
below each bound on `σ * shift - loops`, the alternating sum of `q ^ (σ * shift) (q + q⁻¹) ^ loops`
times the diagrams is a class in the Temperley–Lieb algebra over the Laurent series.  It is
invariant under homotopy equivalence, it vanishes on contractible complexes, stacking a diagram on
top multiplies it by that diagram, and for a complex with the unshifted identity as its only
summand without turnbacks, which every turnback makes contractible, it is the expansion of the
Jones–Wenzl element.

## Main definitions and results

* `BarNatan.signedClass`: the class.
* `BarNatan.exists_signedClass_stack_diagram`: `[A ⊗ P] = A * [P]`.
* `BarNatan.signedClass_eq_laurentExpand`: the class of a projector.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries RatFunc

namespace BarNatan

open TemperleyLiebB (Diagram TL)

variable {n : ℕ} {c : ComplexShape ℤ} {σ : ℤˣ}

/-- A crossingless pairing of the edges as the pairing of the boundary points. -/
def diagramPairing (E : Diagram n n) : CrossinglessPairing (n + n) :=
  (Smoothing.ofDiagram E).arcPairing

/-- A smoothing has the diagram `E` exactly when its pairing is that of `E`. -/
theorem arcPairing_eq_diagramPairing_iff (O : Smoothing (n + n)) (E : Diagram n n) :
    O.arcPairing = diagramPairing E ↔ O.toDiagram = E := by
  constructor
  · intro h
    refine Subtype.ext (funext fun x => ?_)
    have h' : O.pair (boundaryEquiv n n x) =
        boundaryEquiv n n (E.1 ((boundaryEquiv n n).symm (boundaryEquiv n n x))) :=
      congrFun (congrArg Subtype.val h :) (boundaryEquiv n n x)
    show (boundaryEquiv n n).symm (O.pair (boundaryEquiv n n x)) = E.1 x
    rw [h', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro rfl
    refine Subtype.ext (funext fun q => ?_)
    simp [diagramPairing, Smoothing.arcPairing, Smoothing.ofDiagram, Smoothing.toDiagram]

variable {P Q : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) c}

/-- The least exponent, in the names of the definitions. -/
theorem ShiftedDotted.leastExponent_eq (X : ShiftedDotted ℚ (n + n)) :
    ShiftedDotted.leastExponent σ X = (σ : ℤ) * X.shift - X.smoothing.loopCount := rfl

/-- The summable family of a complex at a pairing has the terms of the class at the diagram. -/
theorem coeff_classTerm_diagramPairing (P : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) c)
    (E : Diagram n n) (x : Σ p, (P.X p).ι) (m : ℤ) :
    (ShiftedDotted.classTerm σ P (diagramPairing E) x).coeff m =
      if ((P.X x.1).X x.2).smoothing.toDiagram = E
      then ((x.1.negOnePow : ℤ) : ℚ) * (single ((σ : ℤ) * ((P.X x.1).X x.2).shift) (1 : ℚ) *
        loopSeries ^ ((P.X x.1).X x.2).smoothing.loopCount).coeff m else 0 := by
  have hiff : (ShiftedDotted.underlying ((P.X x.1).X x.2)).arcPairing = diagramPairing E ↔
      ((P.X x.1).X x.2).smoothing.toDiagram = E :=
    arcPairing_eq_diagramPairing_iff _ E
  unfold ShiftedDotted.classTerm
  by_cases h : ((P.X x.1).X x.2).smoothing.toDiagram = E
  · rw [if_pos h, if_pos (hiff.2 h), ShiftedDotted.coeff_single_mul',
      ShiftedDotted.coeff_single_mul', one_mul]
    rfl
  · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]
    rfl

/-- The **class** of a complex of finite type, read in `q ^ σ`. -/
noncomputable def signedClass (hP : ShiftedDotted.HasFiniteType σ P) : TL ℚ⸨X⸩ loopSeries n :=
  ∑ E : Diagram n n, ShiftedDotted.classSeries hP (diagramPairing E) •
    TL.basis ℚ⸨X⸩ loopSeries n E

/-- The coefficient of the class at a diagram is the series at its pairing. -/
theorem repr_signedClass (hP : ShiftedDotted.HasFiniteType σ P) (E : Diagram n n) :
    (TL.basis ℚ⸨X⸩ loopSeries n).repr (signedClass hP) E =
      ShiftedDotted.classSeries hP (diagramPairing E) := by
  rw [signedClass, Module.Basis.repr_sum_self]

/-- Homotopy equivalent complexes of finite type have the same class. -/
theorem signedClass_eq_of_homotopyEquiv (hc : StepsByOne c)
    (hP : ShiftedDotted.HasFiniteType σ P) (hQ : ShiftedDotted.HasFiniteType σ Q)
    (e : HomotopyEquiv P Q) : signedClass hP = signedClass hQ := by
  rw [signedClass, signedClass, ShiftedDotted.classSeries_eq_of_homotopyEquiv hc hP hQ e]

/-- A contractible complex of finite type has class zero. -/
theorem signedClass_eq_zero (hc : StepsByOne c) (hP : ShiftedDotted.HasFiniteType σ P)
    (h : IsContractibleComplex P) : signedClass hP = 0 := by
  refine Finset.sum_eq_zero fun E _ => ?_
  rw [ShiftedDotted.classSeries_eq_zero hc hP h.some, Pi.zero_apply, zero_smul]

/-- Stacking a smoothing without circles on a complex of finite type gives one of finite type,
whose class is the product with the diagram. -/
theorem exists_signedClass_stack_diagram (hc : StepsByOne c) (A : Diagram n n)
    (hP : ShiftedDotted.HasFiniteType σ P) (hb : boundedAbove P) :
    ∃ h : ShiftedDotted.HasFiniteType σ (stackComplex hc (diagramComplex ℚ c (Smoothing.ofDiagram A)) P
        (boundedAbove_diagramComplex ℚ c _) hb),
      signedClass h = TL.basis ℚ⸨X⸩ loopSeries n A * signedClass hP := by
  classical
  obtain ⟨φ, hφ⟩ := exists_stack_diagram_summandEquiv hc (Smoothing.ofDiagram A) P hb
  have hA : (Smoothing.ofDiagram A).toDiagram = A := Subtype.ext (funext fun x => by
    simp [Smoothing.ofDiagram, Smoothing.toDiagram])
  have hA0 : (Smoothing.ofDiagram A).loopCount = 0 := Fintype.card_fin 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ E : Diagram n n, E.loops A ≤ N :=
    ⟨Finset.univ.sup fun E : Diagram n n => E.loops A,
      fun E => Finset.le_sup (f := fun E : Diagram n n => E.loops A) (Finset.mem_univ E)⟩
  have hfin : ShiftedDotted.HasFiniteType σ (stackComplex hc (diagramComplex ℚ c (Smoothing.ofDiagram A)) P
      (boundedAbove_diagramComplex ℚ c _) hb) := fun B => by
    refine ((hP (B + N)).preimage φ.injective.injOn).subset fun s hs => ?_
    obtain ⟨-, h1, -, h3⟩ := hφ s
    rw [hA, hA0] at h3
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ShiftedDotted.leastExponent_eq] at hs ⊢
    rw [h1, h3] at hs
    have := hN ((P.X (φ s).1).X (φ s).2).smoothing.toDiagram
    push_cast at hs
    omega
  refine ⟨hfin, (TL.basis ℚ⸨X⸩ loopSeries n).repr.injective (Finsupp.ext fun E' => ?_)⟩
  have hmul : TL.basis ℚ⸨X⸩ loopSeries n A * signedClass hP =
      ∑ E, (ShiftedDotted.classSeries hP (diagramPairing E) *
        loopSeries ^ E.loops A) • TL.basis ℚ⸨X⸩ loopSeries n (E.comp A) := by
    conv_lhs => rw [← (TL.basis ℚ⸨X⸩ loopSeries n).sum_repr (signedClass hP)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by
      rw [mul_smul_comm, repr_signedClass, TemperleyLiebB.TL.basis_mul_basis, smul_smul]
  have key : ∀ E : Diagram n n,
      (TL.basis ℚ⸨X⸩ loopSeries n).repr ((ShiftedDotted.classSeries hP
          (diagramPairing E) * loopSeries ^ E.loops A) •
        TL.basis ℚ⸨X⸩ loopSeries n (E.comp A)) E' =
      if E.comp A = E' then
        (loopSeries ^ E.loops A • ShiftedDotted.classFamily hP
          (diagramPairing E)).hsum else 0 := fun E => by
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, SummableFamily.hsum_smul, mul_comm (loopSeries ^ _),
      ShiftedDotted.classSeries]
  rw [repr_signedClass, hmul, map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl fun E _ => key E]
  ext m
  -- both sides are one sum over the summands of `P` of low degree at most `m + N`
  set S : Finset (Σ p, (P.X p).ι) := (hP (m + N + 1)).toFinset
  have hS : ∀ x : Σ p, (P.X p).ι, x ∉ S → m + N < ShiftedDotted.leastExponent σ ((P.X x.1).X x.2) := fun x hx => by
    have : ¬ ShiftedDotted.leastExponent σ ((P.X x.1).X x.2) < m + N + 1 := fun h =>
      hx ((hP (m + N + 1)).mem_toFinset.2 h)
    omega
  have hterm : ∀ (E : Diagram n n) (x : Σ p, (P.X p).ι),
      (loopSeries ^ E.loops A * ShiftedDotted.classTerm σ P (diagramPairing E) x).coeff m =
        if ((P.X x.1).X x.2).smoothing.toDiagram = E then ((x.1.negOnePow : ℤ) : ℚ) *
          (single ((σ : ℤ) * ((P.X x.1).X x.2).shift) (1 : ℚ) *
            loopSeries ^ (((P.X x.1).X x.2).smoothing.loopCount + E.loops A)).coeff m
        else 0 := fun E x => by
    have hiff : (ShiftedDotted.underlying ((P.X x.1).X x.2)).arcPairing = diagramPairing E ↔
        ((P.X x.1).X x.2).smoothing.toDiagram = E :=
      arcPairing_eq_diagramPairing_iff _ E
    unfold ShiftedDotted.classTerm
    by_cases h : ((P.X x.1).X x.2).smoothing.toDiagram = E
    · rw [if_pos h, if_pos (hiff.2 h), mul_left_comm,
        ShiftedDotted.coeff_single_mul', ShiftedDotted.coeff_single_mul', one_mul, pow_add,
        mul_comm (loopSeries ^ _)]
      rfl
    · rw [if_neg h, if_neg fun h' => h (hiff.1 h'), mul_zero]
      rfl
  have hR : ∀ E : Diagram n n, (if E.comp A = E' then
      (loopSeries ^ E.loops A • ShiftedDotted.classFamily hP
        (diagramPairing E)).hsum else 0).coeff m =
      ∑ x ∈ S, if ((P.X x.1).X x.2).smoothing.toDiagram = E ∧ E.comp A = E' then
        ((x.1.negOnePow : ℤ) : ℚ) * (single ((σ : ℤ) * ((P.X x.1).X x.2).shift) (1 : ℚ) *
          loopSeries ^ (((P.X x.1).X x.2).smoothing.loopCount + E.loops A)).coeff m else 0 := by
    intro E
    by_cases hE : E.comp A = E'
    · rw [if_pos hE]
      simp only [hE, and_true]
      rw [SummableFamily.coeff_hsum_eq_sum_of_subset (t := S)]
      · exact Finset.sum_congr rfl fun x _ => hterm E x
      · intro x hx
        by_contra hxS
        refine hx ?_
        show (loopSeries ^ E.loops A * ShiftedDotted.classTerm σ P (diagramPairing E) x).coeff m = 0
        rw [hterm]
        split_ifs with h
        · have := hS x hxS
          have := hN E
          rw [ShiftedDotted.leastExponent_eq] at *
          rw [coeff_mul_loopSeries_pow _ _ _ (by push_cast; omega), mul_zero]
        · rfl
    · simp [hE]
  rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun E _ => hR E, Finset.sum_comm,
    ShiftedDotted.classSeries, SummableFamily.coeff_hsum]
  have hlhs : ∀ s, (ShiftedDotted.classFamily hfin (diagramPairing E') s).coeff m =
      if ((P.X (φ s).1).X (φ s).2).smoothing.toDiagram.comp A = E' then
        (((φ s).1.negOnePow : ℤ) : ℚ) * (single ((σ : ℤ) * ((P.X (φ s).1).X (φ s).2).shift) (1 : ℚ) *
          loopSeries ^ (((P.X (φ s).1).X (φ s).2).smoothing.loopCount +
            ((P.X (φ s).1).X (φ s).2).smoothing.toDiagram.loops A)).coeff m else 0 := fun s => by
    refine (coeff_classTerm_diagramPairing _ E' s m).trans ?_
    obtain ⟨h0, h1, h2, h3⟩ := hφ s
    rw [hA] at h2 h3
    rw [hA0, zero_add] at h3
    rw [h1, h2, h3, ← h0]
  rw [finsum_congr hlhs]
  refine (finsum_comp_equiv φ (f := fun x =>
    if ((P.X x.1).X x.2).smoothing.toDiagram.comp A = E' then
      ((x.1.negOnePow : ℤ) : ℚ) * (single ((σ : ℤ) * ((P.X x.1).X x.2).shift) (1 : ℚ) *
        loopSeries ^ (((P.X x.1).X x.2).smoothing.loopCount +
          ((P.X x.1).X x.2).smoothing.toDiagram.loops A)).coeff m else 0)).trans ?_
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ((P.X x.1).X x.2).smoothing.toDiagram
      (fun E _ hE => if_neg fun h => hE h.1.symm) fun h => absurd (Finset.mem_univ _) h]
    simp only [true_and]
  · intro x hx
    by_contra hxS
    have h1 := hS x hxS
    have h2 := hN ((P.X x.1).X x.2).smoothing.toDiagram
    refine hx ?_
    rw [ShiftedDotted.leastExponent_eq] at h1
    simp only
    split_ifs with h
    · rw [coeff_mul_loopSeries_pow _ _ _ (by push_cast; omega), mul_zero]
    · rfl

/-- The expansion of rational functions maps the loop value to the loop value. -/
theorem algebraMap_loopValue :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩ (RatFunc.X + RatFunc.X⁻¹) = loopSeries := by
  rw [map_add, map_inv₀]
  have hX : algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = single (1 : ℤ) 1 := RatFunc.coe_X
  rw [hX, HahnSeries.inv_single, inv_one]
  rfl

/-- The expansion of an element over rational functions is its change of coefficients. -/
theorem laurentExpand_eq_mapCoeff
    (x : TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) :
    laurentExpand x =
      TL.mapCoeff (algebraMap (RatFunc ℚ) ℚ⸨X⸩) _ n algebraMap_loopValue x := by
  refine (TL.basis ℚ⸨X⸩ loopSeries n).repr.injective (Finsupp.ext fun E => ?_)
  rw [laurentExpand, Module.Basis.repr_sum_self]
  rfl

/-- The Chebyshev values at the loop value `q + q⁻¹` are not zero: times `q - q⁻¹` they are
`q ^ (j + 1) - q⁻¹ ^ (j + 1)`. -/
theorem isUnit_eval_S_loopValue (j : ℕ) :
    IsUnit ((Polynomial.Chebyshev.S (RatFunc ℚ) j).eval (RatFunc.X + RatFunc.X⁻¹)) := by
  set q : RatFunc ℚ := RatFunc.X with hq
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  have key : ∀ k : ℕ, (q - q⁻¹) * (Polynomial.Chebyshev.S (RatFunc ℚ) k).eval (q + q⁻¹) =
      q ^ (k + 1) - q⁻¹ ^ (k + 1) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp [Polynomial.Chebyshev.S_one]; ring
    | more k h0 h1 =>
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      push_cast at h1
      linear_combination (q + q⁻¹) * h1 - h0 +
        (q ^ (k + 1) - q⁻¹ ^ (k + 1)) * mul_inv_cancel₀ hq0
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have h1 := key j
  rw [h, mul_zero, eq_comm, sub_eq_zero] at h1
  have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (2 * (j + 1))) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, map_one, RatFunc.algebraMap_X, ← hq, two_mul, pow_add]
    conv_lhs => arg 1; rw [h1]
    rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h2)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  omega

/-- The class of a complex of finite type with the unshifted identity in degree `0` as its only
summand without turnbacks, which every turnback on top makes contractible, is the expansion of the
Jones–Wenzl element over the rational functions, read in `q ^ σ`. -/
theorem signedClass_eq_laurentExpand (hc : StepsByOne c) (hP : ShiftedDotted.HasFiniteType σ P)
    (hb : boundedAbove P)
    (hid : ∃ x : Σ p, (P.X p).ι, x.1 = 0 ∧ ((P.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((P.X x.1).X x.2) ∧
      ∀ y, y ≠ x → HasTurnback ((P.X y.1).X y.2).smoothing.toDiagram)
    (hgen : ∀ i (hi : i + 1 < n), IsContractibleComplex
      (stackComplex hc (turnbackComplex ℚ c i hi) P
        (boundedAbove_turnbackComplex c i hi) hb)) :
    signedClass hP =
      laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) := by
  have hΔ : ∀ j : ℕ, j < n →
      IsUnit ((Polynomial.Chebyshev.S (RatFunc ℚ) j).eval (RatFunc.X + RatFunc.X⁻¹)) :=
    fun j _ => isUnit_eval_S_loopValue j
  rw [laurentExpand_eq_mapCoeff]
  refine ((TemperleyLiebB.isJonesWenzlIdempotent_jonesWenzl hΔ).mapCoeff_eq _ algebraMap_loopValue
    ?_ fun i hi => ?_).symm
  · obtain ⟨x₀, hdeg, hs, ⟨hd, hl⟩, hother⟩ := hid
    show (TL.basis ℚ⸨X⸩ loopSeries n).repr (signedClass hP) (Diagram.id n) = 1
    rw [repr_signedClass]
    ext m
    rw [ShiftedDotted.classSeries, SummableFamily.coeff_hsum, finsum_eq_single _ x₀]
    · refine (coeff_classTerm_diagramPairing P _ x₀ m).trans ?_
      rw [if_pos hd, hs, hl, mul_zero, pow_zero, mul_one, hdeg]
      simp
    · intro y hy
      exact (coeff_classTerm_diagramPairing P _ y m).trans (if_neg (hother y hy).ne_id)
  · obtain ⟨h, he⟩ := exists_signedClass_stack_diagram hc (Diagram.cupCap i hi) hP hb
    exact he.symm.trans (signedClass_eq_zero hc h (hgen i hi))

end BarNatan
