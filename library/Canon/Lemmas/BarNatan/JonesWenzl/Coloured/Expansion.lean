/-
The graded Euler characteristic of the complex of a coloured diagram as a series.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.DegreeComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Summands
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.SignedClass

/-!
# The Euler characteristic of a coloured diagram as a series

When the complexes in the boxes have finitely many summands above every bound on shift plus
circles, so has the complex of the diagram: in each quantum degree only finitely many summands
are visible, and the Euler characteristics of the homology are the coefficients of one series in
`q⁻¹`, the state sum with the classes of the complexes in the boxes.

## Main results

* `Diagram.PD.finite_visible_cutCableComplex`: finiteness in each degree.
* `Diagram.PD.eulerChar_cutCableComplex`: the coefficients of the series.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries

namespace BarNatan

/-- A product of summable families over finitely many index types, indexed by tuples. -/
theorem exists_piFamily : ∀ {k : ℕ} {α : Fin k → Type}
    (f : ∀ j, SummableFamily ℤ ℚ (α j)),
    ∃ g : SummableFamily ℤ ℚ (∀ j, α j),
      (∀ x, g x = ∏ j, f j (x j)) ∧ g.hsum = ∏ j, (f j).hsum
  | 0, α, f => by
    refine ⟨SummableFamily.const _ 1, fun x => ?_, ?_⟩
    · simp
    · rw [SummableFamily.hsum_unique]
      simp
  | k + 1, α, f => by
    obtain ⟨g, hg, hg'⟩ := exists_piFamily fun j : Fin k => f j.succ
    refine ⟨SummableFamily.Equiv (Fin.consEquiv α) (SummableFamily.mul (f 0) g), fun x => ?_, ?_⟩
    · rw [SummableFamily.Equiv_toFun, SummableFamily.mul_toFun, hg, Fin.prod_univ_succ]
      rfl
    · rw [SummableFamily.hsum_equiv, SummableFamily.hsum_mul, hg', Fin.prod_univ_succ]

/-- A product of monomials is a monomial. -/
theorem prod_single_eq {ι : Type*} (S : Finset ι) (a : ι → ℤ) (r : ι → ℚ) :
    ∏ j ∈ S, single (a j) (r j) = single (∑ j ∈ S, a j) (∏ j ∈ S, r j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih, single_mul_single]

/-- The sign of a number plus a sum is a product of signs. -/
theorem cast_negOnePow_natCast_add_sum {ι : Type*} (S : Finset ι) (c : ℕ) (f : ι → ℤ) :
    ((((c : ℤ) + ∑ j ∈ S, f j).negOnePow : ℤ) : ℚ) =
      (-1) ^ c * ∏ j ∈ S, (((f j).negOnePow : ℤ) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_left_comm, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul, ih, mul_left_comm]

end BarNatan

namespace Diagram

namespace PD

open BarNatan

variable {P : PD} {k : ℕ} {o : P.Orientation} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
  (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
  (hC : ∀ j, boundedAbove (C j))

/-- The number of `1`-smoothings of a state. -/
abbrev oneCount (s : (P.cable (colourMult e n)).State) : ℕ :=
  (Finset.univ.filter fun c => s c = true).card

/-- The state sum with the classes of the complexes in the boxes, as a series in `q⁻¹`. -/
noncomputable def colouredSeries
    (hfin : ∀ j, ShiftedDotted.HasFiniteType (-1) (C j)) : ℚ⸨X⸩ :=
  ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (n j) (n j),
    single (-(oneCount e n s : ℤ)) ((-1 : ℚ) ^ oneCount e n s) *
      BarNatan.loopSeries ^ stateLoops e n hn cut s E *
      ∏ j, ShiftedDotted.classSeries (hfin j) (diagramPairing (E j))

/-- The circles of a state with diagrams in the boxes are bounded. -/
theorem exists_stateLoops_le : ∃ B : ℕ, ∀ s E, stateLoops e n hn cut s E ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range (Function.uncurry (stateLoops e n hn cut))).bddAbove
  exact ⟨B, fun s E => hB (Set.mem_range_self (s, E))⟩

variable {C} (hfin : ∀ j, ShiftedDotted.HasFiniteType (-1) (C j))

include hfin in
/-- The exponents of the summands in the boxes are bounded below, read in `q⁻¹`. -/
theorem exists_le_leastExponent : ∃ L : ℤ, L ≤ 0 ∧
    ∀ j (x : Σ p, ((C j).X p).ι), L ≤ ShiftedDotted.leastExponent (-1) (((C j).X x.1).X x.2) := by
  classical
  have h : ∀ j, ∃ L : ℤ, L ≤ 0 ∧ ∀ x : Σ p, ((C j).X p).ι,
      L ≤ ShiftedDotted.leastExponent (-1) (((C j).X x.1).X x.2) := fun j => by
    obtain ⟨B, hB⟩ := ((hfin j 0).image fun x : Σ p, ((C j).X p).ι =>
      ShiftedDotted.leastExponent (-1) (((C j).X x.1).X x.2)).bddBelow
    refine ⟨min B 0, min_le_right _ _, fun x => ?_⟩
    by_cases hx : ShiftedDotted.leastExponent (-1) (((C j).X x.1).X x.2) < 0
    · exact (min_le_left _ _).trans (hB ⟨x, hx, rfl⟩)
    · exact (min_le_right _ _).trans (not_lt.1 hx)
  choose L hL hL' using h
  refine ⟨∑ j, L j, Finset.sum_nonpos fun j _ => hL j, fun j x => le_trans ?_ (hL' j x)⟩
  rw [← Finset.add_sum_erase _ L (Finset.mem_univ j)]
  have : ∑ i ∈ Finset.univ.erase j, L i ≤ 0 := Finset.sum_nonpos fun i _ => hL i
  omega

include hfin in
/-- A visible summand of the diagram has bounded exponents in every box. -/
theorem exists_visible_bound :
    ∃ B : ℤ, ∀ (Φ : (Σ r, ((cutCableComplex e n hn cut C hC).X r).ι) ≃
        (P.cable (colourMult e n)).State × ∀ j, Σ p, ((C j).X p).ι),
      (∀ w, (((cutCableComplex e n hn cut C hC).X w.1).X w.2).shift =
          oneCount e n (Φ w).1 + ∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).shift ∧
        (((cutCableComplex e n hn cut C hC).X w.1).X w.2).smoothing.loopCount =
          stateLoops e n hn cut (Φ w).1
              (fun j => (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.toDiagram) +
            ∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.loopCount) →
      ∀ w J, ShiftedDotted.Visible J (((cutCableComplex e n hn cut C hC).X w.1).X w.2) →
        J ≤ B ∧ ∀ j, ShiftedDotted.leastExponent (-1)
          (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2) ≤ B - J := by
  classical
  obtain ⟨N, hN⟩ := exists_stateLoops_le e n hn cut
  obtain ⟨L, hL0, hL⟩ := exists_le_leastExponent n hfin
  refine ⟨((P.cable (colourMult e n)).numCrossings : ℤ) + N - k * L, fun Φ hΦ w J hJ => ?_⟩
  obtain ⟨h1, h2⟩ := hΦ w
  have hcard : oneCount e n (Φ w).1 ≤ (P.cable (colourMult e n)).numCrossings :=
    (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin _))
  set l : Fin k → ℤ := fun j => ShiftedDotted.leastExponent (-1)
    (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2) with hl
  have hsum : ∑ j, l j =
      -(∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).shift) -
        ((∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.loopCount : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp [hl, ShiftedDotted.leastExponent_eq]
  have hJ' : J ≤ (((cutCableComplex e n hn cut C hC).X w.1).X w.2).shift +
      (((cutCableComplex e n hn cut C hC).X w.1).X w.2).smoothing.loopCount := hJ.2
  rw [h1, h2] at hJ'
  have hs := hN (Φ w).1 fun j => (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.toDiagram
  have hlow : (k : ℤ) * L ≤ ∑ j, l j := by
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ l L fun j _ => hL j _)
    simp
  push_cast at hJ' hsum
  refine ⟨by omega, fun j => ?_⟩
  have hj : l j + ((k : ℤ) - 1) * L ≤ ∑ i, l i := by
    rw [← Finset.add_sum_erase _ l (Finset.mem_univ j)]
    refine (add_le_add_iff_left _).2 (le_trans (le_of_eq ?_)
      (Finset.card_nsmul_le_sum _ l L fun i _ => hL i _))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub j.pos]
    simp
  show l j ≤ _
  rw [sub_mul, one_mul] at hj
  omega

include hfin in
/-- **In each quantum degree only finitely many summands of the diagram are visible.** -/
theorem finite_visible_cutCableComplex (J : ℤ) :
    {w : Σ r, ((cutCableComplex e n hn cut C hC).X r).ι |
      ShiftedDotted.Visible J (((cutCableComplex e n hn cut C hC).X w.1).X w.2)}.Finite := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_cutCableComplex_summandEquiv e n hn cut C hC
  obtain ⟨B, hB⟩ := exists_visible_bound e n hn cut hC hfin
  refine ((Set.finite_univ.prod (Set.Finite.pi fun j => hfin j (B - J + 1))).preimage
    Φ.injective.injOn).subset fun w hw => ⟨Set.mem_univ _, fun j _ => ?_⟩
  have := (hB Φ (fun w => (hΦ w).2) w J hw).2 j
  simp only [Set.mem_ofPred_eq]
  omega

/-- **The Euler characteristics are the coefficients of the series.** -/
theorem eulerChar_cutCableComplex (J : ℤ) :
    ((∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
        ((ShiftedDotted.degreeComplex (cutCableComplex e n hn cut C hC) J).homology i) : ℤ) : ℚ) =
      (colouredSeries e n hn cut C hfin).coeff (-J) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_cutCableComplex_summandEquiv e n hn cut C hC
  rw [ShiftedDotted.finsum_finrank_homology_degreeComplex
    (finite_visible_cutCableComplex e n hn cut hC hfin J)]
  let dia : ∀ j, (Σ p, ((C j).X p).ι) → TemperleyLiebB.Diagram (n j) (n j) := fun j x =>
    (((C j).X x.1).X x.2).smoothing.toDiagram
  choose g hg hg' using fun E : ∀ j, TemperleyLiebB.Diagram (n j) (n j) =>
    exists_piFamily fun j => ShiftedDotted.classFamily (hfin j) (diagramPairing (E j))
  let cst : (P.cable (colourMult e n)).State → (∀ j, TemperleyLiebB.Diagram (n j) (n j)) → ℚ⸨X⸩ :=
    fun s E => single (-(oneCount e n s : ℤ)) ((-1 : ℚ) ^ oneCount e n s) *
      BarNatan.loopSeries ^ stateLoops e n hn cut s E
  let F : (P.cable (colourMult e n)).State → SummableFamily ℤ ℚ (∀ j, Σ p, ((C j).X p).ι) :=
    fun s => ∑ E, cst s E • g E
  have hF : colouredSeries e n hn cut C hfin = ∑ s, (F s).hsum := by
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = (SummableFamily.lsum : SummableFamily ℤ ℚ _ →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) (F s)
    rw [map_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (_ * ·) (hg' E).symm
  have happ : ∀ (S : Finset (∀ j, TemperleyLiebB.Diagram (n j) (n j))) s x,
      (∑ E ∈ S, cst s E • g E) x = ∑ E ∈ S, cst s E * g E x := by
    intro S s x
    induction S using Finset.induction_on with
    | empty => rfl
    | insert E S hE ih =>
      rw [Finset.sum_insert hE, Finset.sum_insert hE, SummableFamily.add_apply, ih]
      refine congrArg (· + _) ?_
      rw [SummableFamily.smul_apply, of_symm_smul_of_eq_mul]
  have hterm : ∀ s x, (F s x) =
      single (-((oneCount e n s : ℤ) + ∑ j, (((C j).X (x j).1).X (x j).2).shift))
          ((-1 : ℚ) ^ oneCount e n s * ∏ j, (((x j).1.negOnePow : ℤ) : ℚ)) *
        BarNatan.loopSeries ^ (stateLoops e n hn cut s (fun j => dia j (x j)) +
          ∑ j, (((C j).X (x j).1).X (x j).2).smoothing.loopCount) := by
    intro s x
    rw [happ, Finset.sum_eq_single fun j => dia j (x j)]
    · rw [hg]
      have hone : ∀ j, ShiftedDotted.classFamily (hfin j) (diagramPairing (dia j (x j))) (x j) =
          single (-(((C j).X (x j).1).X (x j).2).shift) (((x j).1.negOnePow : ℤ) : ℚ) *
            BarNatan.loopSeries ^ (((C j).X (x j).1).X (x j).2).smoothing.loopCount := fun j => by
        show ShiftedDotted.classTerm (-1) (C j) _ (x j) = _
        have hp : (ShiftedDotted.underlying (((C j).X (x j).1).X (x j).2)).arcPairing =
            diagramPairing (dia j (x j)) := (arcPairing_eq_diagramPairing_iff _ _).2 rfl
        rw [ShiftedDotted.classTerm, if_pos hp]
        simp only [Units.val_neg, Units.val_one, neg_one_mul]
        rfl
      rw [Finset.prod_congr rfl fun j _ => hone j, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, prod_single_eq, Finset.sum_neg_distrib]
      simp only [cst]
      rw [mul_mul_mul_comm, single_mul_single, ← pow_add, neg_add]
    · intro E _ hE
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hE
      rw [hg, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      show ShiftedDotted.classTerm (-1) (C j) _ (x j) = 0
      have hn' : (ShiftedDotted.underlying (((C j).X (x j).1).X (x j).2)).arcPairing ≠
          diagramPairing (E j) := fun h => hj ((arcPairing_eq_diagramPairing_iff _ _).1 h).symm
      rw [ShiftedDotted.classTerm, if_neg hn']
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hF, HahnSeries.coeff_sum]
  let G : (P.cable (colourMult e n)).State × (∀ j, Σ p, ((C j).X p).ι) → ℚ :=
    fun y => (F y.1 y.2).coeff (-J)
  have hG : Function.HasFiniteSupport G :=
    ((Set.finite_univ (α := (P.cable (colourMult e n)).State)).prod
      (Set.finite_iUnion fun s => (F s).finite_co_support (-J))).subset fun y hy =>
        ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨y.1, hy⟩⟩
  trans ∑ᶠ y, G y
  · refine Eq.trans (finsum_congr fun w => ?_) (finsum_comp_equiv Φ (f := G))
    obtain ⟨hp, hm, hl⟩ := hΦ w
    show _ = (F (Φ w).1 (Φ w).2).coeff (-J)
    rw [hterm, ShiftedDotted.coeff_single_mul']
    have hsign : ((w.1.negOnePow : ℤ) : ℚ) =
        (-1) ^ oneCount e n (Φ w).1 * ∏ j, ((((Φ w).2 j).1.negOnePow : ℤ) : ℚ) := by
      rw [hp]
      exact cast_negOnePow_natCast_add_sum _ _ _
    rw [← hsign]
    refine congrArg (_ * ·) ?_
    rw [← ShiftedDotted.coeff_loopSeries_pow_neg]
    show ((BarNatan.loopSeries : ℚ⸨X⸩) ^
      (((cutCableComplex e n hn cut C hC).X w.1).X w.2).smoothing.loopCount).coeff
        (-(J - (((cutCableComplex e n hn cut C hC).X w.1).X w.2).shift)) = _
    rw [hm, hl]
    congr 1
    ring
  · rw [finsum_curry G hG, finsum_eq_sum_of_fintype]
    rfl

end PD

end Diagram
