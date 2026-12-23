import Canon.KhovanovRozansky.CobordismMap.Witnesses.TwoCircles
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Lemmas.KhovanovRozansky.SplitPolynomial

/-!
# `η` on the circle with four marks

The map `η` tensored with the identity outside is a morphism of the complexes, for the tests of the
maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- The entries of `η` between two choices. -/
def saddleEntry (r : MvPolynomial (Fin 4) ℚ) (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  if o 0 = e 0 ∧ o 2 = e 2 then outerSign e o • innerEntry n r e o else 0

/-- The entries of the factor of the arc from the mark `i` to the mark `j`. -/
def arcEntry (i j : Fin 4) (h g : Fin 2) : MvPolynomial (Fin 4) ℚ :=
  !![0, X j - X i; arcPoly n (X j) (X i), 0] h g

/-- The factor of an arc has no entry from a choice to itself. -/
theorem arcEntry_diag (i j : Fin 4) (x : Fin 2) (u v : MvPolynomial (Fin 4) ℚ) :
    arcEntry n i j x 0 * (if 0 = x then u else 0) + arcEntry n i j x 1 *
      (if 1 = x then v else 0) = 0 ∧
      arcEntry n i j 0 x * (if x = 0 then u else 0) +
        arcEntry n i j 1 x * (if x = 1 then v else 0) = 0 := by
  fin_cases x <;> simp [arcEntry]

/-- A change of one of four choices. -/
theorem update_four (a b c d x : Fin 2) :
    Function.update ![a, b, c, d] 0 x = ![x, b, c, d] ∧
      Function.update ![a, b, c, d] 1 x = ![a, x, c, d] ∧
      Function.update ![a, b, c, d] 2 x = ![a, b, x, d] ∧
      Function.update ![a, b, c, d] 3 x = ![a, b, c, x] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- The parities before the four arcs. -/
theorem before_four (a b c d : Fin 2) :
    before ![a, b, c, d] 0 = 0 ∧ before ![a, b, c, d] 1 = ((a : ℕ) : ZMod 2) ∧
      before ![a, b, c, d] 2 = ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) ∧
      before ![a, b, c, d] 3 = ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) + ((c : ℕ) : ZMod 2) := by
  revert a b c d
  decide

/-- An entry of `η` in terms of the eight choices. -/
theorem saddleEntry_four (r : MvPolynomial (Fin 4) ℚ) (a b c d a' b' c' d' : Fin 2) :
    saddleEntry n r ![a, b, c, d] ![a', b', c', d'] = if a' = a ∧ c' = c then
      paritySign (((a : ℕ) : ZMod 2) + (c : ℕ) + (c : ℕ) * ((b : ℕ) + (b' : ℕ))) •
        innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] else 0 :=
  rfl

set_option maxHeartbeats 8000000 in
/-- The entries anticommute with those of the factors of the arcs. -/
theorem saddle_entries_commute (r : MvPolynomial (Fin 4) ℚ) (a b c d a' b' c' d' : Fin 2) :
    (∑ i : Fin 4, paritySign (before ![a', b', c', d'] i) •
      ∑ h : Fin 2, arcEntry n i (![1, 0, 3, 2] i) (![a', b', c', d'] i) h *
        saddleEntry n r ![a, b, c, d] (Function.update ![a', b', c', d'] i h)) =
    -∑ i : Fin 4, paritySign (before ![a, b, c, d] i) •
      ∑ h : Fin 2, arcEntry n i (i + 1) h (![a, b, c, d] i) *
        saddleEntry n r (Function.update ![a, b, c, d] i h) ![a', b', c', d'] := by
  have hs := arcPoly_comm n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2)
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have hS : saddleMatrices n r = saddleShape (saddlePoly n) 1 r (X 0 : MvPolynomial (Fin 4) ℚ)
      (X 1) (X 2) (X 3) := rfl
  have hA := saddleShape_snd_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    r (X 0) (X 1) (X 2) (X 3)
  have hB := saddleShape_fst_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    r (X 0) (X 1) (X 2) (X 3)
  rw [← hS] at hA hB
  have k₀₀ := congrFun (congrFun hA 0) 0
  have k₀₁ := congrFun (congrFun hA 0) 1
  have k₁₀ := congrFun (congrFun hA 1) 0
  have k₁₁ := congrFun (congrFun hA 1) 1
  have l₀₀ := congrFun (congrFun hB 0) 0
  have l₀₁ := congrFun (congrFun hB 0) 1
  have l₁₀ := congrFun (congrFun hB 1) 0
  have l₁₁ := congrFun (congrFun hB 1) 1
  simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
    dotProduct] at k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, (update_four _ _ _ _ _).1, (update_four _ _ _ _ _).2.1,
    (update_four _ _ _ _ _).2.2.1, (update_four _ _ _ _ _).2.2.2, (before_four _ _ _ _).1,
    (before_four _ _ _ _).2.1, (before_four _ _ _ _).2.2.1, (before_four _ _ _ _).2.2.2,
    saddleEntry_four]
  by_cases ha : a' = a <;> by_cases hc : c' = c
  · subst ha hc
    have e0 : ![a', b', c', d'] 0 = a' := rfl
    have e2 : ![a', b', c', d'] 2 = c' := rfl
    have e0' : ![a', b, c', d] 0 = a' := rfl
    have e2' : ![a', b, c', d] 2 = c' := rfl
    simp only [true_and, and_true, if_true, e0, e2, e0', e2',
      (arcEntry_diag n _ _ _ _ _).1, (arcEntry_diag n _ _ _ _ _).2, smul_zero, zero_add, add_zero]
    fin_cases a' <;> fin_cases c' <;> fin_cases b <;> fin_cases d <;> fin_cases b' <;>
        fin_cases d' <;> simp [arcEntry, innerEntry, paritySign, two0] <;>
      first
        | ring1
        | linear_combination k₀₀ | linear_combination k₀₁ | linear_combination k₁₀
        | linear_combination k₁₁ | linear_combination l₀₀ | linear_combination l₀₁
        | linear_combination l₁₀ | linear_combination l₁₁
        | linear_combination -k₀₀ | linear_combination -k₀₁ | linear_combination -k₁₀
        | linear_combination -k₁₁ | linear_combination -l₀₀ | linear_combination -l₀₁
        | linear_combination -l₁₀ | linear_combination -l₁₁
  · subst ha
    generalize innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] = I
    simp only [hc, and_false, if_false, mul_zero, smul_zero, add_zero, zero_add, true_and]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hc | skip
    all_goals fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp [arcEntry, paritySign, two0]
  · subst hc
    generalize innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] = I
    simp only [ha, false_and, if_false, mul_zero, smul_zero, add_zero, zero_add, and_true]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases a <;> fin_cases a' <;> first | exact absurd rfl ha | skip
    all_goals fin_cases c' <;> fin_cases b <;> fin_cases b' <;> simp [arcEntry, paritySign, two0]
  · simp [ha, hc]

/-- The choices on the two circles are their four values. -/
theorem eq_tgtGen (γ : twoCircles.Index n) :
    γ = tgtGen n fun i => (show Fin 2 from γ (tgtPos i)) := by
  funext r
  obtain ⟨i, rfl⟩ := tgtPos_surjective r
  rfl

/-- The coefficients of the image of a choice. -/
theorem saddleImage_apply {r : MvPolynomial (Fin 4) ℚ} (e o : Fin 4 → Fin 2) :
    saddleImage n r e (tgtGen n o) = rename tgt (saddleEntry n r e o) := by
  classical
  have hinj : Function.Injective (tgtGen n) := fun u v h => funext fun i => congrFun h (tgtPos i)
  rw [saddleImage, Finsupp.finsetSum_apply, Finset.sum_eq_single (o 1, o 3)]
  · by_cases h : o 0 = e 0 ∧ o 2 = e 2
    · have ho : ![e 0, o 1, e 2, o 3] = o := by
        funext i; fin_cases i <;> simp [h.1, h.2]
      rw [saddleEntry, if_pos h, ho, map_zsmul, Finsupp.smul_apply, Finsupp.single_eq_same]
    · rw [saddleEntry, if_neg h, map_zero, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      exact fun e' => h ⟨congrFun (hinj e') 0, congrFun (hinj e') 2⟩
  · rintro ⟨u, v⟩ _ huv
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    exact fun e' => huv (Prod.ext (congrFun (hinj e') 1).symm (congrFun (hinj e') 3).symm)
  · simp

/-- The arcs of the four marks and of the two circles, as ends. -/
theorem linkArcs_get_pos (i : Fin 4) :
    fourMarks.linkArcs.get ⟨i, i.isLt.trans_le (by decide +kernel)⟩ = (src i, src (i + 1)) ∧
      twoCircles.linkArcs.get ⟨i, i.isLt.trans_le (by decide +kernel)⟩ =
        (tgt i, tgt (![1, 0, 3, 2] i)) := by
  constructor <;> fin_cases i <;> rfl

/-- The entries of the factors of the arcs. -/
theorem dEntry_pos (i : Fin 4) (h g : Fin 2) :
    rename saddleMarks (fourMarks.dEntry n (srcPos i) h g) = rename tgt (arcEntry n i (i + 1) h g) ∧
      twoCircles.dEntry n (tgtPos i) h g = rename tgt (arcEntry n i (![1, 0, 3, 2] i) h g) := by
  have hm : ∀ j, saddleMarks (src j) = tgt j := fun j => rfl
  rw [LinkMarking.dEntry, LinkMarking.dEntry, (linkArcs_get_pos i).1, (linkArcs_get_pos i).2]
  fin_cases h <;> fin_cases g <;> simp [arcEntry, arcPoly, hm, map_sum]

/-- On arcs the differential of the complex is zero. -/
theorem edgeDifferential_fourMarks (v : fourMarks.Chain n) : fourMarks.edgeDifferential
    n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add, hv, hw, add_zero]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.edgeDifferential_single, Finset.sum_eq_zero, smul_zero]
    intro r _
    obtain ⟨i, rfl⟩ := srcPos_surjective r
    simp [LinkMarking.eEntry]

/-- On arcs the differential of the complex is zero. -/
theorem edgeDifferential_twoCircles (v : twoCircles.Chain n) :
    twoCircles.edgeDifferential n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add, hv, hw, add_zero]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.edgeDifferential_single, Finset.sum_eq_zero, smul_zero]
    intro r _
    obtain ⟨i, rfl⟩ := tgtPos_surjective r
    simp [LinkMarking.eEntry]

/-- Property. `η` anticommutes with the differentials of the factorizations, for every `n`. -/
theorem saddleChainMap_anticommutes {r : MvPolynomial (Fin 4) ℚ} (v : fourMarks.Chain n) :
    twoCircles.factorDifferential n (saddleChainMap n r v) =
      -saddleChainMap n r (fourMarks.factorDifferential n v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, saddleChainMap_smul, map_smul,
      map_smul, saddleChainMap_smul, ← smul_neg]
    refine congrArg (_ • ·) (Finsupp.ext fun γ' => ?_)
    obtain ⟨e, rfl⟩ : ∃ e, γ = srcGen n e := ⟨_, eq_srcGen n γ⟩
    obtain ⟨o, rfl⟩ : ∃ o, γ' = tgtGen n o := ⟨_, eq_tgtGen n γ'⟩
    obtain ⟨a', b', c', d', rfl⟩ : ∃ a' b' c' d', o = ![a', b', c', d'] :=
      ⟨o 0, o 1, o 2, o 3, by funext i; fin_cases i <;> rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    have key := congrArg (rename tgt) (saddle_entries_commute n r a b c d a' b' c' d')
    simp only [map_sum, map_neg, map_zsmul, map_mul] at key
    rw [LinkMarking.factorDifferential_apply, LinkMarking.factorDifferential_single, map_sum,
      Finsupp.neg_apply, Finsupp.finsetSum_apply, ← tgtPos_bijective.sum_comp,
      ← srcPos_bijective.sum_comp]
    refine Eq.trans ?_ (key.trans (congrArg Neg.neg ?_))
    · refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun (s : ℤ) x => s • x)
        (congrArg paritySign ?_) (Finset.sum_congr rfl fun h _ => ?_)
      · exact (Fintype.sum_bijective (M := ZMod 2) tgtPos tgtPos_bijective
          (fun j => if j < i then ((![a', b', c', d'] j : ℕ) : ZMod 2) else 0) _ fun j =>
            if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl).symm
      · rw [saddleChainMap_single, map_one, one_smul, tgtGen_update, saddleImage_apply]
        exact congrArg (· * _) (dEntry_pos n i _ h).2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]
      refine congrArg₂ (fun (s : ℤ) x => s • x) (congrArg paritySign ?_)
        (Finset.sum_congr rfl fun h _ => ?_)
      · exact (Fintype.sum_bijective (M := ZMod 2) srcPos srcPos_bijective
          (fun j => if j < i then ((![a, b, c, d] j : ℕ) : ZMod 2) else 0) _ fun j =>
            if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl)
      · rw [srcGen_update, saddleChainMap_single, Finsupp.smul_apply, smul_eq_mul,
          saddleImage_apply]
        exact congrArg (· * _) (dEntry_pos n i h _).1.symm

/-- The total internal degree of choices on four arcs. -/
def degreeOf (e : Fin 4 → Fin 2) : ℤ := (1 - (n : ℤ)) * ∑ i, ((e i : ℕ) : ℤ)

/-- The three degrees of a choice on the circle with four marks. -/
theorem degrees_srcGen (e : Fin 4 → Fin 2) :
    ((fourMarks.tensorProduct n).2.X (fourMarks.indexEquiv n (srcGen n e)).1).parity
        (fourMarks.indexEquiv n (srcGen n e)).2 = ∑ i, ((e i : ℕ) : ZMod 2) ∧
      (fourMarks.indexEquiv n (srcGen n e)).1 = 0 ∧
      ((fourMarks.tensorProduct n).2.X (fourMarks.indexEquiv n (srcGen n e)).1).deg
        (fourMarks.indexEquiv n (srcGen n e)).2 = degreeOf n e := by
  obtain ⟨h1, h2, h3⟩ := fourMarks.degrees_indexEquiv n (srcGen n e)
  rw [← srcPos_bijective.sum_comp] at h1 h2 h3
  refine ⟨h1.trans rfl, h2.trans (Finset.sum_eq_zero fun _ _ => rfl), h3.trans ?_⟩
  rw [degreeOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show LinkMarking.genDeg n (.inr (.inl ())) (e i) = _
  generalize e i = b
  fin_cases b
  · simp [LinkMarking.genDeg]
  · simp [LinkMarking.genDeg]; ring

/-- The three degrees of a choice on the two circles. -/
theorem degrees_tgtGen (e : Fin 4 → Fin 2) :
    ((twoCircles.tensorProduct n).2.X (twoCircles.indexEquiv n (tgtGen n e)).1).parity
        (twoCircles.indexEquiv n (tgtGen n e)).2 = ∑ i, ((e i : ℕ) : ZMod 2) ∧
      (twoCircles.indexEquiv n (tgtGen n e)).1 = 0 ∧
      ((twoCircles.tensorProduct n).2.X (twoCircles.indexEquiv n (tgtGen n e)).1).deg
        (twoCircles.indexEquiv n (tgtGen n e)).2 = degreeOf n e := by
  obtain ⟨h1, h2, h3⟩ := twoCircles.degrees_indexEquiv n (tgtGen n e)
  rw [← tgtPos_bijective.sum_comp] at h1 h2 h3
  refine ⟨h1.trans rfl, h2.trans (Finset.sum_eq_zero fun _ _ => rfl), h3.trans ?_⟩
  rw [degreeOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show LinkMarking.genDeg n (.inr (.inl ())) (e i) = _
  generalize e i = b
  fin_cases b
  · simp [LinkMarking.genDeg]
  · simp [LinkMarking.genDeg]; ring

/-- The entries of `η` have the parity and degree of an odd map of internal degree `n - 1`. -/
theorem innerEntry_degree {r : MvPolynomial (Fin 4) ℚ} (hr : HasDegree r (2 * (n : ℤ) - 4))
    (e o : Fin 4 → Fin 2) (h : innerEntry n r e o ≠ 0) :
    (((o 1 : ℕ) : ZMod 2) + ((o 3 : ℕ) : ZMod 2) = ((e 1 : ℕ) : ZMod 2) +
      ((e 3 : ℕ) : ZMod 2) + 1) ∧
      ∃ d, (innerEntry n r e o).IsHomogeneous d ∧
        ((1 - (n : ℤ)) * ((o 1 : ℕ) + (o 3 : ℕ)) + 2 * (d : ℤ) =
        (1 - (n : ℤ)) * ((e 1 : ℕ) + (e 3 : ℕ)) + ((n : ℤ) - 1)) := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have hp := isHomogeneous_saddlePoly n
  have hX : ∀ i j : Fin 4, 0 < n → ((X i - X j) * r).IsHomogeneous (n - 1) := fun i j hn => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · rw [(isHomogeneous_parameter hr).1 h2, mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have := ((isHomogeneous_X ℚ i).sub (isHomogeneous_X ℚ j)).mul (isHomogeneous_parameter hr).2
      rwa [show 1 + (n - 2) = n - 1 by omega] at this
  have hone : (1 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 := isHomogeneous_one _ _
  revert h
  unfold innerEntry
  generalize e 3 = a, e 1 = b, o 1 = c, o 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    intro h <;> first | exact absurd rfl h | refine ⟨by simp [two], ?_⟩
  all_goals simp [saddleMatrices] at h ⊢
  all_goals first
    | exact hone
    | exact hone.neg
    | exact ⟨0, hone, by ring⟩
    | skip
  all_goals rcases Nat.eq_zero_or_pos n with rfl | hn
  all_goals try (refine absurd ?_ h; simp [saddlePoly, (isHomogeneous_parameter hr).1]; done)
  all_goals refine ⟨n - 1, ?_, by rw [Nat.cast_sub hn]; push_cast; ring⟩
  exacts [((hp _ _ _).neg.sub (hp _ _ _)).add (hX _ _ hn),
    ((hp _ _ _).add (hp _ _ _)).add (hX _ _ hn), (hX _ _ hn).neg.add ((hp _ _ _).add (hp _ _ _)),
    (hX _ _ hn).neg.add ((hp _ _ _).add (hp _ _ _))]

/-- `η` has parity `1` and internal degree `n - 1`. -/
theorem isHomogeneous_saddleChainMap {r : MvPolynomial (Fin 4) ℚ}
    (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    saddleMatching.IsHomogeneous n 1 0 ((n : ℤ) - 1) (saddleChainMap n r) := by
  classical
  intro ε i j v hv γ' a ha
  obtain ⟨o, rfl⟩ : ∃ o, γ' = tgtGen n o := ⟨_, eq_tgtGen n γ'⟩
  conv at ha => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  obtain ⟨γ, -, hγ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum ha)
  obtain ⟨e, rfl⟩ : ∃ e, γ = srcGen n e := ⟨_, eq_srcGen n γ⟩
  rw [saddleChainMap_single, Finsupp.smul_apply, smul_eq_mul, saddleImage_apply, saddleEntry] at hγ
  split_ifs at hγ with hout
  swap
  · simp at hγ
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hγ)
  obtain ⟨s₀, rfl, hs₀⟩ : ∃ s₀, Finsupp.mapDomain saddleMarks s₀ = s ∧
      s₀ ∈ (v (srcGen n e)).support := by
    rw [MvPolynomial.support_rename_of_injective saddleMarks.injective] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨u, rfl, hu⟩
  rw [map_zsmul] at ht
  replace ht := MvPolynomial.support_smul ht
  have hne : innerEntry n r e o ≠ 0 := fun h0 => by simp [h0] at ht
  obtain ⟨hpar, d, hd, hdeg⟩ := innerEntry_degree n hr e o hne
  obtain ⟨e1, e2, e3⟩ := hv _ _ hs₀
  obtain ⟨p1, p2, p3⟩ := degrees_srcGen n e
  obtain ⟨q1, q2, q3⟩ := degrees_tgtGen n o
  have htd : t.degree = d :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one t).trans
      (hd.rename_isHomogeneous (MvPolynomial.mem_support_iff.1 ht))
  refine ⟨?_, ?_, ?_⟩
  · rw [q1, ← e1, p1, Fin.sum_univ_four, Fin.sum_univ_four, hout.1, hout.2]
    linear_combination hpar
  · rw [q2, ← e2, p2, add_zero]
  · rw [q3, ← e3, p3, map_add, htd, Finsupp.degree_mapDomain, degreeOf, degreeOf,
      Fin.sum_univ_four, Fin.sum_univ_four, hout.1, hout.2]
    push_cast
    linear_combination hdeg

/-- `η`, tensored with the identity outside, is a morphism of parity `1` and internal degree
`n - 1` of the complexes. -/
theorem isInsideMap_saddleChainMap {r : MvPolynomial (Fin 4) ℚ}
    (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    saddleMatching.IsInsideMap n 1 0 ((n : ℤ) - 1) (saddleChainMap n r) := by
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨isOutsideLinear_saddleChainMap n,
    isHomogeneous_saddleChainMap n hr, fun v => ?_,
    0, isOutsideLinear_zero n _ _ _, isHomogeneous_zero n _ _ _ _, fun v => ?_⟩
  · rw [saddleChainMap_anticommutes, show paritySign (1 : ZMod 2) = -1 from rfl, neg_one_zsmul]
  · rw [edgeDifferential_twoCircles, edgeDifferential_fourMarks, map_zero, sub_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The marks on the two sides of a saddle map agree, and the labelling is one of the two that
differ by half a turn. -/
theorem saddle_labelling {x : Fin 4 → fourMarks.MarkVar} {x' : Fin 4 → twoCircles.MarkVar}
    (hx : ∀ i, x' i ∈ saddleMarks.toPEquiv (x i)) {j₁ j₂ : Fin fourMarks.linkArcs.length}
    {j₁' j₂' : Fin twoCircles.linkArcs.length} (hj : j₁ ≠ j₂) (hj' : j₁' ≠ j₂')
    (h₁ : saddlePositions (.inr (.inl j₁)) = none) (h₂ : saddlePositions (.inr (.inl j₂)) = none)
    (h₁' : saddlePositions.symm (.inr (.inl j₁')) = none)
    (h₂' : saddlePositions.symm (.inr (.inl j₂')) = none)
    (g₁ : fourMarks.linkArcs.get j₁ = (x 3, x 0))
    (g₁' : twoCircles.linkArcs.get j₁' = (x' 1, x' 0))
    (g₂' : twoCircles.linkArcs.get j₂' = (x' 3, x' 2)) :
    ((j₁ : ℕ) = 3 ∧ (j₂ : ℕ) = 1 ∧ (j₁' : ℕ) = 1 ∧ (j₂' : ℕ) = 3 ∧ x' = tgt) ∨
      ((j₁ : ℕ) = 1 ∧ (j₂ : ℕ) = 3 ∧ (j₁' : ℕ) = 3 ∧ (j₂' : ℕ) = 1 ∧
        x' = tgt ∘ ![2, 3, 0, 1]) := by
  have hsm : ∀ i, saddleMarks (src i) = tgt i := fun i => rfl
  have hsrc : ∀ j : Fin fourMarks.linkArcs.length, saddlePositions (.inr (.inl j)) = none →
      (j : ℕ) = 1 ∨ (j : ℕ) = 3 := fun j h => by
    have h4 : (j : ℕ) < 4 := j.isLt.trans_le (by decide +kernel)
    have hj : srcPos ⟨j, h4⟩ = .inr (.inl j) := rfl
    rw [← hj, mem_saddlePositions] at h
    split_ifs at h with hi
    simp only [Fin.ext_iff] at hi
    simp at hi
    omega
  have hget : ∀ (j : Fin twoCircles.linkArcs.length) (i : Fin 4), (j : ℕ) = i →
      twoCircles.linkArcs.get j = (tgt i, tgt (![1, 0, 3, 2] i)) := fun j i h => by
    rw [← (linkArcs_get_pos i).2]; exact congrArg _ (Fin.ext h)
  have hget₀ : ∀ (j : Fin fourMarks.linkArcs.length) (i : Fin 4), (j : ℕ) = i →
      fourMarks.linkArcs.get j = (src i, src (i + 1)) := fun j i h => by
    rw [← (linkArcs_get_pos i).1]; exact congrArg _ (Fin.ext h)
  have hn : (j₁ : ℕ) ≠ j₂ := fun h => hj (Fin.ext h)
  have hn' : (j₁' : ℕ) ≠ j₂' := fun h => hj' (Fin.ext h)
  have h0 : saddleMarks (x 0) = x' 0 := Option.some.inj (hx 0)
  rcases saddle_none_symm h₁' with e | e <;> rcases saddle_none_symm h₂' with e' | e' <;>
    try omega
  · obtain ⟨a₁, a₀⟩ := Prod.mk.inj (g₁'.symm.trans (hget j₁' 1 e))
    obtain ⟨a₃, a₂⟩ := Prod.mk.inj (g₂'.symm.trans (hget j₂' 3 e'))
    rcases hsrc j₁ h₁ with e₁ | e₁
    · obtain ⟨-, b₀⟩ := Prod.mk.inj (g₁.symm.trans (hget₀ j₁ 1 e₁))
      rw [b₀, hsm, a₀] at h0
      exact absurd (tgt_injective h0) (by decide)
    · refine .inl ⟨e₁, ?_, e, e', ?_⟩
      · rcases hsrc j₂ h₂ with e₂ | e₂ <;> omega
      · funext i; fin_cases i <;> assumption
  · obtain ⟨a₁, a₀⟩ := Prod.mk.inj (g₁'.symm.trans (hget j₁' 3 e))
    obtain ⟨a₃, a₂⟩ := Prod.mk.inj (g₂'.symm.trans (hget j₂' 1 e'))
    rcases hsrc j₁ h₁ with e₁ | e₁
    · refine .inr ⟨e₁, ?_, e, e', ?_⟩
      · rcases hsrc j₂ h₂ with e₂ | e₂ <;> omega
      · funext i; fin_cases i <;> assumption
    · obtain ⟨-, b₀⟩ := Prod.mk.inj (g₁.symm.trans (hget₀ j₁ 3 e₁))
      rw [b₀, hsm, a₀] at h0
      exact absurd (tgt_injective h0) (by decide)

set_option maxHeartbeats 1000000 in
/-- The values of a saddle map on the chains with `1` outside are those of `η` for some `r`, up to
sign. -/
theorem saddle_values {f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n}
    (hf : saddleMatching.IsMorseMap n .saddle f) :
    ∃ (c : ℚ) (r : MvPolynomial (Fin 4) ℚ), (c = 1 ∨ c = -1) ∧ HasDegree r (2 * (n : ℤ) - 4) ∧
      ∀ b d : Fin 2, f (Finsupp.single (srcGen n ![0, b, 0, d]) 1) = c • saddleChainMap n r
        (Finsupp.single (srcGen n ![0, b, 0, d]) 1) := by
  obtain ⟨-, -, -, r, hr, -, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', h₁, h₂, h₁', h₂', hx,
    g₁, -, g₁', g₂',
    hval⟩ := hf
  obtain ⟨hv, hv₂, hv₃, hv₄⟩ := hval (srcGen n fun _ => 0) (tgtGen n fun _ => 0)
    ⟨fun i => i.elim0, fun _ => rfl⟩ ⟨fun i => i.elim0, fun _ => rfl⟩
  obtain ⟨s₁, s₂, s₃, s₄⟩ := saddleChainMap_inner n (r := r)
  obtain ⟨t₁, t₂, t₃, t₄⟩ := saddleChainMap_inner n (r := rename ![2, 3, 0, 1] r)
  have hz : (fun _ : Fin 4 => (0 : Fin 2)) = ![0, 0, 0, 0] := by decide
  have v3 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] := by decide
  have v1 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] := by decide
  have v31 : Function.update ![0, 0, 0, 1] 1 (1 : Fin 2) = (![0, 1, 0, 1] : Fin 4 → Fin 2) := by
    decide
  have v13 : Function.update ![0, 1, 0, 0] 3 (1 : Fin 2) = (![0, 1, 0, 1] : Fin 4 → Fin 2) := by
    decide
  obtain ⟨r₁, r₂, r₇, r₈⟩ := DiscMatching.saddleMatrices_rotate (n := n) ![2, 3, 0, 1] rfl r
  obtain ⟨r₃, r₄, r₅, r₆⟩ :
      rename (![2, 3, 0, 1] : Fin 4 → Fin 4) ((saddleMatrices n r).1 0 1) = 1 ∧
        rename (![2, 3, 0, 1] : Fin 4 → Fin 4) ((saddleMatrices n r).1 1 1) = 1 ∧
        rename (![2, 3, 0, 1] : Fin 4 → Fin 4) ((saddleMatrices n r).2 0 0) = -1 ∧
        rename (![2, 3, 0, 1] : Fin 4 → Fin 4) ((saddleMatrices n r).2 0 1) = 1 := by
    simp [saddleMatrices]
  rcases saddle_labelling hx hj hj' h₁ h₂ h₁' h₂' g₁ g₁' g₂' with
    ⟨e₁, e₂, e₁', e₂', rfl⟩ | ⟨e₁, e₂, e₁', e₂', rfl⟩
  · refine ⟨c, r, hc, hr, fun b d => ?_⟩
    rw [srcUp n _ 3 rfl _ j₁ e₁, map_zsmul, v3, srcUp n _ 1 rfl _ j₂ e₂, v31] at hv₂
    rw [srcUp n _ 3 rfl _ j₁ e₁, v3] at hv₃
    rw [srcUp n _ 1 rfl _ j₂ e₂, v1] at hv₄
    simp only [tgtUp n (fun _ => 0) 1 rfl _ j₁' e₁', v1, tgtUp n (fun _ => 0) 3 rfl _ j₂' e₂',
      v3, map_zsmul,
      tgtUp n ![0, 1, 0, 0] 3 rfl _ j₂' e₂', v13] at hv hv₂ hv₃ hv₄
    simp [before, Fin.sum_univ_four, paritySign, Finsupp.smul_single] at hv hv₂ hv₃ hv₄
    simp only [hz] at hv hv₂ hv₃ hv₄
    fin_cases b <;> fin_cases d <;>
      simp [s₁, s₂, s₃, s₄, hv, hv₂, hv₃, hv₄, Finsupp.smul_single]
  · refine ⟨-c, rename ![2, 3, 0, 1] r,
      (hc.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]),
      HasDegree.rename _ hr, fun b d => ?_⟩
    have hrn : ∀ q : MvPolynomial (Fin 4) ℚ,
        (rename (tgt ∘ (![2, 3, 0, 1] : Fin 4 → Fin 4)) q : MvPolynomial twoCircles.MarkVar ℚ) =
          rename tgt (rename (![2, 3, 0, 1] : Fin 4 → Fin 4) q) :=
      fun q => (rename_rename (![2, 3, 0, 1] : Fin 4 → Fin 4) tgt q).symm
    simp only [hrn, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈] at hv hv₂ hv₃ hv₄
    rw [srcUp n _ 1 rfl _ j₁ e₁, map_zsmul, v1, srcUp n _ 3 rfl _ j₂ e₂, v13] at hv₂
    rw [srcUp n _ 1 rfl _ j₁ e₁, v1] at hv₃
    rw [srcUp n _ 3 rfl _ j₂ e₂, v3] at hv₄
    simp only [tgtUp n (fun _ => 0) 3 rfl _ j₁' e₁', v3, tgtUp n (fun _ => 0) 1 rfl _ j₂' e₂',
      v1, map_zsmul,
      tgtUp n ![0, 0, 0, 1] 1 rfl _ j₂' e₂', v31] at hv hv₂ hv₃ hv₄
    simp [before, Fin.sum_univ_four, paritySign, Finsupp.smul_single] at hv hv₂ hv₃ hv₄
    simp only [hz] at hv hv₂ hv₃ hv₄
    have hm01 : ∀ q, (saddleMatrices n q).1 0 1 = 1 ∧ (saddleMatrices n q).1 1 1 = 1 ∧
        (saddleMatrices n q).2 0 0 = -1 ∧ (saddleMatrices n q).2 0 1 = 1 := by
      simp [saddleMatrices]
    have hv₂' := neg_eq_iff_eq_neg.1 hv₂
    fin_cases b <;> fin_cases d <;>
      simp [t₁, t₂, t₃, t₄, hv, hv₂', hv₃, hv₄, Finsupp.smul_single, hm01, Finsupp.single_neg,
        smul_neg] <;> abel

end KhovanovRozansky.Test

end
