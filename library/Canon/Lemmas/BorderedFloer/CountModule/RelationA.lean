/-
The A∞ relations of the counts from a parity identity of the counts themselves.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.PathSum
import Canon.Lemmas.BorderedFloer.CountModule.AlgebraTerms

/-!
# The A∞ relations from the parity identities

The A∞ relations of the operations defined by the counts follow from one identity for each pair of
generators and each sequence of non-empty sets of chords that the pairs allow: the number of
two-story buildings, plus the counts with one set differentiated, plus those with two neighbouring
sets multiplied, is even.

## Main results

* `BorderedFloer.typeAOperation_relation`: the A∞ relations.
* `BorderedFloer.exists_isTypeAModule_of_parity`: the type A module.
-/

open Finset FurtherNotions

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  (J : H.StructureFamily)

/-- The pairs met along a sequence of sets of chords let each set carry a section. -/
def IsChordChain (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Finset (Fin (4 * k) × Fin (4 * k))) → Prop
  | _, [] => True
  | s, ρ :: ρs =>
    (∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s) ∧
      IsChordChain Z (pairsAfter Z s ρ) ρs

/-- The parity identity: two-story buildings, differentiated sets of chords and multiplied sets of
chords together are even in number. -/
def CountParity [Fintype H.Generator] : Prop :=
  ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
    (∑ y, ∑ j ∈ range (ρs.length + 1),
        H.curveCount J x y (ρs.take j) * H.curveCount J y z (ρs.drop j)) +
      chordDiffTerms Z (H.occupied x) ρs (H.curveCount J x z) +
      chordMergeTerms Z (H.occupied x) ρs (H.curveCount J x z) = 0

open Classical in
/-- The part of the operations that the idempotents contribute. -/
noncomputable def idempotentPart (x : H.Generator) :
    List (MatchedAlgebra Z) → H.Generator → ZMod 2
  | [a], y => if x = y then a.coeffAt (H.occupied x) ∅ else 0
  | _, _ => 0

/-- The operations are the idempotent part and a weighted sum of counts. -/
theorem typeAOperation_eq_weightedSum (x y : H.Generator) (as : List (MatchedAlgebra Z)) :
    H.typeAOperation J x as y =
      idempotentPart H x as y + weightedSum (H.occupied x) as (H.curveCount J x y) := by
  classical
  rw [typeAOperation_eq, weightedSum]
  congr 1
  rcases as with _ | ⟨a, _ | ⟨b, as⟩⟩
  · simp [idempotentPart]
  · by_cases h : x = y <;> simp [idempotentPart, h]
  · simp [idempotentPart]

variable {H J}

/-- A non-zero product of coefficients runs along a chain. -/
theorem isChordChain_of_inputProduct : ∀ (as : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
    inputProduct Z s as ρs ≠ 0 → IsChordChain Z s ρs
  | [], s, [], _ => trivial
  | [], s, _ :: _, h => absurd rfl h
  | _ :: _, s, [], h => absurd rfl h
  | a :: as, s, ρ :: ρs, h => by
    rw [inputProduct] at h
    refine ⟨?_, isChordChain_of_inputProduct as _ ρs (right_ne_zero_of_mul h)⟩
    by_contra e
    exact left_ne_zero_of_mul h (dif_neg e)

/-- The last term is the sum over the inputs before the last times its idempotent part. -/
theorem weightedSum_dropLast (t : Finset (Fin (2 * k))) : ∀ (as : List (MatchedAlgebra Z))
    (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    (∀ ρs, F ρs ≠ 0 → occupiedAfter Z s ρs = t) →
    weightedSum s (a :: as).dropLast F *
        ((a :: as).getLast (List.cons_ne_nil a as)).coeffAt t ∅ = chordLastTerm s (a :: as) F
  | [], a, s, F, h => by
    simp only [List.dropLast_singleton, List.getLast_singleton, weightedSum_nil, chordLastTerm]
    by_cases hF : F [] = 0
    · simp [hF]
    · obtain rfl : s = t := h [] hF
      exact mul_comm _ _
  | b :: as, a, s, F, h => by
    simp only [List.dropLast_cons_cons, List.getLast_cons (List.cons_ne_nil b as),
      weightedSum_cons, Finset.sum_mul, chordLastTerm, mul_assoc]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [weightedSum_dropLast t as b (pairsAfter Z s ρ) fun t => F (ρ :: t)]
    exact fun ρs hρs => h (ρ :: ρs) hρs

variable [Fintype H.Generator]

/-- Two idempotent parts. -/
theorem sum_unitPart_unitPart (x z : H.Generator) (as : List (MatchedAlgebra Z)) :
    ∑ j ∈ range (as.length + 1), ∑ y,
        idempotentPart H x (as.take j) y * idempotentPart H y (as.drop j) z =
      (match as with
        | [a, b] => idempotentPart H x [a] z * b.coeffAt (H.occupied x) ∅
        | _ => 0) := by
  classical
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩
  · simp [idempotentPart]
  · simp [Finset.sum_range_succ, idempotentPart]
  · rw [Finset.sum_eq_single 1]
    · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      by_cases h : x = z
      · subst h; simp [idempotentPart]
      · simp [idempotentPart, h, ite_mul]
    · intro j hj hj1
      obtain rfl | rfl : j = 0 ∨ j = 2 := by
        simp only [List.length_cons, List.length_nil, Finset.mem_range] at hj; omega
      all_goals simp [idempotentPart]
    · simp
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
    rcases j with _ | _ | j <;> simp [idempotentPart]

/-- An idempotent part followed by a weighted sum. -/
theorem sum_unitPart_weightedSum (x : H.Generator) (a : MatchedAlgebra Z)
    (as : List (MatchedAlgebra Z))
    (F : H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    ∑ j ∈ range ((a :: as).length + 1), ∑ y, idempotentPart H x ((a :: as).take j) y *
        weightedSum (H.occupied y) ((a :: as).drop j) (F y) =
      a.coeffAt (H.occupied x) ∅ * weightedSum (H.occupied x) as (F x) := by
  classical
  rw [Finset.sum_eq_single 1]
  · simp [idempotentPart, ite_mul]
  · intro j hj hj1
    rcases j with _ | _ | j
    · simp [idempotentPart]
    · exact absurd rfl hj1
    · refine Finset.sum_eq_zero fun y _ => ?_
      rcases as with _ | ⟨b, as⟩
      · simp only [List.length_cons, List.length_nil, Finset.mem_range] at hj; omega
      · simp [idempotentPart]
  · simp

/-- A weighted sum followed by an idempotent part. -/
theorem sum_weightedSum_unitPart (s : Finset (Fin (2 * k)))
    (F : H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (hF : ∀ y ρs, F y ρs ≠ 0 → occupiedAfter Z s ρs = H.occupied y) (z : H.Generator)
    (a : MatchedAlgebra Z) (as : List (MatchedAlgebra Z)) :
    ∑ j ∈ range ((a :: as).length + 1), ∑ y,
        weightedSum s ((a :: as).take j) (F y) * idempotentPart H y ((a :: as).drop j) z =
      chordLastTerm s (a :: as) (F z) := by
  classical
  rw [Finset.sum_eq_single as.length, ← weightedSum_dropLast (H.occupied z) as a s (F z) (hF z)]
  · rw [show (a :: as).take as.length = (a :: as).dropLast by
        simp [List.dropLast_eq_take],
      show (a :: as).drop as.length = [(a :: as).getLast (List.cons_ne_nil a as)] by
        conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a as)]
        rw [List.drop_left' (by simp)]]
    simp [idempotentPart, mul_ite]
  · intro j hj hne
    refine Finset.sum_eq_zero fun y _ => ?_
    have hlen : ((a :: as).drop j).length ≠ 1 := by
      simp only [List.length_drop, List.length_cons, Finset.mem_range] at hj ⊢; omega
    rcases hd : (a :: as).drop j with _ | ⟨c, _ | ⟨d, l⟩⟩
    · simp [idempotentPart]
    · exact absurd (by simp [hd]) hlen
    · simp [idempotentPart]
  · simp

omit [Fintype H.Generator] in
/-- Two weighted sums over a splitting are one weighted sum. -/
theorem sum_weightedSum_weightedSum {G : Type*} [Fintype G] (s : Finset (Fin (2 * k)))
    (t : G → Finset (Fin (2 * k))) (F F' : G → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (hF : ∀ y ρs, F y ρs ≠ 0 → occupiedAfter Z s ρs = t y) (as : List (MatchedAlgebra Z)) :
    ∑ j ∈ range (as.length + 1), ∑ y,
        weightedSum s (as.take j) (F y) * weightedSum (t y) (as.drop j) (F' y) =
      weightedSum s as fun ρs => ∑ y, ∑ j ∈ range (as.length + 1),
        F y (ρs.take j) * F' y (ρs.drop j) := by
  rw [Finset.sum_comm]
  simp only [weightedSum_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j hj => ?_
  rw [weightedSum_mul (t y) (as.drop j) (F' y) (as.take j) _ _ (hF y), List.take_append_drop]
  have hjn : j ≤ as.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp [List.length_take, min_eq_left hjn]

/-- The idempotent parts of the algebra terms. -/
theorem algebraTerms_unitPart (x z : H.Generator) (as : List (MatchedAlgebra Z)) :
    algebraTerms (borderedDGA Z) (fun as => matrixRows fun x y => idempotentPart H x as y) as x z =
      (match as with
        | [a, b] => idempotentPart H x [a] z * b.coeffAt (H.occupied x) ∅
        | _ => 0) := by
  classical
  simp only [algebraTerms, Pi.add_apply, Finset.sum_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply, matrixRows_apply]
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩
  · simp
  · simp [idempotentPart, borderedDGA, coeffAt_differential, diffConstant_empty_result]
  · have hc : (a * b).coeffAt (H.occupied x) ∅ =
        a.coeffAt (H.occupied x) ∅ * b.coeffAt (H.occupied x) ∅ := by
      rw [coeffAt_mul, Finset.sum_eq_single ∅, Finset.sum_eq_single ∅, pairsAfter_empty,
        mulConstant_empty_left]
      · rw [show (chordElement Z ∅).coeffAt (H.occupied x) ∅ =
            (1 : MatchedAlgebra Z).coeffAt (H.occupied x) ∅ from rfl, coeffAt_one, if_pos rfl,
          mul_one]
      · intro σ _ hσ
        rw [mulConstant_empty_result (.inr (Finset.nonempty_iff_ne_empty.2 hσ)), mul_zero]
      · simp
      · intro ρ _ hρ
        exact Finset.sum_eq_zero fun σ _ => by
          rw [mulConstant_empty_result (.inl (Finset.nonempty_iff_ne_empty.2 hρ)), mul_zero]
      · simp
    simp [idempotentPart, Fin.sum_univ_two, hc, ite_mul]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro l _
      have hlen : 2 ≤ ((a :: b :: c :: as).take (l : ℕ) ++ ((a :: b :: c :: as)[(l : ℕ)] *
          (a :: b :: c :: as)[(l : ℕ) + 1]) :: (a :: b :: c :: as).drop ((l : ℕ) + 2)).length := by
        have := l.2
        simp only [List.length_append, List.length_cons, List.length_take, List.length_drop] at *
        omega
      revert hlen
      generalize (a :: b :: c :: as).take (l : ℕ) ++ _ = L
      rintro hlen
      rcases L with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [idempotentPart]
    · intro l _
      have hlen : 2 ≤ ((a :: b :: c :: as).set (l : ℕ)
          ((borderedDGA Z).d (a :: b :: c :: as)[(l : ℕ)])).length := by simp
      revert hlen
      generalize (a :: b :: c :: as).set (l : ℕ) _ = L
      rintro hlen
      rcases L with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [idempotentPart]

/-- **The A∞ relations of the counts.** -/
theorem typeAOperation_relation (hend : EndsOccupied H J) (hpar : CountParity H J)
    (as : List (MatchedAlgebra Z)) :
    splitSum (fun as => matrixRows fun x y => H.typeAOperation J x as y)
        (fun as => matrixRows fun x y => H.typeAOperation J x as y) as +
      algebraTerms (borderedDGA Z)
        (fun as => matrixRows fun x y => H.typeAOperation J x as y) as = 0 := by
  classical
  ext x z
  have hU := algebraTerms_unitPart x z as
  simp only [algebraTerms, Pi.add_apply, Finset.sum_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply, matrixRows_apply] at hU
  simp only [splitSum_apply, algebraTerms, Pi.add_apply, Finset.sum_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply, matrixRows_apply, Pi.zero_apply, Finsupp.zero_apply,
    typeAOperation_eq_weightedSum, add_mul, mul_add, Finset.sum_add_distrib, sum_unitPart_unitPart]
  rw [sum_weightedSum_weightedSum (H.occupied x) H.occupied (H.curveCount J x)
    (fun y => H.curveCount J y z) (hend x)]
  have hzero : weightedSum (H.occupied x) as (fun ρs =>
      (∑ y, ∑ j ∈ range (as.length + 1),
        H.curveCount J x y (ρs.take j) * H.curveCount J y z (ρs.drop j)) +
      chordDiffTerms Z (H.occupied x) ρs (H.curveCount J x z) +
      chordMergeTerms Z (H.occupied x) ρs (H.curveCount J x z)) = 0 := by
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    beta_reduce
    by_cases hp : inputProduct Z (H.occupied x) as (List.ofFn ρ) = 0
    · rw [hp, mul_zero]
    · have h := hpar x z (List.ofFn ρ) (fun σ hσ => ?_) (isChordChain_of_inputProduct _ _ _ hp)
      · rw [List.length_ofFn] at h
        rw [h, zero_mul]
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 hσ
        exact (Finset.mem_filter.1 hρ).2 i
  rw [weightedSum_add, weightedSum_add] at hzero
  have hdiff := sum_weightedSum_differential as (H.occupied x) (H.curveCount J x z)
  rcases as with _ | ⟨a, as⟩
  · simp [idempotentPart, weightedSum_nil, chordDiffTerms, chordMergeTerms] at hzero ⊢
    exact hzero
  · have hmul := sum_weightedSum_mul as a (H.occupied x) (H.curveCount J x z)
    rw [sum_unitPart_weightedSum x a as fun y => H.curveCount J y z,
      sum_weightedSum_unitPart (H.occupied x) (H.curveCount J x) (hend x)]
    simp only [borderedDGA] at hU ⊢
    grind

/-- **The type A module of the counts, from their parity.** -/
theorem exists_isTypeAModule_of_parity (hJ : J ∈ H.admissibleStructures) (hend : EndsOccupied H J)
    (hpar : CountParity H J) :
    ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M :=
  exists_isTypeAModule H J hJ hend (typeAOperation_relation hend hpar)

end BorderedFloer
