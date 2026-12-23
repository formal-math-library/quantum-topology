/-
Operators on states of bounded order that multiply with a series for each field or put one in.
-/
import Canon.FieldTheoryResults.BVBFV.BoundedOrder
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates

/-!
# Operators on the letters of the composite fields

Multiplying a state with a series in `ħ` that depends on the letters of its composite fields gives a
state: with their number, or with the power that rescales a boundary field.  On finitely many points
so does putting in a field.

## Main definitions

* `FieldTheoryResults.BVBFV.factorOperator`: multiplying with a series.
* `FieldTheoryResults.BVBFV.countOperator`: counting the fields of a letter.
* `FieldTheoryResults.BVBFV.letterNumberOperator`: counting the letters of all composite fields.
* `FieldTheoryResults.BVBFV.insertionOperator`: putting in a field.
* `FieldTheoryResults.BVBFV.letterState`: the value of a letter at a point, as a state.
* `FieldTheoryResults.BVBFV.constantOne`: the constant one, as a state.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The composite fields of a list of variables, each with its part of the boundary and its letters
in any order. -/
def compositeLetters (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    Multiset (Bool × Multiset ι) :=
  l.filterMap fun x => (CompositeIndex.block? x.1).map fun b => (b.1, (b.2 : Multiset ι))

theorem compositeLetters_append (l l' : List (compositeSpace n N ι ρ aPart deg).Point) :
    compositeLetters (l ++ l') = compositeLetters l + compositeLetters l' :=
  congrArg _ List.filterMap_append

theorem compositeLetters_field (inA : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    compositeLetters ((⟨Sum.inr (inA, I, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) :: l) =
      (inA, ↑I.1) ::ₘ compositeLetters l :=
  rfl

/-- The number of fields of one letter in a list of variables. -/
def letterCount (inA : Bool) (i : ι) (l : List (compositeSpace n N ι ρ aPart deg).Point) : ℕ :=
  (compositeLetters l).count (inA, {i})

theorem letterCount_eq_countP (inA : Bool) (i : ι)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    letterCount inA i l = l.countP (IsFieldOf inA ⟨[i], List.cons_ne_nil _ _⟩ ·) := by
  refine (List.countP_filterMap ..).trans (List.countP_congr fun x _ => ?_)
  obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
  · exact iff_of_false (fun h => nomatch h) fun h => nomatch (of_decide_eq_true h).choose_spec
  · have h : (inA, ({i} : Multiset ι)) = (b, (I.1 : Multiset ι)) ↔
        b = inA ∧ I = ⟨[i], List.cons_ne_nil _ _⟩ := by
      rw [Prod.mk.injEq, Subtype.ext_iff]
      exact and_congr eq_comm (eq_comm.trans Multiset.coe_eq_singleton)
    exact decide_eq_true_iff.trans (h.trans (decide_eq_true_iff.trans
      (isFieldOf_inr (c := (b, I, q)) (α := α))).symm)

theorem letterCount_field (inA : Bool) (i : ι)
    (α : SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    letterCount inA i (fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ α :: l) =
      letterCount inA i l + 1 := by
  rw [letterCount, letterCount, fieldVariable, compositeLetters_field]
  exact Multiset.count_cons_self _ _

/-- The number of letters of all composite fields on one part of the boundary. -/
def letterNumber (inA : Bool) (l : List (compositeSpace n N ι ρ aPart deg).Point) : ℕ :=
  ((compositeLetters l).map fun b => if b.1 = inA then b.2.card else 0).sum

theorem letterNumber_field (inA b : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α : sideForms n N (bif b then aPart else aPartᶜ) q)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    letterNumber inA ((⟨Sum.inr (b, I, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) :: l) =
      (if b = inA then I.1.length else 0) + letterNumber inA l := by
  rw [letterNumber, compositeLetters_field, Multiset.map_cons, Multiset.sum_cons]
  rfl

/-- It is the sum over the words of their length times the number of their fields. -/
theorem finsum_length_mul_countP (inA : Bool)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    (Function.support fun I : {I : List ι // I ≠ []} =>
      I.1.length * l.countP (IsFieldOf inA I ·)).Finite ∧
    ∑ᶠ I : {I : List ι // I ≠ []}, I.1.length * l.countP (IsFieldOf inA I ·) =
      letterNumber inA l := by
  induction l with
  | nil => simp [letterNumber, compositeLetters]
  | cons x l ih =>
    have h : (Function.support fun I : {I : List ι // I ≠ []} =>
        I.1.length * if IsFieldOf inA I x then 1 else 0).Finite ∧
        letterNumber inA (x :: l) = letterNumber inA l +
          ∑ᶠ I : {I : List ι // I ≠ []}, I.1.length * if IsFieldOf inA I x then 1 else 0 := by
      obtain ⟨r | ⟨b, J, q⟩, α⟩ := x
      · have h0 : ∀ I, ¬ IsFieldOf inA I
            (⟨Sum.inl r, α⟩ : (compositeSpace n N ι ρ aPart deg).Point) := fun I ⟨q, h⟩ => nomatch h
        simp [h0, letterNumber, compositeLetters, CompositeIndex.block?]
      · have h0 : ∀ I, IsFieldOf inA I
            (⟨Sum.inr (b, J, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) ↔ b = inA ∧ J = I :=
          fun I => isFieldOf_inr
        have h1 : ∀ I ≠ J, (I.1.length * if IsFieldOf inA I
            (⟨Sum.inr (b, J, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) then 1
            else 0) = 0 :=
          fun I hI => by rw [if_neg fun h => hI ((h0 I).1 h).2.symm, mul_zero]
        refine ⟨(Set.finite_singleton J).subset fun I hI => by_contra fun h => hI (h1 I h), ?_⟩
        rw [finsum_eq_single _ J h1, add_comm]
        refine (letterNumber_field inA b J q α l).trans (congrArg (· + _) ?_)
        simp [h0]
    have h2 : ∀ I : {I : List ι // I ≠ []}, I.1.length * (x :: l).countP (IsFieldOf inA I ·) =
        I.1.length * l.countP (IsFieldOf inA I ·) +
          I.1.length * if IsFieldOf inA I x then 1 else 0 := fun I => by
      rw [List.countP_cons, mul_add]
      simp
    simp only [h2]
    refine ⟨(ih.1.union h.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib ih.1 h.1, ih.2, h.2]

/-- The order of a product. -/
theorem coeff_mul_eq_zero {a x : LaurentSeries ℂ} {k m e : ℤ} (ha : ∀ i < k, a.coeff i = 0)
    (hx : ∀ i < m, x.coeff i = 0) (he : e < k + m) : (a * x).coeff e = 0 := by
  rw [coeff_mul_eq_sum_Icc ha hx, Finset.Icc_eq_empty (by linarith), Finset.sum_empty]

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- **Multiplying a state with a series that depends on the letters of its composite fields** and
has no negative powers of `ħ`, an operator on states in every dimension. -/
def factorOperator (z : Multiset (Bool × Multiset ι) → LaurentSeries ℂ)
    (hz : ∀ s, ∀ e < 0, (z s).coeff e = 0) :
    Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN) where
  toFun F := by
    have h : ∀ l l' : List (compositeSpace n N ι ρ aPart deg).Point,
        compositeLetters l = compositeLetters l' →
          z (compositeLetters l) = z (compositeLetters l') := fun _ _ h => congrArg z h
    refine ⟨fun l => z (compositeLetters l) * F.1 l, ⟨⟨fun pre post j v v' => ?_,
      fun pre post j c v => ?_, fun pre post x y => ?_⟩, fun pre post b u v a a' q α => ?_,
      fun r k c => ?_⟩, ?_⟩
    · beta_reduce
      rw [F.2.1.1.1, mul_add, h (pre ++ ⟨j, v + v'⟩ :: post) (pre ++ ⟨j, v⟩ :: post) ?_,
        h (pre ++ ⟨j, v'⟩ :: post) (pre ++ ⟨j, v⟩ :: post) ?_]
      all_goals
        rw [compositeLetters_append, compositeLetters_append]
        rfl
    · beta_reduce
      rw [F.2.1.1.2.1, h (pre ++ ⟨j, c • v⟩ :: post) (pre ++ ⟨j, v⟩ :: post) ?_,
        Algebra.mul_smul_comm]
      rw [compositeLetters_append, compositeLetters_append]
      rfl
    · beta_reduce
      rw [F.2.1.1.2.2, h (pre ++ x :: y :: post) (pre ++ y :: x :: post)
        (Multiset.coe_eq_coe.2 (((List.Perm.swap y x post).append_left pre).filterMap _))]
      ring
    · have h1 := F.2.1.2.1 pre post b u v a a' q α
      beta_reduce
      erw [h1, h (pre ++ ⟨Sum.inr (b, ⟨u ++ a :: a' :: v, by simp⟩, q), α⟩ :: post)
        (pre ++ ⟨Sum.inr (b, ⟨u ++ a' :: a :: v, by simp⟩, q), α⟩ :: post) ?_]
      · ring
      · rw [compositeLetters_append, compositeLetters_append, compositeLetters_field,
          compositeLetters_field, Multiset.coe_eq_coe.2 ((List.Perm.swap a' a v).append_left u)]
    · have h : orderCoefficient (fun l => z (compositeLetters l) * F.1 l) r c = orderCoefficient
          (z (compositeLetters (variableList (n := n) (N := N) (aPart := aPart) (deg := deg) r
            (fun a => (c a).inDegree 0) fun _ => 0)) • F.1) r c := by
        funext e q β
        refine congrArg (fun w => (w * F.1 _ : LaurentSeries ℂ).coeff e) (h _ _ ?_)
        simp only [compositeLetters, variableList, List.filterMap_append, List.ofFn_eq_map,
          List.filterMap_map]
        rfl
      rw [h]
      exact F.2.1.2.2.smul _ r k c
    · obtain ⟨-, c, hc⟩ := F.2
      refine ⟨c, fun l e he => coeff_mul_eq_zero (k := 0) (m := e + 1) (hz _)
        (fun i hi => hc l i (by linarith)) (by linarith)⟩
  map_add' F G := Subtype.ext (funext fun l => mul_add _ _ _)
  map_smul' z F := Subtype.ext (funext fun l => mul_left_comm _ _ _)

/-- A number has no powers of `ħ`. -/
theorem coeff_natCast_eq_zero (m : ℕ) {e : ℤ} (he : e < 0) : (m : LaurentSeries ℂ).coeff e = 0 := by
  rw [← nsmul_one, HahnSeries.coeff_nsmul, Pi.smul_apply, HahnSeries.coeff_one, if_neg he.ne,
    smul_zero]

/-- **Counting the fields of one letter**, an operator on states in every dimension. -/
def countOperator (inA : Bool) (i : ι) :
    Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN) :=
  factorOperator oN (fun s => s.count (inA, {i})) fun _ _ => coeff_natCast_eq_zero _

/-- **Counting the letters of all composite fields** on one part of the boundary. -/
def letterNumberOperator (inA : Bool) :
    Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN) :=
  factorOperator oN (fun s => ((s.map fun b => if b.1 = inA then b.2.card else 0).sum : ℕ))
    fun _ _ => coeff_natCast_eq_zero _

/-- The series `ħ (1 + t ħ)` and `ħ (1 + t ħ)⁻¹` have no constant term. -/
theorem scalingSeries (t : ℝ) :
    (1 + HahnSeries.single 1 (t : ℂ) : LaurentSeries ℂ) ≠ 0 ∧
    (∀ e < 1, (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ)) :
      LaurentSeries ℂ).coeff e = 0) ∧
    ∀ e < 1, (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ :
      LaurentSeries ℂ).coeff e = 0 := by
  set z : LaurentSeries ℂ := 1 + HahnSeries.single 1 (t : ℂ)
  have h0 : z.coeff 0 ≠ 0 := by simp [z]
  have hlow : ∀ e < 0, z.coeff e = 0 := fun e he => by simp [z, he.ne, (show e ≠ 1 by omega)]
  have hne : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  have hord : z.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) (not_lt.1 fun h => ?_)
    exact HahnSeries.coeff_order_eq_zero.not.2 hne (hlow _ h)
  have hinv : (z⁻¹).order = 0 := by
    have h := HahnSeries.order_mul hne (inv_ne_zero hne)
    rw [mul_inv_cancel₀ hne, HahnSeries.order_one, hord, zero_add] at h
    exact h.symm
  refine ⟨hne, fun e he => ?_, fun e he => ?_⟩
  · rw [HahnSeries.coeff_single_mul, hlow _ (by omega), mul_zero]
  · rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_eq_zero_of_lt_order (by omega), mul_zero]

section Points

variable {N : Type} [TopologicalSpace N] [DiscreteTopology N] [Finite N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N)

/-- Putting in a field, an operator on the states of finitely many points. -/
def insertionOperator (x : (boundarySpace 0 N ι aPart).Point) :
    Module.End (LaurentSeries ℂ) (boundedOrderStates ι Empty aPart Empty.elim oN) where
  toFun F := by
    refine ⟨fun l => F.1 (x :: l), (mem_stateSpace_iff_of_dim_zero oN).2
      ⟨insertion_mem F.2.1.1 x, fun pre => F.2.1.2.1 (x :: pre)⟩, ?_⟩
    obtain ⟨-, c, hc⟩ := F.2
    refine ⟨c - listWeight [x], fun l e he => hc _ e ?_⟩
    simp only [listWeight, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at he ⊢
    linarith
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the letter `i` at the point `z`, as a state. -/
def letterState (i : ι) (z : N) : boundedOrderStates ι Empty aPart Empty.elim oN := by
  refine ⟨PointFunctional.endValue aPart i z 0 1, (mem_stateSpace_iff_of_dim_zero oN).2
    ⟨PointFunctional.endValue_mem i z 0 1, fun pre post inA u v a b q α => ?_⟩, 1, fun l e he => ?_⟩
  · have h0 : ∀ w : {I : List ι // I ≠ []}, 2 ≤ w.1.length → PointFunctional.endValue aPart i z 0 1
        (pre ++ (⟨Sum.inr (inA, w, q), α⟩ : (boundarySpace 0 N ι aPart).Point) :: post) = 0 := by
      intro w h2
      by_cases hl : pre = [] ∧ post = []
      · obtain ⟨rfl, rfl⟩ := hl
        exact if_neg fun h => by simp [h] at h2
      · refine PointFunctional.endValue_of_length i z 0 1 fun h => hl ?_
        simp only [List.length_append, List.length_cons] at h
        exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    rw [h0 ⟨u ++ a :: b :: v, by simp⟩ (by simp; omega), h0 ⟨u ++ b :: a :: v, by simp⟩
      (by simp; omega), mul_zero]
  · by_cases hl : l.length = 1
    · obtain ⟨⟨j | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
      · exact j.2.2.elim
      · have h : PointFunctional.endValue aPart i z 0 1 [⟨Sum.inr (b, I, q), α⟩] =
            if I.1 = [i] then HahnSeries.single 0 (1 * ((α.1 z fun _ => 0 : ℝ) : ℂ)) else 0 := rfl
        rw [h]
        split_ifs with hI
        · refine HahnSeries.coeff_single_of_ne fun h0 => ?_
          simp [listWeight, h0, hI] at he
        · rfl
    · rw [PointFunctional.endValue_of_length i z 0 1 hl]
      rfl

/-- It takes the value of a letter to the constant one. -/
theorem insertionOperator_letterState (i : ι) {z : N} (hz : z ∈ aPart) :
    (insertionOperator oN (fieldVariable true ⟨[i], List.cons_ne_nil _ _⟩ ⟨0, pointField aPart z⟩)
      (letterState oN i z)).1 [] = 1 := by
  have h : (insertionOperator oN (fieldVariable true ⟨[i], List.cons_ne_nil _ _⟩
      ⟨0, pointField aPart z⟩) (letterState oN i z)).1 [] =
      if ([i] : List ι) = [i] then HahnSeries.single 0
        (1 * (((pointField aPart z).1 z fun _ => 0 : ℝ) : ℂ)) else 0 := rfl
  rw [h, if_pos rfl]
  simp [pointField, hz]

/-- It has degree one. -/
theorem hasDegree_letterState (i : ι) {z : N} (hz : z ∈ aPart) :
    HasDegree 1 (letterState (aPart := aPart) oN i z).1 := by
  intro l hdeg
  by_cases hl : l.length = 1
  · obtain ⟨⟨j | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
    · exact j.2.2.elim
    · have h : (letterState oN i z).1 [⟨Sum.inr (b, I, q), α⟩] =
          if I.1 = [i] then HahnSeries.single 0 (1 * ((α.1 z fun _ => 0 : ℝ) : ℂ)) else 0 := rfl
      rw [h]
      split_ifs with hI
      · have h0 : α.1 z = 0 := by
          rcases q with _ | q
          · cases b
            · exact α.2.2 z fun h => h hz
            · refine absurd ?_ hdeg
              simp [GradedSpace.listDegree, compositeSpace, compositeDegree, hI]
          · rw [ResidualStates.sideForms_eq_zero (Nat.succ_ne_zero q) α]
            rfl
        rw [h0]
        simp
      · rfl
  · exact PointFunctional.endValue_of_length i z 0 1 hl

/-- It has one field of the letter. -/
theorem letterCount_mul_letterState (i : ι) {z : N} (hz : z ∈ aPart)
    (l : List (boundarySpace 0 N ι aPart).Point) :
    letterCount true i l * (letterState oN i z).1 l = (letterState oN i z).1 l := by
  by_cases hl : l.length = 1
  · obtain ⟨⟨j | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
    · exact j.2.2.elim
    · have h : (letterState oN i z).1 [⟨Sum.inr (b, I, q), α⟩] =
          if I.1 = [i] then HahnSeries.single 0 (1 * ((α.1 z fun _ => 0 : ℝ) : ℂ)) else 0 := rfl
      by_cases hI : I.1 = [i]
      · obtain rfl : I = ⟨[i], List.cons_ne_nil _ _⟩ := Subtype.ext hI
        cases b
        · have h0 : α.1 z = 0 := α.2.2 z fun h => h hz
          rw [h, if_pos rfl, h0]
          simp
        · rw [show letterCount true i [(⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, q), α⟩ :
              (boundarySpace 0 N ι aPart).Point)] = 1 from
            letterCount_field true i ⟨q, α⟩ [], Nat.cast_one, one_mul]
      · rw [h, if_neg hI, mul_zero]
  · rw [show (letterState oN i z).1 l = 0 from PointFunctional.endValue_of_length i z 0 1 hl,
        mul_zero]

end Points

section One

variable {N₀ : Type} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₀]
  [IsManifold (𝓡 0) ∞ N₀] [T2Space N₀] [CompactSpace N₀] {ι ρ : Type} {aPart : Set N₀} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 0) N₀}

omit [T2Space N₀] [CompactSpace N₀] in
/-- The constant one has no terms of negative order. -/
theorem one_coeff_eq_zero {l : List (compositeSpace 0 N₀ ι ρ aPart deg).Point} {e : ℤ}
    (he : 2 * e + listWeight l < 0) : (one l : LaurentSeries ℂ).coeff e = 0 := by
  rcases l with _ | ⟨x, l⟩
  · have : e ≠ 0 := fun h => by simp [h, listWeight] at he
    simp [one, this]
  · simp [one]

/-- The constant one, as a state of bounded order. -/
def constantOne : boundedOrderStates ι ρ aPart deg oN :=
  ⟨one, ResidualStates.one_mem_stateSpace _, 0, fun _ _ => one_coeff_eq_zero⟩

end One

end FieldTheoryResults.BVBFV
