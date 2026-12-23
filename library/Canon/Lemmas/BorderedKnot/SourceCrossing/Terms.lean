/-
The terms of the operations of a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingOutput
import Canon.Lemmas.BorderedKnot.SourceCrossing.Types

/-!
# The terms of the operations of a positive crossing

This file contains lemmas and an auxiliary definition for them only.
-/

namespace BorderedKnot.SourceCrossing

open SliceState SliceAlgebra DAOperations CrossingLocal

variable {m k i : ℕ} {S : Finset ℕ}

/-- The terms of an output. -/
theorem coeff_crossingOutput {X Y : CrossingState m k i} {T : ℕ → ℕ} {J drop : Finset ℕ}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} :
    coeff (crossingOutput (S := S) i X Y T J drop) b ≠ 0 ↔
      b.left = X.lower ∧ b.right = Y.lower ∧
        b.gens = (J \ drop).image (Equiv.swap i (i + 1)) ∧ ∀ t, (b.totalWeight t : ℤ) =
          T (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t := by
  refine ⟨eq_of_coeff_pureOf, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  have h : crossingOutput (S := S) i X Y T J drop = basisElem b := by
    refine (pureOf_eq _ _ _ b.weight _ fun t => (h4 t).symm.trans ?_).trans ?_
    · rw [PureElement.totalWeight, ← h3]
      push_cast
      rfl
    · rw [← h1, ← h2, ← h3, PureElement.ofData_self]
      rfl
  rw [h]
  exact (Finsupp.single_eq_same (a := b) (b := (1 : SliceField))).trans_ne one_ne_zero

/-- The condition of `crossingTwo`, without comparisons. -/
theorem crosses_iff (p q p' q' : ℕ) (Y : Corner) :
    (compare p q ≠ .eq ∧ ((compare (p + p') (q + q') ≠ .eq ∧
        compare (p + p') (q + q') ≠ compare p q) ∨ (compare (p + p') (q + q') = .eq ∧
      ((compare p q = .gt ∧ Y = .east) ∨ (compare p q = .lt ∧ Y = .west))))) ↔
      Crosses p q p' q' Y := by
  have key : ∀ u v : ℕ, compare u v = .lt ∧ u < v ∨ compare u v = .eq ∧ u = v ∨
      compare u v = .gt ∧ v < u := fun u v => by
    rcases lt_trichotomy u v with h | h | h
    exacts [.inl ⟨compare_lt_iff_lt.2 h, h⟩, .inr (.inl ⟨compare_eq_iff_eq.2 h, h⟩),
      .inr (.inr ⟨compare_gt_iff_gt.2 h, h⟩)]
  unfold Crosses
  by_cases hE : Y = .east <;> by_cases hW : Y = .west <;>
    rcases key p q with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases key (p + p') (q + q') with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
    rw [h, k] <;> simp only [hE, hW, reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, or_false, or_self, or_true, false_iff, true_iff] <;> omega

/-- The terms with one input. -/
theorem coeff_crossingOne {X Y : CrossingState m k i} {a : PureElement m k S}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} :
    coeff (crossingOne i X a Y) b ≠ 0 ↔
      (b.left = X.lower ∧ b.right = Y.lower ∧ ∀ t, (b.totalWeight t : ℤ) =
          a.totalWeight (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) ∧
        ((X.corner = .south ∧ Y.corner = .south ∧ a.weight i = a.weight (i + 1) ∨
            crossingMoves (a.weight i) (a.weight (i + 1)) X.corner Y.corner) ∧
          b.gens = a.gens.image (Equiv.swap i (i + 1)) ∨
        X.corner = .south ∧ Y.corner ≠ .south ∧ ∃ j, i + j - 1 ∈ a.gens ∧
          UsesUp j (a.weight i) (a.weight (i + 1)) Y.corner ∧
          b.gens = (a.gens \ {i + j - 1}).image (Equiv.swap i (i + 1))) := by
  have hn : ∀ c : Prop, [Decidable c] → ∀ drop,
      coeff (if c then crossingOutput (S := S) i X Y a.totalWeight a.gens drop else 0) b ≠ 0 ↔
        c ∧ coeff (crossingOutput (S := S) i X Y a.totalWeight a.gens drop) b ≠ 0 :=
      fun c _ drop => by
    split_ifs with h
    · simp [h]
    · exact iff_of_false (fun h' => h' rfl) fun h' => h h'.1
  have hm : ∀ p q, X.corner = .south → ¬ crossingMoves p q X.corner Y.corner := fun p q h => by
    rw [h]; cases Y.corner <;> simp [crossingMoves]
  dsimp only [crossingOne]
  by_cases hX : X.corner = .south
  · rw [if_pos hX]
    by_cases hY : Y.corner = .south
    · rw [if_pos hY, hn, coeff_crossingOutput, Finset.sdiff_empty]
      have := hm (a.weight i) (a.weight (i + 1)) hX
      tauto
    · rw [if_neg hY]
      have hs : ∀ c d : Prop, [Decidable c] → [Decidable d] → ¬ (c ∧ d) →
          ∀ u v : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))),
          (coeff ((if c then u else 0) + if d then v else 0) b ≠ 0 ↔
            c ∧ coeff u b ≠ 0 ∨ d ∧ coeff v b ≠ 0) := fun c d _ _ h u v => by
        by_cases hc : c <;> by_cases hd : d
        · exact absurd ⟨hc, hd⟩ h
        · simp [hc, hd]
        · simp [hc, hd]
        · simp only [hc, hd, if_false, add_zero, false_and, or_false, iff_false, not_not]
          rfl
      rw [hs _ _ (by rintro ⟨⟨-, h⟩, -, h'⟩; cases hYc : Y.corner <;> simp [hYc] at h h' <;> omega),
        coeff_crossingOutput, coeff_crossingOutput]
      have h1 := hm (a.weight i) (a.weight (i + 1)) hX
      constructor
      · rintro (⟨⟨h2, h3⟩, h4, h5, h6, h7⟩ | ⟨⟨h2, h3⟩, h4, h5, h6, h7⟩)
        · exact ⟨⟨h4, h5, h7⟩, .inr ⟨hX, hY, 2, h2, .inl ⟨rfl, h3⟩, h6⟩⟩
        · exact ⟨⟨h4, h5, h7⟩, .inr ⟨hX, hY, 1, h2, .inr ⟨rfl, h3⟩, h6⟩⟩
      · rintro ⟨⟨h4, h5, h7⟩, h | ⟨-, -, j, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩, h6⟩⟩
        · tauto
        · exact .inl ⟨⟨h2, h3⟩, h4, h5, h6, h7⟩
        · exact .inr ⟨⟨h2, h3⟩, h4, h5, h6, h7⟩
  · rw [if_neg hX, hn, coeff_crossingOutput, Finset.sdiff_empty]
    tauto

/-- The terms with two inputs. -/
theorem coeff_crossingTwo {X Y : CrossingState m k i} {a a' : PureElement m k S}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} :
    coeff (crossingTwo i X a a' Y) b ≠ 0 ↔
      (b.left = X.lower ∧ b.right = Y.lower ∧ ∀ t, (b.totalWeight t : ℤ) =
          (a.totalWeight (Equiv.swap i (i + 1) t) + a'.totalWeight (Equiv.swap i (i + 1) t) : ℕ) +
            crossingShift i X.corner Y.corner t) ∧
        X.corner = .south ∧ Y.corner ≠ .south ∧ Disjoint a.gens a'.gens ∧
          Crosses (a.weight i) (a.weight (i + 1)) (a'.weight i) (a'.weight (i + 1)) Y.corner ∧
          b.gens = (a.gens ∪ a'.gens).image (Equiv.swap i (i + 1)) := by
  dsimp only [crossingTwo]
  have hc := crosses_iff (a.weight i) (a.weight (i + 1)) (a'.weight i) (a'.weight (i + 1)) Y.corner
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [coeff_crossingOutput, Finset.sdiff_empty]
    have := hc.1 h4
    tauto
  · refine iff_of_false (fun h' => h' rfl) fun ⟨_, h1, h2, h3, h4, _⟩ => h ⟨h1, h2, h3, hc.2 h4⟩

/-- The middle interval is occupied above a crossing exactly for the corner north. -/
theorem mem_upper_iff (X : CrossingState m k i) : i ∈ X.upper.1 ↔ X.corner = .north := by
  obtain ⟨⟨_ | _ | _ | _, x⟩, -, h⟩ := X
  exacts [iff_of_true h rfl, iff_of_false h nofun, iff_of_false h.1 nofun, iff_of_false h.1 nofun]

/-- The counts below a crossing. -/
theorem countFrom_lower (X : CrossingState m k i) :
    countFrom X.lower.1 i = countFrom X.upper.1 i + liftLeft X.corner ∧
      countFrom X.lower.1 (i + 1) = countFrom X.upper.1 (i + 1) + liftRight X.corner := by
  have h := fun t => countFrom_lowerState X.2.1.1 X.2.2 t
  refine ⟨(h i).trans ?_, (h (i + 1)).trans ?_⟩ <;>
    simp only [CrossingState.upper, CrossingState.corner, liftLeft, liftRight] <;>
    cases X.1.1 <;> simp

/-- The monomial weights of an output. -/
theorem weight_output {X Y : CrossingState m k i} {T : ℕ → ℕ} {G : Finset ℕ}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hg : b.gens = G.image (Equiv.swap i (i + 1))) (hT : ∀ t, (b.totalWeight t : ℤ) =
      T (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) :
    (b.weight i : ℤ) = T (i + 1) - (if i + 1 ∈ G then 2 else 0) +
        (X.corner.grading.1 - Y.corner.grading.1) / 2 ∧
      (b.weight (i + 1) : ℤ) = T i - (if i ∈ G then 2 else 0) +
        (X.corner.grading.2 - Y.corner.grading.2) / 2 := by
  have h1 := hT i
  have h2 := hT (i + 1)
  simp only [PureElement.totalWeight, hg, mem_image_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, crossingShift, if_true, Nat.succ_ne_self, if_false] at h1 h2
  push_cast at h1 h2
  constructor <;> split_ifs at h1 h2 ⊢ <;> omega

/-- `b ⊗ Y` is a term of the right weight whose type the rules for two strands have; the other
exterior generators are carried over. -/
def IsRuleTerm (X : CrossingState m k i) (as : List (PureElement m k S))
    (b : PureElement m k (S.image (Equiv.swap i (i + 1)))) (Y : CrossingState m k i) : Prop :=
  (b.left = X.lower ∧ b.right = Y.lower ∧ ∀ t, (b.totalWeight t : ℤ) =
      inputWeight as (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) ∧
    Action X.corner (as.map (typeAt i)) (typeAt i b) Y.corner ∧
    ∀ t, t ≠ i → t ≠ i + 1 →
      (as.map fun a => if t ∈ a.gens then 1 else 0).sum = if t ∈ b.gens then 1 else 0

/-- The terms of `crossingOne`. -/
theorem isRuleTerm_one {X Y : CrossingState m k i} {a : PureElement m k S}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (hX : a.left = X.upper)
    (hY : a.right = Y.upper) : coeff (crossingOne i X a Y) b ≠ 0 ↔ IsRuleTerm X [a] b Y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := typeAt_spec i a
  rw [hX, hY] at a₁ a₂ a₅
  rw [mem_upper_iff, mem_upper_iff] at a₅
  obtain ⟨x₁, x₂⟩ := countFrom_lower X
  obtain ⟨y₁, y₂⟩ := countFrom_lower Y
  have hin : ∀ t, inputWeight [a] t = a.totalWeight t := fun t => by simp [inputWeight]
  have hone : ∀ p q : Prop, [Decidable p] → [Decidable q] →
      ((if p then 1 else 0) = (if q then 1 else 0) ↔ (p ↔ q)) := fun p q _ _ => by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [coeff_crossingOne, IsRuleTerm]
  simp only [hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hone]
  refine and_congr_right fun ⟨hl, hr, hw⟩ => ?_
  rw [← a₃, ← a₄]
  constructor
  · rintro (⟨hc, hg⟩ | ⟨hXS, hYS, j, hj, hu, hg⟩)
    · obtain ⟨e, he⟩ := exists_one a₅ hc
      obtain ⟨⟨e₁, e₂, e₃, e₄⟩, -⟩ := he.spec
      obtain ⟨w₁, w₂⟩ := weight_output hg hw
      obtain ⟨g₁, g₂⟩ := eq_image_iff.1 hg
      have : typeAt i b = (e, (pairPoints i a.gens).image (Equiv.swap 1 2)) := by
        simp only [PureElement.totalWeight, Nat.cast_add, add_sub_cancel_right, Nat.cast_ite,
          Nat.cast_ofNat, Nat.cast_zero] at w₁ w₂
        refine typeAt_eq ?_ ?_ ?_ ?_ g₁.symm
        · rw [hl, hr]; omega
        · rw [hl, hr]; omega
        · omega
        · omega
      exact ⟨this ▸ .one he _, g₂⟩
    · have hj' : j = 1 ∨ j = 2 := hu.elim (fun h => .inr h.1) fun h => .inl h.1
      obtain ⟨a₀, e, r, he, ha⟩ := exists_exterior (pairPoints_subset i _)
        (mem_pairPoints.2 ⟨hj', hj⟩) (by simpa [hXS] using a₅) hu
      obtain ⟨⟨e₁, e₂⟩, -, j', -, e₃, e₄, e₅, e₆⟩ := exterior_spec he r
      rw [ha] at e₄ e₅ e₆
      obtain rfl := e₄.eq hu
      obtain ⟨w₁, w₂⟩ := weight_output hg hw
      obtain ⟨g₁, g₂⟩ := eq_image_iff.1 hg
      rw [pairPoints_sdiff hj'] at g₁
      have hS : X.corner.grading = (-1, -1) := by rw [hXS]; rfl
      rw [hS] at w₁ w₂
      rw [hXS] at x₁ x₂
      rw [← ha, Elementary.shifts_mul] at a₁ a₂
      simp only [PureElement.totalWeight, Finset.mem_sdiff, Finset.mem_singleton] at w₁ w₂
      have : typeAt i b = (e.mul r r, (pairPoints i a.gens \ {j'}).image (Equiv.swap 1 2)) := by
        refine typeAt_eq ?_ ?_ ?_ ?_ g₁.symm
        · rw [hl, hr, Elementary.shifts_mul]
          simp only [liftLeft] at *
          omega
        · rw [hl, hr, Elementary.shifts_mul]
          simp only [liftRight] at *
          omega
        · obtain rfl | rfl := hj' <;> simp_all <;> omega
        · obtain rfl | rfl := hj' <;> simp_all <;> omega
      refine ⟨?_, fun t h h' => ?_⟩
      · rw [this, hXS, show typeAt i a = (a₀.mul r r, pairPoints i a.gens) from
          Prod.ext ha.symm rfl]
        exact .exterior he r
      · rw [← g₂ t h h', Finset.mem_sdiff, Finset.mem_singleton, and_iff_left]
        obtain rfl | rfl := hj' <;> simpa
  · rintro ⟨h, g₂⟩
    obtain ⟨h, hK⟩ | ⟨hXS, a₀, b₀, r, h, ha, hb⟩ := action_one.1 h
    · exact .inl ⟨h.spec.2, eq_image_iff.2 ⟨hK, g₂⟩⟩
    · obtain ⟨-, hYS, j, hj, hK, hu, -⟩ := exterior_spec h r
      obtain ⟨hj', hj⟩ := mem_pairPoints.1 hj
      rw [ha]
      refine .inr ⟨hXS, hYS, j, hj, hu, eq_image_iff.2 ⟨?_, fun t h h' => ?_⟩⟩
      · rw [pairPoints_sdiff hj']
        exact hK
      · rw [← g₂ t h h', Finset.mem_sdiff, Finset.mem_singleton, and_iff_left]
        obtain rfl | rfl := hj' <;> simpa

/-- The terms without input. -/
theorem isRuleTerm_nil {X Y : CrossingState m k i}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (hX : X.upper = Y.upper) :
    coeff (if (X.corner = .west ∨ X.corner = .east) ∧ Y.corner = .south then
      crossingOutput (S := S) i X Y (fun _ => 0) ∅ ∅ else 0) b ≠ 0 ↔ IsRuleTerm X [] b Y := by
  obtain ⟨x₁, x₂⟩ := countFrom_lower X
  obtain ⟨y₁, y₂⟩ := countFrom_lower Y
  rw [hX] at x₁ x₂
  rw [IsRuleTerm, List.map_nil, action_nil]
  split_ifs with h
  · obtain ⟨h, hY⟩ := h
    rw [coeff_crossingOutput, Finset.sdiff_empty, Finset.image_empty]
    have hg : b.gens = ∅ ↔ pairPoints i b.gens = ∅ ∧ ∀ t, t ≠ i → t ≠ i + 1 → t ∉ b.gens := by
      rw [eq_iff_pairPoints (i := i)]
      simp [pairPoints]
    constructor
    · rintro ⟨hl, hr, hG, hw⟩
      obtain ⟨w₁, w₂⟩ := weight_output (T := fun _ => 0) (G := ∅) (by simpa using hG) hw
      refine ⟨⟨hl, hr, hw⟩, ⟨hY, h.imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩⟩,
        fun t _ _ => by simp [hG]⟩
      all_goals
        rw [h, hY] at w₁ w₂
        rw [h] at x₁ x₂
        rw [hY] at y₁ y₂
        simp only [liftLeft, liftRight, Corner.grading, Finset.notMem_empty, if_false] at *
        refine typeAt_eq ?_ ?_ ?_ ?_ (hg.1 hG).1.symm <;>
          simp only [hl, hr, x₁, x₂, y₁, y₂, Shifts.left, Shifts.right, Elementary.weight₁,
            Elementary.weight₂] <;> omega
    · rintro ⟨⟨hl, hr, hw⟩, ⟨-, h⟩, h'⟩
      refine ⟨hl, hr, hg.2 ⟨?_, fun t h1 h2 => ?_⟩, hw⟩
      · obtain ⟨-, h⟩ | ⟨-, h⟩ := h <;> exact congrArg Prod.snd h
      · simpa using h' t h1 h2
  · refine iff_of_false (fun h' => h' rfl) fun ⟨_, h', _⟩ => h ⟨h'.2.imp And.left And.left, h'.1⟩

/-- An output from the corner south to west or east that does not vanish has no full turn at a
strand where its states agree. -/
theorem weight_lt_two {X Y : CrossingState m k i} {T : Finset ℕ} {b : PureElement m k T}
    (hl : b.left = X.lower) (hr : b.right = Y.lower) (hX : X.corner = .south) :
    (Y.corner = .west → countFrom X.lower.1 i = countFrom Y.lower.1 i → b.weight i < 2) ∧
      (Y.corner = .east → countFrom X.lower.1 (i + 1) = countFrom Y.lower.1 (i + 1) →
        b.weight (i + 1) < 2) := by
  obtain ⟨⟨qX, x⟩, ⟨hi, him⟩, hx⟩ := X
  obtain ⟨⟨qY, y⟩, _, _⟩ := Y
  have hv := b.not_vanishes
  rw [hl, hr] at hv
  obtain rfl : qX = .south := hX
  refine ⟨fun h hc => ?_, fun h hc => ?_⟩
  · obtain rfl : qY = .west := h
    refine not_le.1 fun hw => hv (.inr ⟨i - 1, i, by omega, by omega, fun h => ?_, fun h => ?_,
      fun t h1 h2 => by rw [show t = i by omega]; exact ⟨hc, hw⟩⟩)
    · have := (Finset.mem_inter.1 h).2
      simp [CrossingState.lower, Corner.lowerState] at this
      omega
    · exact hx (Finset.mem_inter.1 h).1
  · obtain rfl : qY = .east := h
    refine not_le.1 fun hw => hv (.inr ⟨i, i + 1, by omega, by omega, fun h => ?_, fun h => ?_,
      fun t h1 h2 => by rw [show t = i + 1 by omega]; exact ⟨hc, hw⟩⟩)
    · exact hx (Finset.mem_inter.1 h).1
    · have := (Finset.mem_inter.1 h).2
      simp [CrossingState.lower, Corner.lowerState] at this

/-- The terms of `crossingTwo`. -/
theorem isRuleTerm_two {X Y : CrossingState m k i} {a a' : PureElement m k S}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (hX : a.left = X.upper)
    (ha : a'.left = a.right) (hY : a'.right = Y.upper) :
    coeff (crossingTwo i X a a' Y) b ≠ 0 ↔ IsRuleTerm X [a, a'] b Y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := typeAt_spec i a
  obtain ⟨a₁', a₂', a₃', a₄', a₅'⟩ := typeAt_spec i a'
  rw [hX] at a₁ a₂ a₅
  rw [hY, ha] at a₁' a₂' a₅'
  rw [mem_upper_iff] at a₅ a₅'
  obtain ⟨x₁, x₂⟩ := countFrom_lower X
  obtain ⟨y₁, y₂⟩ := countFrom_lower Y
  have hin : ∀ t, inputWeight [a, a'] t = a.totalWeight t + a'.totalWeight t := fun t => by
    simp [inputWeight]
  rw [coeff_crossingTwo, IsRuleTerm]
  simp only [hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, action_two]
  refine and_congr_right fun ⟨hl, hr, hw⟩ => ?_
  rw [← a₃, ← a₄, ← a₃', ← a₄']
  have hsum : ∀ t, ((if t ∈ a.gens then 1 else 0) + (if t ∈ a'.gens then 1 else 0) =
      (if t ∈ b.gens then 1 else 0)) ↔
        (t ∈ a.gens → t ∉ a'.gens) ∧ (t ∈ a.gens ∪ a'.gens ↔ t ∈ b.gens) := fun t => by
    rw [Finset.mem_union]
    by_cases h : t ∈ a.gens <;> by_cases h' : t ∈ a'.gens <;> by_cases h'' : t ∈ b.gens <;>
      simp [h, h', h'']
  simp only [hsum]
  constructor
  · rintro ⟨hXS, hYS, hJ, hc, hg⟩
    obtain ⟨w₁, w₂⟩ := weight_output (T := fun t => a.totalWeight t + a'.totalWeight t) hg hw
    obtain ⟨g₁, g₂⟩ := eq_image_iff.1 hg
    obtain ⟨hJ₁, hJ₂⟩ := (disjoint_iff_pairPoints (i := i)).1 hJ
    obtain ⟨b₁, b₂, b₃, b₄, -⟩ := typeAt_spec i b
    have hS : X.corner.grading = (-1, -1) := by rw [hXS]; rfl
    have hW := weight_lt_two hl hr hXS
    have e₁ : (typeAt i b).1.shifts.left = (typeAt i a).1.shifts.left +
        (typeAt i a').1.shifts.left - liftLeft Y.corner := by
      rw [b₁, hl, hr, x₁, hXS, y₁, a₁, a₁', show liftLeft .south = 0 from rfl]; ring
    have e₂ : (typeAt i b).1.shifts.right = (typeAt i a).1.shifts.right +
        (typeAt i a').1.shifts.right - liftRight Y.corner := by
      rw [b₂, hl, hr, x₂, hXS, y₂, a₂, a₂', show liftRight .south = 0 from rfl]; ring
    have hsub : ∀ t, ((a.totalWeight t + a'.totalWeight t : ℕ) : ℤ) -
        (if t ∈ a.gens ∪ a'.gens then 2 else 0) = a.weight t + a'.weight t := fun t => by
      simp only [PureElement.totalWeight, Finset.mem_union]
      by_cases h : t ∈ a.gens <;> by_cases h' : t ∈ a'.gens
      · exact absurd h' (Finset.disjoint_left.1 hJ h)
      all_goals simp [h, h']; try omega
    rw [hsub, hS] at w₁ w₂
    dsimp only at w₁ w₂
    obtain ⟨s₁, s₂⟩ := (typeAt i b).1.shifts.bounds
    obtain ⟨e, he⟩ : ∃ e, Two (typeAt i a).1 (typeAt i a').1 e Y.corner := by
      refine exists_two hYS (by simpa [hXS] using a₅) a₅' (e₁ ▸ s₁) (e₂ ▸ s₂) (fun h h' => ?_)
        (fun h h' => ?_) hc
      · rw [h, h'] at e₁ e₂
        have hE := eq_east hYS (h' ▸ a₅') (e₁ ▸ s₁.2)
        have h₀ : (typeAt i b).1.shifts.right = 0 := by rw [e₂, hE]; rfl
        have := hW.2 hE (by rw [← hl, ← hr]; omega)
        rw [hE, ← a₃, ← a₃', Elementary.weight₁, Elementary.weight₁, h, h',
          show Corner.east.grading = (-1, 1) from rfl, show Shifts.R₁.left = -1 from rfl,
          show Shifts.R₂.left = 0 from rfl] at w₂
        omega
      · rw [h, h'] at e₁ e₂
        have hE := eq_west hYS (h' ▸ a₅') (e₂ ▸ s₂.1)
        have h₀ : (typeAt i b).1.shifts.left = 0 := by rw [e₁, hE]; rfl
        have := hW.1 hE (by rw [← hl, ← hr]; omega)
        rw [hE, ← a₄, ← a₄', Elementary.weight₂, Elementary.weight₂, h, h',
          show Corner.west.grading = (1, -1) from rfl, show Shifts.L₂.right = 1 from rfl,
          show Shifts.L₁.right = 0 from rfl] at w₁
        omega
    obtain ⟨⟨f₁, f₂, f₃, f₄⟩, -⟩ := he.spec
    have : (typeAt i b).1 = e := by
      refine Elementary.ext_weight (e₁.trans f₁.symm) (e₂.trans f₂.symm) ?_ ?_ <;> omega
    exact ⟨⟨hXS, hJ₁, this ▸ he, by rw [pairPoints_union] at g₁; exact g₁⟩,
      fun t h₁ h₂ => ⟨hJ₂ t h₁ h₂, g₂ t h₁ h₂⟩⟩
  · rintro ⟨⟨hXS, hJ, h, hK⟩, h'⟩
    exact ⟨hXS, h.spec.2.1, disjoint_iff_pairPoints.2 ⟨hJ, fun t h₁ h₂ => (h' t h₁ h₂).1⟩,
      h.spec.2.2, eq_image_iff.2 ⟨by rw [pairPoints_union]; exact hK,
        fun t h₁ h₂ => (h' t h₁ h₂).2⟩⟩

end BorderedKnot.SourceCrossing
