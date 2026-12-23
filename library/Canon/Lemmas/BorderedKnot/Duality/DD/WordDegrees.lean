/-
The gradings of words of crossings in a window, and of the terms of matrices of a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.CrossingRules
import Canon.Lemmas.BorderedKnot.Duality.DD.LocalDegrees
import Canon.Lemmas.BorderedKnot.Duality.DD.Realise
import Canon.Lemmas.BorderedKnot.Duality.DD.WordCorners
import Canon.Lemmas.BorderedKnot.Duality.KoszulComplex
import Canon.Lemmas.BorderedKnot.Duality.Slice
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings

/-!
# Degrees in a window

The gradings of a word of crossings in a window of a slice are those computed in the window, and
vanish outside it.  So when a finite computation says that the terms of a matrix of the window
are graded, the terms of the matrix in the slice have a degree and balance on every arc.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DDWindow.shiftWord`: a word of a window as a word of the slice.
* `BorderedKnot.DDWindow.IsGradedFrame`: a frame whose gradings are those of the window.

## Main results

* `BorderedKnot.DDWindow.isGradedFrame_crossingWord`: words of crossings.
* `BorderedKnot.DDWindow.hasDegree_real`: the degree of the terms of a matrix of a window.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD Duality DAOperations

variable {m k o w : ℕ} {S S₂ : Finset ℕ}

/-- A word of a window as a word of the slice. -/
abbrev shiftWord (o : ℕ) (st : List Cross) : List (Bool × ℕ) := st.map fun x => (x.1, o + x.2)

/-! ### Points of a window -/

/-- An exchange in a window does not move what is outside. -/
theorem swap_outside {c t : ℕ} (hc : 1 ≤ c ∧ c + 1 ≤ w) (ht : ¬ (o < t ∧ t ≤ o + w)) :
    Equiv.swap (o + c) (o + c + 1) t = t :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- A word of a window fits the slice. -/
theorem shiftWord_fits {st : List Cross} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (hw : o + w ≤ m) : ∀ x ∈ shiftWord o st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := hst y hy
  exact ⟨by simp only; omega, by simp only; omega⟩

/-- The strands of a word of a window run as computed in the window. -/
theorem crossingWordPerm_add : ∀ (st : List Cross) (t : ℕ),
    crossingWordPerm (shiftWord o st) (o + t) = o + topPoint st t
  | [], _ => rfl
  | x :: st, t => by
    simp only [List.map_cons, crossingWordPerm, Equiv.trans_apply, swap_add, topPoint]
    exact crossingWordPerm_add st _

/-- The strands of a word of a window stay in it. -/
theorem topPoint_mem : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) → ∀ {t : ℕ},
    1 ≤ t → t ≤ w → 1 ≤ topPoint st t ∧ topPoint st t ≤ w
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | x :: st, hst, t, h1, h2 => by
    obtain ⟨e1, e2⟩ := swapAt_bounds (hst x List.mem_cons_self).1 (hst x List.mem_cons_self).2 h1 h2
    exact topPoint_mem (fun y hy => hst y (List.mem_cons_of_mem _ hy)) e1 e2

/-- The strands outside the window are straight. -/
theorem crossingWordPerm_outside : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
    ∀ {t : ℕ}, ¬ (o < t ∧ t ≤ o + w) → crossingWordPerm (shiftWord o st) t = t
  | [], _, _, _ => rfl
  | x :: st, hst, t, ht => by
    simp only [List.map_cons, crossingWordPerm, Equiv.trans_apply,
      swap_outside (hst x List.mem_cons_self) ht]
    exact crossingWordPerm_outside (fun y hy => hst y (List.mem_cons_of_mem _ hy)) ht

/-- Words of a window with the same strands there have the same strands in the slice. -/
theorem crossingWordPerm_eq_of_topPoint {st st' : List Cross}
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) (hst' : ∀ x ∈ st', 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (h : ∀ t, 1 ≤ t → t ≤ w → topPoint st t = topPoint st' t) :
    crossingWordPerm (shiftWord o st) = crossingWordPerm (shiftWord o st') := by
  ext t
  by_cases ht : o < t ∧ t ≤ o + w
  · obtain ⟨s, rfl⟩ : ∃ s, t = o + s := ⟨t - o, by omega⟩
    rw [crossingWordPerm_add, crossingWordPerm_add, h s (by omega) (by omega)]
  · rw [crossingWordPerm_outside hst ht, crossingWordPerm_outside hst' ht]

/-- Words of a window with the same strands there have the same arcs. -/
theorem crossingWordArcs_eq_of_topPoint {st st' : List Cross}
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) (hst' : ∀ x ∈ st', 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (h : ∀ t, 1 ≤ t → t ≤ w → topPoint st t = topPoint st' t) :
    crossingWordArcs (shiftWord o st) = crossingWordArcs (shiftWord o st') := by
  rw [crossingWordArcs_eq, crossingWordArcs_eq, crossingWordPerm_eq_of_topPoint hst hst' h]

/-- The upward points below a word of a window, seen there. -/
theorem upAt_upwardBelow : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
    upAt o w (upwardBelow (shiftWord o st) S) = upBelowAll w st (upAt o w S)
  | [], _ => rfl
  | x :: st, hst => by
    simp only [List.map_cons, upwardBelow, upBelowAll,
      upAt_image_swap (hst x List.mem_cons_self).1 (hst x List.mem_cons_self).2,
      upAt_upwardBelow fun y hy => hst y (List.mem_cons_of_mem _ hy)]

/-- The upward points of the complementary states, seen in a window. -/
theorem upAt_compl (hw : o + w ≤ m) :
    upAt o w (Finset.Icc 1 m \ S) = (upAt o w S).map fun b => !b := by
  rw [upAt, upAt, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  rw [List.mem_range] at hs
  simp [show o + s + 1 ≤ m by omega]

/-! ### Corners -/

/-- The refined grading of a crossing in a window at a point of the window. -/
theorem four_mul_crossingOfGrading (p : Bool) {c : ℕ} (hc : 1 ≤ c ∧ c + 1 ≤ w)
    (g : (crossingOf p m k S (o + c)).Gen) (t : ℕ) :
    4 * crossingOfGrading p g (o + t) =
      ((kindSign p * cornerGrade (upAt o w (S.image (Equiv.swap (o + c) (o + c + 1)))) c t
        (cornerOf p g) : ℤ) : ℚ) := by
  have key : ∀ (U : Finset ℕ) (q : Corner), 4 * crossingGrading U (o + c) q (Sum.inl (o + t)) =
      ((cornerGrade (upAt o w U) c t q : ℤ) : ℚ) := fun U q => by
    rw [cornerGrade, pointSign, pointSign, genAt_upAt hc.1 (by omega),
      genAt_upAt (show 1 ≤ c + 1 by omega) hc.2, crossingGrading, Sum.elim_inl,
      show o + (c + 1) = o + c + 1 from (add_assoc o c 1).symm]
    by_cases h1 : t = c
    · subst h1
      simp only [↓reduceIte, Nat.left_eq_add, one_ne_zero, add_zero,
        decide_eq_true_eq, Int.reduceNeg, ite_mul, neg_mul, one_mul, Int.cast_ite, Int.cast_neg]
      split_ifs <;> ring
    by_cases h2 : t = c + 1
    · subst h2
      simp only [Nat.add_left_cancel_iff, Nat.add_eq_left, one_ne_zero, ↓reduceIte, add_assoc o c 1,
        zero_add, decide_eq_true_eq, Int.reduceNeg, ite_mul, neg_mul, one_mul, Int.cast_ite,
        Int.cast_neg]
      split_ifs <;> ring
    · simp [h1, h2, show o + t ≠ o + c + 1 by omega]
  cases p
  · change 4 * (-crossingGrading _ (o + c) (CrossingState.corner g) _) = _
    rw [mul_neg, key]
    simp [kindSign, cornerOf]
  · simp [crossingOfGrading, key, kindSign, cornerOf]

/-- The refined grading of a crossing in a window vanishes outside the window. -/
theorem crossingOfGrading_outside (p : Bool) {c : ℕ} (hc : 1 ≤ c ∧ c + 1 ≤ w)
    (g : (crossingOf p m k S (o + c)).Gen) {t : ℕ} (ht : ¬ (o < t ∧ t ≤ o + w)) :
    crossingOfGrading p g t = 0 := by
  cases p <;> simp [crossingOfGrading, crossingGrading, show t ≠ o + c by omega,
    show t ≠ o + c + 1 by omega]

/-- The Maslov grading of a crossing in a window. -/
theorem crossingOf_maslov (p : Bool) {c : ℕ} (hc : 1 ≤ c ∧ c + 1 ≤ w)
    (g : (crossingOf p m k S (o + c)).Gen) :
    (crossingOf p m k S (o + c)).maslov g =
      kindSign p * (cornerOf p g).maslov ((Finset.range (w + 1)).filter fun t =>
        genAt (upAt o w (S.image (Equiv.swap (o + c) (o + c + 1)))) t) c := by
  have key : ∀ (U : Finset ℕ) (q : Corner), q.maslov U (o + c) =
      q.maslov ((Finset.range (w + 1)).filter fun t => genAt (upAt o w U) t) c := fun U q => by
    have h : ∀ t, 1 ≤ t → t ≤ w →
        (t ∈ (Finset.range (w + 1)).filter (fun t => genAt (upAt o w U) t) ↔ o + t ∈ U) :=
      fun t h1 h2 => by simp [genAt_upAt h1 h2, show t < w + 1 by omega]
    simp only [Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign, h c hc.1 (by omega),
      h (c + 1) (by omega) hc.2, ← add_assoc]
    congr
  cases p
  · change -((CrossingState.corner g).maslov _ _) = _
    rw [key]
    simp [kindSign, cornerOf]
  · change (CrossingState.corner g).maslov _ _ = _
    rw [key]
    simp [kindSign, cornerOf]

/-! ### Words -/

/-- The refined grading of a word of a window at a point of the window. -/
theorem four_mul_strandGrading : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
    ∀ (g : (crossingWord m k S (shiftWord o st)).Gen) (t : ℕ),
      4 * strandGrading (shiftWord o st) g (o + t) =
        ((gradeBelow w (upAt o w S) st (wordCorners (shiftWord o st) g) t : ℤ) : ℚ)
  | [], _, _, _ => by
    change 4 * (0 : ℚ) = ((0 : ℤ) : ℚ)
    simp
  | x :: st, hst, g, t => by
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ w := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    change 4 * (crossingOfGrading x.1 g.1.1 (o + t) +
      strandGrading (shiftWord o st) g.1.2 (Equiv.swap (o + x.2) (o + x.2 + 1) (o + t))) = _
    rw [swap_add, mul_add, four_mul_crossingOfGrading _ (hst x List.mem_cons_self),
      four_mul_strandGrading hst', ← Int.cast_add,
      show upAt o w ((upwardBelow (shiftWord o st) S).image
          (Equiv.swap (o + x.2) (o + x.2 + 1))) = upBelowAll w (x :: st) (upAt o w S) from
        upAt_upwardBelow hst]
    rfl

/-- The refined grading of a word of a window vanishes outside the window. -/
theorem strandGrading_outside : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
    ∀ (g : (crossingWord m k S (shiftWord o st)).Gen) {t : ℕ}, ¬ (o < t ∧ t ≤ o + w) →
      strandGrading (shiftWord o st) g t = 0
  | [], _, _, _, _ => rfl
  | x :: st, hst, g, t, ht => by
    change crossingOfGrading x.1 g.1.1 t +
      strandGrading (shiftWord o st) g.1.2 (Equiv.swap (o + x.2) (o + x.2 + 1) t) = 0
    rw [swap_outside (hst x List.mem_cons_self) ht,
      crossingOfGrading_outside _ (hst x List.mem_cons_self) _ ht,
      strandGrading_outside (fun y hy => hst y (List.mem_cons_of_mem _ hy)) _ ht, add_zero]

/-- The Maslov grading of a word of a window. -/
theorem crossingWord_maslov : ∀ {st : List Cross}, (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
    ∀ g : (crossingWord m k S (shiftWord o st)).Gen,
      (crossingWord m k S (shiftWord o st)).maslov g =
        maslovOf w (upAt o w S) st (wordCorners (shiftWord o st) g)
  | [], _, _ => rfl
  | x :: st, hst, g => by
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ w := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    change (crossingOf x.1 m k (upwardBelow (shiftWord o st) S) (o + x.2)).maslov g.1.1 +
      (crossingWord m k S (shiftWord o st)).maslov g.1.2 = _
    rw [crossingWord_maslov hst', crossingOf_maslov _ (hst x List.mem_cons_self),
      show upAt o w ((upwardBelow (shiftWord o st) S).image
          (Equiv.swap (o + x.2) (o + x.2 + 1))) = upBelowAll w (x :: st) (upAt o w S) from
        upAt_upwardBelow hst]
    rfl

/-- A frame of a word of a window whose gradings are those computed in the window, the Maslov
gradings raised by `g₀`. -/
structure IsGradedFrame {G : List Gen} {Z : Type*} (X : DAOperations m k S₂ m k S)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (gr : X.Gen → ℕ ⊕ ℕ → ℚ) (st : List Cross) (g₀ : ℤ)
    (F : Frame m k o w G Z) (ι : Z → X.Gen) : Prop where
  left : ∀ z, X.left (ι z) = F.bot z
  maslov : ∀ z, X.maslov (ι z) = maslovOf w (upAt o w S) st (F.corners z) + g₀
  arc : ∀ z p, gr (ι z) (W p) = gr (ι z) p
  inside : ∀ z t, 1 ≤ t → t ≤ w →
    4 * gr (ι z) (Sum.inl (o + t)) = ((gradeBelow w (upAt o w S) st (F.corners z) t : ℤ) : ℚ)
  outside : ∀ z t, ¬ (o < t ∧ t ≤ o + w) → gr (ι z) (Sum.inl t) = 0

/-- A frame of a word of crossings is graded. -/
theorem isGradedFrame_crossingWord {st : List Cross} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    {G : List Gen} (F : Frame m k o w G (crossingWord m k S (shiftWord o st)).Gen)
    (hbot : ∀ z, F.bot z = (crossingWord m k S (shiftWord o st)).left z)
    (hcorners : ∀ z, F.corners z = wordCorners (shiftWord o st) z) :
    IsGradedFrame (crossingWord m k S (shiftWord o st)) (crossingWordArcs (shiftWord o st))
      (crossingWordGrading (shiftWord o st)) st 0 F id where
  left z := (hbot z).symm
  maslov z := by rw [add_zero, hcorners]; exact crossingWord_maslov hst z
  arc z p := crossingWordGrading_arc _ z p
  inside z t _ _ := by rw [hcorners]; exact four_mul_strandGrading hst z t
  outside z _ ht := strandGrading_outside hst z ht

variable {P Q : DAOperations m k S₂ m k S} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {G H : List Gen} {Z Z' : Type*}
  {st st' : List Cross} {g₀ h₀ : ℤ}

/-- The first part of a cone is raised by one. -/
theorem IsGradedFrame.inl {gr : P.Gen → ℕ ⊕ ℕ → ℚ} {gr' : Q.Gen → ℕ ⊕ ℕ → ℚ}
    {F : Frame m k o w G Z} {ι : Z → P.Gen} (h : IsGradedFrame P W gr st g₀ F ι) :
    IsGradedFrame (DAOperations.coneOf P Q 0) W (Sum.elim gr gr') st (g₀ + 1) F
      (fun z => Sum.inl (ι z)) where
  left := h.left
  maslov z := by
    change P.maslov (ι z) + 1 = _
    rw [h.maslov]
    ring
  arc := h.arc
  inside := h.inside
  outside := h.outside

/-- The second part of a cone keeps its gradings. -/
theorem IsGradedFrame.inr {gr : P.Gen → ℕ ⊕ ℕ → ℚ} {gr' : Q.Gen → ℕ ⊕ ℕ → ℚ}
    {F : Frame m k o w H Z'} {ι : Z' → Q.Gen} (h : IsGradedFrame Q W gr' st' h₀ F ι) :
    IsGradedFrame (DAOperations.coneOf P Q 0) W (Sum.elim gr gr') st' h₀ F
      (fun z => Sum.inr (ι z)) where
  left := h.left
  maslov := h.maslov
  arc := h.arc
  inside := h.inside
  outside := h.outside

/-! ### Matrices -/

/-- The Maslov grading of an element with data in a window. -/
theorem maslov_eq_maslovData {k' : ℕ} {U : Finset ℕ} (hw : o + w ≤ m) {p : PureElement m k' U}
    {T : List ℕ} {J : List Bool} (hT : p.totalWeight = spreadWt o w T)
    (hJ : p.gens = spreadGens o w J) : p.maslov = maslovData w (upAt o w U) T J := by
  classical
  have sub : ∀ F : ℕ → ℤ, (∀ t, ¬ (o < t ∧ t ≤ o + w) → F t = 0) →
      ∑ t ∈ Finset.Icc 1 m, F t = ((List.range w).map fun s => F (o + s + 1)).sum := fun F hF => by
    rw [show ((List.range w).map fun s => F (o + s + 1)).sum =
        ∑ s ∈ Finset.range w, F (o + s + 1) from rfl]
    rw [← Finset.sum_image (f := F) (g := fun s => o + s + 1) fun a _ b _ e => by
      simpa using e]
    refine (Finset.sum_subset (fun t ht => ?_) fun t _ ht => hF t fun e => ht ?_).symm
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.mem_range] at hs
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · exact Finset.mem_image.2 ⟨t - o - 1, Finset.mem_range.2 (by omega), by omega⟩
  have hcard : ((spreadGens o w J).card : ℤ) =
      ∑ t ∈ Finset.Icc 1 m, if t ∈ spreadGens o w J then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 fun t ht => ?_]
    · simp
    · have := mem_spreadGens.1 ht
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [PureElement.maslov, hT, hJ, hcard, Finset.inter_comm, ← Finset.sum_ite_mem,
    ← Finset.sum_sub_distrib, sub _ fun t ht => by
      simp only [mem_spreadGens, spreadWt, ht, ↓reduceIte, CharP.cast_eq_zero, ite_self, sub_zero,
        ite_eq_right_iff, one_ne_zero, imp_false, not_and, Bool.not_eq_true]
      exact fun a b => absurd ⟨a, b⟩ ht, maslovData]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [List.mem_range] at hs
  simp [mem_spreadGens, spreadWt, hs, add_assoc,
    genAt_upAt (o := o) (S := U) (show 1 ≤ s + 1 by omega) (show s + 1 ≤ w by omega)]

variable {X : DAOperations m k S₂ m k S} {upA upB : List Bool} {gr : X.Gen → ℕ ⊕ ℕ → ℚ}

open Classical in
/-- The terms of a graded matrix of a window have its degree and balance on every arc. -/
theorem hasDegree_real (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (hS₂ : upwardBelow (shiftWord o st) S = S₂) (hW : W = crossingWordArcs (shiftWord o st))
    {FP : Frame m k o w G Z} {FQ : Frame m k o w H Z'} {ι : Z → X.Gen} {ι' : Z' → X.Gen}
    (hP : IsGradedFrame X W gr st g₀ FP ι) (hQ : IsGradedFrame X W gr st' h₀ FQ ι')
    (hs : Frame.Sees o w S₂ m S upA upB) {e : ℤ} {A : Tab}
    (hA : isTab w upA upB G H A = true)
    (hgr : isGradedTab w (upAt o w S) st st' g₀ h₀ e G H A = true)
    (g : Z) (h : Z') (p : DualElement m k S) (b : PureElement m k S₂)
    (hb : coeff (sliceTensor p (FP.real FQ A g h : Coef m k S₂ S)) b ≠ 0) :
    HasDegree X W gr e (ι g) p.totalWeight (-p.maslov) (ι' h) b := by
  have hw := hs.le
  have hupA : upAt o w S₂ = upBelowAll w st (upAt o w S) := hS₂ ▸ upAt_upwardBelow hst
  simp only [Frame.real] at hb
  split_ifs at hb with hgh
  swap
  · exact absurd (by simp [coeff_eq]) hb
  obtain ⟨t, ht, hbt⟩ : ∃ t ∈ rowAt A (FP.num g),
      coeff (sliceTensor p (FP.termValue FQ g h t : Coef m k S₂ S)) b ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hb ?_
    rw [map_list_sum, List.map_map]
    change coeffAt b _ = 0
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      exact hall t ht
  obtain ⟨-, hsurv⟩ := Frame.of_isTab hA g t ht
  simp only [Frame.termValue] at hbt
  split_ifs at hbt with hh
  swap
  · exact absurd (by simp [coeff_eq]) hbt
  rw [← hh] at hsurv
  obtain ⟨hpA, hpB⟩ := Frame.isPure_of_survives hs hsurv
  obtain ⟨-, q, hq, hql, hqr, hqW, hqJ⟩ :=
    place_ne_zero (FP.sameOutside_bot FQ hgh) hw hpA
  obtain ⟨-, q', hq', -, -, hq'W, hq'J⟩ :=
    place_ne_zero (Frame.sameOutside_compl hgh) hw hpB
  rw [hq, hq', sliceTensor_tmul] at hbt
  obtain ⟨hp', hb'⟩ := mul_ne_zero_iff.1
    (show coeff (basisElem q') p * coeff (basisElem q) b ≠ 0 from
      fun e => hbt (((coeffAt b).map_smul _ _).trans e))
  obtain rfl : p = q' :=
    (Option.some.inj (coeff_ofOption_eq_one (o := some q') hp').2).symm
  obtain rfl : b = q := (Option.some.inj (coeff_ofOption_eq_one (o := some q) hb').2).symm
  simp only [isGradedTab, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hgr
  obtain ⟨hmas, hbal⟩ := hgr _ (FP.num_lt g) t ht
  rw [← hh, FP.genNum_num, FQ.genNum_num] at hmas hbal
  simp only [Frame.code] at hmas hbal
  have hbM := maslov_eq_maslovData hw hqW hqJ
  have hpM := maslov_eq_maslovData hw hq'W hq'J
  rw [hupA] at hbM
  rw [upAt_compl hw] at hpM
  refine ⟨by rw [hql, hP.left], by rw [hqr, hQ.left], ?_, ?_⟩
  · rw [hP.maslov, hQ.maslov, hbM, hpM]
    linarith
  have low : ∀ u ∈ Finset.Icc 1 m,
      gr (ι g) (Sum.inl u) + arcWeight S₂ S W (Sum.elim 0 p.totalWeight) (Sum.inl u) =
        gr (ι' h) (Sum.inl u) + arcWeight S₂ S W (Sum.elim b.totalWeight 0) (Sum.inl u) := by
    intro u _
    have hWu : W (Sum.inl u) = Sum.inr (crossingWordPerm (shiftWord o st) u) := by
      rw [hW, crossingWordArcs_eq]
      rfl
    simp only [arcWeight, hWu, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_div,
      mul_zero, zero_add, add_zero, hqW, hq'W]
    by_cases hu : o < u ∧ u ≤ o + w
    · obtain ⟨s, rfl⟩ : ∃ s, u = o + (s + 1) := ⟨u - o - 1, by omega⟩
      have hb' := hbal s (by omega)
      obtain ⟨e1, e2⟩ := topPoint_mem hst (show 1 ≤ s + 1 by omega) (show s + 1 ≤ w by omega)
      rw [← hupA] at hb'
      simp only [pointSign, genAt_upAt e1 e2, genAt_upAt (o := o) (S := S₂)
        (show 1 ≤ s + 1 by omega) (show s + 1 ≤ w by omega), decide_eq_true_eq] at hb'
      have h1 := hP.inside g (s + 1) (by omega) (by omega)
      have h2 := hQ.inside h (s + 1) (by omega) (by omega)
      have hb'' := congrArg (Int.cast : ℤ → ℚ) hb'
      push_cast [apply_ite (Int.cast : ℤ → ℚ)] at hb''
      simp only [crossingWordPerm_add, spreadWt, show o < o + topPoint st (s + 1) by omega,
        show o + topPoint st (s + 1) ≤ o + w by omega, hu, and_self, if_true,
        Nat.add_sub_cancel_left]
      linarith
    · simp [crossingWordPerm_outside hst hu, spreadWt, hu, hP.outside g u hu, hQ.outside h u hu]
  intro x hx
  rcases x with u | u
  · exact low u (Finset.inl_mem_disjSum.1 hx)
  · set v := (crossingWordPerm (shiftWord o st)).symm u
    have hv := low v
      (crossingWordPerm_mem (shiftWord_fits hst hw) (Finset.inr_mem_disjSum.1 hx)).2
    have e1 : W (Sum.inr u) = Sum.inl v := by
      rw [hW, crossingWordArcs_eq]
      rfl
    have e2 : W (Sum.inl v) = Sum.inr u := by
      rw [hW, crossingWordArcs_eq]
      exact congrArg Sum.inr (Equiv.apply_symm_apply _ u)
    rw [← e2, hP.arc, hQ.arc]
    simp only [arcWeight, e1, e2] at hv ⊢
    linarith

end BorderedKnot.DDWindow
