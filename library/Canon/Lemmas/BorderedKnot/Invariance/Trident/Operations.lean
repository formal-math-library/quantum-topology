/-
The operations of a trident in its window.
-/
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Families

/-!
# The operations of a maximum with a crossing below it

The box product has no operations with two or more inputs.  Without input, and on a letter of the
strand beside the maximum, its operations are the values of the lists of the window.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.TridentWindow.sideOp_eq`: the operations as a crossing after a maximum.
* `BorderedKnot.TridentWindow.sideOp_eq_zero_of_long`: no long operations.
* `BorderedKnot.TridentWindow.sideOp_nil`, `BorderedKnot.TridentWindow.sideMap_strand`: the
  operations in the window.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p low u : Bool}

/-- The operations of the crossing below the maximum. -/
noncomputable abbrev crossOp (p low u : Bool) (S : Finset ℕ)
    (X : CrossingState (m + 2) (k + 1) (o + crossPos low))
    (as : List (PureElement (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S)))
    (Y : CrossingState (m + 2) (k + 1) (o + crossPos low)) :
    SliceAlgebra (m + 2) (k + 1) ((maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1))) :=
  (crossingOf p (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S) (o + crossPos low)).op
    (by cases p <;> exact X) as (by cases p <;> exact Y)

/-- The operations of the maximum above the crossing. -/
noncomputable abbrev maxOp (low u : Bool) (S : Finset ℕ) (y : MaxGen m k (o + maxPos low))
    (as : List (PureElement m k S)) (z : MaxGen m k (o + maxPos low)) :
    SliceAlgebra (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S) :=
  (maximum m k S (o + maxPos low) u).op y as z

variable (hT : (maximumPoints (o + maxPos low) u S).image
  (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)

/-- The operations as a crossing after a maximum. -/
theorem sideOp_eq (g g' : TridentGen m k o low) (as : List (PureElement m k S)) :
    sideOp p low u hT g as g' = castAlgebra hT
      ((if as = [] ∧ g.1.2 = g'.1.2 then crossOp p low u S g.1.1 [] g'.1.1 else 0) +
        extend (fun b => crossOp p low u S g.1.1 [b] g'.1.1) (maxOp low u S g.1.2 as g'.1.2) +
        splitSum (fun v w => ∑ z : MaxGen m k (o + maxPos low),
          extend (fun b => extend (fun b' => crossOp p low u S g.1.1 [b, b'] g'.1.1)
            (maxOp low u S z w g'.1.2)) (maxOp low u S g.1.2 v z)) as) := by
  refine congrArg (castAlgebra hT) ?_
  cases p
  · refine (box_op_of_length_two (crossingOf_length false) (boxGen (S := S) (u := u) false low g)
      (boxGen (S := S) (u := u) false low g') as).trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) rfl) rfl
  · refine (box_op_of_length_two (crossingOf_length true) (boxGen (S := S) (u := u) true low g)
      (boxGen (S := S) (u := u) true low g') as).trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) rfl) rfl

/-- Two inputs without weight at the ends of a crossing's pair give nothing. -/
theorem crossingTwo_eq_zero_of_end {n l i : ℕ} {R : Finset ℕ} (X Y : CrossingState n l i)
    (a b : PureElement n l R)
    (h : a.weight i = 0 ∧ b.weight i = 0 ∨ a.weight (i + 1) = 0 ∧ b.weight (i + 1) = 0) :
    crossingTwo i X a b Y = 0 := by
  classical
  simp only [crossingTwo]
  rw [if_neg]
  rintro ⟨-, -, -, h1, h2⟩
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [e1, e2, Nat.add_zero, ne_eq, compare_eq_iff_eq, compare_gt_iff_gt,
      compare_lt_iff_lt] at h1 h2
  · have hf : compare 0 (a.weight (i + 1)) = .lt := compare_lt_iff_lt.2 (by omega)
    have hb : compare 0 (a.weight (i + 1) + b.weight (i + 1)) = .lt :=
      compare_lt_iff_lt.2 (by omega)
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2 (hb.trans hf.symm)
    · omega
  · have hf : compare (a.weight i) 0 = .gt := compare_gt_iff_gt.2 (by omega)
    have hb : compare (a.weight i + b.weight i) 0 = .gt := compare_gt_iff_gt.2 (by omega)
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2 (hb.trans hf.symm)
    · omega

/-- Extending zero gives zero. -/
theorem extend_zero_fun {n l : ℕ} {R : Finset ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (v : SliceAlgebra n l R) : extend (fun _ => (0 : M)) v = 0 :=
  LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by simp) v

/-- A pushed element has no weight at the ends of the maximum. -/
theorem weight_pushed {c : ℕ} {y z : MaxGen m k c} {a : PureElement m k S}
    {b : PureElement (m + 2) (k + 1) (maximumPoints c u S)} (hb : pushed u y a z = some b) :
    b.weight c = 0 ∧ b.weight (c + 1) = 0 := by
  unfold pushed at hb
  split_ifs at hb with h
  rw [(PureElement.data_of_ofData hb).2.2.1]
  simp [spreadAt]

/-- The box product has no operations with two or more inputs. -/
theorem sideOp_eq_zero_of_long (g g' : TridentGen m k o low) {as : List (PureElement m k S)}
    (h : 2 ≤ as.length) : sideOp p low u hT g as g' = 0 := by
  classical
  have htwo : ∀ (z : MaxGen m k (o + maxPos low)) (a a' : PureElement m k S),
      extend (fun b => extend (fun b' => crossOp p low u S g.1.1 [b, b'] g'.1.1)
        (maxOp low u S z [a'] g'.1.2)) (maxOp low u S g.1.2 [a] z) = 0 := fun z a a' => by
    simp only [maxOp, maximum_op_single]
    rcases hp : pushed u g.1.2 a z with _ | b
    · simp [ofOption]
    rcases hp' : pushed u z a' g'.1.2 with _ | b'
    · simp [ofOption]
    simp only [ofOption, extend_basisElem]
    obtain ⟨h1, h2⟩ := weight_pushed hp
    obtain ⟨h1', h2'⟩ := weight_pushed hp'
    have key : ∀ (X Y : CrossingState (m + 2) (k + 1) (o + crossPos low))
        (b b' : PureElement (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S)),
        b.weight (o + maxPos low) = 0 → b.weight (o + maxPos low + 1) = 0 →
        b'.weight (o + maxPos low) = 0 → b'.weight (o + maxPos low + 1) = 0 →
        (positiveCrossing (m + 2) (k + 1) _ (o + crossPos low)).op X [b, b'] Y = 0 :=
      fun X Y b b' e1 e2 e1' e2' => by
        simp only [positiveCrossing]
        split_ifs
        · refine crossingTwo_eq_zero_of_end X Y b b' ?_
          cases low
          · exact Or.inr (by simpa [maxPos, crossPos, Nat.add_assoc] using And.intro e1 e1')
          · exact Or.inl (by simpa [maxPos, crossPos, Nat.add_assoc] using And.intro e2 e2')
        · rfl
    cases p
    · exact (congrArg opposite (key _ _ b'.opposite b.opposite h1' h2' h1 h2)).trans (map_zero _)
    · exact key _ _ b b' h1 h2 h1' h2'
  rw [sideOp_eq hT, if_neg fun e => by simp [e.1] at h, zero_add,
    show maxOp low u S g.1.2 as g'.1.2 = 0 from maximum_op_long _ _ _ h, map_zero, zero_add]
  obtain ⟨a, a', r, rfl⟩ : ∃ a a' r, as = a :: a' :: r := by
    rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩ <;> simp at h ⊢
  simp only [splitSum]
  rw [splitSum_congr r (g := fun _ _ => 0) fun v w => Finset.sum_eq_zero fun z _ => ?_,
    splitSum_zero, add_zero, Finset.sum_eq_zero fun z _ => ?_, zero_add,
    Finset.sum_eq_zero fun z _ => ?_, map_zero]
  · rcases r with _ | ⟨a₃, r⟩
    · exact htwo z a a'
    · rw [show maxOp low u S z (a' :: a₃ :: r) g'.1.2 = 0 from maximum_op_long _ _ _ (by simp)]
      simp [extend_zero_fun]
  · rw [show maxOp low u S z (a :: a' :: r) g'.1.2 = 0 from maximum_op_long _ _ _ (by simp)]
    simp [extend_zero_fun]
  · rw [show maxOp low u S g.1.2 (a :: a' :: v) z = 0 from maximum_op_long _ _ _ (by simp)]
    simp

/-- A filtered list is a list of pure terms. -/
theorem isPureList_pureTerms {n l : ℕ} {R : Finset ℕ} {up : List Bool} (hup : upAt o 3 R = up)
    (x y : IdemState n l) (t : Terms) :
    IsPureList o 3 R x y (pureTerms up (bitsAt o 3 x.1) (bitsAt o 3 y.1) t) := fun _ hr =>
  hup ▸ (List.mem_filter.1 hr).2

/-- Pure terms join states with equal counts in the window. -/
theorem count_eq_of_pureTerms_ne_nil {up a b : List Bool} {t : Terms}
    (h : pureTerms up a b t ≠ []) : count 3 a 0 = count 3 b 0 := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
  exact ((isPure_iff _ _ _ _ _).1 (List.mem_filter.1 hr).2).1

/-- A sum over the generators of the maximum is one over the states in the window. -/
theorem sum_maxGen {M : Type*} [AddCommMonoid M] (hom : o + 3 ≤ m + 2)
    (y : MaxGen m k (o + maxPos low)) (F : MaxGen m k (o + maxPos low) → M) (G : List Bool → M)
    (hout : ∀ z, ¬ SameOutside o 3 y.1.1 z.1.1 → F z = 0)
    (hval : ∀ z, SameOutside o 3 y.1.1 z.1.1 → F z = G (bitsAt o 3 z.1.1))
    (hcount : ∀ b, G b ≠ 0 → count 3 (bitsAt o 3 y.1.1) 0 = count 3 b 0) :
    ∑ z, F z = ((midStates low).map G).sum := by
  have hsame : ∀ z, F z ≠ 0 → SameOutside o 3 y.1.1 z.1.1 := fun z hz => by
    by_contra e
    exact hz (hout z e)
  refine sum_eq_sum_data (fun z : MaxGen m k (o + maxPos low) => bitsAt o 3 z.1.1) _
    (by cases low <;> decide) F G (fun z z' hz hz' e => ?_) (fun z _ => mem_midStates rfl z)
    (fun z hz => hval z (hsame z hz)) fun b hb hne => ?_
  · exact Subtype.ext (Subtype.ext (eq_of_bitsAt
      (fun a ha => (hsame z hz a ha).symm.trans (hsame z' hz' a ha)) e))
  · rw [midStates, List.mem_filter] at hb
    have hlen : ∀ l ∈ allBits 4, l.length = 4 := by decide
    obtain ⟨v, hv, hbits⟩ := exists_patch y.1 hom (hlen b hb.1) (hcount b hne)
    have hmax : IsAllowedBelowMax m (o + maxPos low) v.1 := by
      refine (allowed_bitsAt_iff rfl ?_ _).1 (by rw [hbits]; exact hb.2)
      cases low <;> simp [maxPos] <;> omega
    exact ⟨⟨v, hmax⟩, hbits, (hval ⟨v, hmax⟩ hv).trans (by rw [hbits])⟩

/-- A value is read alike over an equal set. -/
theorem castAlgebra_outValue {n l : ℕ} {R R' : Finset ℕ} (h : R = R') (x y : IdemState n l)
    (t : Terms) :
    castAlgebra h (outValue (o := o) (w := 3) x y R t) = outValue (o := o) (w := 3) x y R' t := by
  subst h
  rfl

include hT in
/-- The upward points below a trident in the window. -/
theorem upAt_trident : upAt o 3 T = upOut u (decide (o + 1 ∈ S)) := by
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  have key : ∀ low u s : Bool, upBelow 3 (crossPos low) (upMid low u s) = upOut u s := by decide
  rw [← hT, upAt_image_swap h1 h2, upAt_maximumPoints rfl, key]

/-- The value of a list between the states below two generators. -/
noncomputable abbrev winValue (T : Finset ℕ) (g g' : TridentGen m k o low) (t : Terms) :
    SliceAlgebra (m + 2) (k + 1) T :=
  outValue (o := o) (w := 3) g.below g'.below T t

include hT in
/-- The filter of the window does not change a value. -/
theorem winValue_pureTerms (g g' : TridentGen m k o low) (t : Terms) :
    winValue T g g' (pureTerms (upOut u (decide (o + 1 ∈ S))) (bottom low g.code)
      (bottom low g'.code) t) = winValue T g g' t := by
  rw [winValue, g.bottom_code, g'.bottom_code, pureTerms, ← upAt_trident hT, outValue_filter]

variable (hom : o + 3 ≤ m + 2)
include hom

/-- A crossing below pushed values. -/
theorem extend_crossOp_value (g g' : TridentGen m k o low)
    (hgg : SameOutside o 3 g.mid.1 g'.mid.1) {t : Terms}
    (ht : IsPureList o 3 (maximumPoints (o + maxPos low) u S) g.mid g'.mid t) :
    castAlgebra hT (extend (fun b => crossOp p low u S g.1.1 [b] g'.1.1)
        (outValue (o := o) (w := 3) g.mid g'.mid _ t)) =
      winValue T g g' (crossed p low g.code g'.code t) := by
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  have := extend_crossed (S := maximumPoints (o + maxPos low) u S) h1 h2 hom p g.1.1 g'.1.1
    (l := t)
  rw [g.2, g'.2] at this
  rw [this hgg ht, castAlgebra_outValue]
  rfl

/-- A crossing below two pushed values. -/
theorem extend_crossOp_pair_value (g g' : TridentGen m k o low)
    (z : MaxGen m k (o + maxPos low)) (hgg : SameOutside o 3 g.mid.1 g'.mid.1)
    (hgz : SameOutside o 3 g.mid.1 z.1.1) {t t' : Terms}
    (ht : IsPureList o 3 (maximumPoints (o + maxPos low) u S) g.mid z.1 t)
    (ht' : IsPureList o 3 (maximumPoints (o + maxPos low) u S) z.1 g'.mid t') :
    castAlgebra hT (extend (fun b => extend (fun b' => crossOp p low u S g.1.1 [b, b'] g'.1.1)
        (outValue (o := o) (w := 3) z.1 g'.mid _ t')) (outValue (o := o) (w := 3) g.mid z.1 _ t)) =
      winValue T g g' (crossedPair p low g.code g'.code t t') := by
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  have := extend_crossedPair (S := maximumPoints (o + maxPos low) u S) h1 h2 hom p g.1.1 g'.1.1
    (l := t) (l' := t')
  rw [g.2, g'.2] at this
  rw [this hgg z.1 hgz ht ht', castAlgebra_outValue]
  rfl

omit hom in
/-- The maximum without input joins generators that agree beside the window only. -/
theorem maxOp_nil_of_not (y z : MaxGen m k (o + maxPos low))
    (h : ¬ SameOutside o 3 y.1.1 z.1.1) : maxOp low u S y [] z = 0 := by
  rw [maxOp, maximum_op_nil, turned, if_neg fun e => h (by subst e; exact fun _ _ => Iff.rfl),
    if_neg fun e => h ((aboveMaximum_eq_iff rfl rfl y z).1 e).1]
  rfl

/-- The operations without input in the window. -/
theorem sideOp_nil (g g' : TridentGen m k o low) (hgg : SameOutside o 3 g.mid.1 g'.mid.1) :
    sideOp p low u hT g [] g' =
      winValue T g g' (noInput p low u (decide (o + 1 ∈ S)) g.code g'.code) := by
  classical
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  have hup : upAt o 3 (maximumPoints (o + maxPos low) u S) =
      upMid low u (decide (o + 1 ∈ S)) := upAt_maximumPoints rfl
  rw [sideOp_eq hT, noInput, winValue_pureTerms hT, winValue, outValue_append, outValue_append]
  simp only [splitSum, map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [true_and]
    by_cases he : g.1.2 = g'.1.2
    · rw [if_pos he, if_pos (show g.code.2 = g'.code.2 from
        congrArg (fun y : MaxGen m k (o + maxPos low) => bitsAt o 3 y.1.1) he)]
      have := crossingOf_op_nil (maximumPoints (o + maxPos low) u S) h1 h2 hom p g.1.1 g'.1.1
        (g.2.trans ((congrArg Subtype.val he).trans g'.2.symm))
      exact (congrArg (castAlgebra hT) this).trans (castAlgebra_outValue _ _ _ _)
    · rw [if_neg he, if_neg (show ¬ g.code.2 = g'.code.2 from
        fun e => he (Subtype.ext (Subtype.ext (eq_of_bitsAt hgg e)))),
        map_zero, outValue_nil]
  · rw [maxOp, maximum_op_nil_eq rfl hom _ _ hgg]
    exact extend_crossOp_value hT hom g g' hgg (isPureList_pureTerms hup _ _ _)
  · rw [map_sum, outValue_flatMap]
    refine sum_maxGen hom g.1.2 _ _ (fun z hz => ?_) (fun z hz => ?_) fun b hb => ?_
    · rw [maxOp_nil_of_not _ _ hz, map_zero, map_zero]
    · rw [maxOp, maxOp, maximum_op_nil_eq rfl hom _ _ hz,
        maximum_op_nil_eq rfl hom _ _ fun a ha => (hz a ha).symm.trans (hgg a ha)]
      exact extend_crossOp_pair_value hT hom g g' z hgg hz (isPureList_pureTerms hup _ _ _)
        (isPureList_pureTerms hup _ _ _)
    · have hne : turn low u (decide (o + 1 ∈ S)) g.code.2 b ≠ [] := fun e => hb (by
        rw [crossedPair, e, List.flatMap_nil, outValue_nil])
      exact count_eq_of_pureTerms_ne_nil hne

end BorderedKnot.TridentWindow
