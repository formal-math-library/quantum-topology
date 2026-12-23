/-
A letter of the strand through a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Operations

/-!
# A trident on one input

On one input a trident is linear, and respects the states above.  On a letter of the strand beside
the maximum it is the value of the list of the window.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.TridentWindow.sideMap`: the operations on one input as a linear map.

## Main results

* `BorderedKnot.TridentWindow.tridentBox_isDABimodule`: the box product is a bimodule.
* `BorderedKnot.TridentWindow.sideMap_strand`: a letter of the strand.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p low u : Bool}

/-- The box product of a crossing and the maximum is a type DA bimodule. -/
theorem tridentBox_isDABimodule (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2) :
    (tridentBox p m k S o low u).IsDABimodule := by
  have hb := TridentGen.maxPos_bounds (low := low)
  exact (settled_of_length 2 (crossingOf_length p)).isDABimodule_box (crossingOf_isDABimodule p)
    (maximum_isDABimodule hS (by omega) (by omega))

variable (hT : (maximumPoints (o + maxPos low) u S).image
  (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)

/-- The operations on one input. -/
noncomputable def sideMap (p : Bool) (g g' : TridentGen m k o low) :
    SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra (m + 2) (k + 1) T :=
  extend fun a => sideOp p low u hT g [a] g'

/-- The value on a pure element. -/
theorem sideMap_basisElem (g g' : TridentGen m k o low) (a : PureElement m k S) :
    sideMap hT p g g' (basisElem a) = sideOp p low u hT g [a] g' :=
  extend_basisElem _ a

/-- An input is read only between the states above. -/
theorem sideOp_single_eq_zero (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2)
    (g g' : TridentGen m k o low) (a : PureElement m k S)
    (h : ¬ (a.left = g.above ∧ a.right = g'.above)) : sideOp p low u hT g [a] g' = 0 := by
  by_contra hne
  refine h ?_
  have hw : DAOperations.Composable _ [a] _ :=
    (tridentBox_isDABimodule (p := p) (low := low) (u := u) hS hom).incoming (boxGen p low g) [a]
      (boxGen p low g') fun e => hne (by rw [sideOp, e, map_zero])
  rw [(boxGen_states p g).2, (boxGen_states p g').2] at hw
  exact ⟨hw.1, hw.2⟩

/-- An input pushed through the maximum, as a linear map. -/
noncomputable abbrev pushMap (low u : Bool) (y z : MaxGen m k (o + maxPos low)) :
    SliceAlgebra m k S →ₗ[ZMod 2]
      SliceAlgebra (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S) :=
  extend fun a => maxOp low u S y [a] z

/-- The operations on one input as a crossing after a maximum. -/
theorem sideMap_ofOption (g g' : TridentGen m k o low) (q : Option (PureElement m k S)) :
    sideMap hT p g g' (ofOption q) = castAlgebra hT
      (extend (fun b => crossOp p low u S g.1.1 [b] g'.1.1)
          (pushMap low u g.1.2 g'.1.2 (ofOption q)) +
        (∑ z : MaxGen m k (o + maxPos low),
          extend (fun b => extend (fun b' => crossOp p low u S g.1.1 [b, b'] g'.1.1)
            (pushMap low u z g'.1.2 (ofOption q))) (maxOp low u S g.1.2 [] z) +
        ∑ z : MaxGen m k (o + maxPos low),
          extend (fun b => extend (fun b' => crossOp p low u S g.1.1 [b, b'] g'.1.1)
            (maxOp low u S z [] g'.1.2)) (pushMap low u g.1.2 z (ofOption q)))) := by
  rcases q with _ | a
  · simp [ofOption, extend_zero_fun]
  · simp only [ofOption, pushMap, extend_basisElem, sideMap_basisElem]
    rw [sideOp_eq hT, if_neg fun e => List.cons_ne_nil _ _ e.1, zero_add]
    rfl

variable (hom : o + 3 ≤ m + 2)
include hom

/-- A letter of the strand through a trident. -/
theorem sideMap_strand (g g' : TridentGen m k o low) (hgg : SameOutside o 3 g.mid.1 g'.mid.1)
    {v : ℕ} {b : Bool} (hv : v = 1 ∧ b = false ∨ v = 2) :
    sideMap hT p g g' (place o 1 g.above g'.above [v] [b]) =
      winValue T g g' (onLetter p low u (decide (o + 1 ∈ S)) v b g.code g'.code) := by
  have hup : upAt o 3 (maximumPoints (o + maxPos low) u S) =
      upMid low u (decide (o + 1 ∈ S)) := upAt_maximumPoints rfl
  have hab : SameOutside o 1 g.above.1 g'.above.1 := (sameOutside_above_iff rfl rfl _ _).2 hgg
  have hpush : ∀ y z : MaxGen m k (o + maxPos low), SameOutside o 3 g.mid.1 y.1.1 →
      SameOutside o 3 g.mid.1 z.1.1 →
      pushMap low u y z (place o 1 g.above g'.above [v] [b] : SliceAlgebra m k S) =
        outValue (o := o) (w := 3) y.1 z.1 _
          (push low u (decide (o + 1 ∈ S)) v b (aboveBits low g.code.2) (aboveBits low g'.code.2)
            (bitsAt o 3 y.1.1) (bitsAt o 3 z.1.1)) := fun y z hy hz => by
    rw [pushMap, ← g.bitsAt_above, ← g'.bitsAt_above]
    refine extend_maximum_point rfl hom y z (fun a ha => (hy a ha).symm.trans (hz a ha))
      g.above g'.above hv ((sameOutside_above_iff rfl rfl g.1.2 y).2 hy) ?_
    exact (sameOutside_above_iff rfl rfl g'.1.2 z).2 fun a ha =>
      (hgg a ha).symm.trans (hz a ha)
  have hflip : ∀ z : MaxGen m k (o + maxPos low), SameOutside o 3 g.mid.1 z.1.1 →
      SameOutside o 3 z.1.1 g'.mid.1 := fun z hz a ha => (hz a ha).symm.trans (hgg a ha)
  rw [onLetter, winValue_pureTerms hT, winValue, outValue_append, outValue_append, place, elemOf,
    sideMap_ofOption, ← elemOf, ← place]
  simp only [map_add, map_sum, ← add_assoc]
  rw [add_right_comm]
  have hne : ∀ t t' : Terms,
      winValue T g g' (crossedPair p low g.code g'.code t t') ≠ 0 → t ≠ [] := fun t t' h e =>
    h (by rw [crossedPair, e, List.flatMap_nil, winValue, outValue_nil])
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [hpush g.1.2 g'.1.2 (fun _ _ => Iff.rfl) hgg]
    exact extend_crossOp_value hT hom g g' hgg (isPureList_pureTerms hup _ _ _)
  · rw [outValue_flatMap]
    refine sum_maxGen hom g.1.2 _ _ (fun z hz => ?_) (fun z hz => ?_) fun d hd => ?_
    · have h0 : pushMap low u g.1.2 z (place o 1 g.above g'.above [v] [b] : SliceAlgebra m k S) =
          0 := by
        rw [place, elemOf, pushMap, extend_maximum_ofData, if_neg fun e => hz fun a ha => ?_]
        exact ((hgg a ha).trans (((sameOutside_above_iff rfl rfl g'.1.2 z).1
          (by rw [show aboveMaximum z.1 z.2 = g'.above from e.2]; exact fun _ _ => Iff.rfl)) a ha))
      rw [h0, map_zero, map_zero]
    · rw [hpush g.1.2 z (fun _ _ => Iff.rfl) hz, maxOp, maximum_op_nil_eq rfl hom _ _ (hflip z hz)]
      exact extend_crossOp_pair_value hT hom g g' z hgg hz (isPureList_pureTerms hup _ _ _)
        (isPureList_pureTerms hup _ _ _)
    · have h := hne _ _ hd
      exact count_eq_of_pureTerms_ne_nil h
  · rw [outValue_flatMap]
    refine sum_maxGen hom g.1.2 _ _ (fun z hz => ?_) (fun z hz => ?_) fun d hd => ?_
    · rw [maxOp_nil_of_not _ _ hz, map_zero, map_zero]
    · rw [hpush z g'.1.2 hz hgg, maxOp, maximum_op_nil_eq rfl hom _ _ hz]
      exact extend_crossOp_pair_value hT hom g g' z hgg hz (isPureList_pureTerms hup _ _ _)
        (isPureList_pureTerms hup _ _ _)
    · have h := hne _ _ hd
      exact count_eq_of_pureTerms_ne_nil h

end BorderedKnot.TridentWindow
