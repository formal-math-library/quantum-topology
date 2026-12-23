/-
The gradings of a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Strand

/-!
# The gradings of a trident

Both sides of a trident have the same upward points below and the same arcs.  The refined grading
of a side at the outer two of the three points is the sum of the refined gradings of its crossing
there, and at every other point it is the one of the crossing; the operations of both sides have
degree minus one for it, the bijection of the generators keeps it, and the correction has degree
zero.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.TridentWindow.tridentPoints`: the upward points below a trident.
* `BorderedKnot.TridentWindow.sideGen`: the generators of a side over those points.
* `BorderedKnot.TridentWindow.sideGrading`: the refined grading of a side at the lower line.

## Main results

* `BorderedKnot.TridentWindow.sideBox_hasDegree`: the degree of the operations.
* `BorderedKnot.TridentWindow.flipSide_gradings`: the bijection keeps the gradings.
* `BorderedKnot.TridentWindow.correction_hasDegree`: the degree of the correction.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p low u : Bool}

/-! ### Points and arcs -/

/-- The point below a trident on the strand of a point above it. -/
def midPoint (o s : ℕ) : ℕ :=
  if s = o + 1 then o + 2 else if s ≤ o then s else s + 2

/-- The points on the strands from above are not the outer two. -/
theorem midPoint_ne (o s : ℕ) : midPoint o s ≠ o + 1 ∧ midPoint o s ≠ o + 3 := by
  unfold midPoint
  split_ifs <;> omega

/-- Different points above have different strands. -/
theorem midPoint_injective (o : ℕ) : Function.Injective (midPoint o) := fun s s' h => by
  unfold midPoint at h
  split_ifs at h <;> omega

/-- Every point below but the outer two is on a strand from above. -/
theorem exists_midPoint {t : ℕ} (h1 : t ≠ o + 1) (h3 : t ≠ o + 3) :
    ∃ s, midPoint o s = t ∧ tridentArcs o (Sum.inl t) = Sum.inr s := by
  refine ⟨if t ≤ o then t else if t = o + 2 then o + 1 else t - 2, ?_,
    by simp [tridentArcs, h1, h3]⟩
  unfold midPoint
  split_ifs <;> omega

/-- The strands from above on the lines. -/
theorem midPoint_mem_iff (hom : o + 3 ≤ m + 2) (s : ℕ) :
    midPoint o s ∈ Finset.Icc 1 (m + 2) ↔ s ∈ Finset.Icc 1 m := by
  simp only [Finset.mem_Icc, midPoint]
  split_ifs <;> omega

/-- The upward points below a trident. -/
def tridentPoints (o : ℕ) (u : Bool) (S : Finset ℕ) : Finset ℕ :=
  insert (if u then o + 1 else o + 3) (S.image (midPoint o))

/-- The crossing takes the strands to those of the maximum. -/
theorem swap_midPoint (o s : ℕ) :
    Equiv.swap (o + crossPos low) (o + crossPos low + 1) (midPoint o s) =
      shiftUp (o + maxPos low) s := by
  rw [Equiv.swap_apply_def]
  cases low <;> simp only [crossPos, maxPos, midPoint, shiftUp, if_true, if_false,
    Bool.false_eq_true] <;> split_ifs <;> omega

/-- The crossing takes the outer two points to the ends of the maximum. -/
theorem swap_ends (o : ℕ) :
    Equiv.swap (o + crossPos low) (o + crossPos low + 1) (o + 1) = o + maxPos low ∧
      Equiv.swap (o + crossPos low) (o + crossPos low + 1) (o + 3) = o + maxPos low + 1 := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  cases low <;> simp [crossPos, maxPos]

/-- Both sides have these upward points below. -/
theorem image_trident (o : ℕ) (low u : Bool) (S : Finset ℕ) :
    (maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = tridentPoints o u S := by
  obtain ⟨h1, h3⟩ := swap_ends (low := low) o
  rw [maximumPoints, Finset.image_insert, Finset.image_image, tridentPoints]
  congr 1
  · cases u <;> simp only [if_true, if_false, Bool.false_eq_true]
    · rw [← h3, Equiv.swap_apply_self]
    · rw [← h1, Equiv.swap_apply_self]
  · exact Finset.image_congr fun s _ => by
      rw [Function.comp_apply, ← swap_midPoint (low := low), Equiv.swap_apply_self]

/-- Membership in the upward points below a trident. -/
theorem mem_tridentPoints (o : ℕ) (u : Bool) (S : Finset ℕ) :
    (o + 1 ∈ tridentPoints o u S ↔ u = true) ∧ (o + 3 ∈ tridentPoints o u S ↔ u = false) ∧
      ∀ s, midPoint o s ∈ tridentPoints o u S ↔ s ∈ S := by
  have hn : ∀ t, (t = o + 1 ∨ t = o + 3) → t ∉ S.image (midPoint o) := fun t ht h => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
    have := midPoint_ne o s
    omega
  refine ⟨?_, ?_, fun s => ?_⟩
  · cases u <;> simp [tridentPoints, hn (o + 1)]
  · cases u <;> simp [tridentPoints, hn (o + 3)]
  · have := midPoint_ne o s
    cases u <;> simp [tridentPoints, (midPoint_injective o).mem_finset_image, this]

/-- The arcs of a trident orient. -/
theorem tridentArcs_isOrientedMatching (hom : o + 3 ≤ m + 2) :
    IsOrientedMatching (m + 2) (tridentPoints o u S) m S (tridentArcs o) := by
  obtain ⟨e1, e3, es⟩ := mem_tridentPoints o u S
  have harc : ∀ s, tridentArcs o (Sum.inr s) = Sum.inl (midPoint o s) := fun _ => rfl
  rintro (t | s) hp
  · have ht := Finset.mem_Icc.1 (Finset.inl_mem_disjSum.1 hp)
    by_cases h1 : t = o + 1
    · subst h1
      cases u <;>
        simp [tridentArcs, boundaryPoints, IsUpward, e1, e3] <;> omega
    by_cases h3 : t = o + 3
    · subst h3
      cases u <;>
        simp [tridentArcs, boundaryPoints, IsUpward, e1, e3] <;> omega
    obtain ⟨s, rfl, hW⟩ := exists_midPoint h1 h3
    rw [hW, harc]
    refine ⟨Finset.inr_mem_disjSum.2 ((midPoint_mem_iff hom s).1 (Finset.mem_Icc.2 ht)), rfl,
      Sum.inr_ne_inl, ?_⟩
    simp [IsUpward, es s]
  · obtain ⟨s', hs', hW⟩ := exists_midPoint (midPoint_ne o s).1 (midPoint_ne o s).2
    obtain rfl := midPoint_injective o hs'
    rw [harc, hW]
    refine ⟨Finset.inl_mem_disjSum.2 ((midPoint_mem_iff hom _).2 (Finset.inr_mem_disjSum.1 hp)),
      rfl, Sum.inl_ne_inr, ?_⟩
    simp [IsUpward, es]

/-! ### The refined grading -/

/-- A function of the points below, added up on the outer arc of a trident. -/
def outerSum (o : ℕ) (f : ℕ → ℚ) (t : ℕ) : ℚ :=
  if t = o + 1 ∨ t = o + 3 then f (o + 1) + f (o + 3) else f t

/-- The grading on the boundary points of a trident from a function of the points below. -/
def tridentGrading (o : ℕ) (f : ℕ → ℚ) : ℕ ⊕ ℕ → ℚ :=
  Sum.elim (outerSum o f) fun s => outerSum o f (midPoint o s)

/-- The grading is constant on the arcs. -/
theorem tridentGrading_arc (f : ℕ → ℚ) (q : ℕ ⊕ ℕ) :
    tridentGrading o f (tridentArcs o q) = tridentGrading o f q := by
  rcases q with t | s
  · by_cases h1 : t = o + 1
    · simp [h1, tridentArcs, tridentGrading, outerSum]
    by_cases h3 : t = o + 3
    · simp [h3, tridentArcs, tridentGrading, outerSum]
    obtain ⟨s, hs, hW⟩ := exists_midPoint h1 h3
    rw [hW, ← hs]
    rfl
  · rfl

/-- The grading adds up to twice the function. -/
theorem sum_tridentGrading (hom : o + 3 ≤ m + 2) (f : ℕ → ℚ) :
    ∑ q ∈ boundaryPoints (m + 2) m, tridentGrading o f q =
      2 * ∑ t ∈ Finset.Icc 1 (m + 2), f t := by
  have hpair : ({o + 1, o + 3} : Finset ℕ) ⊆ Finset.Icc 1 (m + 2) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_Icc]
    omega
  have himage : (Finset.Icc 1 m).image (midPoint o) = Finset.Icc 1 (m + 2) \ {o + 1, o + 3} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(midPoint_mem_iff hom s).2 hs, not_or.2 (midPoint_ne o s)⟩
    · rintro ⟨ht, hn⟩
      obtain ⟨s, rfl, -⟩ := exists_midPoint (not_or.1 hn).1 (not_or.1 hn).2
      exact ⟨s, (midPoint_mem_iff hom s).1 ht, rfl⟩
  simp only [boundaryPoints, Finset.sum_disjSum, tridentGrading, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_image (f := outerSum o f) fun a _ b _ h => midPoint_injective o h, himage,
    ← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair (f := f)]
  have hrest : ∑ t ∈ Finset.Icc 1 (m + 2) \ {o + 1, o + 3}, outerSum o f t =
      ∑ t ∈ Finset.Icc 1 (m + 2) \ {o + 1, o + 3}, f t :=
    Finset.sum_congr rfl fun t ht => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht
      exact if_neg ht.2
  rw [hrest, Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
  simp only [outerSum, true_or, or_true, if_true]
  ring

/-! ### The two sides -/

/-- The Maslov grading of a generator of a side. -/
def sideMaslov (p : Bool) (T : Finset ℕ) (g : TridentGen m k o low) : ℤ :=
  (if p then 1 else -1) * g.1.1.corner.maslov T (o + crossPos low)

/-- The refined grading of a generator of a side at the lower line. -/
def sideGrading (p : Bool) (T : Finset ℕ) (g : TridentGen m k o low) (t : ℕ) : ℚ :=
  (if p then 1 else -1) * crossingGrading T (o + crossPos low) g.1.1.corner (Sum.inl t)

/-- The grading of a crossing at a point. -/
theorem crossingOfGrading_boxGen (g : TridentGen m k o low) (t : ℕ) :
    crossingOfGrading p (boxGen (S := S) (u := u) p low g).1.1 t =
      sideGrading p ((maximumPoints (o + maxPos low) u S).image
        (Equiv.swap (o + crossPos low) (o + crossPos low + 1))) g t := by
  cases p
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm

variable (hT : (maximumPoints (o + maxPos low) u S).image
  (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)

/-- A side over a given set of upward points. -/
noncomputable abbrev sideBox (p : Bool) : DAOperations (m + 2) (k + 1) T m k S :=
  (tridentBox p m k S o low u).retarget hT

/-- The generators of a side over a given set of upward points. -/
def sideGen (p : Bool) : TridentGen m k o low ≃ (sideBox (m := m) (k := k) hT p).Gen := by
  subst hT
  exact boxGen p low

/-- The data of a named generator of a side. -/
theorem sideGen_spec (hom : o + 3 ≤ m + 2) (g g' : TridentGen m k o low)
    (as : List (PureElement m k S)) :
    (sideBox hT p).left (sideGen hT p g) = g.below ∧
      (sideBox hT p).right (sideGen hT p g) = g.above ∧
      (sideBox hT p).op (sideGen hT p g) as (sideGen hT p g') = sideOp p low u hT g as g' ∧
      (sideBox hT p).maslov (sideGen hT p g) = sideMaslov p T g ∧
      (sideBox hT p).alexander (sideGen hT p g) =
        ∑ t ∈ Finset.Icc 1 (m + 2), sideGrading p T g t := by
  subst hT
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  refine ⟨(boxGen_states p g).1, (boxGen_states p g).2, rfl, ?_, ?_⟩
  · cases p
    · exact (add_zero _).trans (neg_one_mul _).symm
    · exact (add_zero _).trans (one_mul _).symm
  · refine (add_zero _).trans ((crossingOf_alexander p (by omega) (by omega) _).trans ?_)
    exact Finset.sum_congr rfl fun t _ => crossingOfGrading_boxGen g t

/-- A side is a type DA bimodule. -/
theorem sideBox_isDABimodule (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2) :
    (sideBox (m := m) (k := k) hT p).IsDABimodule := by
  subst hT
  exact tridentBox_isDABimodule hS hom

/-- The refined grading of a side on its boundary points. -/
noncomputable def boxGrading (p : Bool) (x : (sideBox (m := m) (k := k) hT p).Gen) : ℕ ⊕ ℕ → ℚ :=
  tridentGrading o (sideGrading p T ((sideGen hT p).symm x))

/-- The inputs and the outputs of the maximum along steps balance on every arc. -/
theorem path_balance (hom : o + 3 ≤ m + 2) {y z : MaxGen m k (o + maxPos low)}
    (steps : List (maximum m k S (o + maxPos low) u).Step)
    (h : (maximum m k S (o + maxPos low) u).pathCoeff y steps z ≠ 0) :
    let l := (maximum m k S (o + maxPos low) u).outputsOf steps
    let σ : ℕ → ℚ := fun t => if t ∈ maximumPoints (o + maxPos low) u S then -1 else 1
    (∀ s ∈ Finset.Icc 1 m, σ (shiftUp (o + maxPos low) s) *
        ((inputWeight l (shiftUp (o + maxPos low) s) : ℚ) / 2) =
      (if s ∈ S then -1 else 1) *
        ((inputWeight (steps.map fun e => e.1).flatten s : ℚ) / 2)) ∧
      σ (o + maxPos low) * ((inputWeight l (o + maxPos low) : ℚ) / 2) +
        σ (o + maxPos low + 1) * ((inputWeight l (o + maxPos low + 1) : ℚ) / 2) = 0 := by
  obtain ⟨h1, h2⟩ := TridentGen.maxPos_bounds (low := low)
  refine path_induction (fun _ w l _ => (∀ s ∈ Finset.Icc 1 m,
      (if shiftUp (o + maxPos low) s ∈ maximumPoints (o + maxPos low) u S then (-1 : ℚ) else 1) *
          ((inputWeight l (shiftUp (o + maxPos low) s) : ℚ) / 2) =
        (if s ∈ S then -1 else 1) * ((inputWeight w s : ℚ) / 2)) ∧
    (if o + maxPos low ∈ maximumPoints (o + maxPos low) u S then (-1 : ℚ) else 1) *
        ((inputWeight l (o + maxPos low) : ℚ) / 2) +
      (if o + maxPos low + 1 ∈ maximumPoints (o + maxPos low) u S then (-1 : ℚ) else 1) *
        ((inputWeight l (o + maxPos low + 1) : ℚ) / 2) = 0)
    (fun _ => by simp [inputWeight]) (fun y' w b z' v l z'' hb hv => ?_) steps y z h
  have hbal := maximum_balance (by omega : 1 ≤ o + maxPos low) hb
  constructor
  · intro s hs
    have e := hbal (Sum.inr s) (Finset.inr_mem_disjSum.2 hs)
    have e' := hv.1 s hs
    simp only [maximumArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at e
    simp only [inputWeight, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      Nat.cast_add, add_div, mul_add] at e e' ⊢
    linarith
  · have e := hbal (Sum.inl (o + maxPos low)) (Finset.inl_mem_disjSum.2 (Finset.mem_Icc.2
      ⟨by omega, by omega⟩))
    have e' := hv.2
    simp only [maximumArcs, Sum.elim_inl, if_true, mul_zero, zero_add, add_zero] at e
    simp only [inputWeight, List.map_cons, List.sum_cons, Nat.cast_add, add_div, mul_add]
      at e e' ⊢
    linarith

/-- The operations of a side have degree minus one. -/
theorem sideBox_hasDegree (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2)
    (x : (sideBox (m := m) (k := k) hT p).Gen) (as : List (PureElement m k S))
    (y : (sideBox (m := m) (k := k) hT p).Gen) (b : PureElement (m + 2) (k + 1) T)
    (hb : coeff ((sideBox hT p).op x as y) b ≠ 0) :
    HasDegree (sideBox hT p) (tridentArcs o) (boxGrading hT p) (-1) x (inputWeight as)
      (wordDegree as) y b := by
  obtain ⟨g, rfl⟩ := (sideGen hT p).surjective x
  obtain ⟨g', rfl⟩ := (sideGen hT p).surjective y
  have hB := sideBox_isDABimodule (p := p) hT hS hom (m := m) (k := k)
  refine ⟨(hB.outgoing _ _ _ b hb).1, (hB.outgoing _ _ _ b hb).2, ?_, fun q hq => ?_⟩
  · have := hB.maslov_op _ _ _ b hb
    simp only [wordDegree]
    linarith
  simp only [boxGrading, Equiv.symm_apply_apply]
  subst hT
  obtain ⟨steps, hfl, hpath, hX⟩ := exists_steps_of_box hb
  obtain ⟨hstr, hcup⟩ := path_balance hom steps hpath
  obtain ⟨c1, c2⟩ := TridentGen.crossPos_bounds (low := low)
  have key : ∀ t ∈ Finset.Icc 1 (m + 2),
      sideGrading p _ g t +
          (if Equiv.swap (o + crossPos low) (o + crossPos low + 1) t ∈
              maximumPoints (o + maxPos low) u S then -1 else 1) *
            ((inputWeight ((maximum m k S (o + maxPos low) u).outputsOf steps)
              (Equiv.swap (o + crossPos low) (o + crossPos low + 1) t) : ℚ) / 2) =
        sideGrading p _ g' t +
          (if t ∈ (maximumPoints (o + maxPos low) u S).image
              (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) then -1 else 1) *
            ((b.totalWeight t : ℚ) / 2) := fun t ht => by
    rw [← crossingOfGrading_boxGen, ← crossingOfGrading_boxGen]
    exact crossingOf_balance p hX ht
  have hmid : ∀ s ∈ Finset.Icc 1 m,
      sideGrading p _ g (midPoint o s) + (if s ∈ S then -1 else 1) *
          ((inputWeight as s : ℚ) / 2) =
        sideGrading p _ g' (midPoint o s) +
          (if midPoint o s ∈ (maximumPoints (o + maxPos low) u S).image
              (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) then -1 else 1) *
            ((b.totalWeight (midPoint o s) : ℚ) / 2) := fun s hs => by
    have e := key _ ((midPoint_mem_iff hom s).2 hs)
    rw [swap_midPoint, hstr s hs, hfl] at e
    exact e
  obtain ⟨e1, e3⟩ := swap_ends (low := low) o
  have hout := key (o + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hout' := key (o + 3) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [e1] at hout
  rw [e3] at hout'
  rcases q with t | s
  · by_cases h1 : t = o + 1
    · subst h1
      simp only [tridentGrading, tridentArcs, arcWeight, outerSum, Sum.elim_inl, true_or, if_true,
        Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero, add_zero]
      linarith
    by_cases h3 : t = o + 3
    · subst h3
      simp only [tridentGrading, tridentArcs, arcWeight, outerSum, Sum.elim_inl, or_true, if_true,
        h1, if_false, Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero,
        add_zero]
      linarith
    obtain ⟨s, rfl, hW⟩ := exists_midPoint h1 h3
    have e := hmid s ((midPoint_mem_iff hom s).1 (Finset.inl_mem_disjSum.1 hq))
    simp only [tridentGrading, arcWeight, hW, outerSum, Sum.elim_inl, Sum.elim_inr, h1, h3,
      or_self, if_false, Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero, add_zero, zero_add]
    exact e
  · have e := hmid s (Finset.inr_mem_disjSum.1 hq)
    simp only [tridentGrading, arcWeight, show tridentArcs o (Sum.inr s) = Sum.inl (midPoint o s)
        from rfl, outerSum, Sum.elim_inl, Sum.elim_inr, midPoint_ne o s, or_self, if_false,
      Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero, add_zero, zero_add]
    exact e

/-- The refined grading lifts the Alexander grading. -/
theorem boxGrading_alexander (hom : o + 3 ≤ m + 2) (x : (sideBox (m := m) (k := k) hT p).Gen) :
    (sideBox hT p).alexander x =
      (∑ q ∈ boundaryPoints (m + 2) m, boxGrading hT p x q) / 2 := by
  obtain ⟨g, rfl⟩ := (sideGen hT p).surjective x
  rw [(sideGen_spec hT hom g g []).2.2.2.2]
  simp only [boxGrading, Equiv.symm_apply_apply, sum_tridentGrading hom]
  ring

/-- A side is graded by the arcs of the trident. -/
theorem sideBox_isGradedBy (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2) :
    (sideBox (m := m) (k := k) hT p).IsGradedBy (tridentArcs o) :=
  (laws_of_hasDegree (gr := boxGrading hT p)
    (by rw [← hT, image_trident]; exact tridentArcs_isOrientedMatching hom)
    (fun _ q _ => tridentGrading_arc _ q) (boxGrading_alexander hT hom)
    (sideBox_hasDegree hT hS hom)).2.2

omit hT

/-! ### The bijection and the correction -/

/-- The corner of the partner. -/
theorem flipSide_corner (hom : o + 3 ≤ m + 2) (g : TridentGen m k o false) :
    (flipSide hom g).1.1.corner = partnerCorner g.1.1.corner :=
  congrArg Prod.fst (flipSide_spec hom g).2.2.2

/-- The partner corner of the other crossing has the same Maslov grading. -/
theorem maslov_partnerCorner (q : Corner) (h : o + 1 ∈ T ↔ o + 3 ∉ T) :
    (partnerCorner q).maslov T (o + 2) = -q.maslov T (o + 1) := by
  by_cases h1 : o + 1 ∈ T <;> by_cases h2 : o + 2 ∈ T <;>
    cases q <;>
    simp_all [partnerCorner, Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign,
      Nat.add_assoc]

/-- The refined grading of the first side at the three points. -/
theorem sideGrading_false (g : TridentGen m k o false) (t : ℕ) :
    sideGrading p T g t = (if p then 1 else -1) *
      ((if t = o + 1 then
          (if o + 1 ∈ T then -(g.1.1.corner.grading.1 : ℚ) else g.1.1.corner.grading.1) / 4
        else 0) +
      if t = o + 2 then
          (if o + 2 ∈ T then -(g.1.1.corner.grading.2 : ℚ) else g.1.1.corner.grading.2) / 4
        else 0) := by
  simp [sideGrading, crossingGrading, crossPos, Nat.add_assoc]

/-- The bijection keeps the gradings. -/
theorem flipSide_gradings (hom : o + 3 ≤ m + 2) (h : o + 1 ∈ T ↔ o + 3 ∉ T)
    (g : TridentGen m k o false) :
    sideMaslov (!p) T (flipSide hom g) = sideMaslov p T g ∧
      tridentGrading o (sideGrading (!p) T (flipSide hom g)) =
        tridentGrading o (sideGrading p T g) := by
  have hc := flipSide_corner hom g
  constructor
  · rw [sideMaslov, sideMaslov, hc]
    change _ * (partnerCorner g.1.1.corner).maslov T (o + 2) =
      _ * g.1.1.corner.maslov T (o + 1)
    rw [maslov_partnerCorner _ h]
    cases p <;> simp
  · have hsum : outerSum o (sideGrading (!p) T (flipSide hom g)) =
        outerSum o (sideGrading p T g) := by
      have h4 : sideGrading (!p) T (flipSide hom g) = fun t => (if !p then (1 : ℚ) else -1) *
          ((if t = o + 2 then (if o + 2 ∈ T then
              -((partnerCorner g.1.1.corner).grading.1 : ℚ)
            else (partnerCorner g.1.1.corner).grading.1) / 4 else 0) +
          if t = o + 3 then (if o + 3 ∈ T then
              -((partnerCorner g.1.1.corner).grading.2 : ℚ)
            else (partnerCorner g.1.1.corner).grading.2) / 4 else 0) := funext fun t => by
        rw [sideGrading, hc]
        simp [crossingGrading, crossPos, Nat.add_assoc]
      funext t
      simp only [outerSum, h4, sideGrading_false]
      generalize g.1.1.corner = q
      by_cases h13 : t = o + 1 ∨ t = o + 3
      · rw [if_pos h13, if_pos h13]
        by_cases hm : o + 1 ∈ T
        · have h' := h.1 hm
          cases p <;> cases q <;> simp [hm, h', partnerCorner, Corner.grading] <;> norm_num
        · have h' : o + 3 ∈ T := not_not.1 fun hn => hm (h.2 hn)
          cases p <;> cases q <;> simp [hm, h', partnerCorner, Corner.grading] <;> norm_num
      · rw [if_neg h13, if_neg h13]
        obtain ⟨h1, h3⟩ := not_or.1 h13
        by_cases h2 : t = o + 2
        · cases p <;> cases q <;> simp [h2, partnerCorner, Corner.grading] <;> split_ifs <;> ring
        · simp [h1, h2, h3]
    simp only [tridentGrading, hsum]

/-- A value of the correction. -/
theorem correction_data {g g' : TridentGen m k o false} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) T} (hb : coeff (correction p u T g as g') b ≠ 0) :
    as = [] ∧ g.1.1.corner = sourceCorner p u ∧ g'.1.1.corner = targetCorner p u ∧
      g.above = g'.above ∧ b.left = g.below ∧ b.right = g'.below ∧
      (∀ t, b.totalWeight t = spreadWt o 3 (hWeights u) t) ∧
      b.gens = spreadGens o 3 (hGens u) := by
  rcases as with _ | ⟨a, as⟩
  swap
  · exact absurd rfl (ne_zero_of_coeff hb)
  rw [show correction p u T g ([] : List (PureElement m k S)) g' = perturbation T p u g g' from rfl,
    perturbation] at hb
  split_ifs at hb with h
  swap
  · exact absurd rfl (ne_zero_of_coeff hb)
  rw [place, elemOf] at hb
  rcases hd : PureElement.ofData (S := T) g.below g'.below
      (fun t => spreadWt o 3 (hWeights u) t - if t ∈ spreadGens o 3 (hGens u) then 2 else 0)
      (spreadGens o 3 (hGens u)) with _ | a
  · exact absurd (by rw [hd]; rfl) (ne_zero_of_coeff hb)
  rw [hd, ofOption] at hb
  obtain rfl : b = a := by
    by_contra hne
    exact hb (Finsupp.single_eq_of_ne hne)
  obtain ⟨hl, hr, hw, hg⟩ := PureElement.data_of_ofData hd
  refine ⟨rfl, h.1, h.2.1, h.2.2, hl, hr, fun t => ?_, hg⟩
  rw [PureElement.totalWeight, hw, hg]
  by_cases ht : t ∈ spreadGens o 3 (hGens u)
  · obtain ⟨l1, l2, l3⟩ := mem_spreadGens.1 ht
    have : 2 ≤ spreadWt o 3 (hWeights u) t := by
      rw [spreadWt, if_pos ⟨l1, l2⟩]
      obtain ⟨i, rfl⟩ : ∃ i, t = o + i := ⟨t - o, by omega⟩
      rw [Nat.add_sub_cancel_left] at l3 ⊢
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals cases u <;> simp [hGens, hWeights, genAt, wtAt] at l3 ⊢
    simp only [ht, if_true]
    omega
  · simp [ht]

/-- The weights and the Maslov grading of a value of the correction. -/
theorem maslov_correction {b : PureElement (m + 2) (k + 1) (tridentPoints o u S)}
    (hom : o + 3 ≤ m + 2) (hw : ∀ t, b.totalWeight t = spreadWt o 3 (hWeights u) t)
    (hg : b.gens = spreadGens o 3 (hGens u)) : b.maslov = -1 := by
  obtain ⟨e1, e3, -⟩ := mem_tridentPoints o u S
  set e := if u then o + 1 else o + 3 with he
  have hgens : spreadGens o 3 (hGens u) = {e} := by
    ext t
    simp only [mem_spreadGens, Finset.mem_singleton, he]
    constructor
    · rintro ⟨l1, l2, l3⟩
      obtain ⟨i, rfl⟩ : ∃ i, t = o + i := ⟨t - o, by omega⟩
      rw [Nat.add_sub_cancel_left] at l3
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals cases u <;> simp [hGens, genAt] at l3 ⊢
    · rintro rfl
      cases u <;> simp [hGens, genAt]
  have hsum : ∀ t ∈ tridentPoints o u S ∩ Finset.Icc 1 (m + 2), t ≠ e →
      (b.totalWeight t : ℤ) = 0 := fun t ht hte => by
    rw [hw, spreadWt]
    split_ifs with hwin
    · obtain ⟨i, rfl⟩ : ∃ i, t = o + i := ⟨t - o, by omega⟩
      have hmem := (Finset.mem_inter.1 ht).1
      rw [Nat.add_sub_cancel_left]
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals cases u <;> simp_all [hWeights, wtAt]
    · rfl
  rw [PureElement.maslov, hg, hgens, Finset.card_singleton,
    Finset.sum_eq_single e hsum fun hn => absurd (Finset.mem_inter.2 ⟨?_, ?_⟩) hn, hw]
  · cases u <;> simp [he, spreadWt, hWeights, wtAt]
  · cases u <;> simp [he, e1, e3]
  · cases u <;> simp [he] <;> omega

/-- The correction has degree zero. -/
theorem correction_hasDegree (hom : o + 3 ≤ m + 2)
    (hT : (maximumPoints (o + maxPos false) u S).image
      (Equiv.swap (o + crossPos false) (o + crossPos false + 1)) = tridentPoints o u S)
    {g g' : TridentGen m k o false} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (tridentPoints o u S)}
    (hb : coeff (correction p u (tridentPoints o u S) g as g') b ≠ 0) :
    HasDegree (sideBox hT p) (tridentArcs o) (boxGrading hT p) 0 (sideGen hT p g)
      (inputWeight as) (wordDegree as) (sideGen hT p g') b := by
  obtain ⟨rfl, hq, hq', -, hl, hr, hw, hg⟩ := correction_data hb
  obtain ⟨e1, e3, es⟩ := mem_tridentPoints o u S
  obtain ⟨s1, -, -, s4, -⟩ := sideGen_spec (p := p) hT hom g g []
  obtain ⟨t1, -, -, t4, -⟩ := sideGen_spec (p := p) hT hom g' g' []
  refine ⟨hl.trans s1.symm, hr.trans t1.symm, ?_, fun q _ => ?_⟩
  · rw [maslov_correction hom hw hg, s4, t4, sideMaslov, sideMaslov, hq, hq',
      show o + crossPos false = o + 1 from rfl]
    simp only [wordDegree, List.map_nil, List.sum_nil, List.length_nil]
    by_cases h2 : o + 2 ∈ tridentPoints o u S <;> cases p <;> cases u <;>
      simp_all [sourceCorner, targetCorner, Corner.maslov, Corner.betweenOutgoing,
        Corner.positiveSign, Nat.add_assoc]
  · simp only [boxGrading, Equiv.symm_apply_apply, arcWeight]
    have hw' : ∀ t, (b.totalWeight t : ℚ) = if t = o + 1 then (if u then 2 else 1) else
        if t = o + 3 then (if u then 1 else 2) else 0 := fun t => by
      rw [hw, spreadWt]
      by_cases hwin : o < t ∧ t ≤ o + 3
      · obtain ⟨i, rfl⟩ : ∃ i, t = o + i := ⟨t - o, by omega⟩
        obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals cases u <;> simp [hWeights, wtAt]
      · rw [if_neg hwin, if_neg (by omega), if_neg (by omega)]
        rfl
    have hf : ∀ t, outerSum o (sideGrading p (tridentPoints o u S) g) t =
        outerSum o (sideGrading p (tridentPoints o u S) g') t -
          if t = o + 1 ∨ t = o + 3 then 1 / 2 else 0 := fun t => by
      simp only [outerSum, sideGrading_false, hq, hq']
      by_cases h13 : t = o + 1 ∨ t = o + 3
      · rw [if_pos h13, if_pos h13, if_pos h13]
        cases p <;> cases u <;> simp [sourceCorner, targetCorner, Corner.grading, e1] <;> norm_num
      · rw [if_neg h13, if_neg h13, if_neg h13]
        obtain ⟨h1, h3⟩ := not_or.1 h13
        cases p <;> cases u <;> simp [h1, sourceCorner, targetCorner, Corner.grading]
    rcases q with t | s
    · by_cases h1 : t = o + 1
      · subst h1
        simp [tridentGrading, tridentArcs, hf, hw', e1, e3]
        cases u <;> simp <;> ring
      by_cases h3 : t = o + 3
      · subst h3
        simp [tridentGrading, tridentArcs, hf, hw', e1, e3]
        cases u <;> simp <;> ring
      obtain ⟨s, rfl, hW⟩ := exists_midPoint h1 h3
      simp [tridentGrading, hW, hf, hw', inputWeight, h1, h3]
    · simp [tridentGrading, show tridentArcs o (Sum.inr s) = Sum.inl (midPoint o s) from rfl, hf,
        hw', inputWeight, midPoint_ne o s]

end BorderedKnot.TridentWindow
