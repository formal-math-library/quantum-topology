/-
Type DA bimodules adapted to oriented intervals.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Tactic.Linarith

/-!
# Type DA bimodules adapted to oriented intervals

A one-manifold between two lines is a disjoint union of oriented intervals whose ends are the points
of the lines. A bimodule is adapted to it if it has a Maslov grading and a grading by the relative
classes of the one-manifold. `BorderedKnot.DAOperations.IsAdapted` takes instead the function that
exchanges the two ends of every interval; for a bimodule with a generator this is the same.

## Main definitions

* `BorderedKnot.OrientedIntervals`: the one-manifolds.
* `BorderedKnot.DAOperations.IsAdaptedTo`: the bimodules adapted to one.

## Main results

* `BorderedKnot.DAOperations.isAdapted_iff_exists_intervals`: the comparison.
-/

namespace BorderedKnot

open DAOperations SliceAlgebra

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- An oriented disjoint union of finitely many intervals whose ends are the points of the two
lines: the interval `a` runs from `tail a` to `head a`. -/
structure OrientedIntervals (m₂ m₁ : ℕ) where
  /-- The intervals. -/
  Arc : Type
  /-- There are finitely many. -/
  fintype : Fintype Arc
  /-- Where an interval starts. -/
  tail : Arc → ℕ ⊕ ℕ
  /-- Where it ends. -/
  head : Arc → ℕ ⊕ ℕ
  /-- Every point of the two lines is the start or the end of exactly one interval. -/
  ends : Set.BijOn (Sum.elim tail head) Set.univ (boundaryPoints m₂ m₁)

namespace OrientedIntervals

variable (V : OrientedIntervals m₂ m₁)

instance : Fintype V.Arc := V.fintype

/-- The number of intervals from a point of the line `i` to one of the line `j`, where `true` stands
for the outgoing line. -/
def count (i j : Bool) : ℕ :=
  (Finset.univ.filter fun a => (V.tail a).isLeft = i ∧ (V.head a).isLeft = j).card

/-- The coboundary of a function on the points: its value on an interval is the difference of the
values at the end and at the start. -/
def coboundary (φ : ℕ ⊕ ℕ → ℚ) (a : V.Arc) : ℚ :=
  φ (V.head a) - φ (V.tail a)

/-- The function `W` exchanges the two ends of every interval. -/
def Joins (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  ∀ a, W (V.tail a) = V.head a ∧ W (V.head a) = V.tail a

/-- A sum over the points is a sum over the ends of the intervals. -/
theorem sum_points {R : Type*} [AddCommMonoid R] (f : ℕ ⊕ ℕ → R) :
    ∑ p ∈ boundaryPoints m₂ m₁, f p = ∑ a, (f (V.tail a) + f (V.head a)) := by
  have h : ∑ e, f (Sum.elim V.tail V.head e) = ∑ p ∈ boundaryPoints m₂ m₁, f p :=
    Finset.sum_nbij (Sum.elim V.tail V.head) (fun e _ => V.ends.mapsTo (Set.mem_univ e))
      (by simpa using V.ends.injOn) (by simpa using V.ends.surjOn) fun _ _ => rfl
  rw [← h, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- The numbers of points on a line whose partners lie on a given line. -/
theorem card_points {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : V.Joins W) :
    ((Finset.Icc 1 m₂).filter fun t => (W (.inl t)).isLeft).card = 2 * V.count true true ∧
      ((Finset.Icc 1 m₂).filter fun t => (W (.inl t)).isRight).card =
        V.count true false + V.count false true ∧
      ((Finset.Icc 1 m₁).filter fun t => (W (.inr t)).isRight).card = 2 * V.count false false := by
  have h1 := V.sum_points fun p => if p.isLeft ∧ (W p).isLeft then 1 else 0
  have h2 := V.sum_points fun p => if p.isLeft ∧ (W p).isRight then 1 else 0
  have h3 := V.sum_points fun p => if p.isRight ∧ (W p).isRight then 1 else 0
  rw [boundaryPoints, Finset.sum_disjSum] at h1 h2 h3
  simp only [h _, Finset.sum_add_distrib, ← Finset.card_filter] at h1 h2 h3
  simp_all [count, two_mul, and_comm, add_comm]

end OrientedIntervals

namespace DAOperations

/-- The operations are adapted to the one-manifold `V` in the words of the source. The upward points
are those where an interval starts on the outgoing line or ends on the incoming one, and `V` fixes
the numbers of occupied intervals up to the choice of `s`. There are a Maslov grading and a grading
by the relative classes of `V`, that is by numbers on its intervals, on which weights act by their
coboundary, those of the incoming line with the opposite sign. -/
structure IsAdaptedTo (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (V : OrientedIntervals m₂ m₁) :
    Prop where
  upward : ∀ a, (IsUpward S₂ S₁ (V.tail a) ↔ (V.tail a).isLeft) ∧
    (IsUpward S₂ S₁ (V.head a) ↔ (V.head a).isRight)
  occupied : ∃ s ≤ V.count true false + V.count false true + 1,
    k₂ = s + V.count true true ∧ k₁ = s + V.count false false
  maslov : ∀ x as y b, coeff (X.op x as y) b ≠ 0 →
    b.maslov + X.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length - 1
  alexander : ∃ gr : X.Gen → V.Arc → ℚ, (∀ x, X.alexander x = ∑ a, gr x a) ∧
    ∀ x as y b, coeff (X.op x as y) b ≠ 0 → ∀ a,
      gr x a - V.coboundary (Sum.elim 0 fun t => inputWeight as t / 2) a =
        gr y a + V.coboundary (Sum.elim (fun t => b.totalWeight t / 2) 0) a

/-- On an interval the signed weights at its ends are their coboundary, up to the sign. -/
theorem balance {V : OrientedIntervals m₂ m₁} {a : V.Arc}
    (h : (IsUpward S₂ S₁ (V.tail a) ↔ (V.tail a).isLeft) ∧
      (IsUpward S₂ S₁ (V.head a) ↔ (V.head a).isRight)) (φ : ℕ → ℚ) :
    let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
      (fun t => if t ∈ S₁ then -1 else 1)
    σ (V.tail a) * Sum.elim (fun _ => 0) φ (V.tail a) +
        σ (V.head a) * Sum.elim (fun _ => 0) φ (V.head a) = -V.coboundary (Sum.elim 0 φ) a ∧
      σ (V.tail a) * Sum.elim φ (fun _ => 0) (V.tail a) +
        σ (V.head a) * Sum.elim φ (fun _ => 0) (V.head a) = V.coboundary (Sum.elim φ 0) a := by
  unfold OrientedIntervals.coboundary
  generalize V.tail a = p at *
  generalize V.head a = q at *
  rcases p with t | t <;> rcases q with u | u <;> simp_all [IsUpward, add_comm, sub_eq_add_neg]

/-- Operations are adapted to oriented intervals exactly if they are graded by the function that
exchanges the two ends of each, and it allows the numbers of occupied intervals. -/
theorem isAdaptedTo_iff {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {V : OrientedIntervals m₂ m₁} (hV : V.Joins W)
    (hup : ∀ a, (IsUpward S₂ S₁ (V.tail a) ↔ (V.tail a).isLeft) ∧
      (IsUpward S₂ S₁ (V.head a) ↔ (V.head a).isRight)) :
    X.IsAdaptedTo V ↔ X.IsGradedBy W ∧ AllowsOccupied m₂ k₂ m₁ k₁ W := by
  obtain ⟨h1, h2, h3⟩ := V.card_points hV
  have hinj : Function.Injective (Sum.elim V.tail V.head) := Set.injOn_univ.1 V.ends.injOn
  have hmem : ∀ a, V.tail a ∈ boundaryPoints m₂ m₁ ∧ V.head a ∈ boundaryPoints m₂ m₁ := fun a =>
    ⟨V.ends.mapsTo (x := .inl a) trivial, V.ends.mapsTo (x := .inr a) trivial⟩
  have hne : ∀ a, V.tail a ≠ V.head a := fun a h =>
    Sum.inl_ne_inr (hinj (a₁ := .inl a) (a₂ := .inr a) h)
  constructor
  · rintro ⟨-, ⟨s, hs, hk₂, hk₁⟩, hM, gr, hA, hgr⟩
    let g : X.Gen → ℕ ⊕ ℕ → ℚ := fun x =>
      Function.extend (Sum.elim V.tail V.head) (Sum.elim (gr x) (gr x)) 0
    have ht : ∀ x a, g x (V.tail a) = gr x a := fun x a => hinj.extend_apply _ _ (.inl a)
    have hh : ∀ x a, g x (V.head a) = gr x a := fun x a => hinj.extend_apply _ _ (.inr a)
    refine ⟨⟨fun p hp => ?_, hM, g, fun x p hp => ?_, fun x => ?_, fun x as y b hb p hp => ?_⟩,
      s, by omega, by omega, by omega⟩
    · have key : ∀ a, (IsUpward S₂ S₁ (V.tail a) ↔ IsUpward S₂ S₁ (V.head a)) ↔
          (V.tail a).isLeft ≠ (V.head a).isLeft := fun a => by
        rw [(hup a).1, (hup a).2]
        cases V.tail a <;> cases V.head a <;> simp
      obtain ⟨a | a, -, rfl⟩ := V.ends.surjOn hp
      · simpa [hV a, hmem a, (hne a).symm] using key a
      · simpa [hV a, hmem a, hne a, iff_comm, eq_comm] using key a
    · obtain ⟨a | a, -, rfl⟩ := V.ends.surjOn hp <;> simp [hV a, ht, hh]
    · rw [hA, V.sum_points]
      simp [ht, hh, ← two_mul, ← Finset.mul_sum]
    · obtain ⟨a | a, -, rfl⟩ := V.ends.surjOn hp
      · have hi := (balance (hup a) fun t => (inputWeight as t : ℚ) / 2).1
        have ho := (balance (hup a) fun t => (b.totalWeight t : ℚ) / 2).2
        have := hgr x as y b hb a
        simp only [Sum.elim_inl, (hV a).1, ht] at hi ho ⊢
        linarith
      · have hi := (balance (hup a) fun t => (inputWeight as t : ℚ) / 2).1
        have ho := (balance (hup a) fun t => (b.totalWeight t : ℚ) / 2).2
        have := hgr x as y b hb a
        simp only [Sum.elim_inr, (hV a).2, hh] at hi ho ⊢
        linarith
  · rintro ⟨⟨-, hM, g, hg1, hg2, hg3⟩, s, hs, hk₂, hk₁⟩
    have hh : ∀ x a, g x (V.head a) = g x (V.tail a) := fun x a => by
      rw [← hg1 x _ (hmem a).1, (hV a).1]
    refine ⟨hup, ⟨s, by omega, by omega, by omega⟩, hM, fun x a => g x (V.tail a), fun x => ?_,
      fun x as y b hb a => ?_⟩
    · rw [hg2, V.sum_points]
      simp [hh, ← two_mul, ← Finset.mul_sum]
    · have hi := (balance (hup a) fun t => (inputWeight as t : ℚ) / 2).1
      have ho := (balance (hup a) fun t => (b.totalWeight t : ℚ) / 2).2
      have := hg3 x as y b hb _ (hmem a).1
      simp only [(hV a).1] at hi ho this
      linarith

/-- An oriented matching comes from oriented intervals: they start at the upward points of the
outgoing line and at the other points of the incoming one. -/
theorem exists_intervals {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) :
    ∃ V : OrientedIntervals m₂ m₁, V.Joins W ∧ ∀ a, (IsUpward S₂ S₁ (V.tail a) ↔ (V.tail a).isLeft) ∧
      (IsUpward S₂ S₁ (V.head a) ↔ (V.head a).isRight) := by
  classical
  let B := (boundaryPoints m₂ m₁).filter fun p => IsUpward S₂ S₁ p ↔ p.isLeft
  have hB : ∀ a : B, a.1 ∈ boundaryPoints m₂ m₁ ∧ (IsUpward S₂ S₁ a ↔ a.1.isLeft) := fun a =>
    Finset.mem_filter.1 a.2
  have hf : ∀ p, (IsUpward S₂ S₁ p ↔ p.isRight) ↔ ¬ (IsUpward S₂ S₁ p ↔ p.isLeft) := fun p => by
    cases p <;> simp
  have hr : ∀ p ∈ boundaryPoints m₂ m₁, (IsUpward S₂ S₁ (W p) ↔ (W p).isLeft) ↔
      ¬ (IsUpward S₂ S₁ p ↔ p.isLeft) := fun p hp => by
    obtain ⟨-, -, -, h⟩ := hW p hp
    revert h
    cases p <;> cases W _ <;> simp <;> tauto
  refine ⟨⟨B, inferInstance, fun a => a, fun a => W a, ?_, ?_, ?_⟩,
    fun a => ⟨rfl, (hW _ (hB a).1).2.1⟩,
    fun a => ⟨(hB a).2, (hf _).2 fun h => (hr _ (hB a).1).1 h (hB a).2⟩⟩
  · rintro (a | a) -
    exacts [(hB a).1, (hW _ (hB a).1).1]
  · rintro (a | a) - (b | b) - (h : _ = _)
    · exact congrArg _ (Subtype.ext h)
    · exact absurd (hB b).2 ((hr _ (hB b).1).1 ((show a.1 = W b from h) ▸ (hB a).2))
    · exact absurd (hB a).2 ((hr _ (hB a).1).1 ((show b.1 = W a from h.symm) ▸ (hB b).2))
    · exact congrArg _ (Subtype.ext ((hW _ (hB a).1).2.1.symm.trans
        ((congrArg W h).trans (hW _ (hB b).1).2.1)))
  · intro p hp
    by_cases h : IsUpward S₂ S₁ p ↔ p.isLeft
    · exact ⟨.inl ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩, trivial, rfl⟩
    · obtain ⟨h1, h2, -⟩ := hW p hp
      exact ⟨.inr ⟨W p, Finset.mem_filter.2 ⟨h1, (hr p hp).2 h⟩⟩, trivial, h2⟩

/-- Operations that are graded by `W`, with numbers of occupied intervals that it allows, are
adapted in the words of the source. -/
theorem exists_isAdaptedTo {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (h : X.IsGradedBy W) (h' : AllowsOccupied m₂ k₂ m₁ k₁ W) :
    ∃ V : OrientedIntervals m₂ m₁, V.Joins W ∧ X.IsAdaptedTo V := by
  obtain ⟨V, hV, hup⟩ := exists_intervals h.1
  exact ⟨V, hV, (isAdaptedTo_iff hV hup).2 ⟨h, h'⟩⟩

/-- **Adapted in the words of the source.** A bimodule with a generator is adapted to `W` exactly if
it is adapted to oriented intervals whose ends `W` exchanges. -/
theorem isAdapted_iff_exists_intervals (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (hX : Nonempty X.Gen)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    X.IsAdapted W ↔ ∃ V : OrientedIntervals m₂ m₁, V.Joins W ∧ X.IsAdaptedTo V := by
  refine ⟨fun h => exists_isAdaptedTo h.1 (h.2 hX), fun ⟨V, hV, h⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := (isAdaptedTo_iff hV h.upward).1 h
  exact ⟨h1, fun _ => h2⟩

end DAOperations

end BorderedKnot
