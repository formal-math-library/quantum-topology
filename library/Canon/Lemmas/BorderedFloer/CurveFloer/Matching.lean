/-
Noncrossing matchings of points of a line and their matrices.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.ChainSum

/-!
# Noncrossing matchings and their chains

The arcs on one side of a line between finitely many points of it form a noncrossing matching, in
which the points without an arc, those of rays, lie under no arc.  It is recorded by the matrix
with an entry one from the left foot to the right foot of each arc.

For a strictly lower matrix `X` the chains along the reversed arcs and `X` give the matrix
`sideMatrix R X`, whose upper part counts the bigons rooted on this side, and the differential
`meanderMatrix R X`.

## Main definitions

* `BorderedFloer.CurveFloer.IsMatching`: noncrossing matchings.
* `BorderedFloer.CurveFloer.sideMatrix`, `BorderedFloer.CurveFloer.meanderMatrix`.
-/

open Matrix

namespace BorderedFloer.CurveFloer

variable {ι k : Type*} [Fintype ι] [LinearOrder ι] [CommRing k]

/-- `IsMatching a b u R`: the matrix `R` is that of a noncrossing matching with left feet `a`,
right feet `b` and unmatched points `u`, none of which lies under an arc. -/
inductive IsMatching : Finset ι → Finset ι → Finset ι → Matrix ι ι k → Prop
  /-- The matching of no point. -/
  | empty : IsMatching ∅ ∅ ∅ 0
  /-- A single unmatched point. -/
  | point (i : ι) : IsMatching ∅ ∅ {i} 0
  /-- An arc around a perfect matching. -/
  | wrap {a b : Finset ι} {R : Matrix ι ι k} {l r : ι} (h : IsMatching a b ∅ R) (hlr : l < r)
      (hin : ∀ i ∈ a ∪ b, l < i ∧ i < r) :
      IsMatching (insert l a) (insert r b) ∅ (R + Matrix.single l r 1)
  /-- Two matchings side by side. -/
  | append {a b u a' b' u' : Finset ι} {R R' : Matrix ι ι k} (h : IsMatching a b u R)
      (h' : IsMatching a' b' u' R') (hlt : ∀ i ∈ a ∪ b ∪ u, ∀ j ∈ a' ∪ b' ∪ u', i < j) :
      IsMatching (a ∪ a') (b ∪ b') (u ∪ u') (R + R')

/-- The chains along the reversed arcs and `X` around one arc run forwards. -/
def sideMatrix (R X : Matrix ι ι k) : Matrix ι ι k :=
  (1 + chainSum Rᵀ X * X) * R * (1 + X * chainSum Rᵀ X)

/-- The differential: bigons rooted on the side of the arcs, and the data `X` of the other side. -/
def meanderMatrix (R X : Matrix ι ι k) : Matrix ι ι k :=
  upperPart (sideMatrix R X) + X

namespace IsMatching

variable {a b u : Finset ι} {R : Matrix ι ι k}

omit [Fintype ι] in
/-- The left feet, the right feet and the unmatched points are different. -/
theorem disjoint (h : IsMatching a b u R) : Disjoint a b ∧ Disjoint a u ∧ Disjoint b u := by
  induction h with
  | empty => simp
  | point i => simp
  | @wrap a b R l r h hlr hin ih =>
    have hla : l ∉ b := fun hl => (hin l (Finset.mem_union_right _ hl)).1.ne rfl
    have hra : r ∉ a := fun hr => (hin r (Finset.mem_union_left _ hr)).2.ne rfl
    simp [hlr.ne', hla, hra, ih.1]
  | @append a b u a' b' u' R R' h h' hlt ih ih' =>
    simp only [Finset.mem_union] at hlt
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨⟨ih.1, ?_⟩, ?_, ih'.1⟩, ⟨⟨ih.2.1, ?_⟩, ?_, ih'.2.1⟩, ⟨ih.2.2, ?_⟩, ?_, ih'.2.2⟩ <;>
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
    · exact (hlt x (by tauto) x (by tauto)).ne rfl
    · exact (hlt x (by tauto) x (by tauto)).ne rfl
    · exact (hlt x (by tauto) x (by tauto)).ne rfl
    · exact (hlt x (by tauto) x (by tauto)).ne rfl
    · exact (hlt x (by tauto) x (by tauto)).ne rfl
    · exact (hlt x (by tauto) x (by tauto)).ne rfl

omit [Fintype ι] in
/-- An entry runs from a left foot to a right foot further right. -/
theorem apply_ne_zero (h : IsMatching a b u R) {i j : ι} (hij : R i j ≠ 0) :
    i ∈ a ∧ j ∈ b ∧ i < j := by
  induction h with
  | empty => simp at hij
  | point i => simp at hij
  | @wrap a b R l r h hlr hin ih =>
    by_cases hR : R i j = 0
    · have : l = i ∧ r = j := by
        by_contra hne
        exact hij (by simp [hR, hne])
      simp [← this.1, ← this.2, hlr]
    · obtain ⟨hi, hj, hlt⟩ := ih hR
      simp [hi, hj, hlt]
  | @append a b u a' b' u' R R' h h' hlt ih ih' =>
    by_cases hR : R i j = 0
    · obtain ⟨hi, hj, hlt⟩ := ih' (by simpa [hR] using hij)
      simp [hi, hj, hlt]
    · obtain ⟨hi, hj, hlt⟩ := ih hR
      simp [hi, hj, hlt]

omit [Fintype ι] in
/-- The reversed arcs run backwards. -/
theorem isLower_transpose (h : IsMatching a b u R) : IsLower Rᵀ := fun i j hij => by
  by_contra hne
  exact (h.apply_ne_zero (i := j) (j := i) hne).2.2.not_ge hij

/-- The arcs leave left feet. -/
theorem proj_left_mul (h : IsMatching a b u R) : proj a * R = R := by
  ext i j
  rw [proj_mul_apply]
  split_ifs with hi
  · rfl
  · by_contra hne
    exact hi (h.apply_ne_zero (Ne.symm hne)).1

/-- The arcs end at right feet. -/
theorem mul_proj_right (h : IsMatching a b u R) : R * proj b = R := by
  ext i j
  rw [mul_proj_apply]
  split_ifs with hj
  · rfl
  · by_contra hne
    exact hj (h.apply_ne_zero (Ne.symm hne)).2.1

/-- The reversed arcs leave right feet. -/
theorem proj_right_mul_transpose (h : IsMatching a b u R) : proj b * Rᵀ = Rᵀ := by
  have := congrArg Matrix.transpose h.mul_proj_right
  rwa [Matrix.transpose_mul, proj, Matrix.diagonal_transpose] at this

/-- The reversed arcs end at left feet. -/
theorem transpose_mul_proj_left (h : IsMatching a b u R) : Rᵀ * proj a = Rᵀ := by
  have := congrArg Matrix.transpose h.proj_left_mul
  rwa [Matrix.transpose_mul, proj, Matrix.diagonal_transpose] at this

/-- The chains leave right feet. -/
theorem proj_right_mul_chainSum (h : IsMatching a b u R) {X : Matrix ι ι k} (hX : IsLower X) :
    proj b * chainSum Rᵀ X = chainSum Rᵀ X := by
  have h1 := chainSum_eq h.isLower_transpose hX
  rw [h1, mul_add, ← mul_assoc, ← mul_assoc, h.proj_right_mul_transpose]

/-- The chains end at left feet. -/
theorem chainSum_mul_proj_left (h : IsMatching a b u R) {X : Matrix ι ι k} :
    chainSum Rᵀ X * proj a = chainSum Rᵀ X := by
  rw [chainSum, mul_assoc, h.transpose_mul_proj_left]

end IsMatching

end BorderedFloer.CurveFloer
