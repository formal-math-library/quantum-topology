/-
Tests for sums of tangle diagrams.
-/
import Canon.Diagram.TangleSum
import Canon.Diagram.Rational.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.TangleSumLeftUnit
import Canon.Lemmas.Diagram.TurnPlanar
import Mathlib.Tactic

namespace Diagram

open Example

/-! ### Sums of tangle diagrams -/

/-- The sum has the crossings of the two summands, those of the first one first, with the same
strands on top. -/
theorem numCrossings_tangleSum (S T : TangleB.PD 2 2) :
    (tangleSum S T).numCrossings = S.numCrossings + T.numCrossings ∧
    (∀ c : Fin S.numCrossings, (tangleSum S T).oddOver (Fin.castAdd _ c) = S.oddOver c) ∧
    ∀ c : Fin T.numCrossings, (tangleSum S T).oddOver (Fin.natAdd _ c) = T.oddOver c := by
  refine ⟨rfl, fun c => ?_, fun c => ?_⟩
  · simp [tangleSum]
  · simp [tangleSum]

/-- The sum of two tangles of horizontal arcs is a tangle of horizontal arcs. -/
theorem tangleSum_zero_zero :
    (tangleSum zeroTangle zeroTangle).edge (Sum.inr endNW) = Sum.inr endNE ∧
    (tangleSum zeroTangle zeroTangle).edge (Sum.inr endSW) = Sum.inr endSE ∧
    (tangleSum zeroTangle zeroTangle).loops = 0 := by decide

/-- The sum of two tangles of vertical arcs is a tangle of vertical arcs together with a circle,
made of the right arc of the first summand and the left arc of the second. -/
theorem tangleSum_infty_infty :
    (tangleSum inftyTangle inftyTangle).edge (Sum.inr endNW) = Sum.inr endSW ∧
    (tangleSum inftyTangle inftyTangle).edge (Sum.inr endNE) = Sum.inr endSE ∧
    (tangleSum inftyTangle inftyTangle).loops = 1 := by decide

/-- No circle appears in the sum unless both summands have an arc between the ends that get
joined. -/
theorem loops_tangleSum_mixed : (tangleSum inftyTangle zeroTangle).loops = 0 ∧
    (tangleSum zeroTangle inftyTangle).loops = 0 ∧
    (tangleSum (rationalTangle [0, 2]) inftyTangle).loops = 0 := by decide

/-- Only the arcs between the ends that are joined make a circle: the curl `T(1, 0)` has an arc
between its two left ends and none between its two right ends, so its sum with the tangle of
vertical arcs has no circle. -/
theorem loops_tangleSum_curl :
    (rationalTangle [1, 0]).edge (Sum.inr endNW) = Sum.inr endSW ∧
    (tangleSum (rationalTangle [1, 0]) inftyTangle).loops = 0 := by decide

/-- Two vertical bands side by side: in `T(0, 2) + T(0, 3)` the crossings `0`, `1` are those of
the first band and `2`, `3`, `4` those of the second, from bottom to top.  The left ends of the
sum are joined to the first band, the right ends to the second, and the right darts at the top
and at the bottom of the first band are joined to the left darts at the top and at the bottom
of the second. -/
theorem tangleSum_bands :
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge (Sum.inr endNW) =
      Sum.inl (⟨1, by decide⟩, 0) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge (Sum.inr endSW) =
      Sum.inl (⟨0, by decide⟩, 1) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge (Sum.inr endNE) =
      Sum.inl (⟨4, by decide⟩, 3) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge (Sum.inr endSE) =
      Sum.inl (⟨2, by decide⟩, 2) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge
      (Sum.inl (⟨1, by decide⟩, 3)) = Sum.inl (⟨4, by decide⟩, 0) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge
      (Sum.inl (⟨0, by decide⟩, 2)) = Sum.inl (⟨2, by decide⟩, 1) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge
      (Sum.inl (⟨0, by decide⟩, 0)) = Sum.inl (⟨1, by decide⟩, 1) ∧
    (tangleSum (rationalTangle [0, 2]) (rationalTangle [0, 3])).edge
      (Sum.inl (⟨2, by decide⟩, 3)) = Sum.inl (⟨3, by decide⟩, 2) := by decide

/-- The sum of two horizontal crossings is the horizontal band of two crossings: `T(1) + T(1)`
has the arcs of `T(2)`. -/
theorem tangleSum_one_one : ∀ x : (Fin 2 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (rationalTangle [1]) (rationalTangle [1])).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
    Sum.map (Prod.map Fin.val id) id
      ((rationalTangle [2]).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) := by
  decide

/-- The integral tangle `3`, a horizontal band of three half twists whose overcrossing strands
have positive slope, is the sum of three single crossings: `T(1) + (T(1) + T(1))` has the arcs of
`T(3)`, and the same strands on top. -/
theorem tangleSum_one_one_one : (∀ x : (Fin 3 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (rationalTangle [1]) (tangleSum (rationalTangle [1]) (rationalTangle [1]))).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
    Sum.map (Prod.map Fin.val id) id
      ((rationalTangle [3]).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x))) ∧
    ∀ c : Fin 3, (tangleSum (rationalTangle [1])
      (tangleSum (rationalTangle [1]) (rationalTangle [1]))).oddOver (Fin.cast (by decide) c) =
        (rationalTangle [3]).oddOver (Fin.cast (by decide) c) := by
  decide

/-- A negative integral tangle is a sum of negative half twists: `T(-2) + T(-1)` has the arcs of
`T(-3)` and the same strands on top.  Half twists of the two signs keep their signs in a sum:
`T(1) + T(-1)` has the arcs of `T(2)`, the first crossing with the same strand on top as in
`T(2)` and the second one with the other. -/
theorem tangleSum_negative : (∀ x : (Fin 3 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (rationalTangle [-2]) (rationalTangle [-1])).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
    Sum.map (Prod.map Fin.val id) id
      ((rationalTangle [-3]).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x))) ∧
    (∀ c : Fin 3, (tangleSum (rationalTangle [-2]) (rationalTangle [-1])).oddOver
      (Fin.cast (by decide) c) = (rationalTangle [-3]).oddOver (Fin.cast (by decide) c)) ∧
    (∀ x : (Fin 2 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      Sum.map (Prod.map Fin.val id) id
        ((tangleSum (rationalTangle [1]) (rationalTangle [-1])).edge
          (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
      Sum.map (Prod.map Fin.val id) id
        ((rationalTangle [2]).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x))) ∧
    (tangleSum (rationalTangle [1]) (rationalTangle [-1])).oddOver ⟨0, by decide⟩ =
      (rationalTangle [2]).oddOver ⟨0, by decide⟩ ∧
    (tangleSum (rationalTangle [1]) (rationalTangle [-1])).oddOver ⟨1, by decide⟩ ≠
      (rationalTangle [2]).oddOver ⟨1, by decide⟩ := by
  decide

/-- Adding the tangle of horizontal arcs on the right changes nothing: `T(2, 1) + T(0)` has the
arcs of `T(2, 1)`. -/
theorem tangleSum_zeroTangle : ∀ x : (Fin 3 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (rationalTangle [2, 1]) zeroTangle).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
    Sum.map (Prod.map Fin.val id) id
      ((rationalTangle [2, 1]).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) := by
  decide

/-- The arcs of a sum of two tangle diagrams, for all summands.  An arc between crossings of one
summand is kept, between the crossings with the numbers that they have in the sum; so are the
arcs of `S` to its left ends and those of `T` to its right ends.  An arc of `S` to its top right
end and one of `T` from its top left end become one arc, and likewise at the bottom. -/
theorem edge_tangleSum (S T : TangleB.PD 2 2) :
    (∀ x x' : Fin S.numCrossings × ZMod 4, S.edge (Sum.inl x) = Sum.inl x' →
      (tangleSum S T).edge (Sum.inl (Fin.castAdd _ x.1, x.2)) =
        Sum.inl (Fin.castAdd _ x'.1, x'.2)) ∧
    (∀ y y' : Fin T.numCrossings × ZMod 4, T.edge (Sum.inl y) = Sum.inl y' →
      (tangleSum S T).edge (Sum.inl (Fin.natAdd _ y.1, y.2)) =
        Sum.inl (Fin.natAdd _ y'.1, y'.2)) ∧
    (∀ x : Fin S.numCrossings × ZMod 4,
      (S.edge (Sum.inl x) = Sum.inr endNW →
        (tangleSum S T).edge (Sum.inl (Fin.castAdd _ x.1, x.2)) = Sum.inr endNW) ∧
      (S.edge (Sum.inl x) = Sum.inr endSW →
        (tangleSum S T).edge (Sum.inl (Fin.castAdd _ x.1, x.2)) = Sum.inr endSW)) ∧
    (∀ y : Fin T.numCrossings × ZMod 4,
      (T.edge (Sum.inl y) = Sum.inr endNE →
        (tangleSum S T).edge (Sum.inl (Fin.natAdd _ y.1, y.2)) = Sum.inr endNE) ∧
      (T.edge (Sum.inl y) = Sum.inr endSE →
        (tangleSum S T).edge (Sum.inl (Fin.natAdd _ y.1, y.2)) = Sum.inr endSE)) ∧
    ∀ (x : Fin S.numCrossings × ZMod 4) (y : Fin T.numCrossings × ZMod 4),
      (S.edge (Sum.inl x) = Sum.inr endNE ∧ T.edge (Sum.inr endNW) = Sum.inl y →
        (tangleSum S T).edge (Sum.inl (Fin.castAdd _ x.1, x.2)) =
          Sum.inl (Fin.natAdd _ y.1, y.2)) ∧
      (S.edge (Sum.inl x) = Sum.inr endSE ∧ T.edge (Sum.inr endSW) = Sum.inl y →
        (tangleSum S T).edge (Sum.inl (Fin.castAdd _ x.1, x.2)) =
          Sum.inl (Fin.natAdd _ y.1, y.2)) := by
  have i0 : ∀ w, Sum.map S.edge T.edge (Sum.map S.edge T.edge w) = w := by
    rintro (w | w) <;> simp [S.edge_edge, T.edge_edge]
  have f0 : ∀ w, Sum.map S.edge T.edge w ≠ w := by
    rintro (w | w) <;> simp [S.edge_ne, T.edge_ne]
  have i1 := detach_detach i0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have f1 := detach_ne f0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  -- the points of the sum
  have eS : ∀ x : Fin S.numCrossings × ZMod 4, sumIncl S.numCrossings T.numCrossings
      (Sum.inl (Fin.castAdd _ x.1, x.2)) = Sum.inl (Sum.inl x) := fun x => by simp [sumIncl]
  have eT : ∀ y : Fin T.numCrossings × ZMod 4, sumIncl S.numCrossings T.numCrossings
      (Sum.inl (Fin.natAdd _ y.1, y.2)) = Sum.inr (Sum.inl y) := fun y => by simp [sumIncl]
  -- an arc that meets none of the joined ends is kept
  have keep : ∀ b b', Sum.map S.edge T.edge (sumIncl _ _ b) = sumIncl _ _ b' →
      (tangleSum S T).edge b = b' := by
    intro b b' hb
    have n1 := sumIncl_ne _ _ b
    have n2 := sumIncl_ne _ _ b'
    simp only [not_or] at n1 n2
    exact pull_eq (sumProj_sumIncl _ _) (detach_of_pair i1 (detach_of_pair i0 hb n1.1 n2.1 n1.2.1
      n2.2.1) n1.2.2.1 n2.2.2.1 n1.2.2.2 n2.2.2.2)
  refine ⟨fun x x' h => keep _ _ ?_, fun y y' h => keep _ _ ?_,
    fun x => ⟨fun h => keep _ _ ?_, fun h => keep _ _ ?_⟩,
    fun y => ⟨fun h => keep _ _ ?_, fun h => keep _ _ ?_⟩,
    fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ((congrArg (Sum.map S.edge T.edge) (eS x)).trans (congrArg Sum.inl h)).trans (eS x').symm
  · exact ((congrArg (Sum.map S.edge T.edge) (eT y)).trans (congrArg Sum.inr h)).trans (eT y').symm
  · exact ((congrArg (Sum.map S.edge T.edge) (eS x)).trans (congrArg Sum.inl h)).trans (by simp [sumIncl])
  · exact ((congrArg (Sum.map S.edge T.edge) (eS x)).trans (congrArg Sum.inl h)).trans (by simp [sumIncl])
  · exact ((congrArg (Sum.map S.edge T.edge) (eT y)).trans (congrArg Sum.inr h)).trans (by simp [sumIncl])
  · exact ((congrArg (Sum.map S.edge T.edge) (eT y)).trans (congrArg Sum.inr h)).trans (by simp [sumIncl])
  · have hx : S.edge (Sum.inr endNE) = Sum.inl x := by rw [← h.1, S.edge_edge]
    have p := detach_partner i0 f0 (a := Sum.inl (Sum.inr endNE)) (b := Sum.inr (Sum.inr endNW))
      Sum.inl_ne_inr
    simp only [Sum.map_inl, Sum.map_inr, hx, h.2] at p
    refine pull_eq (sumProj_sumIncl _ _) ?_
    exact ((congrArg _ (eS x)).trans
      (detach_of_pair i1 p (by simp) (by simp) (by simp) (by simp))).trans (eT y).symm
  · have hx : S.edge (Sum.inr endSE) = Sum.inl x := by rw [← h.1, S.edge_edge]
    have pS : detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
        (Sum.inl (Sum.inr endSE)) = Sum.inl (Sum.inl x) :=
      detach_of_pair i0 (by simp [hx]) (by simp) (by simp) (by simp) (by simp)
    have pT : detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
        (Sum.inr (Sum.inr endSW)) = Sum.inr (Sum.inl y) :=
      detach_of_pair i0 (by simp [h.2]) (by simp) (by simp) (by simp) (by simp)
    have p := detach_partner i1 f1 (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW))
      Sum.inl_ne_inr
    rw [pS, pT] at p
    refine pull_eq (sumProj_sumIncl _ _) ?_
    exact ((congrArg _ (eS x)).trans p).trans (eT y).symm

/-- In the sum `T + Z` of two tangle diagrams, where the two arcs of `Z` at its left ends run
straight to its right ends, the points of `T` are paired as in `T`, the right ends of `T` being
replaced by the right ends of `Z`. -/
theorem detach_sumIncl_of_straight (T Z : TangleB.PD 2 2)
    (hN : Z.edge (Sum.inr endNW) = Sum.inr endNE) (hS : Z.edge (Sum.inr endSW) = Sum.inr endSE)
    (z : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    detach (detach (Sum.map T.edge Z.edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))
      (sumIncl T.numCrossings Z.numCrossings
        (Sum.map (Prod.map (Fin.castAdd Z.numCrossings) id) id z)) =
    sumIncl T.numCrossings Z.numCrossings
      (Sum.map (Prod.map (Fin.castAdd Z.numCrossings) id) id (T.edge z)) := by
  have h2 := T.edge_edge
  have h1 := T.edge_ne
  -- the pairing of the disjoint union and the two cuts
  have i0 : ∀ w, Sum.map T.edge Z.edge (Sum.map T.edge Z.edge w) = w := by
    rintro (w | w) <;> simp [T.edge_edge, Z.edge_edge]
  have f0 : ∀ w, Sum.map T.edge Z.edge w ≠ w := by
    rintro (w | w) <;> simp [T.edge_ne, Z.edge_ne]
  have i1 := detach_detach i0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have f1 := detach_ne f0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have i2 := detach_detach i1 (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))
  -- the points of `T` in the sum
  have hgen : ∀ w : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2, w ≠ Sum.inr endSE →
      w ≠ Sum.inr endNE → sumIncl T.numCrossings Z.numCrossings
        (Sum.map (Prod.map (Fin.castAdd Z.numCrossings) id) id w) = Sum.inl w := by
    rintro (⟨c, i⟩ | k | k) hw1 hw2
    · simp [sumIncl]
    · have hk : k = 0 := by
        by_contra hk
        have hk' : k = 1 := by omega
        exact hw1 (by rw [hk'])
      simp [sumIncl, hk]
    · have hk : k = 0 := by
        by_contra hk
        have hk' : k = 1 := by omega
        exact hw2 (by rw [hk'])
      simp [sumIncl, hk]
  have hSE : sumIncl T.numCrossings Z.numCrossings
      (Sum.map (Prod.map (Fin.castAdd Z.numCrossings) id) id (Sum.inr endSE)) =
      Sum.inr (Sum.inr endSE) := by simp [sumIncl]
  have hNE : sumIncl T.numCrossings Z.numCrossings
      (Sum.map (Prod.map (Fin.castAdd Z.numCrossings) id) id (Sum.inr endNE)) =
      Sum.inr (Sum.inr endNE) := by simp [sumIncl]
  -- the partners of the four cut points
  have p1 : detach (Sum.map T.edge Z.edge) (Sum.inl (Sum.inr endNE))
      (Sum.inr (Sum.inr endNW)) (Sum.inl (T.edge (Sum.inr endNE))) = Sum.inr (Sum.inr endNE) := by
    have := detach_partner i0 f0 (a := Sum.inl (Sum.inr endNE)) (b := Sum.inr (Sum.inr endNW))
      Sum.inl_ne_inr
    simpa [hN] using this
  have q : detach (Sum.map T.edge Z.edge) (Sum.inl (Sum.inr endNE))
      (Sum.inr (Sum.inr endNW)) (Sum.inr (Sum.inr endSW)) = Sum.inr (Sum.inr endSE) :=
    detach_of_pair i0 (by simp [hS]) (by simp) (by simp) (by simp) (by simp)
  have p2 := detach_partner i1 f1 (a := Sum.inl (Sum.inr endSE))
    (b := Sum.inr (Sum.inr endSW)) Sum.inl_ne_inr
  rw [q] at p2
  -- the partner of the bottom right end of `T` after the first cut
  have hc : ∀ y, T.edge (Sum.inr endSE) = y → y ≠ Sum.inr endNE →
      detach (Sum.map T.edge Z.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
        (Sum.inl (Sum.inr endSE)) = Sum.inl y := fun y hy hy' =>
    detach_of_pair i0 (by simp [hy]) (by simp) (by simpa using hy') (by simp) (by simp)
  by_cases hx1 : z = Sum.inr endNE
  · subst hx1
    rw [hNE]
    by_cases hy : T.edge (Sum.inr endNE) = Sum.inr endSE
    · rw [hy, hSE]
      rw [hy] at p1
      rw [p1] at p2
      exact p2
    · have hy' : T.edge (Sum.inr endNE) ≠ Sum.inr endNE := h1 _
      rw [hgen _ hy hy']
      refine detach_of_pair i1 ?_ (by simp) (by simpa using hy) (by simp) (by simp)
      rw [← p1, i1]
  by_cases hx2 : z = Sum.inr endSE
  · subst hx2
    rw [hSE]
    by_cases hy : T.edge (Sum.inr endSE) = Sum.inr endNE
    · have hy2 : T.edge (Sum.inr endNE) = Sum.inr endSE := by rw [← hy, h2]
      rw [hy, hNE]
      rw [hy2] at p1
      rw [p1] at p2
      rw [← p2, i2]
    · have hy' : T.edge (Sum.inr endSE) ≠ Sum.inr endSE := h1 _
      rw [hgen _ hy' hy]
      rw [hc _ rfl hy] at p2
      rw [← p2, i2]
  rw [hgen z hx2 hx1]
  by_cases hy1 : T.edge z = Sum.inr endNE
  · have hx : T.edge (Sum.inr endNE) = z := by rw [← hy1, h2]
    rw [hy1, hNE]
    rw [hx] at p1
    exact detach_of_pair i1 p1 (by simpa using hx2) (by simp) (by simp) (by simp)
  by_cases hy2 : T.edge z = Sum.inr endSE
  · have hx : T.edge (Sum.inr endSE) = z := by rw [← hy2, h2]
    rw [hy2, hSE]
    rw [hc z hx hx1] at p2
    exact p2
  rw [hgen _ hy2 hy1]
  exact detach_of_pair i1 (detach_of_pair i0 (by simp) (by simpa using hx1)
    (by simpa using hy1) (by simp) (by simp)) (by simpa using hx2) (by simpa using hy2)
    (by simp) (by simp)

/-- The tangle of horizontal arcs is a right unit of the sum of tangle diagrams: `T + T(0) = T`
for every tangle diagram `T`, as codes. -/
theorem tangleSum_zeroTangle_right (T : TangleB.PD 2 2) : tangleSum T zeroTangle = T := by
  have hedge : ∀ x, (tangleSum T zeroTangle).edge x = T.edge x := by
    intro x
    have hι : ∀ y : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
        (Sum.map (Prod.map (Fin.castAdd zeroTangle.numCrossings) id) id y :
          (Fin (T.numCrossings + zeroTangle.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) = y := by
      rintro (⟨c, i⟩ | k | k) <;> rfl
    exact (congrArg _ (hι x).symm).trans ((pull_eq (sumProj_sumIncl _ _)
      (detach_sumIncl_of_straight T zeroTangle rfl rfl x)).trans (hι (T.edge x)))
  obtain ⟨n, e, h2, h1, ov, l⟩ := T
  unfold tangleSum
  congr 1
  · funext x
    exact hedge x
  · funext c
    have hc : c.val < n := c.isLt
    simp only [dif_pos hc]
    rfl
  · simp [zeroTangle]

/-- The tangle of horizontal arcs is a left unit of the sum as well: `T(0) + T = T` for every
tangle diagram `T`, as codes.  So the arcs, the strands in front and the circles of the second
summand are those of the sum. -/
theorem zeroTangle_tangleSum (T : TangleB.PD 2 2) : tangleSum zeroTangle T = T :=
  tangleSum_zeroTangle_left T

/-- The sum is associative on the nose in an example: the two ways of adding `T(0, 2)`, `T(1)`
and `T(0, -2)` have the same arcs. -/
theorem tangleSum_assoc_example : ∀ x : (Fin 5 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (tangleSum (rationalTangle [0, 2]) (rationalTangle [1]))
        (rationalTangle [0, -2])).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) =
    Sum.map (Prod.map Fin.val id) id
      ((tangleSum (rationalTangle [0, 2]) (tangleSum (rationalTangle [1])
        (rationalTangle [0, -2]))).edge (Sum.map (Prod.map (Fin.cast (by decide)) id) id x)) := by
  decide

/-! ### Circles of the summands -/

/-- Three tangles of vertical arcs: the sum has vertical arcs and two circles, however it is
bracketed.  The circle of `T(∞) + T(∞)` is counted when this sum is the second summand and when
it is the first, and one more circle appears.  After the tangle of horizontal arcs,
`T(∞) + T(∞)` keeps its vertical arcs and its circle. -/
theorem tangleSum_infty_infty_infty :
    (tangleSum inftyTangle (tangleSum inftyTangle inftyTangle)).loops = 2 ∧
    (tangleSum (tangleSum inftyTangle inftyTangle) inftyTangle).loops = 2 ∧
    (tangleSum inftyTangle (tangleSum inftyTangle inftyTangle)).edge (Sum.inr endNW) =
      Sum.inr endSW ∧
    (tangleSum inftyTangle (tangleSum inftyTangle inftyTangle)).edge (Sum.inr endNE) =
      Sum.inr endSE ∧
    (tangleSum zeroTangle (tangleSum inftyTangle inftyTangle)).loops = 1 ∧
    (tangleSum zeroTangle (tangleSum inftyTangle inftyTangle)).edge (Sum.inr endNW) =
      Sum.inr endSW := by decide

/-- The arc of `T(∞)` between its right ends joins what hangs at the two left ends of the second
summand.  In `T(∞) + T(0, 2)` it joins the left darts at the top and at the bottom of the vertical
band, and no circle appears.  In `T(∞) + T(1, 0)`, where the curl `T(1, 0)` has an arc between its
two left ends, it closes this arc to a circle beside the crossing, which is not changed. -/
theorem tangleSum_infty_left :
    (tangleSum inftyTangle (rationalTangle [0, 2])).edge (Sum.inl (⟨1, by decide⟩, 0)) =
      Sum.inl (⟨0, by decide⟩, 1) ∧
    (tangleSum inftyTangle (rationalTangle [0, 2])).loops = 0 ∧
    (tangleSum inftyTangle (rationalTangle [1, 0])).loops = 1 ∧
    (tangleSum inftyTangle (rationalTangle [1, 0])).edge (Sum.inr endNW) = Sum.inr endSW ∧
    (tangleSum inftyTangle (rationalTangle [1, 0])).edge (Sum.inr endNE) =
      Sum.map (Prod.map (Fin.cast (by decide)) id) id
        ((rationalTangle [1, 0]).edge (Sum.inr endNE)) := by decide

/-! ### Mutations -/

/-- A tangle diagram with four ends with its darts renamed by an involution `ρ` and with the
strands in front given by `front`: the renamed darts `ρ d` and `ρ d'` are joined by an arc when
`d` and `d'` are.  The circles without crossings are kept.  The hypothesis `hP` says that the
renamed arcs are drawn in the strip. -/
def renameDarts (T : TangleB.PD 2 2)
    (ρ : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 →
      (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
    (hρ : ∀ d, ρ (ρ d) = d) (front : Fin T.numCrossings → Bool)
    (hP : TangleB.PD.IsPlanar fun d => ρ (T.edge (ρ d))) : TangleB.PD 2 2 :=
  ⟨T.numCrossings, fun d => ρ (T.edge (ρ d)), fun d => by rw [hρ, T.edge_edge, hρ],
    fun d h => T.edge_ne (ρ d) (by rw [← hρ (T.edge (ρ d)), h]), front, T.loops, hP⟩

/-- The mutation `s_Z` of a tangle diagram with four ends, the half turn about the axis `Z`
perpendicular to the plane of the diagram: the end points NW and SE change places, and so do NE
and SW.  The crossings, the counterclockwise order of the four ends at each of them and the
strands in front are not changed. -/
def turnZ (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  renameDarts T (Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)))
    (by rintro (d | k | k) <;> simp) T.oddOver
    (TangleB.PD.isPlanar_turnZ T.edge_edge T.edge_ne T.planar)

/-- The mutation `s_X` of a tangle diagram with four ends, the half turn about the horizontal
axis `X` in the plane of the diagram: the end points NW and SW change places, and so do NE and
SE.  The four ends at each crossing follow each other the other way round, and the strand that
was behind is in front. -/
def turnX (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  renameDarts T (Sum.map (Prod.map id Neg.neg) Sum.swap)
    (by rintro (⟨c, i⟩ | k | k) <;> simp) (fun c => !T.oddOver c)
    (TangleB.PD.isPlanar_turnX T.edge_edge T.edge_ne T.planar)

/-- The codes `D` and `D'` are the same diagram, the crossings of `D` being numbered in `D'` by
`f`: the same arcs, the same strands in front and as many circles without crossings. -/
def SameDiagramVia (D D' : TangleB.PD 2 2) (f : Fin D.numCrossings → Fin D'.numCrossings) :
    Prop :=
  (∀ x, Sum.map (Prod.map f id) id (D.edge x) = D'.edge (Sum.map (Prod.map f id) id x)) ∧
    (∀ c, D.oddOver c = D'.oddOver (f c)) ∧ D.loops = D'.loops

instance (D D' : TangleB.PD 2 2) (f : Fin D.numCrossings → Fin D'.numCrossings) :
    Decidable (SameDiagramVia D D' f) := by
  unfold SameDiagramVia
  infer_instance

/-- The crossings of a sum `S + T` of diagrams with `m` and `n` crossings as crossings of a sum
`T' + S'` of diagrams with `n` and `m` crossings: the two blocks of crossings are exchanged. -/
def exchangeCrossings (m n : ℕ) {D D' : TangleB.PD 2 2} (h : D.numCrossings = m + n)
    (h' : D'.numCrossings = n + m) (c : Fin D.numCrossings) : Fin D'.numCrossings :=
  ⟨(c.val + n) % (n + m), by
    have hc : c.val < m + n := h ▸ c.isLt
    rw [h']
    exact Nat.mod_lt _ (by omega)⟩

/-- The half turns of the tangles of horizontal and of vertical arcs are these tangles, and the
half turn of a diagram with a circle keeps the circle.  In the vertical band `T(0, 2)` the top
left end is joined to the top crossing; the half turn about `Z` carries this arc to the bottom
right end, and the half turn about `X` to the bottom left end. -/
theorem turn_examples :
    SameDiagramVia (turnZ zeroTangle) zeroTangle (Fin.cast (by decide)) ∧
    SameDiagramVia (turnX zeroTangle) zeroTangle (Fin.cast (by decide)) ∧
    SameDiagramVia (turnZ inftyTangle) inftyTangle (Fin.cast (by decide)) ∧
    SameDiagramVia (turnX inftyTangle) inftyTangle (Fin.cast (by decide)) ∧
    (turnZ (tangleSum inftyTangle inftyTangle)).loops = 1 ∧
    (rationalTangle [0, 2]).edge (Sum.inr endNW) = Sum.inl (⟨1, by decide⟩, 0) ∧
    (turnZ (rationalTangle [0, 2])).edge (Sum.inr endSE) = Sum.inl (⟨1, by decide⟩, 0) ∧
    (turnX (rationalTangle [0, 2])).edge (Sum.inr endSW) = Sum.inl (⟨1, by decide⟩, 0) := by
  decide

/-- The rule `s_X(T₁ + T₂) = s_X(T₁) + s_X(T₂)` of the half turn about the horizontal axis, on
examples: a vertical band of two crossings and a single crossing; the tangle `T(2, 1)` and a
vertical band; a tangle of vertical arcs and a diagram with a circle.  The two sides are the
same code. -/
theorem turnX_tangleSum :
    SameDiagramVia (turnX (tangleSum (rationalTangle [0, 2]) (rationalTangle [1])))
      (tangleSum (turnX (rationalTangle [0, 2])) (turnX (rationalTangle [1])))
      (Fin.cast (by decide)) ∧
    SameDiagramVia (turnX (tangleSum (rationalTangle [2, 1]) (rationalTangle [0, -2])))
      (tangleSum (turnX (rationalTangle [2, 1])) (turnX (rationalTangle [0, -2])))
      (Fin.cast (by decide)) ∧
    SameDiagramVia (turnX (tangleSum inftyTangle (tangleSum inftyTangle inftyTangle)))
      (tangleSum (turnX inftyTangle) (turnX (tangleSum inftyTangle inftyTangle)))
      (Fin.cast (by decide)) := by
  decide

/-- The rule `s_Z(T₁ + T₂) = s_Z(T₂) + s_Z(T₁)` of the half turn about the axis perpendicular
to the plane, on the same examples: the half turn exchanges the summands, and the two sides are
the same diagram once the two blocks of crossings are exchanged. -/
theorem turnZ_tangleSum :
    SameDiagramVia (turnZ (tangleSum (rationalTangle [0, 2]) (rationalTangle [1])))
      (tangleSum (turnZ (rationalTangle [1])) (turnZ (rationalTangle [0, 2])))
      (exchangeCrossings 2 1 (by decide) (by decide)) ∧
    SameDiagramVia (turnZ (tangleSum (rationalTangle [2, 1]) (rationalTangle [0, -2])))
      (tangleSum (turnZ (rationalTangle [0, -2])) (turnZ (rationalTangle [2, 1])))
      (exchangeCrossings 3 2 (by decide) (by decide)) ∧
    SameDiagramVia (turnZ (tangleSum inftyTangle (tangleSum inftyTangle inftyTangle)))
      (tangleSum (turnZ (tangleSum inftyTangle inftyTangle)) (turnZ inftyTangle))
      (exchangeCrossings 0 0 (by decide) (by decide)) := by
  decide

/-- The order of the summands matters in the rule for `s_Z`: the half turn of
`T(0, 2) + T(1)` is not the sum `s_Z(T(0, 2)) + s_Z(T(1))`, with the crossings numbered in the
same order. -/
theorem not_turnZ_tangleSum :
    ¬ SameDiagramVia (turnZ (tangleSum (rationalTangle [0, 2]) (rationalTangle [1])))
      (tangleSum (turnZ (rationalTangle [0, 2])) (turnZ (rationalTangle [1])))
      (Fin.cast (by decide)) := by
  decide

/-! ### The mutation rules for all diagrams -/

/-- In a diagram with renamed darts, the darts `ρ x` and `ρ y` are joined by an arc exactly when
`x` and `y` are joined in the diagram. -/
theorem renameDarts_edge_eq_iff (T : TangleB.PD 2 2)
    (ρ : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 →
      (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
    (hρ : ∀ d, ρ (ρ d) = d) (front : Fin T.numCrossings → Bool)
    (hP : TangleB.PD.IsPlanar fun d => ρ (T.edge (ρ d)))
    (x y : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    (renameDarts T ρ hρ front hP).edge (ρ x) = ρ y ↔ T.edge x = y := by
  constructor
  · intro h
    have h' := congrArg ρ h
    simp only [renameDarts, hρ] at h'
    exact h'
  · intro h
    simp only [renameDarts, hρ, h]

/-- The half turn about the horizontal axis carries the points of each summand among the points
of a sum to points of the same summand. -/
theorem sumIncl_turnX (m n : ℕ) (x : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    sumIncl m n (Sum.map (Prod.map id Neg.neg) Sum.swap x) =
      Sum.map (Sum.map (Prod.map id Neg.neg) Sum.swap) (Sum.map (Prod.map id Neg.neg) Sum.swap)
        (sumIncl m n x) := by
  rcases x with ⟨c, i⟩ | k | k
  · by_cases h : c.val < m <;> simp [sumIncl, h]
  · by_cases hk : k = 0
    · simp [sumIncl, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, hk']
  · by_cases hk : k = 0
    · simp [sumIncl, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, hk']

/-- The rule `s_X(T₁ + T₂) = s_X(T₁) + s_X(T₂)` of the half turn about the horizontal axis, for
all tangle diagrams: the two sides are the same code. -/
theorem turnX_tangleSum_eq (S T : TangleB.PD 2 2) :
    turnX (tangleSum S T) = tangleSum (turnX S) (turnX T) := by
  -- the half turn on the points of `S` and of `T`
  let Φ : ((Fin S.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) →
      ((Fin S.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :=
    Sum.map (Sum.map (Prod.map id Neg.neg) Sum.swap) (Sum.map (Prod.map id Neg.neg) Sum.swap)
  let ρ : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 →
      (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 :=
    Sum.map (Prod.map id Neg.neg) Sum.swap
  have i0 : Function.Involutive (Sum.map S.edge T.edge) := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have f0 : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  have hΦ2 : ∀ p, Φ (Φ p) = p := by
    rintro ((⟨c, i⟩ | k | k) | (⟨c, i⟩ | k | k)) <;> simp [Φ]
  have hΦ : Function.Injective Φ := Function.LeftInverse.injective hΦ2
  -- the arcs of the two mutants are those of `S` and `T`, turned
  have hE : ∀ p, Sum.map (turnX S).edge (turnX T).edge (Φ p) = Φ (Sum.map S.edge T.edge p) := by
    rintro ((⟨c, i⟩ | k | k) | (⟨c, i⟩ | k | k)) <;> simp [Φ, turnX, renameDarts]
  -- and so are the arcs after the two cuts, which are made in the other order
  have hD : ∀ p, detach (detach (Sum.map (turnX S).edge (turnX T).edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) (Φ p) =
      Φ (detach (detach (Sum.map S.edge T.edge)
          (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
          (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) p) := by
    intro p
    rw [← detach_detach_comm i0 f0 (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact detach_map hΦ (fun l => detach_map hΦ hE (Sum.inl (Sum.inr endSE))
      (Sum.inr (Sum.inr endSW)) l) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)) p
  have hedge : ∀ x : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      (turnX (tangleSum S T)).edge x = (tangleSum (turnX S) (turnX T)).edge x := by
    intro x
    obtain ⟨y, hy⟩ := exists_detach_detach_sumIncl S T (ρ x)
    have hL : (turnX (tangleSum S T)).edge x = ρ y :=
      congrArg ρ (pull_eq (sumProj_sumIncl _ _) hy)
    have hR : (tangleSum (turnX S) (turnX T)).edge x = ρ y := by
      refine pull_eq (sumProj_sumIncl _ _) ?_
      have hx := hD (sumIncl S.numCrossings T.numCrossings (ρ x))
      have e1 : Φ (sumIncl S.numCrossings T.numCrossings (ρ x)) =
          sumIncl S.numCrossings T.numCrossings x := by
        rw [sumIncl_turnX]
        exact hΦ2 _
      have e2 : Φ (sumIncl S.numCrossings T.numCrossings y) =
          sumIncl S.numCrossings T.numCrossings (ρ y) := (sumIncl_turnX _ _ y).symm
      exact ((congrArg _ e1.symm).trans hx).trans ((congrArg Φ hy).trans e2)
    rw [hL, hR]
  have hodd : ∀ c : Fin (S.numCrossings + T.numCrossings),
      (turnX (tangleSum S T)).oddOver c = (tangleSum (turnX S) (turnX T)).oddOver c := by
    intro c
    by_cases h : c.val < S.numCrossings <;> simp [turnX, renameDarts, tangleSum, h]
  have hid : ∀ (h : S.numCrossings + T.numCrossings = S.numCrossings + T.numCrossings)
      (z : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2),
      Sum.map (Prod.map (Fin.cast h) id) id z = z := by
    rintro h (⟨c, i⟩ | k) <;> rfl
  -- the joined ends of the mutants are the joined ends of `S` and `T`
  have h1 : (turnX S).edge (Sum.inr endNE) = Sum.inr endSE ↔
      S.edge (Sum.inr endNE) = Sum.inr endSE :=
    (renameDarts_edge_eq_iff S _ _ _ _ (Sum.inr endSE) (Sum.inr endNE)).trans
      ⟨fun h => by rw [← h, S.edge_edge], fun h => by rw [← h, S.edge_edge]⟩
  have h2 : (turnX T).edge (Sum.inr endNW) = Sum.inr endSW ↔
      T.edge (Sum.inr endNW) = Sum.inr endSW :=
    (renameDarts_edge_eq_iff T _ _ _ _ (Sum.inr endSW) (Sum.inr endNW)).trans
      ⟨fun h => by rw [← h, T.edge_edge], fun h => by rw [← h, T.edge_edge]⟩
  refine TangleB.PD.eq_of_cast rfl (fun x => ?_) (fun c => hodd c) ?_
  · exact (hid rfl _).trans ((hedge x).trans (congrArg _ (hid rfl x).symm))
  · simp only [tangleSum, h1, h2]
    rfl

/-- The half turn about the axis perpendicular to the plane exchanges the two summands: a point
of the sum of two diagrams with `n` and `m` crossings, the two blocks of crossings being
exchanged by `f`, is the turned point of the sum of two diagrams with `m` and `n` crossings, in
the other summand. -/
theorem sumIncl_turnZ (m n : ℕ) (f : Fin (m + n) → Fin (n + m))
    (hl : ∀ c : Fin m, f (Fin.castAdd n c) = Fin.natAdd n c)
    (hr : ∀ c : Fin n, f (Fin.natAdd m c) = Fin.castAdd m c)
    (x : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    sumIncl n m (Sum.map (Prod.map f id) id x) =
      Sum.swap (Sum.map
        (Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)))
        (Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)))
        (sumIncl m n
          (Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)) x))) := by
  rcases x with ⟨c, i⟩ | k | k
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simp [sumIncl, hl]
    · simp [sumIncl, hr]
  · by_cases hk : k = 0
    · simp [sumIncl, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, hk']
  · by_cases hk : k = 0
    · simp [sumIncl, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, hk']

/-- The rule `s_Z(T₁ + T₂) = s_Z(T₂) + s_Z(T₁)` of the half turn about the axis perpendicular to
the plane, for all tangle diagrams: the half turn exchanges the summands, and the two sides are
the same diagram once the two blocks of crossings are exchanged. -/
theorem turnZ_tangleSum_sameDiagramVia (S T : TangleB.PD 2 2) :
    SameDiagramVia (turnZ (tangleSum S T)) (tangleSum (turnZ T) (turnZ S))
      (exchangeCrossings S.numCrossings T.numCrossings rfl rfl) := by
  -- the half turn on the points of a diagram, and from the points of `S` and of `T` to the
  -- points of `s_Z(T)` and of `s_Z(S)`
  let τ : (k : ℕ) → (Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 → (Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 :=
    fun _ => Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k))
  let Ψ : ((Fin S.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) →
      ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      ((Fin S.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :=
    fun p => Sum.swap (Sum.map (τ _) (τ _) p)
  let f : Fin (S.numCrossings + T.numCrossings) → Fin (T.numCrossings + S.numCrossings) :=
    exchangeCrossings S.numCrossings T.numCrossings (D := turnZ (tangleSum S T))
      (D' := tangleSum (turnZ T) (turnZ S)) rfl rfl
  have hl : ∀ c : Fin S.numCrossings, f (Fin.castAdd T.numCrossings c) =
      Fin.natAdd T.numCrossings c := fun c =>
    Fin.ext ((Nat.mod_eq_of_lt (by have := c.isLt; simp; omega)).trans (Nat.add_comm _ _))
  have hr : ∀ c : Fin T.numCrossings, f (Fin.natAdd S.numCrossings c) =
      Fin.castAdd S.numCrossings c := fun c =>
    Fin.ext (by
      have h : (Fin.natAdd S.numCrossings c).val + T.numCrossings =
          c.val + (T.numCrossings + S.numCrossings) := by simp; omega
      show ((Fin.natAdd S.numCrossings c).val + T.numCrossings) %
        (T.numCrossings + S.numCrossings) = c.val
      rw [h, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by have := c.isLt; omega))
  have hτ : ∀ k x, τ k (τ k x) = x := by
    rintro k (⟨c, i⟩ | j | j) <;> simp [τ]
  have i0 : Function.Involutive (Sum.map S.edge T.edge) := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have f0 : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  have hΨ : Function.Injective Ψ :=
    Function.LeftInverse.injective (g := fun q => Sum.swap (Sum.map (τ _) (τ _) q)) (by
      rintro (x | x) <;> simp [Ψ, hτ])
  -- the arcs of the two mutants are those of `S` and `T`, turned
  have hE : ∀ p, Sum.map (turnZ T).edge (turnZ S).edge (Ψ p) = Ψ (Sum.map S.edge T.edge p) := by
    rintro (x | x)
    · exact congrArg (fun y => Sum.inr (τ _ y)) (congrArg S.edge (hτ _ x))
    · exact congrArg (fun y => Sum.inl (τ _ y)) (congrArg T.edge (hτ _ x))
  -- and so are the arcs after the two cuts, which are made in the other order
  have hD : ∀ p, detach (detach (Sum.map (turnZ T).edge (turnZ S).edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) (Ψ p) =
      Ψ (detach (detach (Sum.map S.edge T.edge)
          (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
          (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) p) := by
    intro p
    rw [← detach_detach_comm i0 f0 (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      detach_comm i0 f0 (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW)) (by simp),
      detach_comm (detach_involutive i0 _ _) (detach_ne f0 _ _)
        (a := Sum.inl (Sum.inr endNE)) (b := Sum.inr (Sum.inr endNW)) (by simp)]
    exact detach_map hΨ (fun l => detach_map hΨ hE (Sum.inr (Sum.inr endSW))
      (Sum.inl (Sum.inr endSE)) l) (Sum.inr (Sum.inr endNW)) (Sum.inl (Sum.inr endNE)) p
  -- the joined ends of the mutants are the joined ends of `S` and `T`
  have h1 : (turnZ T).edge (Sum.inr endNE) = Sum.inr endSE ↔
      T.edge (Sum.inr endNW) = Sum.inr endSW :=
    (renameDarts_edge_eq_iff T _ _ _ _ (Sum.inr endSW) (Sum.inr endNW)).trans
      ⟨fun h => by rw [← h, T.edge_edge], fun h => by rw [← h, T.edge_edge]⟩
  have h2 : (turnZ S).edge (Sum.inr endNW) = Sum.inr endSW ↔
      S.edge (Sum.inr endNE) = Sum.inr endSE :=
    (renameDarts_edge_eq_iff S _ _ _ _ (Sum.inr endSE) (Sum.inr endNE)).trans
      ⟨fun h => by rw [← h, S.edge_edge], fun h => by rw [← h, S.edge_edge]⟩
  refine ⟨fun x => ?_, fun c => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_detach_detach_sumIncl S T (τ _ x)
    have hL : (turnZ (tangleSum S T)).edge x = τ _ y :=
      congrArg (τ _) (pull_eq (sumProj_sumIncl _ _) hy)
    refine (congrArg (Sum.map (Prod.map f id) id) hL).trans (Eq.symm ?_)
    refine pull_eq (sumProj_sumIncl _ _) ?_
    have hx := hD (sumIncl S.numCrossings T.numCrossings (τ _ x))
    have e1 : sumIncl T.numCrossings S.numCrossings (Sum.map (Prod.map f id) id x) =
        Ψ (sumIncl S.numCrossings T.numCrossings (τ _ x)) :=
      sumIncl_turnZ S.numCrossings T.numCrossings f hl hr x
    have e2 : sumIncl T.numCrossings S.numCrossings (Sum.map (Prod.map f id) id (τ _ y)) =
        Ψ (sumIncl S.numCrossings T.numCrossings y) :=
      (sumIncl_turnZ S.numCrossings T.numCrossings f hl hr (τ _ y)).trans
        (congrArg (fun z => Ψ (sumIncl S.numCrossings T.numCrossings z)) (hτ _ y))
    exact ((congrArg _ e1).trans hx).trans ((congrArg Ψ hy).trans e2.symm)
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · exact (((numCrossings_tangleSum S T).2.1 c).trans
        ((numCrossings_tangleSum (turnZ T) (turnZ S)).2.2 c).symm).trans
        (congrArg (tangleSum (turnZ T) (turnZ S)).oddOver (hl c)).symm
    · exact (((numCrossings_tangleSum S T).2.2 c).trans
        ((numCrossings_tangleSum (turnZ T) (turnZ S)).2.1 c).symm).trans
        (congrArg (tangleSum (turnZ T) (turnZ S)).oddOver (hr c)).symm
  · have hl' : (tangleSum (turnZ T) (turnZ S)).loops = T.loops + S.loops +
        if T.edge (Sum.inr endNW) = Sum.inr endSW ∧ S.edge (Sum.inr endNE) = Sum.inr endSE
        then 1 else 0 := by
      simp only [tangleSum, h1, h2]
      rfl
    rw [hl']
    by_cases hS : S.edge (Sum.inr endNE) = Sum.inr endSE <;>
      by_cases hT : T.edge (Sum.inr endNW) = Sum.inr endSW <;>
      simp [tangleSum, turnZ, renameDarts, hS, hT, Nat.add_comm]

end Diagram
