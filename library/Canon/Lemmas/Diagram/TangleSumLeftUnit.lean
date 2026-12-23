/-
The tangle of horizontal arcs is a left unit of the sum of tangle diagrams.
-/
import Canon.Diagram.TangleSum

/-!
# The left unit law of the sum of tangle diagrams

Adding the tangle of horizontal arcs on the left of a tangle diagram with four ends gives the
same code back.  The number of crossings of the sum is `0 + n`, not `n` on the nose, so the two
codes are compared by `TangleB.PD.eq_of_cast`.

## Main results

* `TangleB.PD.eq_of_cast`: two codes with the same number of crossings, arcs, strands on top
  and circles are equal.
* `Diagram.detach_sumIncl_of_straight_left`: the arcs of a sum `Z + T` whose left summand has
  its two arcs running straight from its left to its right ends.
* `Diagram.tangleSum_zeroTangle_left`: `T(0) + T = T`.
-/

namespace TangleB.PD

/-- Two codes of tangle diagrams with the same number of crossings are equal when, read through
this equation, they have the same arcs, the same strands on top and the same number of circles. -/
theorem eq_of_cast {a b : ℕ} {S T : TangleB.PD a b} (h : S.numCrossings = T.numCrossings)
    (hedge : ∀ x, Sum.map (Prod.map (Fin.cast h) id) id (S.edge x) =
      T.edge (Sum.map (Prod.map (Fin.cast h) id) id x))
    (hover : ∀ c, S.oddOver c = T.oddOver (Fin.cast h c)) (hloops : S.loops = T.loops) :
    S = T := by
  obtain ⟨m, e, _, _, ov, l⟩ := S
  obtain ⟨n, e', _, _, ov', l'⟩ := T
  obtain rfl : m = n := h
  obtain rfl : l = l' := hloops
  have hid : ∀ (h' : m = m) (y : (Fin m × ZMod 4) ⊕ Fin a ⊕ Fin b),
      Sum.map (Prod.map (Fin.cast h') id) id y = y := by
    rintro h' (⟨c, i⟩ | k) <;> rfl
  obtain rfl : e = e' := funext fun x =>
    (hid rfl _).symm.trans ((hedge x).trans (congrArg e' (hid rfl x)))
  obtain rfl : ov = ov' := funext fun c => hover c
  rfl

end TangleB.PD

namespace Diagram

/-- In the sum `Z + T` of two tangle diagrams, where the two arcs of `Z` at its left ends run
straight to its right ends, the points of `T` are paired as in `T`, the left ends of `T` being
replaced by the left ends of `Z`. -/
theorem detach_sumIncl_of_straight_left (Z T : TangleB.PD 2 2)
    (hN : Z.edge (Sum.inr endNW) = Sum.inr endNE) (hS : Z.edge (Sum.inr endSW) = Sum.inr endSE)
    (z : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    detach (detach (Sum.map Z.edge T.edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))
      (sumIncl Z.numCrossings T.numCrossings
        (Sum.map (Prod.map (Fin.natAdd Z.numCrossings) id) id z)) =
    sumIncl Z.numCrossings T.numCrossings
      (Sum.map (Prod.map (Fin.natAdd Z.numCrossings) id) id (T.edge z)) := by
  have h2 := T.edge_edge
  have h1 := T.edge_ne
  have hN' : Z.edge (Sum.inr endNE) = Sum.inr endNW := by rw [← hN, Z.edge_edge]
  have hS' : Z.edge (Sum.inr endSE) = Sum.inr endSW := by rw [← hS, Z.edge_edge]
  -- the pairing of the disjoint union and the two cuts
  have i0 : ∀ w, Sum.map Z.edge T.edge (Sum.map Z.edge T.edge w) = w := by
    rintro (w | w) <;> simp [T.edge_edge, Z.edge_edge]
  have f0 : ∀ w, Sum.map Z.edge T.edge w ≠ w := by
    rintro (w | w) <;> simp [T.edge_ne, Z.edge_ne]
  have i1 := detach_detach i0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have f1 := detach_ne f0 (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have i2 := detach_detach i1 (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))
  -- the points of `T` in the sum
  have hgen : ∀ w : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2, w ≠ Sum.inr endSW →
      w ≠ Sum.inr endNW → sumIncl Z.numCrossings T.numCrossings
        (Sum.map (Prod.map (Fin.natAdd Z.numCrossings) id) id w) = Sum.inr w := by
    rintro (⟨c, i⟩ | k | k) hw1 hw2
    · simp [sumIncl]
    · have hk : k = 1 := by
        by_contra hk
        have hk' : k = 0 := by omega
        exact hw1 (by rw [hk'])
      simp [sumIncl, hk]
    · have hk : k = 1 := by
        by_contra hk
        have hk' : k = 0 := by omega
        exact hw2 (by rw [hk'])
      simp [sumIncl, hk]
  have hSW : sumIncl Z.numCrossings T.numCrossings
      (Sum.map (Prod.map (Fin.natAdd Z.numCrossings) id) id (Sum.inr endSW)) =
      Sum.inl (Sum.inr endSW) := by simp [sumIncl]
  have hNW : sumIncl Z.numCrossings T.numCrossings
      (Sum.map (Prod.map (Fin.natAdd Z.numCrossings) id) id (Sum.inr endNW)) =
      Sum.inl (Sum.inr endNW) := by simp [sumIncl]
  -- the partners of the four cut points
  have p1 : detach (Sum.map Z.edge T.edge) (Sum.inl (Sum.inr endNE))
      (Sum.inr (Sum.inr endNW)) (Sum.inl (Sum.inr endNW)) = Sum.inr (T.edge (Sum.inr endNW)) := by
    have := detach_partner i0 f0 (a := Sum.inl (Sum.inr endNE)) (b := Sum.inr (Sum.inr endNW))
      Sum.inl_ne_inr
    simpa [hN'] using this
  have q : detach (Sum.map Z.edge T.edge) (Sum.inl (Sum.inr endNE))
      (Sum.inr (Sum.inr endNW)) (Sum.inl (Sum.inr endSE)) = Sum.inl (Sum.inr endSW) :=
    detach_of_pair i0 (by simp [hS']) (by simp) (by simp) (by simp) (by simp)
  have p2 := detach_partner i1 f1 (a := Sum.inl (Sum.inr endSE))
    (b := Sum.inr (Sum.inr endSW)) Sum.inl_ne_inr
  rw [q] at p2
  -- the partner of the bottom left end of `T` after the first cut
  have hc : ∀ y, T.edge (Sum.inr endSW) = y → y ≠ Sum.inr endNW →
      detach (Sum.map Z.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
        (Sum.inr (Sum.inr endSW)) = Sum.inr y := fun y hy hy' =>
    detach_of_pair i0 (by simp [hy]) (by simp) (by simp) (by simp) (by simpa using hy')
  by_cases hx1 : z = Sum.inr endNW
  · subst hx1
    rw [hNW]
    by_cases hy : T.edge (Sum.inr endNW) = Sum.inr endSW
    · rw [hy, hSW]
      rw [hy] at p1
      have p1' := i1 (Sum.inl (Sum.inr endNW))
      rw [p1] at p1'
      rw [p1'] at p2
      rw [← p2, i2]
    · have hy' : T.edge (Sum.inr endNW) ≠ Sum.inr endNW := h1 _
      rw [hgen _ hy hy']
      exact detach_of_pair i1 p1 (by simp) (by simp) (by simp) (by simpa using hy)
  by_cases hx2 : z = Sum.inr endSW
  · subst hx2
    rw [hSW, p2]
    by_cases hy : T.edge (Sum.inr endSW) = Sum.inr endNW
    · have hy2 : T.edge (Sum.inr endNW) = Sum.inr endSW := by rw [← hy, h2]
      rw [hy, hNW]
      rw [hy2] at p1
      rw [← p1, i1]
    · have hy' : T.edge (Sum.inr endSW) ≠ Sum.inr endSW := h1 _
      rw [hgen _ hy' hy]
      exact hc _ rfl hy
  rw [hgen z hx2 hx1]
  by_cases hy1 : T.edge z = Sum.inr endNW
  · have hx : T.edge (Sum.inr endNW) = z := by rw [← hy1, h2]
    rw [hy1, hNW]
    rw [hx] at p1
    refine detach_of_pair i1 ?_ (by simp) (by simp) (by simpa using hx2) (by simp)
    rw [← p1, i1]
  by_cases hy2 : T.edge z = Sum.inr endSW
  · have hx : T.edge (Sum.inr endSW) = z := by rw [← hy2, h2]
    rw [hy2, hSW]
    rw [hc z hx hx1] at p2
    rw [← p2, i2]
  rw [hgen _ hy2 hy1]
  exact detach_of_pair i1 (detach_of_pair i0 (by simp) (by simp) (by simp)
    (by simpa using hx1) (by simpa using hy1)) (by simp) (by simp) (by simpa using hx2)
    (by simpa using hy2)

/-- The tangle of horizontal arcs is a left unit of the sum of tangle diagrams: `T(0) + T = T`
for every tangle diagram `T`, as codes. -/
theorem tangleSum_zeroTangle_left (T : TangleB.PD 2 2) : tangleSum zeroTangle T = T := by
  have hn : (tangleSum zeroTangle T).numCrossings = T.numCrossings := Nat.zero_add _
  have hι : ∀ y : (Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      Sum.map (Prod.map (Fin.cast hn) id) id
        (Sum.map (Prod.map (Fin.natAdd zeroTangle.numCrossings) id) id y :
          (Fin (tangleSum zeroTangle T).numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) = y := by
    rintro (⟨c, i⟩ | k | k)
    · exact congrArg (fun d : Fin _ => Sum.inl (d, i)) (Fin.ext (Nat.zero_add _))
    · rfl
    · rfl
  have hι' : ∀ x : (Fin (tangleSum zeroTangle T).numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      (Sum.map (Prod.map (Fin.natAdd zeroTangle.numCrossings) id) id
        (Sum.map (Prod.map (Fin.cast hn) id) id x) :
          (Fin (tangleSum zeroTangle T).numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) = x := by
    rintro (⟨c, i⟩ | k | k)
    · exact congrArg (fun d : Fin _ => Sum.inl (d, i)) (Fin.ext (Nat.zero_add _))
    · rfl
    · rfl
  refine TangleB.PD.eq_of_cast hn (fun x => ?_) (fun c => ?_) ?_
  · have hx := pull_eq (sumProj_sumIncl _ _)
      (detach_sumIncl_of_straight_left zeroTangle T rfl rfl
        (Sum.map (Prod.map (Fin.cast hn) id) id x))
    exact (congrArg _ ((congrArg _ (hι' x).symm).trans hx)).trans (hι _)
  · have hc : ¬ c.val < zeroTangle.numCrossings := Nat.not_lt_zero _
    simp only [tangleSum, dif_neg hc]
    rfl
  · simp [tangleSum, zeroTangle]

end Diagram
