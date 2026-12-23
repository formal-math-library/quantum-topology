/-
Sums of tangle diagrams with four ends.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.TangleSumPlanar

/-!
# Sums of tangle diagrams

The sum of two tangle diagrams with four ends places the second diagram on the right of the
first one and joins the two right ends of the first to the two left ends of the second.

## Main definitions

* `Diagram.tangleSum`: the sum of two tangle diagrams with four ends.
-/

namespace Diagram

/-- The points of the sum of a tangle diagram `S` with `m` crossings and a tangle diagram `T`
with `n` crossings, as points of `S` or of `T`: the crossings of `S` come first, the two left
ends of the sum are those of `S` and the two right ends are those of `T`. -/
def sumIncl (m n : ℕ) : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 →
    ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
  | Sum.inl (c, i) =>
    if h : c.val < m then Sum.inl (Sum.inl (⟨c.val, h⟩, i))
    else Sum.inr (Sum.inl (⟨c.val - m, by have := c.isLt; omega⟩, i))
  | Sum.inr (Sum.inl k) => if k = 0 then Sum.inl (Sum.inr endSW) else Sum.inr (Sum.inr endSE)
  | Sum.inr (Sum.inr k) => if k = 0 then Sum.inl (Sum.inr endNW) else Sum.inr (Sum.inr endNE)

/-- The partial inverse of `sumIncl`: the two right ends of `S` and the two left ends of `T` are
not points of the sum. -/
def sumProj (m n : ℕ) : ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) →
    Option ((Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
  | Sum.inl (Sum.inl (c, i)) => some (Sum.inl (Fin.castAdd n c, i))
  | Sum.inr (Sum.inl (c, i)) => some (Sum.inl (Fin.natAdd m c, i))
  | Sum.inl (Sum.inr (Sum.inl k)) => if k = 0 then some (Sum.inr endSW) else none
  | Sum.inl (Sum.inr (Sum.inr k)) => if k = 0 then some (Sum.inr endNW) else none
  | Sum.inr (Sum.inr (Sum.inl k)) => if k = 0 then none else some (Sum.inr endSE)
  | Sum.inr (Sum.inr (Sum.inr k)) => if k = 0 then none else some (Sum.inr endNE)

/-- `sumProj` is a left inverse of `sumIncl`. -/
theorem sumProj_sumIncl (m n : ℕ) (x : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    sumProj m n (sumIncl m n x) = some x := by
  rcases x with ⟨c, i⟩ | k | k
  · by_cases h : c.val < m
    · simp [sumIncl, sumProj, h, Fin.castAdd]
    · have : m + (c.val - m) = c.val := by omega
      simp [sumIncl, sumProj, h, Fin.natAdd, this]
  · by_cases hk : k = 0
    · simp [sumIncl, sumProj, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, sumProj, hk']
  · by_cases hk : k = 0
    · simp [sumIncl, sumProj, hk]
    · have hk' : k = 1 := by omega
      simp [sumIncl, sumProj, hk']

/-- No point of the sum is one of the four ends that are joined. -/
theorem sumIncl_ne (m n : ℕ) (x : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    ¬ (sumIncl m n x = Sum.inl (Sum.inr endNE) ∨ sumIncl m n x = Sum.inr (Sum.inr endNW) ∨
      sumIncl m n x = Sum.inl (Sum.inr endSE) ∨ sumIncl m n x = Sum.inr (Sum.inr endSW)) := by
  rcases x with ⟨c, i⟩ | k | k
  · by_cases h : c.val < m <;> simp [sumIncl, h]
  · by_cases hk : k = 0 <;> simp [sumIncl, hk]
  · by_cases hk : k = 0 <;> simp [sumIncl, hk]

/-- Every point of `S` or `T` other than the four ends that are joined is a point of the sum. -/
theorem exists_sumIncl (m n : ℕ)
    (y : ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))
    (hy : ¬ (y = Sum.inl (Sum.inr endNE) ∨ y = Sum.inr (Sum.inr endNW) ∨
      y = Sum.inl (Sum.inr endSE) ∨ y = Sum.inr (Sum.inr endSW))) :
    ∃ x, y = sumIncl m n x := by
  rcases y with (⟨c, i⟩ | k | k) | (⟨c, i⟩ | k | k)
  · refine ⟨Sum.inl (Fin.castAdd n c, i), ?_⟩
    simp [sumIncl]
  · refine ⟨Sum.inr endSW, ?_⟩
    have hk : k = 0 := by
      by_contra hk
      have hk' : k = 1 := by omega
      simp [hk'] at hy
    simp [sumIncl, hk]
  · refine ⟨Sum.inr endNW, ?_⟩
    have hk : k = 0 := by
      by_contra hk
      have hk' : k = 1 := by omega
      simp [hk'] at hy
    simp [sumIncl, hk]
  · refine ⟨Sum.inl (Fin.natAdd m c, i), ?_⟩
    simp [sumIncl]
  · refine ⟨Sum.inr endSE, ?_⟩
    have hk : k = 1 := by
      by_contra hk
      have hk' : k = 0 := by omega
      simp [hk'] at hy
    simp [sumIncl, hk]
  · refine ⟨Sum.inr endNE, ?_⟩
    have hk : k = 1 := by
      by_contra hk
      have hk' : k = 0 := by omega
      simp [hk'] at hy
    simp [sumIncl, hk]

/-- After the right ends of `S` are joined to the left ends of `T`, the partner of a point of the
sum is a point of the sum. -/
theorem exists_detach_detach_sumIncl (S T : TangleB.PD 2 2)
    (b : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    ∃ b', detach (detach (Sum.map S.edge T.edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) (sumIncl _ _ b) = sumIncl _ _ b' := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have h : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  apply exists_sumIncl
  intro hb
  exact sumIncl_ne _ _ b (detach_detach_mem h2 h (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) hb)

/-- After the right ends of `S` are joined to the left ends of `T`, the arcs between the points of
the sum are drawn in the strip. -/
theorem isPlanar_pull_detach_detach_sumIncl (S T : TangleB.PD 2 2) :
    TangleB.PD.IsPlanar (pull (detach (detach (Sum.map S.edge T.edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))) (sumIncl _ _) (sumProj _ _)) := by
  refine TangleB.PD.isPlanar_of_sideBySide S T
    (pull_pull (detach_detach (detach_detach (by
      rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]) _ _) _ _) (sumProj_sumIncl _ _)
      (exists_detach_detach_sumIncl S T))
    (pull_ne (detach_ne (detach_ne (by
      rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]) _ _) _ _) (sumProj_sumIncl _ _)
      (exists_detach_detach_sumIncl S T))
    (sumIncl S.numCrossings T.numCrossings)
    (fun x y hxy => Option.some_injective _
      ((sumProj_sumIncl S.numCrossings T.numCrossings x).symm.trans
        ((congrArg (sumProj S.numCrossings T.numCrossings) hxy).trans (sumProj_sumIncl _ _ y))))
    (fun c => ?_) rfl rfl rfl rfl fun d => ?_
  · by_cases hc : c.val < S.numCrossings
    · exact Or.inl ⟨⟨c.val, hc⟩, fun i => by simp [sumIncl, hc]⟩
    · have hc' : c.val < S.numCrossings + T.numCrossings := c.isLt
      exact Or.inr ⟨⟨c.val - S.numCrossings, by omega⟩, fun i => by simp [sumIncl, hc]⟩
  · obtain ⟨d', hd'⟩ := exists_detach_detach_sumIncl S T d
    exact (congrArg _ (pull_eq (sumProj_sumIncl _ _) hd')).trans hd'.symm

/-- The sum `S + T` of two tangle diagrams with four ends: `T` is placed on the right of `S`,
the top right end of `S` is joined to the top left end of `T`, and the bottom right end of `S`
to the bottom left end of `T`.  The ends of the sum are the two left ends of `S` and the two
right ends of `T`; its crossings are those of `S` followed by those of `T`.  A component
without crossings appears when the two right ends of `S` are the ends of one arc of `S` and the
two left ends of `T` are the ends of one arc of `T`.

See more: tuzun-sikora-jones-unknot p.3
Convention: the four ends are those of a code `TangleB.PD 2 2`: bottom end points SW, SE, top end points NW, NE; diagrams are added, not isotopy classes, and the sum gets one more circle when both summands have an arc between the ends that are joined. -/
def tangleSum (S T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  ⟨S.numCrossings + T.numCrossings,
    pull (detach (detach (Sum.map S.edge T.edge)
      (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))) (sumIncl _ _) (sumProj _ _),
    pull_pull (detach_detach (detach_detach (by
      rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]) _ _) _ _) (sumProj_sumIncl _ _)
      (exists_detach_detach_sumIncl S T),
    pull_ne (detach_ne (detach_ne (by
      rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]) _ _) _ _) (sumProj_sumIncl _ _)
      (exists_detach_detach_sumIncl S T),
    fun c =>
      if h : c.val < S.numCrossings then S.oddOver ⟨c.val, h⟩
      else T.oddOver ⟨c.val - S.numCrossings, by have := c.isLt; omega⟩,
    S.loops + T.loops +
      if S.edge (Sum.inr endNE) = Sum.inr endSE ∧ T.edge (Sum.inr endNW) = Sum.inr endSW then 1
      else 0,
    isPlanar_pull_detach_detach_sumIncl S T⟩

end Diagram
