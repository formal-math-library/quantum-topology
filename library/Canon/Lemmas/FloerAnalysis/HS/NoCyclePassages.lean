/-
Triangles of a small translate, given by their passages, form no cycle.
-/
import Canon.Lemmas.FloerAnalysis.HS.NoCycle
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# No cycle of triangles of a small translate

Every crossing `p` of `α` and `β` has a window of angles `lo p … hi p` on its `α` circle `circ p`,
which reaches beyond the translate of `p`.  A triangle from a generator `x` to the translate of a
generator `y` jumps across `α` by the passages of its edge, so at the four points beyond the ends
of the window its alternating sum is the number of the points of `x` minus that of the translated
points of `y` in the window.  With admissibility this forbids cycles.

## Main results

* `FloerAnalysis.HS.not_transGen_self_of_passages`: the relation has no cycle.
-/

open Set HeegaardFloer Manifold3

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] {G : Type*} {d : ℕ} {a c : Fin d → Circle → S}
  {b Q D : Set S} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}

/-- The function `f` jumps across the `α` circle of each crossing, at both ends of its window, by
the passages of the edge from the angles `A` to the angles `A'`: `q p` are the four points beside
the ends, the first two to the left. -/
def HasEdgePassages (a c : Fin d → Circle → S) (q : S → ZMod 4 → S) (circ : S → Fin d)
    (lo hi : S → ℝ) (A A' : Fin d → ℝ) (f : S → ℤ) : Prop :=
  ∀ p ∈ circleSet a ∩ circleSet c,
    f (q p 0) - f (q p 3) = crossCount (hi p) (A (circ p)) (A' (circ p)) ∧
      f (q p 1) - f (q p 2) = crossCount (lo p) (A (circ p)) (A' (circ p))

variable {q : S → ZMod 4 → S} {circ : S → Fin d} {lo hi : S → ℝ}

omit [TopologicalSpace S] in
/-- The alternating sum beyond a window is the change of the ends in it. -/
theorem HasEdgePassages.sum_eq {A A' : Fin d → ℝ} {f : S → ℤ}
    (hf : HasEdgePassages a c q circ lo hi A A' f) {p : S}
    (hp : p ∈ circleSet a ∩ circleSet c) :
    ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) =
      windowCount (lo p) (hi p) (A (circ p)) - windowCount (lo p) (hi p) (A' (circ p)) := by
  rw [sum_neg_one_pow_val_mul fun j => f (q p j), ← crossCount_sub_crossCount]
  have := hf p hp
  omega

/-- Generators are read by the angles `par` of their points on the `α` circles, their translates
by `par'`, in the same windows; generators with the same windows are equal.  A relation between
different generators, each pair carrying a domain that is non-negative at the points outside the
band and passes along `α` from the first to the translate of the second, has no cycle in an
admissible diagram. -/
theorem not_transGen_self_of_passages [LocallyConnectedSpace S]
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet c))
    (hadm : IsAdmissibleDiagram univ a c b)
    (hbQ : b ⊆ Q) (hQT : Q ⊆ univ \ (circleSet a ∪ circleSet c))
    (hQ : ∀ x ∈ univ \ (circleSet a ∪ circleSet c),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x ∩ Q).Nonempty)
    (hjoin : ∀ q ∈ Q, ∀ q' ∈ Q,
      q' ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) q →
        q' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) q)
    (hch : ∀ p ∈ circleSet a ∩ circleSet c,
      IsCrossingChart univ (circleSet a) (circleSet c) p (ch p))
    (hq : ∀ p ∈ circleSet a ∩ circleSet c, ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q)
    {par par' : G → Fin d → ℝ}
    (hpar : ∀ x, ∀ p ∈ circleSet a ∩ circleSet c,
      windowCount (lo p) (hi p) (par' x (circ p)) = windowCount (lo p) (hi p) (par x (circ p)))
    (hinj : ∀ x y : G, (∀ p ∈ circleSet a ∩ circleSet c,
      windowCount (lo p) (hi p) (par x (circ p)) = windowCount (lo p) (hi p) (par y (circ p))) →
        x = y)
    {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ f A A',
      (∀ k, Circle.exp (A k) = Circle.exp (par x k)) ∧
      (∀ k, Circle.exp (A' k) = Circle.exp (par' y k)) ∧
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u) ∧
      (∀ v ∈ b, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧ HasEdgePassages a c q circ lo hi A A' f)
    (x : G) : ¬ Relation.TransGen r x x := by
  refine not_transGen_self_of_outside hclosed hadm hbQ hQT hQ hjoin hch
    (corner := fun x p => windowCount (lo p) (hi p) (par x (circ p))) hinj hq
    (fun y z hyz => ?_) x
  obtain ⟨hne, f, A, A', hA, hA', hf, hfb, hfQ, hpass⟩ := hr y z hyz
  refine ⟨hne, f, hf, hfb, hfQ, fun p hp => ?_⟩
  rw [hpass.sum_eq hp, windowCount_eq_of_exp_eq (hA _), windowCount_eq_of_exp_eq (hA' _),
    hpar z p hp]

end FloerAnalysis.HS
