/-
State sums of a diagram at one crossing: smoothings, a changed crossing, the Jones skein relation.
-/
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.LinkPoly.SkeinStateSum

/-!
# State sums and one crossing of a diagram

Changing a crossing of a diagram exchanges the two smoothings of that crossing and keeps those of
the other crossings, so a state of the changed diagram has the circles of the state of the
diagram with the other value at that crossing.

A sum over the states of a diagram of a monomial in the numbers of `A`-smoothed and of
`B`-smoothed crossings, weighted by a function of the number of circles, splits at a crossing `c`
into the sums for the two diagrams in which `c` is replaced by one of its smoothings.  This is
the rule `⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩` of the Kauffman bracket, for arbitrary weights.

For a skein triple `(L₊, L₋, L₀)` of oriented diagrams, the state sums
`(-1) ^ n * x ^ p * x⁻¹ ^ (2 * m) * ∑ x ^ b * (-x - x⁻¹) ^ (c - 1)` of the three diagrams
(`n` crossings, `p` positive, `m` negative; a state with `b` crossings `B`-smoothed and `c`
circles) satisfy `x⁻¹ ^ 2 * V(L₊) - x ^ 2 * V(L₋) = (x - x⁻¹) * V(L₀)`: with `x = t ^ (1 / 2)` this
is the skein relation `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)` of the Jones
polynomial.

All sums are written out: the file imports neither the definition of the Kauffman bracket nor
that of the Jones polynomial, so that the tests of those definitions can use the lemmas.

## Main results

* `Diagram.PD.smooth_crossingChange`, `Diagram.PD.numCircles_crossingChange`: the smoothings and
  the circle counts of a diagram with one crossing changed.
* `Diagram.PD.sum_state_resolve`: the expansion of a state sum at a crossing.
* `Diagram.PD.sum_state_crossingChange`: the expansion at a crossing that has been changed, in
  terms of the smoothings of the original crossing.
* `Diagram.PD.orientedState_of_sign_eq_one`: the smoothing of a positive crossing that respects
  the orientation is the `A`-smoothing.
* `LinkPoly.jonesSum_skein`: the skein relation, at a unit of any commutative ring.
-/

namespace Diagram

namespace PD

/-! ### A changed crossing -/

/-- A state of the diagram with the crossing `c` changed has as many circles as the state of the
diagram with the other value at `c`. -/
theorem numCircles_crossingChange (D : PD) (c : D.Crossing) (s : D.State) :
    (D.crossingChange c).numCircles s = D.numCircles (Function.update s c (!s c)) := by
  have h : (D.crossingChange c).smoothPerm s = D.smoothPerm (Function.update s c (!s c)) :=
    Equiv.ext (D.smooth_crossingChange c s)
  unfold numCircles
  rw [h]
  rfl

/-! ### Expansion at a crossing -/

/-- Every crossing other than `c` is listed by `skip c`. -/
theorem exists_skip_eq {n : ℕ} (c i : Fin n) (h : i ≠ c) : ∃ j, skip c j = i :=
  ⟨unskip c i h, skip_unskip c i h⟩

/-- **Expansion of a state sum at a crossing.**  The sum over the states of a diagram of
`a ^ i * b ^ j * w k`, for a state with `i` crossings `A`-smoothed, `j` crossings `B`-smoothed
and `k` circles, is `a` times the sum for the diagram with the crossing `c` replaced by its
`A`-smoothing plus `b` times the sum for the diagram with `c` replaced by its `B`-smoothing. -/
theorem sum_state_resolve {R : Type*} [CommRing R] (a b : R) (w : ℕ → R) (D : PD)
    (c : D.Crossing) :
    ∑ s : D.State, a ^ (Finset.univ.filter fun i => s i = false).card *
        b ^ (Finset.univ.filter fun i => s i = true).card * w (D.numCircles s) =
      a * ∑ t : (D.resolve c false).State,
          a ^ (Finset.univ.filter fun j => t j = false).card *
            b ^ (Finset.univ.filter fun j => t j = true).card *
              w ((D.resolve c false).numCircles t) +
        b * ∑ t : (D.resolve c true).State,
          a ^ (Finset.univ.filter fun j => t j = false).card *
            b ^ (Finset.univ.filter fun j => t j = true).card *
              w ((D.resolve c true).numCircles t) :=
  StateSum.sum_bracket_expand a b w (skip_injective c) (skip_ne c) (exists_skip_eq c)
    D.numCircles (D.resolve c false).numCircles (D.resolve c true).numCircles
    (fun s hs => (D.numCircles_resolve_of_eq c false s hs).symm)
    (fun s hs => (D.numCircles_resolve_of_eq c true s hs).symm)

/-- **Expansion of a state sum at a changed crossing.**  For the diagram with the crossing `c`
changed, the two smoothings of `c` exchange their roles: the sum is `b` times the sum for the
diagram with `c` replaced by its `A`-smoothing plus `a` times the sum for the diagram with `c`
replaced by its `B`-smoothing. -/
theorem sum_state_crossingChange {R : Type*} [CommRing R] (a b : R) (w : ℕ → R) (D : PD)
    (c : D.Crossing) :
    ∑ s : (D.crossingChange c).State, a ^ (Finset.univ.filter fun i => s i = false).card *
        b ^ (Finset.univ.filter fun i => s i = true).card *
          w ((D.crossingChange c).numCircles s) =
      b * ∑ t : (D.resolve c false).State,
          a ^ (Finset.univ.filter fun j => t j = false).card *
            b ^ (Finset.univ.filter fun j => t j = true).card *
              w ((D.resolve c false).numCircles t) +
        a * ∑ t : (D.resolve c true).State,
          a ^ (Finset.univ.filter fun j => t j = false).card *
            b ^ (Finset.univ.filter fun j => t j = true).card *
              w ((D.resolve c true).numCircles t) :=
  StateSum.sum_bracket_expand_update a b w (skip_injective c) (skip_ne c) (exists_skip_eq c)
    D.numCircles (D.crossingChange c).numCircles (D.resolve c false).numCircles
    (D.resolve c true).numCircles (D.numCircles_crossingChange c)
    (fun s hs => (D.numCircles_resolve_of_eq c false s hs).symm)
    (fun s hs => (D.numCircles_resolve_of_eq c true s hs).symm)

/-! ### Skein triples -/

/-- The smoothing of a positive crossing that respects the orientation is its `A`-smoothing. -/
theorem orientedState_of_sign_eq_one (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = 1) : D.orientedState o c = false := by
  have key : ∀ p q : Bool, (if (p != q) = true then (1 : ℤ) else -1) = 1 → (p == q) = false := by
    decide
  rw [orientedState_apply]
  exact key _ _ h

end PD

end Diagram

namespace LinkPoly

open Diagram

/-- **The skein relation of the Jones state sum.**  For a skein triple `(L₊, L₋, L₀)` of oriented
diagrams and a unit `x` of a commutative ring, the Jones state sums `V` at `x` satisfy
`x⁻¹ ^ 2 * V(L₊) - x ^ 2 * V(L₋) = (x - x⁻¹) * V(L₀)`.  The three sums are written out, so that
the statement does not depend on the file that names them. -/
theorem jonesSum_skein {R : Type*} [CommRing R] (x : Rˣ) {P M Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple P M Z) :
    ((x⁻¹ : Rˣ) : R) ^ 2 * ((-1) ^ P.1.numCrossings *
        (x : R) ^ (Finset.univ.filter fun c => P.1.sign P.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => P.1.sign P.2 c = -1).card) *
        ∑ s : P.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (P.1.numCircles s - 1)) -
      (x : R) ^ 2 * ((-1) ^ M.1.numCrossings *
        (x : R) ^ (Finset.univ.filter fun c => M.1.sign M.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => M.1.sign M.2 c = -1).card) *
        ∑ s : M.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (M.1.numCircles s - 1)) =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * ((-1) ^ Z.1.numCrossings *
        (x : R) ^ (Finset.univ.filter fun c => Z.1.sign Z.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => Z.1.sign Z.2 c = -1).card) *
        ∑ s : Z.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (Z.1.numCircles s - 1)) := by
  obtain ⟨D, o⟩ := P
  obtain ⟨c, hc, rfl, o', ho', rfl⟩ := h
  have hb : D.orientedState o c = false := D.orientedState_of_sign_eq_one o c hc
  exact StateSum.sum_jones_skein x (PD.skip_injective c) (PD.skip_ne c) (PD.exists_skip_eq c)
    (D.sign o) ((D.crossingChange c).sign (o.crossingChange c))
    ((D.resolve c (D.orientedState o c)).sign o') D.numCircles (D.crossingChange c).numCircles
    (D.resolve c (D.orientedState o c)).numCircles hc
    (D.sign_crossingChange_self o c) (fun i hi => D.sign_crossingChange_of_ne o hi)
    (D.sign_resolve o c _ o' ho') (D.numCircles_crossingChange c)
    (fun s hs => (D.numCircles_resolve_of_eq c _ s (hs.trans hb.symm)).symm)

end LinkPoly
