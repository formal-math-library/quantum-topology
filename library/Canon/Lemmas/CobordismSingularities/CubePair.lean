import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Two disjoint framed boxes

For intervals `I` in `n` directions and two isomorphisms `g`, `g'` of `ℝ^n`, the open box of `I`
taken twice, at the coordinates `0` and `1` of `ℝ`, with the framings `g` and `g'`, is a pair of
disjoint framed bordisms.  These are the examples of links of codimension one: two points, each
with its own framing.

## Main definitions

* `CobordismSingularities.boxPairGraphs I g g'`: the two graphs.

## Main results

* `CobordismSingularities.boxPair_property`: they form a tuple of disjoint framed bordisms.
-/

open Bundle

namespace CobordismSingularities

open HigherBord

variable {n : ℕ} {k : Fin n → ℕ}

/-- The graphs of the box of the intervals `I` at the coordinates `0` and `1` of `ℝ`, framed by
`g` and by `g'`. -/
noncomputable def boxPairGraphs (I : ∀ i, IntSimplex (k i) 0)
    (g g' : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Fin 2 → Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) :=
  fun β => GraphInf.shift ((β : ℕ) : ℝ) ''
    (StrSimplex.box I PUnit.unit (![g, g'] β)).graphInf

/-- The two boxes are disjoint framed bordisms with the intervals `I`. -/
theorem boxPair_property (I : ∀ i, IntSimplex (k i) 0)
    (g g' : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∃ r : ℕ, ∀ β : Fin 2, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k 0,
        σ.I = I ∧ σ.graphInf = boxPairGraphs I g g' β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (boxPairGraphs I g g' β)) := by
  refine ⟨⟨0 + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · generalize hτ : StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) I PUnit.unit (![g, g'] β) = τ
    have hI : τ.I = I := hτ ▸ rfl
    refine ⟨τ.shift ((β : ℕ) : ℝ), hI, ?_⟩
    rw [τ.graphInf_shift, boxPairGraphs, hτ]
  refine Set.disjoint_left.2 ?_
  rintro y ⟨_, ⟨z, -, rfl⟩, rfl⟩ ⟨_, ⟨z', -, rfl⟩, hzz'⟩
  have h : ((β' : ℕ) : ℝ) = ((β : ℕ) : ℝ) := congrArg (fun w => w.1 0) hzz'
  exact hne (Fin.ext (Nat.cast_injective h).symm)

end CobordismSingularities
