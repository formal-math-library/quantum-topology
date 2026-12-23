import Canon.Bordism.Higher.FramedAction
import Canon.Bridge.Proofs.HigherBord.Natural.Framed

/-!
# Rotated framings over topological simplices

Rotating a simplex of tuples of framed bordisms by a simplex of the orthogonal group changes the
vectors of its framing by the matrices, parameter by parameter.  So restriction to topological
simplices carries rotations to changes of framings.

## Main results

* `CobordismLow.vec_rotate`: the vectors of a rotated tuple.
* `CobordismLow.toOfDim_rotate`: restriction carries rotations to changes of framings.
-/

open CategoryTheory Opposite Set Bundle HigherBord Canon.Bordism

namespace CobordismLow

variable {n m l : ℕ} {k : Fin n → ℕ}

/-- An orthogonal matrix sends each of its rows to the standard vector of the same index. -/
theorem orthogonalLinearEquiv_row (g : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    orthogonalLinearEquiv g (WithLp.toLp 2 fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) j i) =
      EuclideanSpace.single j 1 := by
  rw [orthogonalLinearEquiv_apply]
  ext i
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp g.2) i) j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm,
    Pi.single_apply] using h

/-- The vectors of a rotated tuple are the rotated vectors. -/
theorem vec_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : FramedTuple n m k l) (q : (StableStrTuple.forget (p.rotate γ)).toFamily.total)
    (hq : q.1 ∈ p.forget.toFamily.total) :
    FramedTuple.vec (p.rotate γ) q = Canon.frameSMul (γ q.1.2) (p.vec ⟨q.1, hq⟩) := by
  funext j
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  refine FramedTuple.vec_eq_of_mem (p.rotate γ) q (β := β)
    ⟨((FramedTuple.pointInf q.1, Canon.frameSMul (γ q.1.2) (p.vec ⟨q.1, hq⟩) j),
      ⟨PUnit.unit, WithLp.toLp 2 fun i ↦ (γ q.1.2 : Matrix (Fin n) (Fin n) ℝ) j i⟩),
      (p.mem_graph_iff).2 ⟨hβ, rfl⟩, Prod.ext rfl ?_⟩
  show TotalSpace.mk' _ PUnit.unit _ = stdVector j
  exact congrArg (TotalSpace.mk' _ PUnit.unit) (orthogonalLinearEquiv_row (γ q.1.2) j)

/-- Restriction to topological simplices carries rotations to changes of framings. -/
theorem toOfDim_rotate {a : SimplexCategory}
    (γ : C(ExtSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ)) (p : FramedTuple n m k a.len) :
    FramedTuple.toOfDim (a := a) (p.rotate γ) =
      ⟨p.toOfDim.family, Framing.changeBy (γ.comp ⟨stdToExt, continuous_stdToExt⟩)
        (p.toOfDim.str : Framing _)⟩ := by
  refine framedFamily_ext (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (FramedTuple.toOfDim_family (p.rotate γ)).trans ?_
    rw [StableStrTuple.forget_rotate]
    rfl
  · exact vec_rotate γ p
      ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq⟩
      (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq')

end CobordismLow
