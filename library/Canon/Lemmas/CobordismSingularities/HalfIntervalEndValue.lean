import Canon.CobordismSingularities.LinkEvaluation

/-!
# The values of the end of the half-interval as a link

The frame of the half-interval lists the directions of the boundary first and the direction of the
interval last, and so do the values of its end as the link of a datum.

## Main results

* `CobordismSingularities.halfIntervalFrame_apply`: the coordinates in that frame.
* `CobordismSingularities.halfIntervalEnd_link_value`: the values of the link.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

/-- The coordinates of a combination of the frame of the half-interval: the coefficient of the
direction `0` comes last, that of the direction `e + 1` at `e`. -/
theorem halfIntervalFrame_apply (n : ℕ) (u : Fin (n + 1) → ℝ) :
    let w := (CobordismProgram.halfIntervalFrame n).repr.symm (WithLp.toLp 2 u)
    w (Fin.last n) = u 0 ∧ ∀ e : Fin n, w e.castSucc = u e.succ := by
  intro w
  have hB : ∀ i p, (CobordismProgram.halfIntervalFrame n i) p =
      if i = finRotate (n + 1) p then 1 else 0 := fun i p => by
    rw [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
    exact if_congr (by rw [Equiv.eq_symm_apply, eq_comm]) rfl rfl
  have h : ∀ p : Fin (n + 1), w p = u (finRotate (n + 1) p) := fun p => by
    show (CobordismProgram.halfIntervalFrame n).repr.symm (WithLp.toLp 2 u) p = _
    rw [← OrthonormalBasis.sum_repr_symm]
    simp [hB]
  exact ⟨(h _).trans (congrArg u finRotate_last), fun e => (h _).trans (congrArg u (by simp))⟩

/-- The value of the end of the half-interval at a vector has as last coordinate the component of
the vector in the direction `0`, and as coordinate `e` that in the direction `e + 1`. -/
theorem halfIntervalEnd_link_value (n : ℕ) (x : (halfIntervalEnd n).datum.Label (Fin.succ 0))
    {z : (halfIntervalEnd n).datum.toShape.Graph 0 0}
    (hz : z ∈ (halfIntervalEnd n).datum.link 0 x 0) :
    let w : EuclideanSpace ℝ (Fin (n + 1)) := z.2.snd
    w (Fin.last n) = z.1.2.2 0 ∧ ∀ e : Fin n, w e.castSucc = z.1.2.2 e.succ := by
  obtain ⟨-, g2, -⟩ := (Link.baseDatum (n := n + 1) 0).baseInclusion_graphs
    (Link.regularLabel 0) _ (halfIntervalEnd n).cell
  have hz' : z ∈ (halfIntervalEnd n).regularCell.1.2 0 0 := hz
  rw [show (halfIntervalEnd n).regularCell.1.2 0 0 = _ from congrFun g2 0] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  obtain ⟨-, -, -, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ y).1 hy
  intro w
  have hw : w = (CobordismProgram.halfIntervalFrame n).repr.symm (WithLp.toLp 2 y.1.2.2) :=
    congrArg TotalSpace.snd h4
  rw [hw]
  exact halfIntervalFrame_apply n y.1.2.2

end CobordismSingularities
