import Canon.Lemmas.Bordism.Higher.BallCover
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# Charts of submanifolds

A set with a local equation at a point has near this point a chart in the kernel of the derivative
of the equation.  So a submanifold of dimension `n` is locally homeomorphic to `ℝ^n`.

## Main results

* `HigherBord.IsLocalEquation.exists_chart`: the chart.
* `HigherBord.IsSubmanifold.nonempty_chartedSpace`: an atlas of a submanifold.
-/

open Set Filter Topology Module

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E}
  {n : ℕ}

/-- A set with a local equation at one of its points has a chart at this point. -/
theorem IsLocalEquation.exists_chart {x : M} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hc : c + n = finrank ℝ E) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  classical
  let H := LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)
  have hH : finrank ℝ H = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.add_right_cancel (hF.finrank_ker_add.trans (hc.symm.trans (Nat.add_comm c n)))
  obtain ⟨φ, ψ, h0, hφ, hl, hr⟩ := hF.exists_graphChart x.2 0 fun _ => ⟨0, by simp, rfl⟩
  obtain ⟨O, hO, hOo, h0O⟩ := mem_nhds_iff.1 (hl.and (hφ.eventually (by simp)))
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hr
  have hc : ContinuousOn φ O := fun u hu => (hO hu).2.continuousAt.continuousWithinAt
  let e : OpenPartialHomeomorph M H :=
    { toFun := fun y => ψ (y - x)
      invFun := fun u => if h : φ u ∈ M then ⟨φ u, h⟩ else x
      source := {y | (y : E) ∈ W ∧ ψ (y - x) ∈ O}
      target := O ∩ φ ⁻¹' W
      map_source' := fun y hy => ⟨hy.2, (congrArg (· ∈ W) (hW hy.1 y.2)).mpr hy.1⟩
      map_target' := fun u hu => by
        simp only [dif_pos (hO hu.1).1.1]
        exact ⟨hu.2, (hO hu.1).1.2.1.symm ▸ hu.1⟩
      left_inv' := fun y hy => by
        simp only [dif_pos (hO hy.2).1.1]
        exact Subtype.ext (hW hy.1 y.2)
      right_inv' := fun u hu => by
        simp only [dif_pos (hO hu.1).1.1]
        exact (hO hu.1).1.2.1
      open_source := (hWo.preimage continuous_subtype_val).inter (hOo.preimage (by fun_prop))
      open_target := hc.isOpen_inter_preimage hOo hWo
      continuousOn_toFun := Continuous.continuousOn (by fun_prop)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
        (hc.mono inter_subset_left).congr fun u hu => by simp [(hO hu.1).1.1] }
  refine ⟨e.trans (ContinuousLinearEquiv.ofFinrankEq hH).toHomeomorph.toOpenPartialHomeomorph,
    ⟨⟨hxW, ?_⟩, trivial⟩⟩
  rw [sub_self, map_zero]
  exact h0O

/-- A submanifold of dimension `n` has an atlas of charts in `ℝ^n`. -/
theorem IsSubmanifold.nonempty_chartedSpace (h : IsSubmanifold n M) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) := by
  have key : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => let ⟨_, _, hc, hF⟩ := h x x.2; hF.exists_chart hc
  choose e he using key
  exact ⟨⟨range e, e, he, mem_range_self⟩⟩

end HigherBord
