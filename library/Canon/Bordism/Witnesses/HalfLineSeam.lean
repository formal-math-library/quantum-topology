/-
Two half lines glued at their end points into an open half line.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.HalfLineMaps
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Two half lines glued at their end points

The open half line `(0, ∞)` is glued from two copies of the closed half line along their end
points, by the inclusions `u ↦ exp (-u)` and `u ↦ exp u`, through the collar `(t, _) ↦ t` of the
end point in both copies.  The map `(t, _) ↦ t ^ 2` is not a collar of the end point.

## Main results

* `BordismB.HalfLineSeam.isSeamGluing`: the open half line is a gluing of the two half lines.
* `BordismB.HalfLineSeam.not_isFaceCollar_squareCollar`: the square is no collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB.HalfLineSeam

/-- The collar `(t, _) ↦ t` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ collar := fun _ =>
  isLocalDiffeomorph_fst_prod_euclidean_zero (𝓡∂ 1) (EuclideanHalfSpace 1) ∞ _

/-- The collar `(t, _) ↦ t` is a collar of the end point. -/
theorem isFaceCollar_collar : IsFaceCollar (𝓡∂ 1) (𝓡 0) collar :=
  ⟨continuous_const.isClosedEmbedding fun a b _ => Subsingleton.elim a b, univ, isOpen_univ,
    fun _ => trivial, fun p _ q _ h => Prod.ext h (Subsingleton.elim _ _),
    fun p => isLocalDiffeomorph_collar p⟩

/-- The open half line, with `u ↦ exp (-u)` and `u ↦ exp u`, is a gluing of two half lines along
their end points. -/
theorem isSeamGluing :
    IsSeamGluing (𝓡∂ 1) (𝓡 0) collar collar (-halfLine) halfLine
      (halfLine.restrictOpens openHalfLine) left right := by
  refine ⟨⟨continuous_lift _ (Real.continuous_exp.comp continuous_neg),
      continuous_lift _ Real.continuous_exp⟩,
    ⟨injective_lift _ fun a _ b _ h => neg_injective (Real.exp_injective h),
      injective_lift _ Real.exp_injective.injOn⟩, ⟨?_, fun a b => ?_⟩,
    fun a ha => left_spec ?_, fun b hb => right_spec ?_, fun y => ?_,
    isFaceCollar_collar, isFaceCollar_collar⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases le_total (Real.log (halfLineCoord x.1)) 0 with hs | hs
    · refine Or.inl ⟨halfLineMk (-Real.log (halfLineCoord x.1)), openHalfLine_ext ?_⟩
      rw [left, coord_lift, halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs), neg_neg,
        Real.exp_log x.2]
    · refine Or.inr ⟨halfLineMk (Real.log (halfLineCoord x.1)), openHalfLine_ext ?_⟩
      rw [right, coord_lift, halfLineCoord_mk_of_nonneg hs, Real.exp_log x.2]
  · constructor
    · intro h
      have := congrArg (fun x : openHalfLine => halfLineCoord (x : EuclideanHalfSpace 1)) h
      rw [left, right, coord_lift, coord_lift] at this
      have h' := Real.exp_injective this
      have ha := halfLineCoord_nonneg a
      have hb := halfLineCoord_nonneg b
      refine ⟨0, ?_, ?_⟩ <;> refine halfLine_ext ?_ <;>
        rw [(collar_zero 0).1, halfLineCoord_mk_of_nonneg le_rfl] <;> linarith
    · rintro ⟨y, rfl, rfl⟩
      rw [(collar_zero y).1]
      exact openHalfLine_ext (by simp [left, right, coord_lift])
  · exact (halfLineCoord_nonneg a).lt_of_ne fun h => ha ⟨(a, 0), h.symm, rfl⟩
  · exact (halfLineCoord_nonneg b).lt_of_ne fun h => hb ⟨(b, 0), h.symm, rfl⟩
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (twoSided.isLocalDiffeomorph (0, y))
      (Filter.Eventually.of_forall fun p => openHalfLine_ext ?_)
    rw [coord_twoSided, seamBicollar]
    split_ifs with hp
    · rw [left, coord_lift, collar, halfLineCoord_mk_of_nonneg (neg_nonneg.2 hp), neg_neg]
    · rw [right, coord_lift, collar, halfLineCoord_mk_of_nonneg (not_le.1 hp).le]

/-- The square `(t, _) ↦ t ^ 2` is not a collar of the end point: it is not an immersion
there. -/
theorem not_isFaceCollar_squareCollar : ¬ IsFaceCollar (𝓡∂ 1) (𝓡 0) squareCollar := by
  intro h
  obtain ⟨U, -, hU, -, hl⟩ := h.2
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap fun t : ℝ => t ^ 2)
      (halfLineMk 0) :=
    isLocalDiffeomorphAt_of_comp_right (j := collar) (w := (halfLineMk 0, 0))
      (isLocalDiffeomorph_collar _) (hl ⟨_, hU 0⟩)
  have hm := hasMFDerivAt_halfLineMap_of_hasDerivAt (fun t => sq_nonneg t) (continuous_pow 2)
    (p := halfLineMk 0) (d := 0) (by
      have := hasDerivAt_pow 2 (halfLineCoord (halfLineMk (0 : ℝ)))
      simpa using this)
  have hbij := (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  have hv : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := by simp
  refine hv (hbij (a₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (a₂ := 0) ?_)
  rw [map_zero]
  show mfderiv (𝓡∂ 1) (𝓡∂ 1) _ _ _ = _
  rw [hm.mfderiv]
  exact zero_smul ℝ _

end BordismB.HalfLineSeam
