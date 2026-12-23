/-
Complex spin structures of a 4-manifold with the opposite orientation.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairClass
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.SpinCFour.OutwardNormal
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.OutwardField
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Boundary

/-!
# The opposite of a 4-manifold with a complex spin structure

Let a closed oriented 3-manifold `M` bound a compact oriented 4-manifold `W` with a complex spin
structure.  With the opposite orientation `W` bounds the opposite of `M`, and a complex structure
of the opposite orientation which agrees with the given one on the complex lines of an outward
vector field restricts to the same structure of `M`.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_restrictsTo_neg`.
-/

open Set FloerAnalysis FurtherNotions.QuadraticCorrection FloerTheory.NegativeDefinite.SpinC
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- An outward vector and a tangent vector of the boundary add up to an outward vector. -/
theorem _root_.Manifold.IsOutwardPointing.smul_add_mfderiv {m : ℕ} {Y X : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {j : Y → X} {y : Y}
    (hj : MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) j y) {ν : TangentSpace (𝓡∂ (m + 1)) (j y)}
    (hν : Manifold.IsOutwardPointing (𝓡∂ (m + 1)) (j y) ν) {a : ℝ} (ha : 0 < a)
    (v : TangentSpace (𝓡 m) y) :
    Manifold.IsOutwardPointing (𝓡∂ (m + 1)) (j y) (a • ν + mfderiv (𝓡 m) (𝓡∂ (m + 1)) j y v) := by
  obtain ⟨hb, h0⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν
  refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
  have h1 := Manifold.mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint hb v
  refine (congrArg₂ (· + ·) (rfl : _ = a * _) h1).trans_lt ?_
  rw [add_zero]
  exact mul_neg_of_pos_of_neg ha h0

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)}

/-- **The opposite of a filling**: the restriction of a complex spin structure to the boundary is
also that of a complex spin structure for the opposite orientation. -/
theorem exists_restrictsTo_neg {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame (-o) e) (h : o.IsBoundary j oW) {S : AlmostComplexPair oW}
    {τ : SmoothEulerStructure (𝓡 3) M} (hS : RestrictsTo (-o) j S.spinC τ) :
    ∃ T : AlmostComplexPair (-oW), RestrictsTo o j T.spinC τ := by
  classical
  obtain ⟨ξ, hξ, hout, P, hP, hPi, hP0⟩ := h.exists_outwardField hS.1.1
  obtain ⟨g⟩ := exists_riemannianMetric_of_modelWithCorners (I := 𝓡∂ 4) (M := W)
  obtain ⟨A, hA, hAξ⟩ := exists_isEndFrame_of_isOutwardPointing h he (ν := fun y => ξ (j y))
    (hξ.continuous.comp j.continuous) hout
  have hsq : ∀ x ∉ S.punctures, ∀ v, S.J x (S.J x v) = -v := fun x hx =>
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx).1
  let F : IndependentFields W :=
    { points := hP.toFinset ∪ S.punctures
      isInterior := fun p hp => (Finset.mem_union.1 hp).elim (fun h => hPi p (hP.mem_toFinset.1 h))
        (S.isInterior p)
      fst := ξ
      snd := fun x => S.J x (ξ x)
      continuousOn_fst := hξ.continuous.continuousOn
      continuousOn_snd := S.isAlmostComplex.1.comp
        (f := fun x => ((0 : ℝ), (⟨x, ξ x⟩ : TangentBundle (𝓡∂ 4) W)))
        (continuous_const.prodMk hξ.continuous).continuousOn fun x hx =>
          ⟨left_mem_Icc.2 zero_le_one, fun h => hx (Finset.mem_union_right _ h)⟩
      independent := fun x hx => by
        rw [Finset.mem_union, hP.mem_toFinset, not_or] at hx
        exact linearIndependent_apply (hsq x hx.2) (hP0 x hx.1) }
  let T := pairOfFields (-oW) g F
  have hT : ∀ y, T.J (j y) (ξ (j y)) = S.J (j y) (ξ (j y)) := fun y =>
    pairOfFields_J_fst fun hy => IsEndFrame.notMem_punctures hS.1 T y hy
  have hv := hA.isRelativeVectorField_endField hS.1 S
  refine ⟨T, hS.1, T, rfl, _, hv, ?_, ((hA.restrictsTo_iff hS.1 S τ).1 hS).symm⟩
  rw [← Manifold.Orientation.neg_neg o]
  refine isPositiveNormal_of_isOutwardPointing h.neg T fun y => ?_
  set s := (tubeRead (A y) (S.J (j y)) (0, 1)).2
  have e1 : mfderiv (𝓡 3) (𝓡∂ 4) j y (endField j e A S.J y) =
      s • ξ (j y) - S.J (j y) (ξ (j y)) := by
    rw [← hAξ, ← hA.reading.apply_tubeRead, endField, ← hA.tangent, ← map_smul, ← map_sub]
    exact congrArg (A y) (Prod.ext (by simp [LoopSurgery.upright]) (by simp [s]))
  have e2 : T.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (endField j e A S.J y)) =
      (1 + s * s) • ξ (j y) + mfderiv (𝓡 3) (𝓡∂ 4) j y (-s • endField j e A S.J y) := by
    have h1 := (T.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _
      (IsEndFrame.notMem_punctures hS.1 T y)).1 (ξ (j y))
    rw [hT] at h1
    rw [map_smul, e1, map_sub, map_smul, hT, h1]
    module
  rw [e2]
  exact (hout y).smul_add_mfderiv (hS.1.1.mdifferentiableAt (by simp))
    (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg s)) _

end ComparisonTheorems.QuadraticLinking

end
