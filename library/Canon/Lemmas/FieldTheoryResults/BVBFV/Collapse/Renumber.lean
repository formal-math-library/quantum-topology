/-
The fibre integral of a collapse with its bulk points renumbered.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Renumber
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseForm

/-!
# The fibre integral of a collapse does not depend on the first bulk point

The points that collapse to a point of the boundary have relative positions with the first bulk
point at `(1, 0)`.  The integral over these positions, of the coefficients and the limiting
propagators of the edges, is read in the chart at the point of collapse.  There another choice of
the first bulk point is a change of variables.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.setIntegral_edgeFactors`: the integral in the chart.
* `FieldTheoryResults.BVBFV.ResidualSpace.setIntegral_edgeFactors_map`: **renumbering the bulk points.**

This file contains lemmas and an auxiliary definition only.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n k m d : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P}
  {q : Fin (k + 1) → ℕ} {α : ∀ v, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q v)]→L[ℝ] ℝ}
  (hα : ∀ v, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (α v))
  {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ}

namespace ResidualSpace

variable (α F) in
/-- The factors in the chart at the point of collapse. -/
def chartFactors (y : P.N) (E : List (FacePoint k m × FacePoint k m))
    (z : ConfigurationVector n k m) : List (HomForm (FaceSpace n k m)) :=
  ((List.finRange (k + 1)).map fun v => ⟨q v, (Manifold.formInChartB (𝓡∂ (n + 1)) (P.incl y) (α v)
      (horizontalLift n (boundaryCoord P y y))).compContinuousLinearMap
        ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _))⟩) ++
    E.map fun e => ⟨n, (nearbyPull F (masterPair e.1 e.2) (0, (boundaryCoord P y y, z))
      |>.compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ _))⟩

theorem product_edgeGraph {E : List (FacePoint k m × FacePoint k m)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')) (y : P.N)
    (z : ConfigurationVector n k m) {N : ℕ} (w : Fin N → FaceSpace n k m) :
    (W.edgeGraph hα hE).product y (fun _ => F) N (0, (boundaryCoord P y y, z))
      (fun i => (0, w i)) = wedgeValue (chartFactors α F y E z) w := by
  have h1 : (fun i => ((0 : ℝ), w i)) = ContinuousLinearMap.inr ℝ ℝ (FaceSpace n k m) ∘ w := rfl
  have h2 : ∀ v : Fin (k + 1), (fderiv ℝ (masterPoint (n := n) (m := m) (Sum.inl v))
      (0, (boundaryCoord P y y, z))).comp (ContinuousLinearMap.inr ℝ ℝ _) =
        (horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) := fun v => by
    have h := (((contDiff_masterPoint (r := 1) (Sum.inl v)).differentiable one_ne_zero
      (0, (boundaryCoord P y y, z))).hasFDerivAt).comp (boundaryCoord P y y, z)
        (ContinuousLinearMap.inr ℝ ℝ (FaceSpace n k m)).hasFDerivAt
    refine h.unique (HasFDerivAt.congr_of_eventuallyEq (ContinuousLinearMap.hasFDerivAt
      ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k m))))
      (.of_forall fun x => ?_))
    simp [masterPoint]
  refine (wedgeForm_apply _ _).trans ?_
  rw [h1, ← wedgeValue_map_comp, chartFactors, ← wedgeValue_append_ones _ _ m]
  refine congrArg (wedgeValue · w) ?_
  simp only [FaceGraph.indexList, List.map_append, List.map_map, List.append_assoc]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => ?_) (congrArg₂ (· ++ ·) ?_ ?_)
  · refine Sigma.ext rfl (heq_of_eq ?_)
    have h3 : masterPoint (Sum.inl v) (0, (boundaryCoord P y y, z)) =
        horizontalLift n (boundaryCoord P y y) := by simp [masterPoint]
    rw [← h2 v, ← h3]
    rfl
  · refine List.eq_replicate_iff.2 ⟨by simp, fun f hf => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hf
    rfl
  · conv_rhs => rw [← List.map_get_finRange E, List.map_map]
    rfl

include hα in
/-- The integral over the relative positions in the chart at the point of collapse. -/
theorem setIntegral_edgeFactors {E : List (FacePoint k m × FacePoint k m)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')) {y : P.N}
    (hF : IsNearbyExtension P (P.incl y) W.propagator F) (v : Fin d → EuclideanSpace ℝ (Fin n)) :
    ∫ u in relativeDomain m, fibreContraction d relativeFrame (W.edgeFactors α E y u) v =
      SignType.sign (relativeLinear k m (collapseHeight P y y) (boundaryFrame P y y)
          (collapseDrift P y y)).det *
        ∫ z in relativeDomain m, wedgeValue (chartFactors α F y E z)
          (Fin.append (fun i => (boundaryFrame P y y (v i), 0)) fun i => (0, relativeFrame i)) := by
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := mem_extChartAt_source _
  obtain ⟨fr, hfr⟩ := exists_basis_eq_relativeFrame n k m
  have hval : ∀ u ∈ relativeDomain (n := n) (k' := k) m,
      fibreContraction d relativeFrame (W.edgeFactors α E y u) v =
        (relativeLinear k m (collapseHeight P y y) (boundaryFrame P y y)
          (collapseDrift P y y)).det * wedgeValue (chartFactors α F y E (collapseAction P y y u))
            (Fin.append (fun i => (boundaryFrame P y y (v i), 0)) fun i => (0, relativeFrame i)) :=
    fun u hu => tendsto_nhds_unique (tendsto_edgeFactors hα hE y hu v) (by
      rw [← hfr, ← product_edgeGraph (W := W) hα hE]
      have h := tendsto_collapseProduct (G := W.gaugeData) hy rfl hu.1 (W.edgeGraph hα hE)
        (F := fun _ => F) (fun _ => hF) (fun e => pointPosition_ne_of_mem_relativeDomain hu
          ((W.edgeGraph hα hE).edge_ne e)) v fr
      refine h.mono_right (le_of_eq (congrArg 𝓝 (congrArg (_ * ·)
        (congrArg _ (funext fun i => ?_)))))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp)
  rw [setIntegral_congr_fun isOpen_relativeDomain.measurableSet hval]
  refine setIntegral_comp_relativeAffine ?_ _ fun z => wedgeValue (chartFactors α F y E z)
    (Fin.append (fun i => (boundaryFrame P y y (v i), 0)) fun i => (0, relativeFrame i))
  have hT := (LinearEquiv.ofBijective (boundaryFrame P y y).toLinearMap
    (boundaryFrame_bijective hy)).isUnit_det'.ne_zero
  have hκ := inv_ne_zero (collapseHeight_pos hy).ne'
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hκ) hT

variable (α) in
/-- The factors in the chart after renumbering the bulk points of the edges. -/
theorem wedgeValue_chartFactors_map {η : P.PairForm n} {y : P.N}
    (hF : IsNearbyExtension P (P.incl y) η F) {E : List (FacePoint k m × FacePoint k m)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (σ : Equiv.Perm (Fin (k + 1))) {z : ConfigurationVector n k m}
    (hz : z ∈ relativeDomain (n := n) (k' := k) m) (v : Fin d → EuclideanSpace ℝ (Fin n)) :
    wedgeValue (chartFactors α F y (E.map (Prod.map (Sum.map σ id) (Sum.map σ id))) z)
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) =
      (fderiv ℝ (renumberPositions σ) z).det *
        wedgeValue (chartFactors α F y E (renumberPositions σ z))
          (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) := by
  obtain ⟨fr, hfr⟩ := exists_basis_eq_relativeFrame n k m
  set D := fderiv ℝ (renumberPositions σ) z
  have hp : boundaryCoord P y y ∈ boundaryCoordRange P y :=
    boundaryCoord_mem_range (mem_extChartAt_source _)
  have hl : chartFactors α F y (E.map (Prod.map (Sum.map σ id) (Sum.map σ id))) z =
      (chartFactors α F y E (renumberPositions σ z)).map
        (·.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap D)) := by
    simp only [chartFactors, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) rfl (List.map_congr_left fun e he => Sigma.ext rfl (heq_of_eq ?_))
    exact nearbyPull_renumberPositions hF hp hz (hE e he)
  have hv : ⇑((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap D) ∘
      Fin.append (fun i => (v i, (0 : ConfigurationVector n k m))) (fun i => (0, fr i)) =
      Fin.append (fun i => (v i, 0)) (LinearMap.inr ℝ _ _ ∘ D.toLinearMap ∘ fr) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hl, wedgeValue_map_comp, ← hfr, hv, ← wedgeForm_apply, ← wedgeForm_apply]
  exact apply_append_eq_det_mul _ _ _ fr D.toLinearMap

include hα in
/-- **Renumbering the bulk points** of a collapse by a permutation `p` multiplies the integral over
the relative positions by `sgn p ^ (n + 1)`. -/
theorem setIntegral_edgeFactors_map {E : List (FacePoint k m × FacePoint k m)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')) (y : P.N)
    (v : Fin d → EuclideanSpace ℝ (Fin n)) (p : Equiv.Perm (Fin (k + 1))) :
    ∫ u in relativeDomain m, fibreContraction d relativeFrame
        (W.edgeFactors α (E.map (Prod.map (Sum.map p id) (Sum.map p id))) y u) v =
      ((Equiv.Perm.sign p : ℤ) : ℝ) ^ (n + 1) *
        ∫ u in relativeDomain m, fibreContraction d relativeFrame (W.edgeFactors α E y u) v := by
  obtain ⟨F, hF⟩ := W.smooth_propagator.2 (P.incl y)
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul p a b hab ih =>
    have hmap : ∀ (p : Equiv.Perm (Fin (k + 1))) {E : List (FacePoint k m × FacePoint k m)},
        (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')) →
        ∀ e ∈ E.map (Prod.map (Sum.map p id) (Sum.map p id)),
          e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b') := fun p E hE e he => by
      obtain ⟨⟨x, x'⟩, he', rfl⟩ := List.mem_map.1 he
      refine ⟨(p.injective.sumMap Function.injective_id).ne (hE _ he').1, fun b b' h => ?_⟩
      have h' := (hE _ he').2
      rcases x with v | c <;> rcases x' with v' | c' <;> simp at h h'
    set E' := E.map (Prod.map (Sum.map p id) (Sum.map p id))
    have hE' := hmap p hE
    have hs : E.map (Prod.map (Sum.map (Equiv.swap a b * p) id) (Sum.map (Equiv.swap a b * p) id)) =
        E'.map (Prod.map (Sum.map (Equiv.swap a b) id) (Sum.map (Equiv.swap a b) id)) := by
      rw [List.map_map, Prod.map_comp_map, Sum.map_comp_map]
      rfl
    rw [hs, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Int.cast_mul, mul_pow,
      mul_assoc, ← ih, setIntegral_edgeFactors hα (hmap _ hE') hF,
      setIntegral_edgeFactors hα hE' hF,
      setIntegral_congr_fun isOpen_relativeDomain.measurableSet fun z hz =>
        wedgeValue_chartFactors_map α hF (fun e he => (hE' e he).1) _ hz _,
      mul_left_comm]
    refine congrArg _ ((setIntegral_renumberPositions_swap hab fun z =>
      wedgeValue (chartFactors α F y E' z) (Fin.append (fun i => (boundaryFrame P y y (v i), 0))
        fun i => (0, relativeFrame i))).trans ?_)
    simp [E']

end ResidualSpace

end FieldTheoryResults.BVBFV
