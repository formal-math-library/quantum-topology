/-
The points of a collapse at the boundary in the charts at a nearby boundary point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Normalise
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Collapses read in a nearby chart

The collapse at `y` is defined in the charts at `y`.  In the chart at `incl y₀` its points leave
the point of `y` with velocities given by the change of charts at `y`.

## Main definitions

* `BVBFV.collapseChange P y₀ y`: the change of charts at the point of collapse.
* `BVBFV.collapseAction P y₀ y`: its action on relative positions.
* `BVBFV.collapseCoord`: the points of the collapse in the chart at `incl y₀`.

## Main results

* `BVBFV.eventually_collapse`: for small positive scales they lie in the charts.
* `BVBFV.exists_collapseDeriv`: their differentials.
* `BVBFV.tendsto_collapseCoord`: their velocities at scale zero.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ} {P : PolarisedManifold n}

variable (P) in
/-- The differential of the inclusion of the boundary, in the charts at the point. -/
def inclDeriv (y : P.N) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y

variable (P) in
/-- The velocity of a point of a collapse at `y` with given relative position. -/
def collapseLift (y : P.N) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 1) +
    (inclDeriv P y).comp (horizontalProj n)

variable (P) in
/-- The change from the chart at the point of collapse to the chart at `incl y₀`. -/
def collapseChange (y₀ y : P.N) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) (P.incl y₀) (P.incl y)

variable (P) in
/-- The normal velocity in the chart at `incl y₀` of the inward unit vector at `y`. -/
def collapseHeight (y₀ y : P.N) : ℝ :=
  collapseChange P y₀ y (EuclideanSpace.single 0 1) 0

variable (P) in
/-- The horizontal velocity in the chart at `incl y₀` of the inward unit vector at `y`. -/
def collapseDrift (y₀ y : P.N) : EuclideanSpace ℝ (Fin n) :=
  horizontalPart (collapseChange P y₀ y (EuclideanSpace.single 0 1))

variable (P) in
/-- The action of the change of charts on relative positions. -/
def collapseAction (y₀ y : P.N) : ConfigurationVector n k' m → ConfigurationVector n k' m :=
  relativeAffine (collapseHeight P y₀ y) (boundaryFrame P y₀ y) (collapseDrift P y₀ y)

variable {y₀ y : P.N}

theorem horizontalLift_boundaryFrame_self (v : EuclideanSpace ℝ (Fin n)) :
    horizontalLift n (boundaryFrame P y y v) = inclDeriv P y v :=
  (horizontalLift_boundaryFrame (mem_extChartAt_source _) v).trans
    (tangentCoordChange_self (mem_extChartAt_source _))

@[simp] theorem inclDeriv_apply_zero (v : EuclideanSpace ℝ (Fin n)) : inclDeriv P y v 0 = 0 := by
  rw [← horizontalLift_boundaryFrame_self, horizontalLift_apply_zero]

@[simp] theorem collapseLift_apply_zero (U : EuclideanSpace ℝ (Fin (n + 1))) :
    collapseLift P y U 0 = U 0 := by
  simp [collapseLift]

theorem extChartAt_incl_self_apply_zero (y : P.N) :
    extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl y) 0 = 0 := by
  rw [extChartAt_incl (mem_extChartAt_source _), horizontalLift_apply_zero]

variable (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source)

include hy

theorem collapseChange_inclDeriv (v : EuclideanSpace ℝ (Fin n)) :
    collapseChange P y₀ y (inclDeriv P y v) = horizontalLift n (boundaryFrame P y₀ y v) :=
  (horizontalLift_boundaryFrame hy v).symm

/-- A change of charts along the boundary keeps the inward side. -/
theorem collapseHeight_pos : 0 < collapseHeight P y₀ y := by
  set Qy := extChartAt (𝓡∂ (n + 1)) (P.incl y)
  set Q := extChartAt (𝓡∂ (n + 1)) (P.incl y₀)
  have hz : ∀ U : EuclideanSpace ℝ (Fin (n + 1)),
      collapseChange P y₀ y U 0 = U 0 * collapseHeight P y₀ y := fun U => by
    have h0 : collapseChange P y₀ y (horizontalLift n (horizontalPart U)) 0 = 0 :=
      Manifold.tangentCoordChange_apply_zero hy (isBoundaryPoint_incl P y)
        (horizontalLift_apply_zero _)
    conv_lhs => rw [← horizontalLift_add_vertical U, horizontalProj_eq_horizontalPart]
    simp [collapseHeight, h0]
  have hne : collapseHeight P y₀ y ≠ 0 := fun h0 => by
    have h1 := hz (tangentCoordChange (𝓡∂ (n + 1)) (P.incl y₀) (P.incl y) (P.incl y)
      (EuclideanSpace.single 0 1))
    rw [h0, mul_zero, collapseChange, tangentCoordChange_comp
      ⟨⟨hy, mem_extChartAt_source _⟩, hy⟩, tangentCoordChange_self hy] at h1
    simp at h1
  refine lt_of_le_of_ne ?_ (Ne.symm hne)
  have hφ : ∀ t : ℝ, 0 ≤ t →
      Qy (P.incl y) + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        range (𝓡∂ (n + 1)) := fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ _
    simp only [Qy, PiLp.add_apply, PiLp.smul_apply, extChartAt_incl_self_apply_zero]
    simpa using ht
  have h1 : HasDerivWithinAt (fun t : ℝ =>
      (Q ∘ Qy.symm) (Qy (P.incl y) + t • EuclideanSpace.single 0 1) 0)
      (collapseHeight P y₀ y) (Ici 0) 0 := by
    have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1)) (x := P.incl y)
      (y := P.incl y₀) (z := P.incl y) ⟨mem_extChartAt_source _, hy⟩
    have hl : HasDerivWithinAt (fun t : ℝ =>
        Qy (P.incl y) + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))))
        (EuclideanSpace.single 0 1) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))).const_add
          (Qy (P.incl y))).hasDerivWithinAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt).comp_hasDerivWithinAt 0
      (hd.comp_hasDerivWithinAt_of_eq 0 hl (fun t ht => hφ t ht) (by simp [Qy]))
  refine ge_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (h1.mono Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, sub_zero]
  refine div_nonneg (sub_nonneg.2 ?_) ht.le
  simp only [zero_smul, add_zero]
  rw [Function.comp_apply, Qy.left_inv (mem_extChartAt_source _), extChartAt_incl hy,
    horizontalLift_apply_zero]
  exact Manifold.zero_le_extChartAt_apply_zero _ _

/-- The change of charts on velocities of a collapse. -/
theorem collapseChange_collapseLift (U : EuclideanSpace ℝ (Fin (n + 1))) :
    collapseChange P y₀ y (collapseLift P y U) = collapseHeight P y₀ y •
      heightLinear (collapseHeight P y₀ y) (boundaryFrame P y₀ y) (collapseDrift P y₀ y) U := by
  have hκ := (collapseHeight_pos hy).ne'
  set κ := collapseHeight P y₀ y with hκd
  set q := collapseDrift P y₀ y with hqd
  have he : collapseChange P y₀ y (EuclideanSpace.single 0 1) =
      horizontalLift n q + κ • EuclideanSpace.single 0 1 := by
    conv_lhs => rw [← horizontalLift_add_vertical (collapseChange P y₀ y (EuclideanSpace.single 0 1)),
      horizontalProj_eq_horizontalPart]
    rfl
  simp only [collapseLift, heightLinear, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, horizontalProj_eq_horizontalPart, map_add,
    map_smul, smul_apply, collapseChange_inclDeriv hy, he]
  match_scalars <;> field_simp

omit hy

section Points

variable (G : GaugeData n P.M P.N) (y₀ y)

/-- A bulk point of a collapse at `y` in the chart at its point. -/
def bulkCoord (t : ℝ) (v : Fin (k' + 1)) (w : FaceSpace n k' m) : EuclideanSpace ℝ (Fin (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl (collapseBase y w.1)) +
    t • collapseLift P y (pointPosition (Sum.inl v) w.2)

/-- A point of a collapse at `y`. -/
def collapseMap (t : ℝ) : FacePoint k' m → FaceSpace n k' m → P.M :=
  FaceGraph.movingPoint (fun v w => (collapsePoints G y t w).1 v)
    (fun b w => (collapsePoints G y t w).2 b)

/-- A point of a collapse at `y` in the chart at `incl y₀`. -/
def collapseCoord (t : ℝ) (a : FacePoint k' m) (w : FaceSpace n k' m) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) (P.incl y₀) (collapseMap y G t a w)

variable {y₀ y G}

theorem collapseMap_inl (hincl : G.incl = P.incl) (t : ℝ) (v : Fin (k' + 1))
    (w : FaceSpace n k' m) : collapseMap y G t (Sum.inl v) w =
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).symm (bulkCoord y t v w) := by
  obtain ⟨incl, aPart, Res, deg, chi, chiDual, eta⟩ := G
  dsimp only at hincl
  subst hincl
  simp [collapseMap, FaceGraph.movingPoint, collapsePoints, collapseBulk, bulkCoord,
    collapseLift, pointPosition, inclDeriv]
  congr 5

theorem collapseMap_inr (t : ℝ) (b : Fin m) (w : FaceSpace n k' m) :
    collapseMap y G t (Sum.inr b) w = P.incl (collapseBase y (w.1 + t • w.2.2 b)) :=
  rfl

theorem collapseBase_zero : collapseBase y (0 : EuclideanSpace ℝ (Fin n)) = y := by
  simp [collapseBase]

theorem continuousAt_collapseBase :
    ContinuousAt (collapseBase y : EuclideanSpace ℝ (Fin n) → P.N) 0 := by
  unfold collapseBase
  refine ContinuousAt.comp' ?_ (continuousAt_const.add continuousAt_id)
  rw [add_zero]
  exact continuousAt_extChartAt_symm y

/-- The differential of a bulk point of a collapse in the chart at its point. -/
theorem hasFDerivAt_bulkCoord (t : ℝ) (v : Fin (k' + 1)) (u : ConfigurationVector n k' m) :
    HasFDerivAt (bulkCoord (P := P) y t v)
      ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (collapseLift P y).comp
          ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  have h := ((P.smooth_incl.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt).2
  have h1 : HasFDerivAt (writtenInExtChartAt (𝓡 n) (𝓡∂ (n + 1)) y P.incl) (inclDeriv P y)
      (extChartAt (𝓡 n) y y + (0 : EuclideanSpace ℝ (Fin n))) := by
    rw [add_zero]
    exact h.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  have hz : HasFDerivAt (fun h => extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl (collapseBase y h)))
      (inclDeriv P y) (0 : EuclideanSpace ℝ (Fin n)) :=
    (hasFDerivAt_comp_add_left (extChartAt (𝓡 n) y y)).2 h1
  have h2 : HasFDerivAt (fun w : FaceSpace n k' m =>
      extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl (collapseBase y w.1)))
      ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _))
      ((0 : EuclideanSpace ℝ (Fin n)), u) :=
    HasFDerivAt.comp (f := Prod.fst) (f' := ContinuousLinearMap.fst ℝ _ _)
      (g := fun h => extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl (collapseBase y h)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) hz hasFDerivAt_fst
  have h3 : HasFDerivAt (fun w : FaceSpace n k' m => pointPosition (Sum.inl v) w.2)
      ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((0 : EuclideanSpace ℝ (Fin n)), u) :=
    HasFDerivAt.comp (f := Prod.snd) (f' := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (ConfigurationVector n k' m))
      (g := pointPosition (Sum.inl v)) ((0 : EuclideanSpace ℝ (Fin n)), u)
      (hasFDerivAt_pointPosition _ _) hasFDerivAt_snd
  exact h2.add (((collapseLift P y).hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin n)), u)
    h3).const_smul t)

/-- The differential of a boundary point of a collapse in a nearby chart. -/
theorem hasFDerivAt_collapseCoord_inr (t : ℝ) (b : Fin m) (u : ConfigurationVector n k' m)
    (hs : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u),
      collapseMap y G t (Sum.inr b) w ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hπ : HasFDerivAt (boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm) D
      (extChartAt (𝓡 n) y y + t • u.2 b)) :
    HasFDerivAt (collapseCoord y₀ y G t (Sum.inr b))
      (((horizontalLift n).comp (D.comp (horizontalProj n))).comp
        ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) +
          t • (pointLinear (Sum.inr b)).comp (ContinuousLinearMap.snd ℝ _ _)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  let L : FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _ +
    t • (ContinuousLinearMap.proj b).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h0 : HasFDerivAt (fun w : FaceSpace n k' m => w.1 + t • w.2.2 b) L
      ((0 : EuclideanSpace ℝ (Fin n)), u) := L.hasFDerivAt
  have h1 : HasFDerivAt (fun w : FaceSpace n k' m => extChartAt (𝓡 n) y y + (w.1 + t • w.2.2 b)) L
      ((0 : EuclideanSpace ℝ (Fin n)), u) := h0.const_add _
  have hπ' : HasFDerivAt (boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm) D
      (extChartAt (𝓡 n) y y + ((0 : EuclideanSpace ℝ (Fin n)) + t • u.2 b)) := by
    rw [zero_add]; exact hπ
  have h2 : HasFDerivAt ((boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm) ∘
      fun w : FaceSpace n k' m => extChartAt (𝓡 n) y y + (w.1 + t • w.2.2 b)) (D.comp L)
      ((0 : EuclideanSpace ℝ (Fin n)), u) :=
    HasFDerivAt.comp (g := boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm)
      ((0 : EuclideanSpace ℝ (Fin n)), u) hπ' h1
  refine (((horizontalLift n).hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin n)), u)
    h2).congr_of_eventuallyEq (hs.mono fun w hw => ?_)).congr_fderiv ?_
  · exact extChartAt_incl hw
  · refine ContinuousLinearMap.ext fun w => ?_
    simp [L, pointLinear, -horizontalProj_eq_horizontalPart, horizontalProj_eq_horizontalPart
      (horizontalLift n _)]

variable (hincl : G.incl = P.incl)

include hincl hy

/-- For small positive scales the points of a collapse near relative positions off the boundary
lie in both charts. -/
theorem eventually_collapse {u : ConfigurationVector n k' m} (hu : ∀ v, 0 < u.1 v 0) :
    ∀ᶠ x in 𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, (0, u)),
      (∀ a, collapseMap y G x.1 a x.2 ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) ∧
      ∀ v, bulkCoord y x.1 v x.2 ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).target ∧
        0 < bulkCoord y x.1 v x.2 0 := by
  set Qy := extChartAt (𝓡∂ (n + 1)) (P.incl y)
  set S : Set (ℝ × FaceSpace n k' m) := {x | 0 < x.1}
  have hsrc : (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source ∈ 𝓝 (P.incl y) :=
    extChartAt_source_mem_nhds' hy
  have hic : ContinuousAt (fun h => P.incl (collapseBase y h)) (0 : EuclideanSpace ℝ (Fin n)) :=
    P.smooth_incl.continuous.continuousAt.comp continuousAt_collapseBase
  have hbd : ∀ b : Fin m, ∀ᶠ x in 𝓝[S] ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u)),
      collapseMap y G x.1 (Sum.inr b) x.2 ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source := by
    intro b
    have h1 : Tendsto (fun x : ℝ × FaceSpace n k' m => x.2.1 + x.1 • x.2.2.2 b)
        (𝓝 (0, (0, u))) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 := (hic.tendsto.comp h1).mono_left (nhdsWithin_le_nhds (s := S))
    rw [collapseBase_zero] at h2
    exact h2.eventually hsrc
  have hblk : ∀ v : Fin (k' + 1), ∀ᶠ x in 𝓝[S] ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u)),
      collapseMap y G x.1 (Sum.inl v) x.2 ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source ∧
      bulkCoord y x.1 v x.2 ∈ Qy.target ∧ 0 < bulkCoord y x.1 v x.2 0 := by
    intro v
    have hQ : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), P.incl (collapseBase y h) ∈ Qy.source := by
      refine hic.preimage_mem_nhds ?_
      rw [collapseBase_zero]
      exact extChartAt_source_mem_nhds _
    have hA : Tendsto (fun x : ℝ × FaceSpace n k' m => Qy (P.incl (collapseBase y x.2.1)))
        (𝓝 (0, (0, u))) (𝓝 (Qy (P.incl y))) := by
      have h3 : ContinuousAt (fun h => Qy (P.incl (collapseBase y h)))
          (0 : EuclideanSpace ℝ (Fin n)) := by
        refine ContinuousAt.comp' ?_ hic
        rw [collapseBase_zero]
        exact continuousAt_extChartAt _
      have h4 := h3.tendsto
      rw [collapseBase_zero] at h4
      exact h4.comp (Continuous.tendsto' (continuous_fst.comp continuous_snd) _ _ rfl)
    have hB : Tendsto (fun x : ℝ × FaceSpace n k' m =>
        x.1 • collapseLift P y (pointPosition (Sum.inl v) x.2.2)) (𝓝 (0, (0, u))) (𝓝 0) :=
      Continuous.tendsto' (continuous_fst.smul ((collapseLift P y).continuous.comp
        ((contDiff_pointPosition (r := 0) _).continuous.comp
          (continuous_snd.comp continuous_snd)))) _ _ (zero_smul ℝ _)
    have hlim : Tendsto (fun x : ℝ × FaceSpace n k' m => bulkCoord y x.1 v x.2)
        (𝓝[S] (0, (0, u))) (𝓝 (Qy (P.incl y))) := by
      have h := (hA.add hB).mono_left (nhdsWithin_le_nhds (s := S))
      rw [add_zero] at h
      exact h
    have hpv : ∀ᶠ x in 𝓝 ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u)),
        0 < pointPosition (Sum.inl v) x.2.2 0 := by
      have hc : Continuous fun x : ℝ × FaceSpace n k' m =>
          pointPosition (Sum.inl v) x.2.2 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
          ((contDiff_pointPosition (r := 0) _).continuous.comp
            (continuous_snd.comp continuous_snd))
      refine (hc.tendsto _).eventually (eventually_gt_nhds ?_)
      obtain rfl | ⟨w, rfl⟩ := v.eq_zero_or_eq_succ
      · simp [pointPosition, boundaryRelative]
      · exact hu w
    have hq : ∀ᶠ x in 𝓝 ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u)),
        P.incl (collapseBase y x.2.1) ∈ Qy.source :=
      ((continuous_fst.comp continuous_snd).tendsto ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u))
        ).eventually hQ
    have hpos : ∀ᶠ x in 𝓝[S] ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u)),
        0 < bulkCoord y x.1 v x.2 0 := by
      filter_upwards [nhdsWithin_le_nhds hpv, nhdsWithin_le_nhds hq, self_mem_nhdsWithin]
        with x h1 h2 (h3 : 0 < x.1)
      simp only [bulkCoord, PiLp.add_apply, PiLp.smul_apply, collapseLift_apply_zero,
        extChartAt_incl h2, horizontalLift_apply_zero, zero_add, smul_eq_mul]
      exact mul_pos h3 h1
    have hlimr : Tendsto (fun x : ℝ × FaceSpace n k' m => bulkCoord y x.1 v x.2)
        (𝓝[S] (0, (0, u))) (𝓝[range (𝓡∂ (n + 1))] Qy (P.incl y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlim, hpos.mono fun x hx => ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hx.le
    have hsym : Tendsto (fun x : ℝ × FaceSpace n k' m => Qy.symm (bulkCoord y x.1 v x.2))
        (𝓝[S] (0, (0, u))) (𝓝 (P.incl y)) := by
      have hc : ContinuousWithinAt Qy.symm (range (𝓡∂ (n + 1))) (Qy (P.incl y)) :=
        (continuousOn_extChartAt_symm (P.incl y) _ (mem_extChartAt_target _)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin _)
      have := hc.tendsto.comp hlimr
      rwa [Qy.left_inv (mem_extChartAt_source _)] at this
    filter_upwards [hsym.eventually hsrc, hlimr.eventually (extChartAt_target_mem_nhdsWithin _),
      hpos] with x h1 h2 h3
    exact ⟨by rw [collapseMap_inl hincl]; exact h1, h2, h3⟩
  filter_upwards [eventually_all.2 hblk, eventually_all.2 hbd] with x h1 h2
  exact ⟨fun a => match a with
    | Sum.inl v => (h1 v).1
    | Sum.inr b => h2 b, fun v => (h1 v).2⟩

omit hincl hy

/-- The boundary coordinates in the chart at a point. -/
theorem contDiffAt_boundaryCoord_symm
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    ContDiffAt ℝ ∞ (boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm) (extChartAt (𝓡 n) y y) ∧
      fderiv ℝ (boundaryCoord P y₀ ∘ (extChartAt (𝓡 n) y).symm) (extChartAt (𝓡 n) y y) =
        boundaryFrame P y₀ y := by
  refine ⟨?_, ?_⟩
  · have h := (contMDiffAt_iff.1 (contMDiffAt_boundaryCoord hy)).2
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  · rw [boundaryFrame, ((contMDiffAt_boundaryCoord hy).mdifferentiableAt (by simp)).mfderiv]
    simp [extChartAt, chartAt_self_eq]

include hincl hy

/-- **The differentials of the points of a collapse**, for small positive scales. -/
theorem exists_collapseDeriv {u : ConfigurationVector n k' m} (hu : ∀ v, 0 < u.1 v 0) :
    ∃ A : FacePoint k' m → ℝ →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ a, Tendsto (A a) (𝓝[>] 0) (𝓝 (A a 0))) ∧
      (∀ v, A (Sum.inl v) 0 = collapseChange P y₀ y) ∧
      (∀ b x, A (Sum.inr b) 0 x = horizontalLift n (boundaryFrame P y₀ y (horizontalPart x))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ v, HasFDerivAt (collapseCoord y₀ y G t (Sum.inl v))
          ((A (Sum.inl v) t).comp ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) +
            t • (collapseLift P y).comp
              ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _))))
          ((0 : EuclideanSpace ℝ (Fin n)), u)) ∧
        ∀ b, HasFDerivAt (collapseCoord y₀ y G t (Sum.inr b))
          ((A (Sum.inr b) t).comp
            ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) +
              t • (pointLinear (Sum.inr b)).comp (ContinuousLinearMap.snd ℝ _ _)))
          ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  set Qy := extChartAt (𝓡∂ (n + 1)) (P.incl y)
  set Q := extChartAt (𝓡∂ (n + 1)) (P.incl y₀)
  set e := extChartAt (𝓡 n) y
  obtain ⟨hπ, hπd⟩ := contDiffAt_boundaryCoord_symm hy
  let π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := boundaryCoord P y₀ ∘ e.symm
  let A : FacePoint k' m → ℝ →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun a t => match a with
    | Sum.inl v => tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) (P.incl y₀)
        (Qy.symm (bulkCoord y t v ((0 : EuclideanSpace ℝ (Fin n)), u)))
    | Sum.inr b => (horizontalLift n).comp ((fderiv ℝ π (e y + t • u.2 b)).comp (horizontalProj n))
  have hA0 : ∀ v, A (Sum.inl v) 0 = collapseChange P y₀ y := fun v => by
    show tangentCoordChange (𝓡∂ (n + 1)) _ _ (Qy.symm _) = _
    rw [bulkCoord, collapseBase_zero, zero_smul, add_zero, Qy.left_inv (mem_extChartAt_source _)]
    rfl
  have hev := eventually_collapse (y₀ := y₀) (G := G) hy hincl hu
  have hline : Tendsto (fun t : ℝ => (t, ((0 : EuclideanSpace ℝ (Fin n)), u))) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, (0, u))) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  refine ⟨A, ?_, hA0, fun b x => ?_, ?_⟩
  · rintro (v | b)
    · have hc : ContinuousAt (tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) (P.incl y₀))
          (P.incl y) :=
        (continuousOn_tangentCoordChange (I := 𝓡∂ (n + 1)) (P.incl y) (P.incl y₀)).continuousAt
          (inter_mem (extChartAt_source_mem_nhds _) (extChartAt_source_mem_nhds' hy))
      have hB : Tendsto (fun t : ℝ => bulkCoord y t v ((0 : EuclideanSpace ℝ (Fin n)), u))
          (𝓝[>] 0) (𝓝[Qy.target] Qy (P.incl y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, (hline.eventually hev).mono fun t h => (h.2 v).1⟩
        refine Tendsto.mono_left (Continuous.tendsto' ?_ 0 _ ?_) nhdsWithin_le_nhds
        · exact continuous_const.add (continuous_id.smul continuous_const)
        · simp [bulkCoord, collapseBase_zero, Qy]
      have h1 := ((continuousOn_extChartAt_symm (P.incl y) _
        (mem_extChartAt_target _)).tendsto.comp hB)
      rw [Qy.left_inv (mem_extChartAt_source _)] at h1
      rw [hA0 v]
      exact hc.tendsto.comp h1
    · have hc : ContinuousAt (fun z => (horizontalLift n).comp
          ((fderiv ℝ π z).comp (horizontalProj n))) (e y) :=
        continuousAt_const.clm_comp
          ((hπ.continuousAt_fderiv (by simp)).clm_comp continuousAt_const)
      have hl : Tendsto (fun t : ℝ => e y + t • u.2 b) (𝓝[>] 0) (𝓝 (e y)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      show Tendsto (fun t : ℝ => (horizontalLift n).comp
        ((fderiv ℝ π (e y + t • u.2 b)).comp (horizontalProj n))) _
          (𝓝 ((horizontalLift n).comp ((fderiv ℝ π (e y + (0 : ℝ) • u.2 b)).comp (horizontalProj n))))
      rw [zero_smul, add_zero]
      exact hc.tendsto.comp hl
  · show horizontalLift n (fderiv ℝ π (e y + (0 : ℝ) • u.2 b) (horizontalProj n x)) = _
    rw [zero_smul, add_zero, hπd, horizontalProj_eq_horizontalPart]
  · have hπt : ∀ b : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        HasFDerivAt π (fderiv ℝ π (e y + t • u.2 b)) (e y + t • u.2 b) := fun b => by
      have hl : Tendsto (fun t : ℝ => e y + t • u.2 b) (𝓝[>] 0) (𝓝 (e y)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact (hl.eventually ((hπ.of_le (m := 1) (by simp)).eventually (by simp))).mono
        fun t ht => (ht.differentiableAt one_ne_zero).hasFDerivAt
    filter_upwards [hline.eventually (hev.and self_mem_nhdsWithin),
      hline.eventually ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen
        (isOpen_lt continuous_const continuous_fst)).2 hev), eventually_all.2 hπt] with t ht htn htπ
    have hnear : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u),
        (∀ a, collapseMap y G t a w ∈ Q.source) ∧
          ∀ v, bulkCoord y t v w ∈ Qy.target ∧ 0 < bulkCoord y t v w 0 :=
      (Continuous.tendsto' (continuous_const.prodMk continuous_id)
        ((0 : EuclideanSpace ℝ (Fin n)), u) (t, ((0 : EuclideanSpace ℝ (Fin n)), u)) rfl).eventually
          htn
    refine ⟨fun v => ?_, fun b => ?_⟩
    · obtain ⟨htar, hpos⟩ := ht.1.2 v
      have hC := hasFDerivAt_bulkCoord (P := P) (y := y) t v u
      set z := Qy.symm (bulkCoord y t v ((0 : EuclideanSpace ℝ (Fin n)), u))
      have hzs : z ∈ Q.source := by
        have := ht.1.1 (Sum.inl v)
        rwa [collapseMap_inl hincl] at this
      have hH := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1)) (x := P.incl y)
        (y := P.incl y₀) (z := z) ⟨Qy.map_target htar, hzs⟩
      rw [Qy.right_inv htar] at hH
      have hr : range (𝓡∂ (n + 1)) ∈ 𝓝 (bulkCoord y t v ((0 : EuclideanSpace ℝ (Fin n)), u)) := by
        rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      refine ((hH.hasFDerivAt hr).comp _ hC).congr_of_eventuallyEq (.of_forall fun w => ?_)
      rw [collapseCoord, collapseMap_inl hincl]
      rfl
    · exact hasFDerivAt_collapseCoord_inr t b u (hnear.mono fun w hw => hw.1 (Sum.inr b)) (htπ b)

/-- **The velocities at scale zero of the points of a collapse.** -/
theorem tendsto_collapseCoord {u : ConfigurationVector n k' m} (hu : ∀ v, 0 < u.1 v 0)
    (a : FacePoint k' m) :
    Tendsto (fun t : ℝ => t⁻¹ • (collapseCoord y₀ y G t a ((0 : EuclideanSpace ℝ (Fin n)), u) -
        horizontalLift n (boundaryCoord P y₀ y))) (𝓝[>] 0)
      (𝓝 (collapseHeight P y₀ y • heightLinear (collapseHeight P y₀ y) (boundaryFrame P y₀ y)
        (collapseDrift P y₀ y) (pointPosition a u))) := by
  set Qy := extChartAt (𝓡∂ (n + 1)) (P.incl y)
  set Q := extChartAt (𝓡∂ (n + 1)) (P.incl y₀)
  have h0 : horizontalLift n (boundaryCoord P y₀ y) = Q (P.incl y) := (extChartAt_incl hy).symm
  rcases a with v | b
  · rw [← collapseChange_collapseLift hy, h0]
    set U := pointPosition (Sum.inl v) u
    have hU : 0 ≤ U 0 := by
      obtain rfl | ⟨w, rfl⟩ := v.eq_zero_or_eq_succ
      · simp [U, pointPosition, boundaryRelative]
      · exact (hu w).le
    have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1)) (x := P.incl y)
      (y := P.incl y₀) (z := P.incl y) ⟨mem_extChartAt_source _, hy⟩
    have hl : HasDerivWithinAt (fun t : ℝ => Qy (P.incl y) + t • collapseLift P y U)
        (collapseLift P y U) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (collapseLift P y U)).const_add
        (Qy (P.incl y))).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun t : ℝ => Q (Qy.symm (Qy (P.incl y) + t • collapseLift P y U)))
        (collapseChange P y₀ y (collapseLift P y U)) (Ici 0) 0 := by
      refine hd.comp_hasDerivWithinAt_of_eq 0 hl (fun t (ht : 0 ≤ t) => ?_) (by simp [Qy])
      rw [range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) ≤ _
      simp only [Qy, PiLp.add_apply, PiLp.smul_apply, extChartAt_incl_self_apply_zero,
        collapseLift_apply_zero, zero_add, smul_eq_mul]
      exact mul_nonneg ht hU
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (h1.mono Ioi_subset_Ici_self)
    refine h2.congr' (.of_forall fun t => ?_)
    simp only [slope_def_module, sub_zero, zero_smul, add_zero,
      Qy.left_inv (mem_extChartAt_source _)]
    rw [collapseCoord, collapseMap_inl hincl]
    rw [bulkCoord, collapseBase_zero]
  · obtain ⟨hπ, hπd⟩ := contDiffAt_boundaryCoord_symm hy
    set e := extChartAt (𝓡 n) y
    have hl : HasDerivAt (fun t : ℝ => e y + t • u.2 b) (u.2 b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u.2 b)).const_add (e y)
    have h1 := (horizontalLift n).hasFDerivAt.comp_hasDerivAt 0
      ((hπ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
    rw [hπd] at h1
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) self_notMem_Ioi).1
      h1.hasDerivWithinAt
    have hval : collapseHeight P y₀ y • heightLinear (collapseHeight P y₀ y)
        (boundaryFrame P y₀ y) (collapseDrift P y₀ y) (horizontalLift n (u.2 b)) =
        horizontalLift n (boundaryFrame P y₀ y (u.2 b)) := by
      simp [heightLinear, smul_smul, (collapseHeight_pos hy).ne']
    rw [show pointPosition (Sum.inr b) u = horizontalLift n (u.2 b) from rfl, hval]
    have hline : Tendsto (fun t : ℝ => (t, ((0 : EuclideanSpace ℝ (Fin n)), u))) (𝓝[>] 0)
        (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, (0, u))) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
        nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
    refine h2.congr' ((hline.eventually (eventually_collapse (y₀ := y₀) (G := G) hy hincl hu)).mono
      fun t ht => ?_)
    simp only [slope_def_module, Function.comp_apply, sub_zero, zero_smul, add_zero]
    have hs : P.incl (collapseBase y ((0 : EuclideanSpace ℝ (Fin n)) + t • u.2 b)) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source := ht.1 (Sum.inr b)
    rw [collapseCoord, collapseMap_inr, extChartAt_incl hs, zero_add,
      e.left_inv (mem_extChartAt_source _)]
    rfl

end Points

end BVBFV
