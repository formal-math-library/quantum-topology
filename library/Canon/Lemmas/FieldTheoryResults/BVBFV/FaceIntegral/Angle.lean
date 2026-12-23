/-
Three points of the interval that come together.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalIntegral
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.CutOffExistence
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.Supplements.BVBFV.SphereFace
import Canon.Lemmas.Supplements.Manifold.SphereSlices
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.PointPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.Reversed
import Canon.Lemmas.FieldTheoryResults.BVBFV.FaceIntegral.Edge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Three points of the interval

The relative positions of three points of the interval are the directions in the plane, and the
differential of the angle has integral `2π` over them.

## Main definitions

* `FieldTheoryResults.BVBFV.angleForm`: the differential of the angle, times that of the first point.

## Main results

* `FieldTheoryResults.BVBFV.fibreIntegral_faceLimit_angleForm`: its integral over the fibre of the face.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Finset MeasureTheory Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV BulkFaceExample IntervalForms Supplements QuantisationTheory.BVBFV
open _root_.BVBFV.IntervalModel

/-- The differential of the angle in the plane. -/
def angleDifferential (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ _ 0
    ((u 0 ^ 2 + u 1 ^ 2)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0))

theorem angleDifferential_apply (u : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    angleDifferential u v = (u 0 ^ 2 + u 1 ^ 2)⁻¹ * (u 0 * v 0 1 - u 1 * v 0 0) := by
  simp [angleDifferential]

theorem integral_angleDifferential :
    Manifold.integral (𝓡 1) (sphereOrientation 1)
      (pullback (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) angleDifferential) =
      2 * Real.pi := by
  let J : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)
  have hm : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have he : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
    ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding
  have hα : ∀ (s : Bool) (y : EuclideanSpace ℝ (Fin 1)),
      angleDifferential
        ((bif s then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) + J y)
        (fun i => J (EuclideanSpace.single i 1)) = (bif s then 1 else -1) * (1 + y 0 ^ 2)⁻¹ := by
    intro s y
    rw [angleDifferential_apply]
    cases s <;> simp [J, mul_comm]
  refine (Supplements.integral_sphere_eq_sub (N := 1) (a := EuclideanSpace.single 0 1) (J := J)
    ?_ ?_ ?_).trans ?_
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (Module.Basis.det_self _)
    fin_cases i <;> simp [J]
  · intro s
    refine Eventually.of_forall fun y r hr c => ?_
    rw [hα, angleDifferential_apply]
    cases s <;> simp [J] <;> field_simp <;> ring
  · intro s
    simp only [hα]
    exact (hm.integrable_comp_emb he).2 integrable_inv_one_add_sq |>.const_mul _
  · have h1 := hα true
    have h2 := hα false
    simp only [cond_true, cond_false] at h1 h2
    simp only [h1, h2, integral_const_mul]
    have h3 : ∫ y : EuclideanSpace ℝ (Fin 1), (1 + y 0 ^ 2)⁻¹ = Real.pi :=
      (hm.integral_comp he fun r => (1 + r ^ 2)⁻¹).trans integral_univ_inv_one_add_sq
    rw [h3]
    ring

local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The differential of the coordinate of one of `k` points of the interval. -/
def pointDt {k : ℕ} (x : Fin k → unitInterval) (a : Fin k) :
    ConfigurationVector 0 k 0 [⋀^Fin 1]→L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from dt (x a)).compContinuousLinearMap
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The form `dφ ∧ dx₀` for three points of the interval, where `φ` is the angle of the vector
`(x₁ - x₀, x₂ - x₀)` of the plane. -/
def angleForm (x : Fin 3 → unitInterval) : HomForm (ConfigurationVector 0 3 0) :=
  let p := fun a => (x a : ℝ) - x 0
  let dp := fun a => pointDt x a - pointDt x 0
  ⟨1 + 1, wedgeAt ((p 1 ^ 2 + p 2 ^ 2)⁻¹ • (p 1 • dp 2 - p 2 • dp 1)) (pointDt x 0)⟩

section

variable {o : Orientation (𝓡∂ (0 + 1)) (interval ∅).M} {o' : Orientation (𝓡 0) (interval ∅).N}
  (h : o'.IsBoundary (interval ∅).incl o)

/-- The interval with any orientation. -/
abbrev orientedInterval : PolarisedManifold 0 where
  __ := interval ∅
  orientation := o
  boundaryOrientation := o'
  isBoundary := h

/-- The coordinate of a point. -/
private abbrev position (z : unitInterval) : ℝ := z

variable {h} in
/-- Points of the interval that come together move on straight lines. -/
private theorem eventually_collapsingPoints {z : (orientedInterval h).M}
    (hz : (𝓡∂ (0 + 1)).IsInteriorPoint z) (u : RelativePositions 0 1) (a : Fin (1 + 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
      position (collapsingPoints z t (0, u) a) = position z + t * relativePoints u a 0 ∧
      position (collapsingPoints z t (0, u) a) < 1 ∧
      ∀ (w : EuclideanSpace ℝ (Fin (0 + 1))) (v : RelativePositions 0 1),
        (show EuclideanSpace ℝ (Fin (0 + 1)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × RelativePositions 0 1) (𝓡∂ (0 + 1))
            (fun z' => collapsingPoints z t z' a) (0, u) (w, v)) 0 =
          w 0 + t * relativePoints v a 0 := by
  obtain ⟨h0, h1⟩ := IntervalPropagator.pos_and_lt_one_of_isInteriorPoint (s := ∅) hz
  have hφ : ∀ c : unitInterval, (c : ℝ) < 1 → extChartAt (𝓡∂ 1) c c 0 = c := fun c hc => by
    simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top hc, IccLeftChart]
  let g := fun t : ℝ => extChartAt (𝓡∂ (0 + 1)) z z + 0 + t • relativePoints u a
  have hg : ∀ t, g t 0 = position z + t * relativePoints u a 0 := fun t =>
    congrArg₂ (· + ·) ((add_zero _).trans (hφ z h1)) rfl
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t 0 ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [hg]
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_mem (by fun_prop) (isOpen_Ioo.mem_nhds ?_))
    simpa using ⟨h0, h1⟩
  filter_upwards [hI, nhdsWithin_le_nhds (eventually_hasMFDerivAt_collapsingPoints hz u a),
    self_mem_nhdsWithin] with t ht hd ht0
  have hc : position (collapsingPoints z t (0, u) a) = g t 0 :=
    (congrArg position (Manifold.unitPath_eq_extChartAt_symm h1 ht)).trans
      (Manifold.coe_unitPath (Set.Ioo_subset_Icc_self ht))
  refine ⟨ht0, hc.trans (hg t), hc ▸ ht.2, fun w v => ?_⟩
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin (0 + 1)) × RelativePositions 0 1 →L[ℝ]
    EuclideanSpace ℝ (Fin (0 + 1)) => L (w, v) 0) hd.mfderiv).trans ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin (0 + 1)) => v 0) (tangentCoordChange_left h1
    (hc ▸ ht.2 : position (collapsingPoints z t (0, u) a) < 1) _)).trans ?_
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (0 + 1)) => (w + t • v) 0) (relativePoint_apply a v)

variable {h} in
/-- **The integral over the fibre** of the differential of the angle, when the second and third
points have the relative positions `b` and `c`, in the order of the coordinates up to the sign `ε`.
-/
theorem fibreIntegral_faceLimit_angleForm {e : Fin (1 + 2) ⊕ Fin 0 ≃ Fin 3} {b c : Fin (1 + 2)}
    {ε : ℝ} (he : ∀ i, e (Sum.inl (![0, b, c] i)) = i)
    (hn : ∀ u : RelativePositions 0 1,
      relativePoints u b 0 ^ 2 + relativePoints u c 0 ^ 2 = u 0 ^ 2 + u 1 ^ 2)
    (hε : ∀ u v : RelativePositions 0 1, relativePoints u b 0 * relativePoints v c 0 -
      relativePoints u c 0 * relativePoints v b 0 = ε * (u 0 * v 1 - u 1 * v 0))
    {x : Fin (0 + 1) → (orientedInterval h).M} (hx : (𝓡∂ (0 + 1)).IsInteriorPoint (x 0))
    (y : Fin 0 → (orientedInterval h).N)
    (w : Fin ((0 + 1) * (0 + 1) + 0 * 0) → ConfigurationVector 0 (0 + 1) 0) :
    fibreIntegral (faceLimit e (fun x _ => angleForm x) x y w) =
      2 * Real.pi * ε * dt (x 0) fun i => (w i).1 0 := by
  set r : Fin 3 → Fin (1 + 2) := ![0, b, c]
  have hs : ∀ i : Fin 3, e.symm i = Sum.inl (r i) := fun i => by
    rw [Equiv.symm_apply_eq, he]
  set l : ℝ := dt (x 0) fun i => (w i).1 0
  have hval : ∀ (u : RelativePositions 0 1) (v : Fin 1 → RelativePositions 0 1),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), formValue (angleForm (facePoints e x t u))
        (Fin.append (fun i => faceVelocity e (x 0) t u (v i) (0 : ConfigurationVector 0 (0 + 1) 0))
          fun i => faceVelocity e (x 0) t u 0 (w i)) = ε * l * angleDifferential u v := by
    intro u v
    filter_upwards [eventually_all.2 fun a => eventually_collapsingPoints hx u a] with t ht
    have hP : ∀ a : Fin 3, facePoints e x t u a = collapsingPoints (x 0) t (0, u) (r a) :=
      fun a => by simp only [facePoints, hs, Sum.elim_inl]
    have hV : ∀ (a : Fin 3) (v : RelativePositions 0 1) (w : ConfigurationVector 0 (0 + 1) 0),
        (faceVelocity e (x 0) t u v w).1 a 0 = w.1 0 0 + t * relativePoints v (r a) 0 :=
      fun a v w => by
        simp only [faceVelocity, hs]
        exact (ht (r a)).2.2.2 (w.1 0) v
    have hdt : ∀ (a : Fin 3) (z : Fin 1 → ConfigurationVector 0 3 0),
        pointDt (facePoints e x t u) a z = (z 0).1 a 0 := fun a z => by
      have h1 : position (facePoints e x t u a) < 1 := by rw [hP]; exact (ht (r a)).2.2.1
      exact (dt_apply _ _).trans ((congrArg (· * _) (if_pos h1)).trans (one_mul _))
    have hl : l = (w 0).1 0 0 := by
      have h1 := (IntervalPropagator.pos_and_lt_one_of_isInteriorPoint (s := ∅) hx).2
      exact (dt_apply _ _).trans ((congrArg (· * _) (if_pos h1)).trans (one_mul _))
    have hr0 : ∀ u : RelativePositions 0 1, relativePoints u (r 0) 0 = 0 := fun u => rfl
    refine (dif_pos rfl).trans ((wedgeAt_append_of_forall _ _ _ _ fun i z i' hz => ?_).trans ?_)
    · rw [hdt, (congrArg z (Subsingleton.elim 0 i')).trans hz, hV, hr0, mul_zero, add_zero]
      rfl
    · have hpos : ∀ a : Fin 3, position (facePoints e x t u a) =
          position (x 0) + t * relativePoints u (r a) 0 := fun a =>
        (congrArg position (hP a)).trans (ht (r a)).2.1
      have hp : ∀ a : Fin 3, position (facePoints e x t u a) - position (facePoints e x t u 0) =
          t * relativePoints u (r a) 0 := fun a => by
        rw [hpos, hpos, hr0]
        ring
      have ht0 : t ≠ 0 := (ht 0).1.ne'
      have hinv : ((t * relativePoints u b 0) ^ 2 + (t * relativePoints u c 0) ^ 2)⁻¹ =
          (t ^ 2)⁻¹ * (u 0 ^ 2 + u 1 ^ 2)⁻¹ := by
        rw [← mul_inv, ← hn]
        ring
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, hdt, hV]
      rw [angleDifferential_apply, hl, hp 1, hp 2, show r 1 = b from rfl, show r 2 = c from rfl,
        hinv, mul_assoc ε, mul_left_comm ε, mul_left_comm ε, ← hε]
      simp only [hr0, Prod.fst_zero, Pi.zero_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, zero_add, sub_zero]
      field_simp
  rw [fibreIntegral_eq_mul (c := ε * l) (F' := angleDifferential) fun u => ?_]
  · refine (congrArg (_ * ·) integral_angleDifferential).trans ?_
    ring
  · exact formOfValues_eq ((ε * l) • angleDifferential (u : RelativePositions 0 1)) fun v =>
      (tendsto_const_nhds.congr' ((hval u v).mono fun t ht => ht.symm)).limUnder_eq.symm

/-- The form `dt` in a list. -/
abbrev dtList : List (TwoVertexThree.SomeForm (orientedInterval h)) :=
  [⟨1, dt⟩]

theorem isSmoothForm_of_mem_dtList : ∀ f ∈ dtList h, IsSmoothForm (𝓡∂ (0 + 1)) f.2 :=
  fun f hf => by
    obtain rfl := List.mem_singleton.1 hf
    exact isSmoothForm_dt

theorem productIntegral_dtList :
    TwoVertexThree.productIntegral (dtList h) = integral (𝓡∂ (0 + 1)) o dt :=
  congrArg (integral (𝓡∂ (0 + 1)) o) (funext fun _ =>
    ContinuousAlternatingMap.ext fun w => (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (0 + 1)))
      _ w).trans (wedgeValue_singleton_apply _ _))

/-- The integral of `dt` over one point of the interval. -/
theorem configurationIntegral_dt :
    (configurationIntegral (k := 0 + 1) (m := 0) (orientedInterval h).orientation
      (orientedInterval h).boundaryOrientation fun x _ w =>
        ((dt (x 0) fun i => (w i).1 0 : ℝ) : ℂ)) = (integral (𝓡∂ (0 + 1)) o dt : ℝ) := by
  obtain ⟨W⟩ := nonempty_residualSpace (orientedInterval h)
  have h1 := TwoVertexThree.configurationIntegral_oneListIntegrand (dtList h)
    (TwoVertexThree.isConfigurationIntegrable_oneListIntegrand (G := W.gaugeData) rfl
      W.smooth_propagator (isSmoothForm_of_mem_dtList h))
  rw [productIntegral_dtList] at h1
  refine Eq.trans ?_ h1
  exact congrArg _ (funext fun x => funext fun y => funext fun w =>
    congrArg Complex.ofReal (wedgeValue_singleton_apply _ _).symm)

/-- The integral of `dt` at both of two points of the interval. -/
theorem configurationIntegral_dt_dt :
    (configurationIntegral (k := 1 + 1) (m := 0) (orientedInterval h).orientation
      (orientedInterval h).boundaryOrientation fun x _ w =>
        ((wedgeAt (pointDt x 0) (pointDt x 1) w : ℝ) : ℂ)) =
      (TwoVertexThree.pairSign 0 * (integral (𝓡∂ (0 + 1)) o dt) ^ 2 : ℝ) := by
  obtain ⟨W⟩ := nonempty_residualSpace (orientedInterval h)
  have h1 := TwoVertexThree.configurationIntegral_pointPair (P := orientedInterval h)
    (G := W.gaugeData) (F := fun x _ w => ((wedgeAt (pointDt x 0) (pointDt x 1) w : ℝ) : ℂ)) rfl
    W.smooth_propagator (isSmoothForm_of_mem_dtList h) (isSmoothForm_of_mem_dtList h) 1
    fun x _ w => (congrArg Complex.ofReal (_root_.BVBFV.wedgeValue_pair (pointDt x 0) (pointDt x 1)
      rfl w)).symm.trans (one_mul _).symm
  rw [productIntegral_dtList] at h1
  refine h1.trans ?_
  push_cast
  ring

end

end FieldTheoryResults.BVBFV
