/-
Differentials of weights and products of factors in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightCoordinates

/-!
# Weights and products in straight coordinates

In straight coordinates a weight has as differential its covector pulled back by the differential
of the coordinates, and a product of factors pulled back is the product of the factors read there.

* `BVBFV.straightList`: the factors read in straight coordinates.
* `BVBFV.hasFDerivAt_eval_straight`: the differential of a weight.
* `BVBFV.wedgeValue_cons_straight`: a covector times the factors on a frame of the coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

variable (x₀ y₀) in
/-- The factors read in straight coordinates. -/
abbrev straightList (G : GaugeData n P.M P.N) (S : List (PointFactor n k m P.M P.N))
    (v : ConfigurationVector n k m) : List (HomForm (ConfigurationVector n k m)) :=
  S.map fun j => ⟨j.degree, straightValue P x₀ y₀ G v j⟩

/-- The differential of a bulk point at positive height. -/
theorem hasMFDerivAt_straightBulk {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) {i : Fin k} (hi : 0 < v.1 i 0) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
      (fun u => straightBulk P x₀ u i) v
      ((configurationPosition (Sum.inl i)).comp (straightTangent P x₀ y₀ v)) := by
  have hz := hv.1 i
  have hrange : range (𝓡∂ (n + 1)) ∈ 𝓝 (v.1 i) := by
    refine mem_interior_iff_mem_nhds.mp ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hi
  have hx : straightBulk P x₀ v i ∈
      (chartAt (EuclideanHalfSpace (n + 1)) (x₀ i)).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact (extChartAt (𝓡∂ (n + 1)) (x₀ i)).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓡∂ (n + 1)) (x := x₀ i) hz).hasMFDerivWithinAt.hasMFDerivAt hrange
  have e := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ (n + 1)) hx
  rw [show extChartAt (𝓡∂ (n + 1)) (x₀ i) (straightBulk P x₀ v i) = v.1 i from
    (extChartAt (𝓡∂ (n + 1)) (x₀ i)).right_inv hz] at e
  replace h1 := h1.congr_mfderiv e
  refine (h1.comp v (configurationPosition (n := n) (m := m) (Sum.inl i)).hasMFDerivAt).congr_mfderiv
    ?_
  ext w
  simp [straightTangent, configurationPosition_inl]
  rfl

/-- The differential of a boundary point. -/
theorem hasMFDerivAt_straightBoundary {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) (b : Fin m) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡 n)
      (fun u => straightBoundary P y₀ u b) v
      (((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (straightTangent P x₀ y₀ v)) := by
  have h1 := ((contMDiffAt_boundaryParam (P := P) (hv.2 b)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  refine (h1.comp v ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ
    (Fin k → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n)))).hasMFDerivAt
      ).congr_mfderiv ?_
  ext w
  simp [straightTangent]
  rfl

/-- **The differential of a weight in straight coordinates.** -/
theorem hasFDerivAt_eval_straight {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
    {φ : PointFunction k m P.M P.N} (hφ : φ.IsSmooth (n := n))
    {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀)
    (hpos : ∀ i, 0 < v.1 i 0) :
    ∃ L : ConfigurationVector n k m →L[ℝ] ℝ,
      HasFDerivAt (fun u => φ.eval G.incl (straightBulk P x₀ u) (straightBoundary P y₀ u)) L v ∧
      ∀ w, L w = φ.covector G (straightBulk P x₀ v) (straightBoundary P y₀ v)
        ![straightTangent P x₀ y₀ v w] := by
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hincl ▸ P.smooth_incl
  have hpt : ∀ p : Fin k ⊕ Fin m, HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
      (fun u => configurationPoint G.incl (straightBulk P x₀ u) (straightBoundary P y₀ u) p) v
      ((configurationPointDeriv G.incl (straightBoundary P y₀ v) p).comp
        (straightTangent P x₀ y₀ v)) := by
    rintro (i | b)
    · exact hasMFDerivAt_straightBulk hv (hpos i)
    · exact (HasMFDerivAt.comp (f := fun u => straightBoundary P y₀ u b) (g := G.incl) v
        ((hsm _).mdifferentiableAt (by simp)).hasMFDerivAt
        (hasMFDerivAt_straightBoundary hv b)).congr_mfderiv rfl
  have harg : ∀ i, ∃ L : ConfigurationVector n k m →L[ℝ] ℝ,
      HasFDerivAt (fun u => (φ.arg i).eval G.incl (straightBulk P x₀ u)
        (straightBoundary P y₀ u)) L v ∧
      ∀ w, L w = (φ.arg i).covector G (straightBulk P x₀ v) (straightBoundary P y₀ v)
        ![straightTangent P x₀ y₀ v w] := by
    intro i
    have hreg := hφ.arg i
    generalize φ.arg i = a at hreg ⊢
    rcases a with ⟨p, h⟩ | ⟨b, h⟩
    · have hh : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) h (configurationPoint G.incl
          (straightBulk P x₀ v) (straightBoundary P y₀ v) p) :=
        (hreg _).mdifferentiableAt (by simp)
      refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 (hh.hasMFDerivAt.comp v (hpt p)), fun w => ?_⟩
      refine (Manifold.differential_apply hh _).symm.trans ?_
      exact congrArg (Manifold.differential (𝓡∂ (n + 1)) h _) (funext fun l => by fin_cases l; rfl)
    · have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) h (straightBoundary P y₀ v b) :=
        (hreg _).mdifferentiableAt (by simp)
      refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.1
        (hh.hasMFDerivAt.comp v (hasMFDerivAt_straightBoundary hv b)), fun w => ?_⟩
      refine (Manifold.differential_apply hh _).symm.trans ?_
      exact congrArg (Manifold.differential (𝓡 n) h _) (funext fun l => by fin_cases l; rfl)
  choose L hL hLw using harg
  refine ⟨(fderiv ℝ φ.outer (φ.values G.incl (straightBulk P x₀ v)
    (straightBoundary P y₀ v))).comp (ContinuousLinearMap.pi L),
    ((hφ.outer.differentiable (by simp)) _).hasFDerivAt.comp v (hasFDerivAt_pi.2 hL), fun w => ?_⟩
  rw [PointFunction.covector, ContinuousAlternatingMap.sum_apply, ContinuousLinearMap.comp_apply,
    pi_eq_sum_univ' (ContinuousLinearMap.pi L w), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.pi_apply, hLw,
    smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- **A covector times the factors on a frame carried over from straight coordinates.** -/
theorem wedgeValue_cons_straight {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
    (S : List (PointFactor n k m P.M P.N)) {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) (α : ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ)
    {L : ConfigurationVector n k m →L[ℝ] ℝ} (hL : ∀ w, L w = α ![straightTangent P x₀ y₀ v w])
    {N : ℕ} (w : Fin N → ConfigurationVector n k m) :
    wedgeValue (⟨1, α⟩ :: S.map fun j =>
        (⟨j.degree, j.value G (straightBulk P x₀ v) (straightBoundary P y₀ v)⟩ :
          HomForm (ConfigurationVector n k m)))
        (⇑(straightTangent P x₀ y₀ v) ∘ w) =
      wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
        (0 : Fin 1) L⟩ :: straightList x₀ y₀ G S v) w := by
  rw [← wedgeValue_map_comp, List.map_cons, List.map_map]
  congr 1
  rw [List.cons.injEq]
  refine ⟨congrArg (Sigma.mk 1) (ContinuousAlternatingMap.ext fun z => ?_),
    List.map_congr_left fun j _ => congrArg (Sigma.mk j.degree) (straightValue_eq hincl hv j)⟩
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, hL]
  exact congrArg α (funext fun i => by fin_cases i; rfl)

end BVBFV
