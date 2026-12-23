/-
The tangent planes of the unit sphere of `ℝ³`.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Topology.SphereVectorField
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent planes of the unit sphere

The tangent plane of the unit sphere of `ℝ³` at `v` is the orthogonal complement of `v`.  A
continuous family of linear forms on these planes vanishes on one of them: its gradient is a
tangent vector field.

## Main results

* `HigherBord.isSubmanifold_unitSphere`: the sphere is a surface.
* `HigherBord.mem_tangentSpace_unitSphere`: the tangent planes.
* `HigherBord.not_forall_tangent_form_ne_zero`: no family of nowhere vanishing forms on them.
-/

open Metric
open scoped ContDiff

namespace HigherBord

/-- The function `‖y‖² - 1` whose zero set is the unit sphere. -/
noncomputable def unitSphereEquation (y : EuclideanSpace ℝ (Fin 3)) : Fin 1 → ℝ :=
    fun _ => ‖y‖ ^ 2 - 1

/-- The derivative of the equation of the unit sphere. -/
theorem fderiv_unitSphereEquation_apply (x w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ unitSphereEquation x w = fun _ => 2 * inner ℝ x w := by
  have h : HasFDerivAt unitSphereEquation
      (ContinuousLinearMap.pi fun _ : Fin 1 => 2 • innerSL ℝ x) x :=
    hasFDerivAt_pi.2 fun _ => (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  rw [h.fderiv]
  funext i
  simp

/-- The unit sphere is cut out by `‖y‖² - 1`. -/
theorem isLocalEquation_unitSphere {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ sphere 0 1) :
    IsLocalEquation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v unitSphereEquation := by
  refine ⟨contDiff_pi.2 fun _ => (contDiff_norm_sq ℝ).sub contDiff_const,
    fun y => ⟨(y 0 / 2) • v, ?_⟩, Set.univ, isOpen_univ, Set.mem_univ v, ?_⟩
  · rw [fderiv_unitSphereEquation_apply]
    funext i
    rw [Fin.fin_one_eq_zero i, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 hv]
    ring
  · ext y
    simp only [Set.inter_univ, mem_sphere_zero_iff_norm, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simp [unitSphereEquation, h]
    · intro h
      have h0 : ‖y‖ ^ 2 - 1 = 0 := congrFun h 0
      nlinarith [norm_nonneg y]

/-- The unit sphere is a surface. -/
theorem isSubmanifold_unitSphere :
    IsSubmanifold 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun _ hv =>
  ⟨_, unitSphereEquation, by simp, isLocalEquation_unitSphere hv⟩

/-- The tangent plane of the unit sphere at `v` consists of the vectors orthogonal to `v`. -/
theorem mem_tangentSpace_unitSphere {v u : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ sphere 0 1) :
    u ∈ tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v ↔ inner ℝ v u = 0 := by
  rw [tangentSpace_eq_ker (isLocalEquation_unitSphere hv) hv, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_unitSphereEquation_apply]
  constructor
  · intro h
    have h0 : 2 * inner ℝ v u = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    simp [h]

/-- The vector `u - ⟪v, u⟫ v` is tangent to the unit sphere at `v`. -/
theorem sub_inner_smul_mem_tangentSpace {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ sphere 0 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u - inner ℝ v u • v ∈ tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v :=
  (mem_tangentSpace_unitSphere hv).2 (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 hv]
    ring)

/-- Linear forms on the tangent planes of the unit sphere that depend continuously on the point
and the vector vanish on some plane. -/
theorem not_forall_tangent_form_ne_zero
    (L : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ)
    (hL : Continuous fun q : {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 3) // p.2 ∈ tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (p.1 : EuclideanSpace ℝ (Fin 3))} => L q.1.1 ⟨q.1.2, q.2⟩) :
    ¬ ∀ v, ∃ u, L v u ≠ 0 := by
  intro hne
  let p : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) :=
    fun v => LinearMap.codRestrict _ (LinearMap.id -
      (innerₗ (EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))).smulRight
        (v : EuclideanSpace ℝ (Fin 3)))
      fun u => sub_inner_smul_mem_tangentSpace v.2 u
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun v =>
    ∑ j, L v (p v (b j)) • b j
  have hw : Continuous w := by
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    refine Continuous.smul (f := fun v => L v (p v (b j))) (g := fun _ => b j) ?_ continuous_const
    have hc : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (v, b j - inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (b j) •
          (v : EuclideanSpace ℝ (Fin 3))) := by fun_prop
    exact hL.comp (hc.subtype_mk fun v => sub_inner_smul_mem_tangentSpace v.2 _)
  have hwv : ∀ v x, inner ℝ x (w v) = L v (p v x) := fun v x => by
    calc inner ℝ x (w v) = ∑ j, L v (p v (b j)) * inner ℝ x (b j) := by
          simp [w, inner_sum, inner_smul_right]
      _ = L v (p v (∑ j, inner ℝ (b j) x • b j)) := by
          simp [map_sum, real_inner_comm x, mul_comm]
      _ = L v (p v x) := by rw [b.sum_repr' x]
  obtain ⟨v, hv⟩ := EuclideanSpace.exists_eq_zero_of_tangent_sphere hw fun v => by
    rw [hwv, show p v (v : EuclideanSpace ℝ (Fin 3)) = 0 from Subtype.ext ?_, map_zero]
    show (v : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (v : EuclideanSpace ℝ (Fin 3)) v • (v : EuclideanSpace ℝ (Fin 3)) = 0
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2]
    simp
  obtain ⟨u, hu⟩ := hne v
  refine hu ?_
  have h := hwv v (u : EuclideanSpace ℝ (Fin 3))
  have hu' : p v (u : EuclideanSpace ℝ (Fin 3)) = u := Subtype.ext <| by
    show (u : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (v : EuclideanSpace ℝ (Fin 3)) u • (v : EuclideanSpace ℝ (Fin 3)) = u
    rw [(mem_tangentSpace_unitSphere v.2).1 u.2]
    simp
  rw [hv, inner_zero_right, hu'] at h
  exact h.symm

end HigherBord
