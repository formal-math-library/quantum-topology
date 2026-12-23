/-
Tests for holonomy perturbations, the variation of a function of connections and critical
points.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# Tests for holonomy perturbations and critical points

* The variation: on an open subset of the sphere the 2-form that represents the derivative of a
  function of connections is unique, so the choice made in `variation` does not matter; a constant
  function has variation zero; the linear function `B ↦ ∫ ∑ₐ ⟨c u_a, B_a⟩` on the connections over
  the whole sphere has the left-invariant 2-form `c u_a` as its variation.
* Critical points: without perturbation they are the flat connections, so the zero connection and
  the Maurer-Cartan form are critical and `θ / 2` is not; for the linear perturbation with
  `c = 1/2` the connection `θ / 2`, of curvature `-u_a / 2`, is critical, and the zero connection
  is not.
* Cylinder functions: the value at the zero connection is `h(1, …, 1) ∫ μ`; for the real part of
  one holonomy around the great circle, the value at `c θ` is `cos(2πc) ∫ μ`.
* A cylinder function on `V` depends only on the restriction of the connection to `V`.
-/

namespace SingularInstanton

namespace PerturbationSanity

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric MeasureTheory

/-! ### The variation of a function of connections -/

/-- On an open subset `V = U ∩ S³` of the sphere, the 2-form that represents the derivative of a
function of connections is unique. -/
theorem isVariation_unique {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {f : Form → ℝ} {B ν ν' : Form} (h : IsVariation V f B ν) (h' : IsVariation V f B ν') :
    ν = ν' :=
  form_eq_of_forall_sphere_integral_eq hU hV h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1
    fun b hb1 hb2 hb3 => (h.2.2.2 b hb1 hb2 hb3).unique (h'.2.2.2 b hb1 hb2 hb3)

/-- On an open subset of the sphere, the variation is the 2-form of any representation of the
derivative: the choice in its definition does not matter. -/
theorem variation_eq {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : Form → ℝ}
    {B ν : Form} (h : IsVariation V f B ν) : variation V f B = ν := by
  have hex : ∃ ν, IsVariation V f B ν := ⟨ν, h⟩
  rw [variation, dif_pos hex]
  exact isVariation_unique hU hV (Classical.choose_spec hex) h

/-- The zero 2-form represents the derivative of a constant function of connections. -/
theorem isVariation_const (V : Set ℍ[ℝ]) (c : ℝ) (B : Form) :
    IsVariation V (fun _ => c) B 0 := by
  refine ⟨fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl, fun b _ _ _ => ?_⟩
  have h0 : (sphereIntegral fun x => ∑ a, ⟪(0 : Form) a x, b a x⟫) = 0 := by
    simp [sphereIntegral]
  rw [h0]
  exact hasDerivAt_const (0 : ℝ) c

/-- A constant function of connections has variation zero. -/
theorem variation_const {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (c : ℝ)
    (B : Form) : variation V (fun _ => c) B = 0 :=
  variation_eq hU hV (isVariation_const V c B)

/-- The left-invariant 2-form with components `c u_a` on the sphere represents the derivative of
the linear function `B ↦ ∫ ∑ₐ ⟨c u_a, B_a⟩` of connections over the whole sphere. -/
theorem isVariation_linear (c : ℝ) {B : Form} (hB : ∀ a, ContinuousOn (B a) (sphere 0 1)) :
    IsVariation (sphere 0 1) (fun B => sphereIntegral fun x => ∑ a, ⟪c • imUnit a, B a x⟫) B
      (fun a x => if ‖x‖ = 1 then c • imUnit a else 0) := by
  refine ⟨fun a => ?_, fun a x => ?_, fun a x hx => ?_, fun b hb _ _ => ?_⟩
  · refine (contDiffOn_const (c := c • imUnit a)).congr fun x hx => ?_
    exact if_pos (mem_sphere_zero_iff_norm.1 hx)
  · show (if ‖x‖ = 1 then c • imUnit a else 0 : ℍ[ℝ]).re = 0
    split_ifs
    · rw [Quaternion.re_smul, re_imUnit, smul_zero]
    · rfl
  · exact if_neg fun h => hx (mem_sphere_zero_iff_norm.2 h)
  · have hcB : ContinuousOn (fun x => ∑ a, ⟪c • imUnit a, B a x⟫) (sphere 0 1) :=
      continuousOn_finsetSum _ fun a _ => continuousOn_const.inner (hB a)
    have hcb : ContinuousOn (fun x => ∑ a, ⟪c • imUnit a, b a x⟫) (sphere 0 1) :=
      continuousOn_finsetSum _ fun a _ =>
        continuousOn_const.inner ((hb a).continuousOn (le_refl _))
    have hs : ∀ s : ℝ, (sphereIntegral fun x => ∑ a, ⟪c • imUnit a, (B + s • b) a x⟫) =
        (sphereIntegral fun x => ∑ a, ⟪c • imUnit a, B a x⟫) +
          s * sphereIntegral fun x => ∑ a, ⟪c • imUnit a, b a x⟫ := by
      intro s
      simp only [sphereIntegral]
      rw [← integral_const_mul, ← integral_add (integrable_comp_toQuaternion hcB)
        ((integrable_comp_toQuaternion hcb).const_mul s)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show ∑ a, ⟪c • imUnit a, B a (toQuaternion p) + s • b a (toQuaternion p)⟫ = _
      simp only [inner_add_right, inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum]
    have he : (sphereIntegral fun x => ∑ a, ⟪(if ‖x‖ = 1 then c • imUnit a else 0), b a x⟫) =
        sphereIntegral fun x => ∑ a, ⟪c • imUnit a, b a x⟫ := by
      simp only [sphereIntegral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show ∑ a, ⟪(if ‖toQuaternion p‖ = 1 then c • imUnit a else 0), b a (toQuaternion p)⟫ = _
      simp only [mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p), if_true]
    rw [he]
    simp only [hs]
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
      (sphereIntegral fun x => ∑ a, ⟪c • imUnit a, b a x⟫)).const_add
      (sphereIntegral fun x => ∑ a, ⟪c • imUnit a, B a x⟫)
    simpa using h1

/-- The variation of the linear function `B ↦ ∫ ∑ₐ ⟨c u_a, B_a⟩` on the sphere is the
left-invariant 2-form with components `c u_a`. -/
theorem variation_linear (c : ℝ) {B : Form} (hB : ∀ a, ContinuousOn (B a) (sphere 0 1)) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    variation (sphere 0 1) (fun B => sphereIntegral fun x => ∑ a, ⟪c • imUnit a, B a x⟫) B a x =
      c • imUnit a := by
  rw [variation_eq isOpen_univ (Set.univ_inter _).symm (isVariation_linear c hB)]
  exact if_pos hx

/-! ### Critical points -/

/-- Without perturbation the critical points on an open subset of the sphere are the flat
connections. -/
theorem isCriticalPoint_zero_iff {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (B : Form) : IsCriticalPoint V (fun _ => 0) B ↔ ∀ a, ∀ x ∈ V, curvatureForm B a x = 0 := by
  simp only [IsCriticalPoint, variation_const hU hV 0 B, Pi.zero_apply, add_zero]

/-- The zero connection is a critical point of the unperturbed functional on the sphere. -/
theorem isCriticalPoint_zero_zero : IsCriticalPoint (sphere 0 1) (fun _ => 0) 0 := by
  refine (isCriticalPoint_zero_iff isOpen_univ (Set.univ_inter _).symm 0).2 fun a x _ => ?_
  have h : ∀ b c : Fin 3, frameDeriv b ((0 : Form) c) x = 0 := fun b c =>
    frameDeriv_const b (0 : ℍ[ℝ]) x
  rw [curvatureForm, h, h, Ring.lie_def]
  simp

/-- The connection `θ / 2`, whose curvature is `-u_a / 2`, is not a critical point of the
unperturbed functional on the sphere. -/
theorem not_isCriticalPoint_zero_half :
    ¬ IsCriticalPoint (sphere 0 1) (fun _ => 0) fun b _ => (1 / 2 : ℝ) • imUnit b := by
  intro h
  have h1 := (isCriticalPoint_zero_iff isOpen_univ (Set.univ_inter _).symm _).1 h 0 1 (by simp)
  have hd : ∀ b d : Fin 3, frameDeriv b (fun _ : ℍ[ℝ] => (1 / 2 : ℝ) • imUnit d) 1 = 0 :=
    fun b d => frameDeriv_const b ((1 / 2 : ℝ) • imUnit d) 1
  have hl := lie_imUnit 0
  rw [Ring.lie_def] at hl
  rw [curvatureForm, hd, hd, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, hl]
    at h1
  have h2 : (-(1 / 2) : ℝ) • imUnit 0 = 0 := by
    rw [← h1]
    module
  exact smul_ne_zero (by norm_num) (imUnit_ne_zero 0) h2

/-- For the linear perturbation `B ↦ ∫ ∑ₐ ⟨u_a / 2, B_a⟩` the connection `θ / 2`, whose curvature
is `-u_a / 2`, is a critical point on the sphere: the equation is `F_B + ν_B = 0`. -/
theorem isCriticalPoint_linear_half :
    IsCriticalPoint (sphere 0 1)
      (fun B => sphereIntegral fun x => ∑ a, ⟪(1 / 2 : ℝ) • imUnit a, B a x⟫)
      fun b _ => (1 / 2 : ℝ) • imUnit b := by
  intro a x hx
  rw [variation_linear (1 / 2) (fun a => continuousOn_const) a (mem_sphere_zero_iff_norm.1 hx)]
  have hd : ∀ b d : Fin 3, frameDeriv b (fun _ : ℍ[ℝ] => (1 / 2 : ℝ) • imUnit d) x = 0 :=
    fun b d => frameDeriv_const b ((1 / 2 : ℝ) • imUnit d) x
  have hl := lie_imUnit a
  rw [Ring.lie_def] at hl
  rw [curvatureForm, hd, hd, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, hl]
  module

/-- For the linear perturbation `B ↦ ∫ ∑ₐ ⟨u_a / 2, B_a⟩` the zero connection is not a critical
point on the sphere. -/
theorem not_isCriticalPoint_linear_zero :
    ¬ IsCriticalPoint (sphere 0 1)
      (fun B => sphereIntegral fun x => ∑ a, ⟪(1 / 2 : ℝ) • imUnit a, B a x⟫) 0 := by
  intro h
  have h1 := h 0 1 (by simp)
  rw [variation_linear (1 / 2) (B := 0)
    (fun _ => (continuousOn_const : ContinuousOn (fun _ : ℍ[ℝ] => (0 : ℍ[ℝ])) (sphere 0 1))) 0
    (by simp)] at h1
  have hd : ∀ b c : Fin 3, frameDeriv b ((0 : Form) c) (1 : ℍ[ℝ]) = 0 := fun b c =>
    frameDeriv_const b (0 : ℍ[ℝ]) 1
  rw [curvatureForm, hd, hd, Ring.lie_def] at h1
  simp only [Pi.zero_apply, smul_zero, sub_self, mul_zero, zero_add] at h1
  exact smul_ne_zero (by norm_num) (imUnit_ne_zero 0) h1

/-! ### Cylinder functions -/

/-- At the zero connection every holonomy is `1`, and a cylinder function takes the value
`h(1, …, 1) ∫ μ`. -/
theorem cylinderFunctional_zero {l : ℕ} (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
    (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cylinderFunctional q h μ 0 = h (fun _ => 1) * ∫ y, μ y := by
  simp only [cylinderFunctional, holonomyAround_zero_form]
  exact integral_const_mul _ _

/-- The cylinder function of the real part of the holonomy around the great circle
`τ ↦ cos τ + sin τ i` takes the value `cos(2πc) ∫ μ` at the left-invariant connection `c θ`. -/
theorem cylinderFunctional_greatCircle (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ) :
    cylinderFunctional (fun (_ : Fin 1) (τ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) =>
        Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) (fun w => (w 0).re) μ
        (fun b _ => c • imUnit b) =
      Real.cos (c * (2 * Real.pi)) * ∫ y, μ y := by
  simp only [cylinderFunctional, holonomyAround_smul_imUnit_cos_add_sin]
  rw [integral_const_mul]
  simp [re_imUnit]

/-- A cylinder function on `V` depends only on the restriction of the connection to `V`. -/
theorem cylinderFunctional_eq_of_forall_eq {V : Set ℍ[ℝ]} {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hcyl : IsCylinder V q h μ) {B B' : Form}
    (hB : ∀ a, ∀ x ∈ V, B a x = B' a x) :
    cylinderFunctional q h μ B = cylinderFunctional q h μ B' := by
  obtain ⟨-, -, hV, -, -, -, -, -, ⟨r, hr, hμ⟩, -⟩ := hcyl
  simp only [cylinderFunctional]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show h (fun j => holonomyAround B fun τ => q j τ y) * μ y =
    h (fun j => holonomyAround B' fun τ => q j τ y) * μ y
  by_cases hy : ‖y‖ ≤ 1
  · have hh : (fun j => holonomyAround B fun τ => q j τ y) =
        fun j => holonomyAround B' fun τ => q j τ y := by
      funext j
      exact holonomyAround_congr fun τ => alongCurve_congr fun a => hB a _ (hV j τ y hy).1
    rw [hh]
  · rw [hμ y (by linarith), mul_zero, mul_zero]

end PerturbationSanity

end SingularInstanton
