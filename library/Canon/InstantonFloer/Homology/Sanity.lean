/-
Tests for the auxiliary data of the Floer complex of a link with an arc in the 3-sphere.
-/
import Canon.InstantonFloer.Homology
import Canon.InstantonFloer.Homology.Models.CurvedCircle
import Canon.InstantonFloer.Orbifold.Sanity
import Canon.InstantonFloer.Perturbation.Sanity
import Canon.InstantonFloer.Trajectory.Sanity
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.ConeMetric
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.FlowLine
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.InstantonFloer.HopfModel.Irreducible
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.NonRegular
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SingularModel
import Canon.Lemmas.InstantonFloer.SplitLink.NoFlat
import Canon.Lemmas.InstantonFloer.TubeCylinder
import Canon.Lemmas.FurtherNotions.HopfInstanton.HopfData
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the auxiliary data

The tests of the helpers are made on the whole 3-sphere with the round metric, the zero model
connection and no perturbation, where the left-invariant connections are the multiples `c θ` of
the Maurer-Cartan form `θ = x⁻¹ dx`; the tests of the auxiliary data use the Hopf link of two
great circles with an arc between them, `greatHopf`, and its defining function `hopfFn`.

* Gauge group: the constant unit quaternions are gauge transformations, the constant `2` is not.
* Irreducibility: a connection with values in one complex line, such as the zero connection, is
  fixed by the constant gauge transformation `i`, so it is reducible; the connection `θ / 2` on
  the sphere is irreducible, because a gauge transformation that fixes a connection commutes with
  its curvature.
* Critical set: without perturbation the zero connection and `θ` are critical points on the
  sphere, `θ / 2` is not, and a flat connection with real values is not, since it lies outside
  the configuration space.
* Configuration space: a model connection lies in its own configuration space, whatever it
  is, the zero form being a smooth orbifold 1-form.
* Orbifold metrics: the cone metric of a defining function of the link is an orbifold metric,
  with the product metric of `ℍ × ℂ` on the double cover; an orbifold metric is smooth and positive
  definite on the complement of the link and the arc, so the zero field of matrices is not
  one; its Gram matrix is unbounded on the complement of the link, so the round metric, with
  cone angle `2π`, is not one.
* Holonomy perturbations: in a perturbation space the sequences of finite norm form a linear
  space, in bijection with `ℓ¹`, so a Banach space, and contain the finite sequences; their
  series converge to functions that are bounded by the norm on the configuration space and
  smooth along lines; the gradients of its functions are smooth orbifold one-forms, and Lipschitz
  along lines by the weights; the bounds on values and derivatives are met by the cylinder function
  of the real part of one holonomy, which is not constant; the weights are a restriction: constants
  `2^i` form a space with the weights `2^i` and not with the weights `1`, and `π i = 2^(-i)` has
  infinite norm for the weights `2^i`; a function that is not bounded on the configuration space is
  no perturbation; a holonomy perturbation only depends on the connection over the complement of
  the link and the arc, so the value of a connection at a point outside is not one.
* Non-degenerate critical points: for the zero model connection the zero connection is
  degenerate on every non-empty set, for every metric and perturbation, the constant function
  `i` being parallel; the condition only concerns the complement, and over the empty set every
  connection satisfies it.
* Trajectories on the round sphere: the standard instanton `A(t) = φ(t) θ`,
  `φ(t) = 1 / (1 + exp(-2t))`, is a trajectory of the unperturbed flow from the zero connection
  to `θ`; run backwards it is not a trajectory, and it is not a trajectory from the zero
  connection to itself; a constant path is a trajectory exactly at a critical point, so the
  constant paths at the zero connection and at `θ` are trajectories and the constant path at
  `θ / 2` is not one; a trajectory stays in the configuration space of the model connection.
* Regular paths: the condition only concerns the complement, and over the empty set, where the
  only smooth decaying section is zero, every path is regular; on the round sphere the constant
  trajectory at the trivial connection is not regular, a parallel section being orthogonal to
  the image of its linearised operator, and the standard instanton run backwards is not regular,
  the generator of the translations being orthogonal to the image.
* Auxiliary data: the metric is symmetric and positive definite on the complement of the link
  and the arc, the model connection lies in its configuration space, the base point is a
  connection of the configuration space and every such connection is one, no critical point
  takes its values in one complex line, and the zero
  connection is not a critical point when it is the model; a function of connections that is
  not a holonomy perturbation and the zero field of matrices belong to no auxiliary data; the
  metric is unbounded on the complement of the link, and is not the round metric; for the
  Hopf link the cone metric of `z₁ z₂` satisfies the law of the metric.
* Non-degeneracy: a critical point of auxiliary data has no parallel section of the adjoint
  bundle, and no line of critical points in the Coulomb gauge passes through it.
* The perturbation: it depends on the connection over the complement only, it is invariant
  under the gauge group, so that a component of the connection at a point is not one; on the
  configuration space it has a gradient, which is differentiable along lines, and it enters
  the equation of the critical points through the 2-form that represents its derivative; that
  2-form is unique, so that the equation of the trajectories and the Hessian hold for every
  2-form that represents the derivative, and nothing is chosen.
* Trajectories: the pairing of `F_A + ν_A` with the velocity is non-positive along a trajectory
  and vanishes only where the velocity does, so the flow goes down; a constant path is a
  trajectory exactly at a critical point, and the constant trajectory is regular, unlike the
  constant trajectory at the trivial connection of the round sphere; a trajectory converges to
  its two ends on the complement, which it therefore determines there.
* The base point is any connection of the configuration space, and no other one.
* The critical set is invariant under the gauge group.
* No reducibles: for the Hopf link with its arc, the cone metric and the flat model, every
  connection of the configuration space is irreducible, as the singular bundle data predict, so
  that the hypothesis of irreducibility holds for every perturbation and the stabiliser of every
  connection is exactly `±1`; without the arc's bundle data the trivial connection is reducible.
* The source's data, with a finite sum of cylinder functions as perturbation, give auxiliary
  data.
* The hypothesis on the model connection is satisfiable: the Hopf link with its arc has a
  model singular connection, and with it an orbifold metric and a base point.
* The Hopf link with its arc has auxiliary data with one critical point up to gauge, which is
  non-degenerate and irreducible, and every link with an arc has auxiliary data for each orbifold
  metric and each model connection.
* A split link: two unlinked circles with an arc between them have auxiliary data with the cone
  metric, no perturbation and a model connection, built outright; there is no critical point,
  because the great sphere between the circles meets the arc once.
* The singular bundle data: for the Hopf link with its arc, the model connection of auxiliary
  data has holonomy `-1` around the small circles that link the arc, and holonomy of real part
  zero and square `-1` around the small circles that link the first circle; its holonomies
  around closed curves in the complement are unit quaternions; it is not bounded, and the
  trivial connection is not a model connection, so that it belongs to no auxiliary data.
* Flatness: for a link of three circles with an arc between two of them, a connection with all
  holonomies of a model connection that is curved near the third circle is no model connection.
-/

namespace SingularInstanton

namespace HomologySanity

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric

/-! ### The gauge group -/

/-- A constant unit quaternion is a gauge transformation. -/
theorem const_mem_gaugeGroup (V : Set ℍ[ℝ]) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    (fun _ => q) ∈ gaugeGroup V :=
  ⟨contDiffOn_const, fun _ _ => hq⟩

/-- The constant `2` is not a gauge transformation: the values have norm one. -/
theorem const_two_notMem_gaugeGroup {V : Set ℍ[ℝ]} (hV : V.Nonempty) :
    (fun _ => (2 : ℍ[ℝ])) ∉ gaugeGroup V := by
  intro h
  obtain ⟨x, hx⟩ := hV
  have h1 := h.2 x hx
  rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast, Quaternion.norm_coe] at h1
  norm_num at h1

/-! ### Irreducible connections -/

/-- A connection with values in the complex line `ℝ i` is reducible: the constant gauge
transformation `i` fixes it. -/
theorem not_isIrreducible_smul_imUnit {V : Set ℍ[ℝ]} (hV : V.Nonempty) (φ : Fin 3 → ℍ[ℝ] → ℝ) :
    ¬ IsIrreducible V fun a x => φ a x • imUnit 0 := by
  intro h
  obtain ⟨x, hx⟩ := hV
  have hi : (imUnit 0)⁻¹ * imUnit 0 = 1 := inv_mul_cancel₀ (imUnit_ne_zero 0)
  have hfix : ∀ a, ∀ y ∈ V, gaugeTransform (fun _ => imUnit 0) (fun a x => φ a x • imUnit 0) a y =
      φ a y • imUnit 0 := by
    intro a y _
    rw [gaugeTransform, frameDeriv_const, mul_zero, add_zero, mul_smul_comm, hi, smul_mul_assoc,
      one_mul]
  have hne : imUnit 0 ≠ 1 := by
    intro h1
    have h2 := re_imUnit 0
    rw [h1] at h2
    simp at h2
  have hne' : imUnit 0 ≠ -1 := by
    intro h1
    have h2 := re_imUnit 0
    rw [h1] at h2
    simp at h2
  rcases h _ (const_mem_gaugeGroup V (norm_imUnit 0)) hfix with h1 | h1
  · exact hne (h1 x hx)
  · exact hne' (h1 x hx)

/-- The zero connection is reducible on every non-empty set. -/
theorem not_isIrreducible_zero {V : Set ℍ[ℝ]} (hV : V.Nonempty) : ¬ IsIrreducible V 0 := by
  have h := not_isIrreducible_smul_imUnit hV 0
  have h0 : (fun (a : Fin 3) (x : ℍ[ℝ]) => (0 : Fin 3 → ℍ[ℝ] → ℝ) a x • imUnit 0) = (0 : Form) := by
    funext a x
    simp
  rwa [h0] at h

/-- A quaternion that commutes with the three imaginary units is real. -/
theorem eq_coe_re_of_commute {q : ℍ[ℝ]} (h : ∀ a, q * imUnit a = imUnit a * q) :
    q = (q.re : ℍ[ℝ]) := by
  have h0 := Quaternion.ext_iff.1 (h 0)
  have h1 := Quaternion.ext_iff.1 (h 1)
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    at h0 h1
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2] at h0
  rw [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2] at h1
  ext
  · simp
  · simp
    linarith [h1.2.2.2]
  · simp
    linarith [h0.2.2.2]
  · simp
    linarith [h0.2.2.1]

/-- On the sphere the curvature of the image `B^g` of a connection `B` under a gauge
transformation `g` is `g⁻¹ F_B g`; only the values of `B^g` on the sphere enter. -/
theorem curvatureForm_eq_of_gaugeGroup {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup (sphere 0 1))
    {B B' : Form} (hB : ∀ c, ∀ x : ℍ[ℝ], ‖x‖ = 1 → DifferentiableAt ℝ (B c) x)
    (h : ∀ a, ∀ x ∈ sphere (0 : ℍ[ℝ]) 1, B' a x = gaugeTransform g B a x) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : curvatureForm B' a x = (g x)⁻¹ * curvatureForm B a x * g x := by
  obtain ⟨hs, hn⟩ := hg
  have hsphere : ∀ y : ℍ[ℝ], ‖y‖ = 1 → g (‖y‖⁻¹ • y) = g y := by
    intro y hy
    rw [hy, inv_one, one_smul]
  have hset : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ sphere (0 : ℍ[ℝ]) 1} = {y | y ≠ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    constructor
    · intro h h0
      rw [h0, norm_zero, inv_zero, zero_mul] at h
      exact zero_ne_one h
    · intro h
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hcd : ContDiffAt ℝ 2 (fun y => g (‖y‖⁻¹ • y)) x := by
    have h1 : ContDiffOn ℝ ∞ (fun y => g (‖y‖⁻¹ • y)) {y | y ≠ 0} := hset ▸ hs
    exact ((h1 x hx0).contDiffAt (isOpen_ne.mem_nhds hx0)).of_le (WithTop.coe_le_coe.2 le_top)
  have hgx : g x ≠ 0 := by
    intro h0
    have h1 := hn x (mem_sphere_zero_iff_norm.2 hx)
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hgx' : (fun y => g (‖y‖⁻¹ • y)) x ≠ 0 := by
    show g (‖x‖⁻¹ • x) ≠ 0
    rw [hsphere x hx]
    exact hgx
  have h1 := curvatureForm_gaugeTransform (A := B) (fun c => hB c x hx) hcd hgx' a
  have e : ∀ c, ∀ y : ℍ[ℝ], ‖y‖ = 1 →
      gaugeTransform (fun y => g (‖y‖⁻¹ • y)) B c y = B' c y := by
    intro c y hy
    rw [h c y (mem_sphere_zero_iff_norm.2 hy)]
    unfold gaugeTransform
    beta_reduce
    rw [hsphere y hy, frameDeriv_congr_sphere c hsphere hy]
  have h2 : curvatureForm (gaugeTransform (fun y => g (‖y‖⁻¹ • y)) B) a x =
      curvatureForm B' a x := by
    unfold curvatureForm
    rw [frameDeriv_congr_sphere (a + 1) (e (a + 2)) hx,
      frameDeriv_congr_sphere (a + 2) (e (a + 1)) hx, e a x hx, e (a + 1) x hx, e (a + 2) x hx]
  rw [h2] at h1
  rw [hsphere x hx] at h1
  exact h1

/-- A gauge transformation that fixes a connection on the sphere commutes, at every point, with
the components of its curvature: the curvature of `B^g` is `g⁻¹ F_B g`. -/
theorem commute_curvatureForm_of_fix {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup (sphere 0 1))
    {B : Form} (hB : ∀ c, ∀ x : ℍ[ℝ], ‖x‖ = 1 → DifferentiableAt ℝ (B c) x)
    (hfix : ∀ a, ∀ x ∈ sphere (0 : ℍ[ℝ]) 1, gaugeTransform g B a x = B a x) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : g x * curvatureForm B a x = curvatureForm B a x * g x := by
  have h1 := curvatureForm_eq_of_gaugeGroup hg hB (fun a x hx => (hfix a x hx).symm) a hx
  have hgx : g x ≠ 0 := by
    intro h0
    have h2 := hg.2 x (mem_sphere_zero_iff_norm.2 hx)
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  calc g x * curvatureForm B a x = g x * ((g x)⁻¹ * curvatureForm B a x * g x) := by rw [← h1]
    _ = curvatureForm B a x * g x := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hgx, one_mul]

/-- The connection `θ / 2` on the sphere is irreducible: its curvature has the components
`-u_a / 2`, so a gauge transformation that fixes it has real values, which are `1` or `-1`, and
it is constant because the sphere is connected. -/
theorem isIrreducible_half : IsIrreducible (sphere 0 1) fun b _ => (1 / 2 : ℝ) • imUnit b := by
  intro g hg hfix
  have hreal : ∀ x : ℍ[ℝ], ‖x‖ = 1 → g x = ((g x).re : ℍ[ℝ]) := by
    intro x hx
    refine eq_coe_re_of_commute fun a => ?_
    have h := commute_curvatureForm_of_fix hg (fun c y _ => differentiableAt_const _) hfix a hx
    rw [curvatureForm_smul_imUnit, mul_smul_comm, smul_mul_assoc] at h
    exact smul_right_injective _ (by norm_num) h
  have hre : ∀ x : ℍ[ℝ], ‖x‖ = 1 → (g x).re = 1 ∨ (g x).re = -1 := by
    intro x hx
    have h1 := hg.2 x (mem_sphere_zero_iff_norm.2 hx)
    rw [hreal x hx, Quaternion.norm_coe, Real.norm_eq_abs] at h1
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcont : ContinuousOn (fun x => (g x).re) (sphere (0 : ℍ[ℝ]) 1) :=
    Quaternion.continuous_re.comp_continuousOn (hg.1.continuousOn subset_rfl)
  have hconn : IsPreconnected (sphere (0 : ℍ[ℝ]) 1) :=
    isPreconnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) 0 1
  have hval : ∀ x : ℍ[ℝ], ‖x‖ = 1 → ∀ r : ℝ, (g x).re = r → g x = (r : ℍ[ℝ]) := by
    intro x hx r hr
    rw [hreal x hx, hr]
  by_cases hall : ∀ x ∈ sphere (0 : ℍ[ℝ]) 1, (g x).re = 1
  · left
    intro x hx
    have h1 := hval x (mem_sphere_zero_iff_norm.1 hx) 1 (hall x hx)
    simpa using h1
  · right
    push Not at hall
    obtain ⟨x₀, hx₀, h0⟩ := hall
    have h0' : (g x₀).re = -1 := (hre x₀ (mem_sphere_zero_iff_norm.1 hx₀)).resolve_left h0
    intro x hx
    rcases hre x (mem_sphere_zero_iff_norm.1 hx) with h | h
    · exfalso
      have hiv := hconn.intermediate_value hx₀ hx hcont
      have hmem : (0 : ℝ) ∈ Set.Icc ((g x₀).re) ((g x).re) := by
        rw [h0', h]
        constructor <;> norm_num
      obtain ⟨y, hy, hy0⟩ := hiv hmem
      have hy0' : (g y).re = 0 := hy0
      rcases hre y (mem_sphere_zero_iff_norm.1 hy) with h' | h'
      · rw [h'] at hy0'
        norm_num at hy0'
      · rw [h'] at hy0'
        norm_num at hy0'
    · have h1 := hval x (mem_sphere_zero_iff_norm.1 hx) (-1) h
      simpa using h1

/-! ### The critical set -/

/-- Without perturbation the zero connection is a critical point on the sphere, for the round
metric and the zero model connection. -/
theorem zero_mem_criticalSet : (0 : Form) ∈ criticalSet (sphere 0 1) 1 0 fun _ => 0 := by
  refine ⟨?_, PerturbationSanity.isCriticalPoint_zero_zero⟩
  show IsOrbifoldSmooth (sphere 0 1) 1 0 (0, (0 : Form) - 0)
  rw [sub_zero]
  exact OrbifoldSanity.isOrbifoldSmooth_zero _ _ _

/-- Without perturbation the flat connection `θ` is a critical point on the sphere. -/
theorem theta_mem_criticalSet :
    (fun a _ => imUnit a) ∈ criticalSet (sphere 0 1) 1 0 fun _ => 0 := by
  have h1 : (fun (a : Fin 3) (_ : ℍ[ℝ]) => (1 : ℝ) • imUnit a) = fun a _ => imUnit a := by
    funext a x
    rw [one_smul]
  refine ⟨?_, (PerturbationSanity.isCriticalPoint_zero_iff isOpen_univ (Set.univ_inter _).symm
    _).2 fun a x _ => ?_⟩
  · show IsOrbifoldSmooth (sphere 0 1) 1 0 (0, (fun a _ => imUnit a) - 0)
    have h := isOrbifoldSmooth_thetaPair (sphere 0 1) 1
    rw [sub_zero, ← h1]
    exact h
  · have h := curvatureForm_smul_imUnit 1 a x
    rw [h1] at h
    rw [h]
    simp

/-- The connection `θ / 2` is not a critical point of the unperturbed functional on the
sphere. -/
theorem half_notMem_criticalSet (G : Gram) (A₀ : Form) :
    (fun b _ => (1 / 2 : ℝ) • imUnit b) ∉ criticalSet (sphere 0 1) G A₀ fun _ => 0 :=
  fun h => PerturbationSanity.not_isCriticalPoint_zero_half h.2

/-- The flat connection `d(Re x)`, with real values, satisfies the equation of the critical
points of the unperturbed functional on the sphere. -/
theorem isCriticalPoint_exact_one :
    IsCriticalPoint (sphere 0 1) (fun _ => 0) fun b y => (y * imUnit b).re • (1 : ℍ[ℝ]) := by
  refine (PerturbationSanity.isCriticalPoint_zero_iff isOpen_univ (Set.univ_inter _).symm
    _).2 fun a x _ => ?_
  rw [curvatureForm, frameDeriv_mul_re_smul, frameDeriv_mul_re_smul, Ring.lie_def,
    smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc x, mul_assoc x, imUnit_mul_succ,
    imUnit_mul_pred, mul_neg, Quaternion.re_neg, mul_comm (x * imUnit (a + 1)).re]
  module

/-- The flat connection `d(Re x)`, with real values, is not in the critical set for the zero
model connection: it lies outside the configuration space, whose connections differ from the
model by forms with values in the imaginary quaternions. -/
theorem exact_one_notMem_criticalSet (G : Gram) :
    (fun b y => (y * imUnit b).re • (1 : ℍ[ℝ])) ∉ criticalSet (sphere 0 1) G 0 fun _ => 0 := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  have h1 := (h (imUnit 0) (mem_sphere_zero_iff_norm.2 (norm_imUnit 0))).2 0
  have h2 : ((fun (b : Fin 3) (y : ℍ[ℝ]) => (y * imUnit b).re • (1 : ℍ[ℝ])) - 0 : Form) 0
      (imUnit 0) = (-1 : ℝ) • (1 : ℍ[ℝ]) := by
    show (imUnit 0 * imUnit 0).re • (1 : ℍ[ℝ]) - 0 = (-1 : ℝ) • (1 : ℍ[ℝ])
    rw [imUnit_mul_self, sub_zero]
    simp
  have h3 : (((fun (b : Fin 3) (y : ℍ[ℝ]) => (y * imUnit b).re • (1 : ℍ[ℝ])) - 0 : Form) 0
      (imUnit 0)).re = 0 := h1
  rw [h2] at h3
  simp at h3

/-! ### The configuration space -/

/-- A model connection lies in its own configuration space, whatever it is: the configuration
space is the translate by the model connection of the smooth orbifold 1-forms, among which is
the zero form. -/
theorem mem_configurationSpace_self (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) :
    A₀ ∈ configurationSpace V G A₀ := by
  show IsOrbifoldSmooth V G A₀ (0, A₀ - A₀)
  rw [sub_self]
  exact OrbifoldSanity.isOrbifoldSmooth_zero _ _ _

/-- The identity map of the sphere is a gauge transformation over every subset of the sphere. -/
theorem id_mem_gaugeGroup {V : Set ℍ[ℝ]} (hV : V ⊆ sphere 0 1) :
    (fun y : ℍ[ℝ] => y) ∈ gaugeGroup V := by
  refine ⟨fun x hx => ?_, fun x hx => mem_sphere_zero_iff_norm.1 (hV hx)⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 (hV hx)
    rw [h0, smul_zero, norm_zero] at h1
    exact zero_ne_one h1
  exact (((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.2 hx0)).smul contDiffAt_id).contDiffWithinAt

/-! ### Orbifold metrics -/

section Metric

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The cone metric of a defining function `ζ` of the link is an orbifold metric with cone angle
`π` along the link: on the double cover `w² = ζ` it is the product metric of `ℍ × ℂ`, since the
cone term `|dζ|² / (4 |ζ|)` is `|dw|²`. -/
theorem isOrbifoldMetric_coneMetric {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) :
    IsOrbifoldMetric Γ (coneMetric ζ) := by
  refine ⟨ζ, hζ, fun x _ _ => OrbifoldSanity.coneMetric_isSymm ζ x,
    fun p => ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))
  · intro p ξ r
    show ‖r • ξ.1‖ ^ 2 + ‖r • ξ.2‖ ^ 2 = r ^ 2 * (‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2)
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  · intro x w hx hw hw0 c
    have h1 := OrbifoldSanity.dotProduct_coneMetric_mulVec ζ x c
    have h2 : ∑ a, ∑ b, coneMetric ζ x a b * c a * c b = c ⬝ᵥ (coneMetric ζ x).mulVec c := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h3 : ∑ a, (c a : ℂ) * frameDeriv a ζ x = ∑ a, c a • frameDeriv a ζ x :=
      Finset.sum_congr rfl fun a _ => (Complex.real_smul).symm
    have h4 : ‖w‖ ^ 2 = ‖ζ x‖ := by rw [← norm_pow, hw]
    show _ = ‖∑ a, c a • (x * imUnit a)‖ ^ 2 + ‖(∑ a, c a • frameDeriv a ζ x) / (2 * w)‖ ^ 2
    rw [h2, h1, h3, norm_sq_sum_smul_mul_imUnit hx, norm_div, norm_mul, div_pow, mul_pow, h4]
    norm_num
  · intro x w hx hw c z hz hcz
    show 0 < ‖∑ a, c a • (x * imUnit a)‖ ^ 2 + ‖z‖ ^ 2
    rw [norm_sq_sum_smul_mul_imUnit hx]
    rcases hcz with hc | hz0
    · have h1 : 0 < c ⬝ᵥ c := by
        have h := Matrix.dotProduct_star_self_pos_iff.2 hc
        rwa [star_trivial] at h
      positivity
    · have h1 : 0 ≤ c ⬝ᵥ c := by
        have h := dotProduct_star_self_nonneg c
        rwa [star_trivial] at h
      have h2 : 0 < ‖z‖ ^ 2 := by positivity
      linarith

/-- An orbifold metric is positive definite on the complement of the link and the arc: every
non-zero tangent vector `∑ c_a e_a` has positive length. -/
theorem isOrbifoldMetric_pos {G : Gram} (h : IsOrbifoldMetric Γ G) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) {c : Fin 3 → ℝ} (hc : c ≠ 0) :
    0 < ∑ a, ∑ b, G x a b * c a * c b := by
  obtain ⟨ζ, hζ, -, Q, -, -, hQ, hpos⟩ := h
  have hz : ζ x ≠ 0 := fun h => hx.2 (Or.inl ((hζ.2.1 x hx.1).1 h))
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ x :=
    ⟨ζ x ^ (((2 : ℕ) : ℂ)⁻¹), Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hw
    exact hz hw.symm
  rw [hQ x w hx.1 hw hw0 c]
  refine hpos x w hx.1 hw c _ ?_ (Or.inl hc)
  field_simp

/-- An orbifold metric is smooth on the complement of the link and the arc. -/
theorem smoothOn_of_isOrbifoldMetric {G : Gram} (h : IsOrbifoldMetric Γ G) (a b : Fin 3) :
    SmoothOn (fun x => G x a b) Γ.complement :=
  GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric h a b

/-- What fails: the zero field of matrices is not an orbifold metric. -/
theorem not_isOrbifoldMetric_zero (hV : Γ.complement.Nonempty) : ¬ IsOrbifoldMetric Γ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hV
  have h1 := isOrbifoldMetric_pos h hx (c := fun _ => 1) fun e => one_ne_zero (congrFun e 0)
  simp at h1

/-- The Gram matrix of an orbifold metric is unbounded on the complement of the link in the
sphere: transverse to the link the lengths grow like `|dζ| / (2 √|ζ|)`, as the cone angle `π`
requires in coordinates that are smooth across the link. -/
theorem exists_lt_of_isOrbifoldMetric {G : Gram} (h : IsOrbifoldMetric Γ G) (C : ℝ) :
    ∃ x : ℍ[ℝ], ‖x‖ = 1 ∧ (∀ i t, x ≠ toQuaternion (Γ.link i t)) ∧ ∃ a, C < G x a a :=
  h.exists_lt C

/-- What fails: the round metric, whose Gram matrix is the identity and whose cone angle along
the link is `2π`, is not an orbifold metric. -/
theorem not_isOrbifoldMetric_one : ¬ IsOrbifoldMetric Γ 1 :=
  SingularInstanton.not_isOrbifoldMetric_one

end Metric

/-! ### Holonomy perturbations -/

section Space

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {F : ℕ → Form → ℝ} {C : ℕ → ℝ}

/-- The zero sequence has finite norm. -/
theorem zero_mem_perturbationSequences (C : ℕ → ℝ) : (0 : ℕ → ℝ) ∈ perturbationSequences C := by
  simp [perturbationSequences, summable_zero]

/-- For positive weights the sequences of finite norm are a linear space. -/
theorem add_smul_mem_perturbationSequences (hC : ∀ i, 0 < C i) (t : ℝ) {π π' : ℕ → ℝ}
    (h : π ∈ perturbationSequences C) (h' : π' ∈ perturbationSequences C) :
    π + t • π' ∈ perturbationSequences C := by
  refine (h.add (h'.mul_left |t|)).of_nonneg_of_le
    (fun i => mul_nonneg (hC i).le (abs_nonneg _)) fun i => ?_
  calc C i * |π i + t * π' i| ≤ C i * (|π i| + |t * π' i|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (hC i).le
    _ = C i * |π i| + |t| * (C i * |π' i|) := by rw [abs_mul]; ring

/-- For positive weights `π ↦ (C i π i)` carries the sequences of finite norm `∑ C i |π i|` onto
those of `ℓ¹`, with the norms: the perturbations form a separable Banach space. -/
theorem bijOn_perturbationSequences (hC : ∀ i, 0 < C i) :
    Set.BijOn (fun π i => C i * π i) (perturbationSequences C)
      {w : ℕ → ℝ | Summable fun i => ‖w i‖} := by
  refine ⟨fun π hπ => ?_, fun π _ π' _ e => ?_, fun w hw => ⟨fun i => w i / C i, ?_, ?_⟩⟩
  · show Summable fun i => ‖C i * π i‖
    refine Summable.congr hπ fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hC i)]
  · funext i
    exact mul_left_cancel₀ (hC i).ne' (congrFun e i)
  · show Summable fun i => C i * |w i / C i|
    refine hw.congr fun i => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hC i), mul_div_cancel₀ _ (hC i).ne']
  · funext i
    exact mul_div_cancel₀ _ (hC i).ne'

/-- The norm is weighted: the sequence `2^(-i)`, which is summable, has infinite norm for the
weights `2^i`. -/
theorem half_pow_notMem_perturbationSequences :
    (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹) ∉ perturbationSequences fun i => (2 : ℝ) ^ i := by
  intro h
  have h' : Summable fun _ : ℕ => (1 : ℝ) := h.congr fun i => by
    rw [abs_of_nonneg (by positivity), mul_inv_cancel₀ (by positivity)]
  simp [summable_const_iff] at h'

/-- A finite combination of the functions of a perturbation space is a holonomy perturbation. -/
theorem isHolonomyPerturbation_sum (h : IsPerturbationSpace V G A₀ F C) (s : Finset ℕ)
    (t : ℕ → ℝ) : IsHolonomyPerturbation V G A₀ fun B => ∑ i ∈ s, t i * F i B := by
  classical
  refine ⟨F, C, h, fun i => if i ∈ s then t i else 0, ?_, ?_⟩
  · show Summable fun i => C i * |if i ∈ s then t i else 0|
    refine summable_of_ne_finset_zero (s := s) fun i hi => ?_
    simp [hi]
  · funext B
    rw [tsum_eq_sum (s := s) fun i hi => by simp [hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- Each cylinder function of a perturbation space is a holonomy perturbation. -/
theorem isHolonomyPerturbation_single (h : IsPerturbationSpace V G A₀ F C) (i : ℕ) :
    IsHolonomyPerturbation V G A₀ (F i) := by
  simpa using isHolonomyPerturbation_sum h {i} fun _ => 1

/-- The series of an element of a perturbation space converges on the configuration space, to a
function bounded by a multiple of the norm of the element. -/
theorem summable_and_abs_tsum_le (h : IsPerturbationSpace V G A₀ F C) :
    ∃ K, ∀ π ∈ perturbationSequences C, ∀ B ∈ configurationSpace V G A₀,
      (Summable fun i => π i * F i B) ∧ |∑' i, π i * F i B| ≤ K * ∑' i, C i * |π i| := by
  obtain ⟨K, hK⟩ := h.exists_abs_tsum_le
  exact ⟨K, fun π hπ B hB => ⟨(h.summable_mul hπ hB).of_abs, hK π hπ B hB⟩⟩

/-- A holonomy perturbation is bounded on the configuration space. -/
theorem exists_abs_le_of_isHolonomyPerturbation {f : Form → ℝ}
    (hf : IsHolonomyPerturbation V G A₀ f) :
    ∃ K, ∀ B ∈ configurationSpace V G A₀, |f B| ≤ K := by
  obtain ⟨F, C, hF, π, hπ, rfl⟩ := hf
  obtain ⟨K, hK⟩ := hF.exists_abs_tsum_le
  exact ⟨_, fun B hB => hK π hπ B hB⟩

/-- The function of an element of a perturbation space is smooth along the lines of the
configuration space. -/
theorem contDiff_line_of_isHolonomyPerturbation {f : Form → ℝ}
    (hf : IsHolonomyPerturbation V G A₀ f) {B b : Form}
    (hline : ∀ s : ℝ, B + s • b ∈ configurationSpace V G A₀)
    (hb : IsOrbifoldSmooth V G A₀ (0, b)) (hb1 : HasHessianBound V G A₀ 0 1 (0, b)) :
    ContDiff ℝ ∞ fun s : ℝ => f (B + s • b) := by
  obtain ⟨F, C, hF, π, hπ, rfl⟩ := hf
  exact hF.contDiff_tsum_line hπ hline hb hb1

/-- The gradients of a perturbation space are Lipschitz along lines, by the weights: for the round
metric, a smooth one-form of norm at most one, added to a connection, changes the gradient form of
`F i` by at most a fixed multiple of `C i` at every point. -/
theorem exists_norm_variation_sub_le (h : IsPerturbationSpace V 1 A₀ F C) :
    ∃ K, ∀ i, ∀ B b : Form, (∀ s : ℝ, B + s • b ∈ configurationSpace V 1 A₀) →
      IsOrbifoldSmooth V 1 A₀ (0, b) → HasHessianBound V 1 A₀ 0 1 (0, b) → ∀ a, ∀ x ∈ V,
        ‖variation V (F i) (B + b) a x - variation V (F i) B a x‖ ≤ K * C i := by
  obtain ⟨K, hK⟩ := h.2.2.2.2.2.1 1
  refine ⟨K, fun i B b hB hb hb1 a x hx => ?_⟩
  have hd := (h.2.2.2.1 i B (by simpa using hB 0) b hb).2 a x hx
  have hle (s : ℝ) : ‖deriv (fun s : ℝ => variation V (F i) (B + s • b) a x) s‖ ≤ K * C i := by
    have h1 := (norm_snd_le_pairNorm_one _ a x).trans (hK i _ (hB s) b hb hb1 0 le_rfl x hx)
    rw [Function.iterate_zero_apply, gradientDeriv, starTwo_one] at h1
    refine le_trans (le_of_eq (congrArg _ ?_)) h1
    change _ = iteratedDeriv 1 (fun t : ℝ => variation V (F i) (B + s • b + t • b) a x) 0
    rw [iteratedDeriv_one]
    have e : (fun t : ℝ => variation V (F i) (B + s • b + t • b) a x) =
        fun t : ℝ => (fun r : ℝ => variation V (F i) (B + r • b) a x) (s + t) := by
      funext t
      simp [add_smul, add_assoc]
    rw [e]
    simpa using (deriv_comp_const_add (fun r : ℝ => variation V (F i) (B + r • b) a x) s 0).symm
  have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (x := (0 : ℝ)) (y := 1)
    (fun s _ => hd.differentiable (by simp) s) (fun s _ => hle s) trivial trivial
  simpa using h1

/-- The gradient of a function of a perturbation space is a vector field on the configuration space:
at each connection it is a smooth orbifold one-form. -/
theorem isOrbifoldSmooth_gradient (h : IsPerturbationSpace V G A₀ F C)
    (hG : ∀ a b, SmoothOn (fun x => G x a b) V) (hG0 : ∀ x ∈ V, 0 < (G x).det) (i : ℕ) {B : Form}
    (hB : B ∈ configurationSpace V G A₀) :
    IsOrbifoldSmooth V G A₀ (0, starTwo G (variation V (F i) B)) := by
  have hex := h.2.2.1 i B hB
  obtain ⟨hν, hre, -, -⟩ : IsVariation V (F i) B (variation V (F i) B) := by
    rw [variation, dif_pos hex]
    exact hex.choose_spec
  have hdet : SmoothOn (fun x => (G x).det) V := by
    simp only [Matrix.det_fin_three]
    exact ((((((hG 0 0).mul (hG 1 1)).mul (hG 2 2)).sub (((hG 0 0).mul (hG 1 2)).mul (hG 2 1))).sub
      (((hG 0 1).mul (hG 1 0)).mul (hG 2 2))).add (((hG 0 1).mul (hG 1 2)).mul (hG 2 0))).add
      (((hG 0 2).mul (hG 1 0)).mul (hG 2 1)) |>.sub (((hG 0 2).mul (hG 1 1)).mul (hG 2 0))
  refine ⟨contDiffOn_const, fun a => ?_, fun x _ => ⟨rfl, fun a => ?_⟩, fun m => ?_⟩
  · refine ContDiffOn.smul (ContDiffOn.inv (hdet.sqrt fun x hx => (hG0 _ hx).ne') fun x hx =>
      (Real.sqrt_pos.2 (hG0 _ hx)).ne') (ContDiffOn.sum fun d _ => (hG a d).smul (hν d))
  · simp [starTwo, Fin.sum_univ_three, hre]
  · obtain ⟨p, hp⟩ := h.2.2.2.2.2.2 0 m
    choose R hR using hB.2.2.2
    obtain ⟨K, hK⟩ := hp (∑ l ∈ Finset.range (p + 1), |R l|)
    refine ⟨K * C i, fun x hx => ?_⟩
    have h1 := hK i B hB 0 (fun l hl x hx => (hR l x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |R l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))))) (isOrbifoldSmooth_zero_direction V G A₀)
      (hasHessianBound_zero V G A₀ p zero_le_one) m le_rfl x hx
    simpa [gradientDeriv] using h1

/-- Every cylinder function is bounded on the configuration space by a constant of its data
alone: the holonomies of its connections are unit quaternions.  So weights that dominate the
values exist for every sequence of cylinder functions. -/
theorem exists_abs_cylinderFunctional_le {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hcyl : IsCylinder V q h μ)
    (hA₀ : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) :
    ∃ K, ∀ B ∈ configurationSpace V G A₀, |cylinderFunctional q h μ B| ≤ K := by
  obtain ⟨-, -, hqV, -, hh, -, -, hμ0, ⟨r, hr, hμr⟩, hμ1⟩ := hcyl
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin l =>
    isCompact_sphere (0 : ℍ[ℝ]) 1).bddAbove_image hh.continuous.abs.continuousOn
  refine ⟨M, fun B hB => ?_⟩
  have hre : ∀ a, ∀ x ∈ V, (B a x).re = 0 := fun a x hx => by
    have h1 : (B a x - A₀ a x).re = 0 := (hB.2.2.1 x hx).2 a
    rwa [Quaternion.re_sub, hA₀ a x hx, sub_zero] at h1
  have hint : MeasureTheory.Integrable fun y => M * μ y := by
    refine (MeasureTheory.Integrable.of_integral_ne_zero ?_).const_mul M
    rw [hμ1]
    exact one_ne_zero
  calc |cylinderFunctional q h μ B| ≤ ∫ y, M * μ y := by
        rw [← Real.norm_eq_abs]
        refine MeasureTheory.norm_integral_le_of_norm_le hint
          (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hμ0 y)]
        by_cases hy : ‖y‖ ≤ 1
        · refine mul_le_mul_of_nonneg_right (hM ⟨_, fun j _ => ?_, rfl⟩) (hμ0 y)
          rw [mem_sphere_zero_iff_norm]
          refine norm_holonomyAround_of_re_eq_zero fun τ _ => ?_
          have hx := (hqV j τ y hy).1
          simp only [alongCurve, Quaternion.re_add, Quaternion.re_smul, hre _ _ hx, smul_zero,
            add_zero]
        · rw [hμr y (by linarith), mul_zero, mul_zero]
    _ = M := by rw [MeasureTheory.integral_const_mul, hμ1, mul_one]

/-- A cylinder function that is not constant meets the conditions on values and derivatives of a
perturbation space.  For the round metric, the cylinder function of the real part of one
holonomy is smooth along the lines of the configuration space, and its derivatives of each order
along directions of norm at most one are bounded on the whole configuration space. -/
theorem deriv_bounds_re_holonomy {U : Set ℍ[ℝ]} (hV : V = U ∩ sphere 0 1)
    {q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcyl : IsCylinder V q (fun w => (w 0).re) μ) (hA₀ : ∀ a, SmoothOn (A₀ a) V)
    (hA₀' : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (j : ℕ) :
    ∃ K, ∀ B ∈ configurationSpace V 1 A₀, ∀ b : Form, IsOrbifoldSmooth V 1 A₀ (0, b) →
      HasHessianBound V 1 A₀ 0 1 (0, b) →
      ContDiff ℝ ∞ (fun s : ℝ => cylinderFunctional q (fun w => (w 0).re) μ (B + s • b)) ∧
        |iteratedDeriv j
          (fun s : ℝ => cylinderFunctional q (fun w => (w 0).re) μ (B + s • b)) 0| ≤ K := by
  have hVs : V ⊆ sphere 0 1 := hV ▸ Set.inter_subset_right
  have hq := hcyl.1 0
  have hqV : ∀ τ y, ‖y‖ ≤ 1 → q 0 τ y ∈ V := fun τ y hy => (hcyl.2.2.1 0 τ y hy).1
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).bddAbove_image
    ((hq.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))))).norm.continuousOn
  have hspeed : ∀ τ y, ‖y‖ ≤ 1 → ‖deriv (fun t => q 0 t y) τ‖ ≤ D := by
    intro τ y hy
    have hd : ∀ t, deriv (fun t => q 0 t y) t =
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q 0 p.1 p.2) (t, y) (1, 0) := fun t => by
      have h1 : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact ((hq.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t h1).deriv
    have hper : Function.Periodic (fun t => deriv (fun t => q 0 t y) t) (2 * Real.pi) := by
      intro t
      have e : (fun t => q 0 t y) = fun t => (fun t => q 0 t y) (t + 2 * Real.pi) :=
        funext fun t => (hcyl.2.1 0 y t).symm
      conv_rhs => rw [e]
      exact (deriv_comp_add_const (fun t => q 0 t y) (2 * Real.pi) t).symm
    obtain ⟨t, ht, e⟩ := hper.exists_mem_Ico₀ (by positivity) τ
    rw [e]
    exact (hd t).symm ▸ hD ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hy⟩, rfl⟩
  refine ⟨(2 * Real.pi * (3 * D)) ^ j, fun B hB b hb hb1 => ?_⟩
  have hBs : ∀ a, ContinuousOn (B a) V := fun a => by
    have h := ((hB.2.1 a).continuousOn hVs).add ((hA₀ a).continuousOn hVs)
    refine h.congr fun x _ => ?_
    show B a x = B a x - A₀ a x + A₀ a x
    abel
  have hBre : ∀ a, ∀ x ∈ V, (B a x).re = 0 := fun a x hx => by
    have h1 : (B a x - A₀ a x).re = 0 := (hB.2.2.1 x hx).2 a
    rwa [Quaternion.re_sub, hA₀' a x hx, sub_zero] at h1
  have h := contDiff_and_abs_iteratedDeriv_le hcyl hBs hBre
    (fun a => (hb.2.1 a).continuousOn hVs) (fun a x hx => (hb.2.2.1 x hx).2 a) (M := 3 * D)
    fun τ y hy => by
      have hx := hqV τ y hy
      refine (norm_alongCurve_le (C := 1) (mem_sphere_zero_iff_norm.1 (hVs hx))
        fun a => ?_).trans ?_
      · exact (norm_snd_le_pairNorm_one ((0, b) : Pair) a _).trans (hb1 0 le_rfl _ hx)
      · rw [one_mul]
        exact mul_le_mul_of_nonneg_left (hspeed τ y hy) (by norm_num)
  exact ⟨h.1, h.2 j⟩

/-- Such cylinder functions exist and are not constant on the configuration space: on the whole
sphere that of a tube of great circles takes the value `1` at the zero connection and `-1` at
`θ / 2`. -/
theorem exists_isCylinder_nonconstant :
    ∃ (q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder (sphere 0 1) q (fun w => (w 0).re) μ ∧
      ∃ B ∈ configurationSpace (sphere 0 1) 1 0, ∃ B' ∈ configurationSpace (sphere 0 1) 1 0,
        cylinderFunctional q (fun w => (w 0).re) μ B = 1 ∧
          cylinderFunctional q (fun w => (w 0).re) μ B' = -1 := by
  obtain ⟨μ, hμ⟩ := exists_isCylinder_tube
  have hmem : ∀ c : ℝ, (fun a _ => c • imUnit a : Form) ∈ configurationSpace (sphere 0 1) 1 0 :=
    fun c => by
      show IsOrbifoldSmooth (sphere 0 1) 1 0 (0, (fun a _ => c • imUnit a : Form) - 0)
      rw [sub_zero]
      exact isOrbifoldSmooth_thetaPair (sphere 0 1) c
  have hint : ∫ y, μ y = 1 := hμ.2.2.2.2.2.2.2.2.2
  refine ⟨tubeCurve, μ, hμ, _, hmem 0, _, hmem (1 / 2), ?_, ?_⟩
  · rw [cylinderFunctional_tube hint, zero_mul, Real.cos_zero]
  · rw [cylinderFunctional_tube hint, show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring,
      Real.cos_pi]

/-- The constants `2^i` form a perturbation space with the weights `2^i`: its function of `π` is
the constant `∑ 2^i π i`. -/
theorem isPerturbationSpace_two_pow {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    IsPerturbationSpace V G A₀ (fun i _ => (2 : ℝ) ^ i) fun i => (2 : ℝ) ^ i :=
  isPerturbationSpace_const hU hV G A₀ (K := 1) (fun i => by positivity) fun i => by simp

/-- What fails: with the weights `1` the constants `2^i` form no perturbation space, as the
bounds must be uniform in `i`. -/
theorem not_isPerturbationSpace_two_pow :
    ¬ IsPerturbationSpace V G A₀ (fun i _ => (2 : ℝ) ^ i) fun _ => 1 := by
  intro h
  obtain ⟨K, -, hK⟩ := h.exists_abs_le
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have h1 := hK i A₀ (mem_configurationSpace_self V G A₀)
  rw [mul_one, abs_of_pos (by positivity)] at h1
  linarith

/-- The zero function is a holonomy perturbation on every open subset of the sphere. -/
theorem isHolonomyPerturbation_zero {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    IsHolonomyPerturbation V G A₀ fun _ => 0 :=
  isHolonomyPerturbation_zero_of_isOpen hU hV G A₀

/-- A holonomy perturbation on `V` depends only on the restriction of the connection to `V`. -/
theorem isHolonomyPerturbation_congr {f : Form → ℝ}
    (hf : IsHolonomyPerturbation V G A₀ f) {B B' : Form} (hB : ∀ a, ∀ x ∈ V, B a x = B' a x) :
    f B = f B' :=
  hf.congr hB

/-- The bounded sets of the smooth topology are those of finitely many seminorms: on the round
sphere the pair `(0, θ / 2)` has norm at most one in the seminorm of order zero, and not in that
of order one, where the Hessian of the zero connection has doubled it. -/
theorem hasHessianBound_thetaPair :
    HasHessianBound (sphere 0 1) 1 0 0 1 (thetaPair (1 / 2)) ∧
      ¬ HasHessianBound (sphere 0 1) 1 0 1 1 (thetaPair (1 / 2)) := by
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h1 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  refine ⟨fun l hl x _ => ?_, fun h => ?_⟩
  · rw [Nat.le_zero.1 hl, iterate_extendedHessian_one_zero_thetaPair, pairNorm_one_thetaPair]
    rw [pow_zero, one_mul, abs_of_pos (by norm_num)]
    linarith
  · have h2 := h 1 le_rfl 1 (by simp)
    rw [iterate_extendedHessian_one_zero_thetaPair, pairNorm_one_thetaPair] at h2
    norm_num at h2

/-- The value of a connection form at a point outside `V` is not a holonomy perturbation on
`V`. -/
theorem not_isHolonomyPerturbation_apply {x₀ : ℍ[ℝ]} (hx₀ : x₀ ∉ V) :
    ¬ IsHolonomyPerturbation V G A₀ fun B => (B 0 x₀).re := by
  classical
  intro hf
  have h := isHolonomyPerturbation_congr hf (B := 0) (B' := fun _ x => if x = x₀ then 1 else 0)
    (fun a x hx => by
      have hne : x ≠ x₀ := fun e => hx₀ (e ▸ hx)
      simp [hne])
  simp at h

/-- What fails on the whole sphere: a component of the connection at a point, a function that is
not bounded on the configuration space, is no holonomy perturbation. -/
theorem not_isHolonomyPerturbation_imI :
    ¬ IsHolonomyPerturbation (sphere 0 1) 1 0 fun B => (B 0 1).imI := by
  intro hf
  obtain ⟨K, hK⟩ := exists_abs_le_of_isHolonomyPerturbation hf
  have h := hK (fun a _ => (|K| + 1) • imUnit a) (by
    show IsOrbifoldSmooth (sphere 0 1) 1 0 (0, (fun a _ => (|K| + 1) • imUnit a) - 0)
    rw [sub_zero]
    exact isOrbifoldSmooth_thetaPair (sphere 0 1) (|K| + 1))
  have h3 : ((|K| + 1) • imUnit 0).imI = |K| + 1 := by
    rw [Quaternion.imI_smul, show (imUnit 0).imI = 1 from rfl, smul_eq_mul, mul_one]
  rw [h3, abs_of_pos (by positivity)] at h
  linarith [le_abs_self K]

end Space

/-! ### Non-degenerate critical points -/

/-- The zero connection is reducible: the constant function `i` is parallel.  So, for the zero
model connection, it is a degenerate critical point of every perturbation, on every non-empty
set and for every metric. -/
theorem not_hasInjectiveHessian_zero {V : Set ℍ[ℝ]} (hV : V.Nonempty) (G : Gram) (f : Form → ℝ) :
    ¬ HasInjectiveHessian V G 0 f 0 :=
  SingularInstanton.not_hasInjectiveHessian_zero hV G f

/-- Non-degeneracy is a condition on the complement alone: over the empty set, where a pair of
forms is subject to no condition at all and there is nothing for it to vanish on, every
connection is non-degenerate. -/
theorem hasInjectiveHessian_empty (G : Gram) (A₀ : Form) (f : Form → ℝ) (B : Form) :
    HasInjectiveHessian ∅ G A₀ f B :=
  fun _ _ _ x hx => absurd hx (Set.notMem_empty x)

/-! ### Trajectories -/

/-- The standard instanton `A(t) = φ(t) θ`, with `φ(t) = 1 / (1 + exp(-2t))`, is a trajectory of
the unperturbed Chern-Simons flow on the round sphere, from the zero connection to the
Maurer-Cartan form `θ`. -/
theorem isFlowLine_standardInstanton :
    IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 (fun a _ => imUnit a) standardInstanton :=
  SingularInstanton.isFlowLine_standardInstanton

/-- The standard instanton run backwards, from `θ` to the zero connection, is not a trajectory:
the flow has a direction. -/
theorem not_isFlowLine_standardInstanton_neg :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) (fun a _ => imUnit a) 0
      fun t => standardInstanton (-t) :=
  SingularInstanton.not_isFlowLine_standardInstanton_neg _ _

/-- The standard instanton is not a trajectory from the zero connection to itself: the end of a
trajectory is its limit. -/
theorem not_isFlowLine_standardInstanton_zero_zero :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 0 standardInstanton :=
  SingularInstanton.not_isFlowLine_standardInstanton_zero_zero

/-- The constant path at a smooth connection `B` of the configuration space is a trajectory from
`B` to `B` exactly when `B` is a critical point of the perturbed functional. -/
theorem isFlowLine_const_iff {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} {B : Form}
    (hB : ∀ a, SmoothOn (B a) V) (hc : B ∈ configurationSpace V G A₀) :
    IsFlowLine V G A₀ f B B (fun _ => B) ↔ IsCriticalPoint V f B :=
  SingularInstanton.isFlowLine_const_iff hB hc

/-- The constant path at the zero connection is a trajectory on the round sphere. -/
theorem isFlowLine_const_zero :
    IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 0 fun _ => 0 := by
  have hc : (0 : Form) ∈ configurationSpace (sphere 0 1) 1 0 := by
    have h := isOrbifoldSmooth_thetaPair (sphere 0 1) 0
    have h0 : thetaPair 0 = ((0 : ℍ[ℝ] → ℍ[ℝ]), (0 : Form) - 0) := by
      refine Prod.ext rfl ?_
      funext a x
      simp [thetaPair]
    rwa [h0] at h
  have hs : ∀ a, SmoothOn ((0 : Form) a) (sphere 0 1) := fun a => contDiffOn_const
  refine (SingularInstanton.isFlowLine_const_iff hs hc).2 fun a x _ => ?_
  rw [variation_zero_sphere, curvatureForm_zero]
  simp

/-- The constant path at the flat connection `θ` is a trajectory on the round sphere. -/
theorem isFlowLine_const_theta :
    IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) (fun a _ => imUnit a) (fun a _ => imUnit a)
      fun _ a _ => imUnit a := by
  have hc : (fun (a : Fin 3) (_ : ℍ[ℝ]) => imUnit a) ∈ configurationSpace (sphere 0 1) 1 0 := by
    have h := isOrbifoldSmooth_thetaPair (sphere 0 1) 1
    have h0 : thetaPair 1 =
        ((0 : ℍ[ℝ] → ℍ[ℝ]), (fun (a : Fin 3) (_ : ℍ[ℝ]) => imUnit a) - 0) := by
      refine Prod.ext rfl ?_
      funext a x
      simp [thetaPair]
    rwa [h0] at h
  have hs : ∀ a, SmoothOn ((fun (b : Fin 3) (_ : ℍ[ℝ]) => imUnit b) a) (sphere 0 1) :=
    fun a => contDiffOn_const
  refine (SingularInstanton.isFlowLine_const_iff hs hc).2 fun a x _ => ?_
  rw [variation_zero_sphere]
  have h := curvatureForm_smul_imUnit 1 a x
  simp only [one_smul] at h
  rw [h]
  simp

/-- The constant path at the connection `θ / 2`, which is not flat, is not a trajectory on the
round sphere, whatever the ends. -/
theorem not_isFlowLine_const_half (α β : Form) :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) α β fun _ a _ => (1 / 2 : ℝ) • imUnit a :=
  SingularInstanton.not_isFlowLine_const_half α β

/-- A trajectory stays in the configuration space of the model connection.  With the function
`1` as model, which is not a connection form with values in the imaginary quaternions, the
constant path at the zero connection is not a trajectory. -/
theorem not_isFlowLine_const_zero_model_one :
    ¬IsFlowLine (sphere 0 1) 1 (fun _ _ => 1) (fun _ => 0) 0 0 fun _ => 0 := by
  intro h
  have h1 : (1 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := by simp
  have h2 := ((h.2.2.1 0).2.2.1 1 h1).2 0
  simp at h2

/-! ### Regular paths -/

/-- Regularity is a condition on the complement alone: over the empty set the only smooth
decaying section is zero, which the linearised operator of any path of connections carries to
zero, so that every path is regular. -/
theorem isRegularPath_empty (G : Gram) (A₀ : Form) (f : Form → ℝ) (A : ℝ → Form) :
    IsRegularPath ∅ G A₀ f A := by
  intro w hw
  rw [sections_empty, Set.mem_singleton_iff] at hw
  exact ⟨0, zero_mem_sections ∅ G A₀, by rw [hw, linearizedOperator_empty_zero]⟩

/-- What fails: on the round sphere without perturbation the constant path at the trivial
connection, a trajectory from a critical point to itself, is not regular.  The section `m(t) i`
of the adjoint bundle, parallel for the trivial connection, is not in the image of the linearised
operator `d/dt + K_0`: the integral of its pairing with a solution would increase and tend to
zero at both ends. -/
theorem not_isRegularPath_const_zero :
    ¬ IsRegularPath (sphere 0 1) 1 0 (fun _ => 0) fun _ => 0 :=
  SingularInstanton.not_isRegularPath_const_zero

/-- What fails: the standard instanton run backwards is not a regular path.  The generator of
the translations of the instanton spans the kernel of the formal adjoint `-d/dt + K_{A(-t)}`
of its linearised operator, so it is not in the image: the direction of the time matters. -/
theorem not_isRegularPath_standardInstanton_neg :
    ¬ IsRegularPath (sphere 0 1) 1 0 (fun _ => 0) fun t => standardInstanton (-t) :=
  SingularInstanton.not_isRegularPath_standardInstanton_neg

/-! ### Auxiliary data -/

section AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- The metric of auxiliary data is symmetric on the complement of the link and the arc. -/
theorem metric_isSymm (a : AuxData Γ A₀) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    (a.metric x).IsSymm := by
  obtain ⟨ζ, hζ, hs, -⟩ := a.isAdmissible.2.2.1
  exact hs x hx.1 fun h => hx.2 (Or.inl ((hζ.2.1 x hx.1).1 h))

/-- The metric of auxiliary data is positive definite on the complement of the link and the
arc: every non-zero tangent vector `∑ c_a e_a` has positive length. -/
theorem metric_pos (a : AuxData Γ A₀) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) {c : Fin 3 → ℝ}
    (hc : c ≠ 0) : 0 < ∑ a', ∑ b, a.metric x a' b * c a' * c b :=
  isOrbifoldMetric_pos a.isAdmissible.2.2.1 hx hc

/-- The model connection of auxiliary data is a model singular connection for the link with its
arc. -/
theorem isSingularModel_model (a : AuxData Γ A₀) : IsSingularModel Γ A₀ :=
  a.isAdmissible.2.2.2.2.2.1

/-- The model connection of auxiliary data lies in its configuration space. -/
theorem model_mem_configurationSpace (a : AuxData Γ A₀) :
    A₀ ∈ configurationSpace Γ.complement a.metric A₀ :=
  mem_configurationSpace_self _ _ _

/-- The base point of auxiliary data is a connection of the configuration space. -/
theorem basepoint_mem_configurationSpace (a : AuxData Γ A₀) :
    a.basepoint ∈ configurationSpace Γ.complement a.metric A₀ :=
  a.isAdmissible.2.2.2.2.2.2

/-- The base point is arbitrary: every connection of the configuration space, the model
connection too, is the base point of auxiliary data with the same metric and perturbation. -/
theorem exists_auxData_basepoint (a : AuxData Γ A₀) {θ : Form}
    (hθ : θ ∈ configurationSpace Γ.complement a.metric A₀) :
    ∃ a' : AuxData Γ A₀,
      a'.metric = a.metric ∧ a'.perturbation = a.perturbation ∧ a'.basepoint = θ :=
  ⟨⟨a.metric, a.perturbation, θ,
    ⟨a.isAdmissible.1, a.isAdmissible.2.1, a.isAdmissible.2.2.1, a.isAdmissible.2.2.2.1,
      a.isAdmissible.2.2.2.2.1, a.isAdmissible.2.2.2.2.2.1, hθ⟩⟩, rfl, rfl, rfl⟩

/-- No critical point of auxiliary data takes its values in one complex line: such a connection
is reducible.  In particular the zero connection is not a critical point. -/
theorem smul_imUnit_notMem_criticalSet (a : AuxData Γ A₀) (hV : Γ.complement.Nonempty)
    (φ : Fin 3 → ℍ[ℝ] → ℝ) :
    (fun b x => φ b x • imUnit 0) ∉
      criticalSet Γ.complement a.metric A₀ a.perturbation :=
  fun h => not_isIrreducible_smul_imUnit hV φ (a.isAdmissible.1 _ h).2

/-- When the model connection of auxiliary data is the zero connection, the zero connection is
not a critical point: its Hessian is not injective. -/
theorem zero_notMem_criticalSet_of_model_eq_zero (a : AuxData Γ 0) (hV : Γ.complement.Nonempty) :
    (0 : Form) ∉ criticalSet Γ.complement a.metric 0 a.perturbation := fun h =>
  not_hasInjectiveHessian_zero hV _ _ (a.isAdmissible.1 0 h).1

/-- The linearised operator of a trajectory of auxiliary data between critical points has no
cokernel: an equation `du/dt + K_{A(t)} u = w` with a smooth decaying right-hand side has a
smooth decaying solution. -/
theorem exists_linearizedOperator_eq (a : AuxData Γ A₀) {α β : Form} {A : ℝ → Form}
    (hα : α ∈ criticalSet Γ.complement a.metric A₀ a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation)
    (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A) {w : PairPath}
    (hw : w ∈ sections Γ.complement a.metric A₀) :
    ∃ u ∈ sections Γ.complement a.metric A₀,
      linearizedOperator Γ.complement a.metric a.perturbation A u = w :=
  a.isAdmissible.2.1 α hα β hβ A h w hw

/-- An example of the law of the metric: for the Hopf link of two great circles the cone metric
of the defining function `z₁ z₂` is an orbifold metric. -/
theorem isOrbifoldMetric_coneMetric_hopfFn : IsOrbifoldMetric greatHopf (coneMetric hopfFn) :=
  isOrbifoldMetric_coneMetric OrbifoldSanity.isDefiningFunction_hopfFn

/-- What fails: the value of a connection at a point of the link or the arc is the perturbation
of no auxiliary data. -/
theorem not_exists_auxData_perturbation_apply {x₀ : ℍ[ℝ]} (hx₀ : x₀ ∉ Γ.complement) :
    ¬ ∃ a : AuxData Γ A₀, a.perturbation = fun B => (B 0 x₀).re := by
  rintro ⟨a, h⟩
  exact not_isHolonomyPerturbation_apply hx₀ (h ▸ a.isAdmissible.2.2.2.1)

/-- What fails: the zero field of matrices is the metric of no auxiliary data. -/
theorem not_exists_auxData_metric_zero (hV : Γ.complement.Nonempty) :
    ¬ ∃ a : AuxData Γ A₀, a.metric = 0 := by
  rintro ⟨a, h⟩
  exact not_isOrbifoldMetric_zero hV (h ▸ a.isAdmissible.2.2.1)

/-- The metric of auxiliary data is unbounded on the complement of the link in the sphere: it
has cone angle `π` along the link, and is not smooth across it. -/
theorem exists_lt_metric (a : AuxData Γ A₀) (C : ℝ) :
    ∃ x : ℍ[ℝ], ‖x‖ = 1 ∧ (∀ i t, x ≠ toQuaternion (Γ.link i t)) ∧ ∃ b, C < a.metric x b b :=
  a.isAdmissible.2.2.1.exists_lt C

/-- What fails: the round metric, with cone angle `2π` along the link, is the metric of no
auxiliary data. -/
theorem not_exists_auxData_metric_one : ¬ ∃ a : AuxData Γ A₀, a.metric = 1 := by
  rintro ⟨a, h⟩
  exact not_isOrbifoldMetric_one (h ▸ a.isAdmissible.2.2.1)

/-- What fails: the model connection plus the real constant `1` is the base point of no auxiliary
data, since a connection of the configuration space differs from the model connection by a form
with imaginary values. -/
theorem not_exists_auxData_basepoint_real (hV : Γ.complement.Nonempty) :
    ¬ ∃ a : AuxData Γ A₀, a.basepoint = fun b x => A₀ b x + 1 := by
  rintro ⟨a, h⟩
  obtain ⟨x, hx⟩ := hV
  have h1 := ((basepoint_mem_configurationSpace a).2.2.1 x hx).2 0
  simp [h] at h1

/-! ### Auxiliary data: non-degeneracy, the perturbation and the trajectories -/

/-- The metric of auxiliary data is a positive definite matrix at every point of the complement
of the link and the arc. -/
theorem metric_posDef (a : AuxData Γ A₀) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    (a.metric x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (metric_isSymm a hx) fun c hc => ?_
  have h := metric_pos a hx hc
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [(metric_isSymm a hx).apply j i]
  ring

/-- The connections of the configuration space of auxiliary data are smooth on the complement
of the link and the arc: they differ from the model connection by a smooth orbifold form. -/
theorem smoothOn_of_mem_configurationSpace (a : AuxData Γ A₀) {B : Form}
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) (c : Fin 3) :
    SmoothOn (B c) Γ.complement := by
  have h1 : SmoothOn (fun y => B c y - A₀ c y) Γ.complement := hB.2.1 c
  have h2 : SmoothOn (A₀ c) Γ.complement := a.isAdmissible.2.2.2.2.2.1.1 c
  refine (ContDiffOn.add h1 h2).congr fun y _ => ?_
  simp

/-- Non-degeneracy in the directions of the gauge orbit: a critical point `β` of auxiliary data
has no infinitesimal symmetry.  A smooth orbifold section `γ` of the adjoint bundle that is
parallel, `d_β γ = 0` on the complement of the link and the arc, vanishes there: the extended
Hessian carries `(γ, 0)` to `(0, -d_β γ)`. -/
theorem eq_zero_of_covDeriv_eq_zero (a : AuxData Γ A₀) {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation) {γ : ℍ[ℝ] → ℍ[ℝ]}
    (hγ : IsOrbifoldSmooth Γ.complement a.metric A₀ (γ, 0))
    (h : ∀ c, ∀ x ∈ Γ.complement, covDeriv β γ c x = 0) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    γ x = 0 := by
  refine ((a.isAdmissible.1 β hβ).1 (γ, 0) hγ (fun y hy => ?_) x hx).1
  rw [perturbedHessian_pair_zero]
  exact ⟨rfl, fun c => neg_eq_zero.2 (h c y hy)⟩

/-- Non-degeneracy in the directions transverse to the gauge orbit: a critical point `β` of
auxiliary data is isolated to first order.  If `β + s b` is a critical point for every `s`,
where `b` is a smooth orbifold 1-form in the Coulomb gauge `d_β^* b = 0`, then `b` vanishes on
the complement of the link and the arc: the derivative of `F + ν = 0` along the line is
`d_β b + (Dν)_β(b) = 0`, so the extended Hessian annihilates `(0, b)`. -/
theorem eq_zero_of_line_subset_criticalSet (a : AuxData Γ A₀) {β b : Form}
    (hb : IsOrbifoldSmooth Γ.complement a.metric A₀ (0, b))
    (hline : ∀ s : ℝ, β + s • b ∈ criticalSet Γ.complement a.metric A₀ a.perturbation)
    (hgauge : ∀ x ∈ Γ.complement, covDiv β (starOne a.metric b) x = 0) (c : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) : b c x = 0 := by
  have hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation := by
    have h := hline 0
    rwa [zero_smul, add_zero] at h
  have hH := fun y (hy : y ∈ Γ.complement) =>
    perturbedHessian_zero_pair_of_isCriticalPoint Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter a.metric (smoothOn_of_mem_configurationSpace a hβ.1) hb.2.1
      (fun s => (hline s).2) hy
  refine ((a.isAdmissible.1 β hβ).1 (0, b) hb (fun y hy => ⟨?_, (hH y hy).2⟩) x hx).2 c
  rw [(hH y hy).1, hgauge y hy, smul_zero]

/-- At every connection of the configuration space of auxiliary data the perturbation has a
gradient: the variation is a 2-form that represents the derivative of the perturbation, and the
value zero of a missing gradient is not used there. -/
theorem isVariation_variation (a : AuxData Γ A₀) {B : Form}
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) :
    IsVariation Γ.complement a.perturbation B (variation Γ.complement a.perturbation B) := by
  have hex := (a.isAdmissible.2.2.2.2.1 B hB).1
  rw [variation, dif_pos hex]
  exact Classical.choose_spec hex

/-- The term of the perturbation in the Hessian of auxiliary data is a derivative: along a line
`B + s b` through a connection of the configuration space, with `(γ, b)` a smooth orbifold
pair, the gradient of the perturbation is differentiable at `s = 0` at every point of the
complement of the link and the arc. -/
theorem hasDerivAt_variation (a : AuxData Γ A₀) {B : Form}
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) {u : Pair}
    (hu : IsOrbifoldSmooth Γ.complement a.metric A₀ u) (c : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (B + s • u.2) c x)
      (deriv (fun s : ℝ => variation Γ.complement a.perturbation (B + s • u.2) c x) 0) 0 :=
  ((a.isAdmissible.2.2.2.2.1 B hB).2 u hu c x hx).hasDerivAt

/-- The perturbation enters the equation of the critical points through its derivative.  If the
2-form `ν` represents the derivative of the perturbation of auxiliary data at a connection `β`
of the configuration space, then `β` is a critical point exactly when `F_β + ν = 0` on the
complement of the link and the arc. -/
theorem mem_criticalSet_iff_of_isVariation (a : AuxData Γ A₀) {β ν : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.metric A₀)
    (hν : IsVariation Γ.complement a.perturbation β ν) :
    β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation ↔
      ∀ c, ∀ x ∈ Γ.complement, curvatureForm β c x + ν c x = 0 := by
  have h := PerturbationSanity.variation_eq Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter hν
  constructor
  · intro hc c x hx
    have h1 := hc.2 c x hx
    rwa [h] at h1
  · intro hc
    refine ⟨hβ, fun c x hx => ?_⟩
    rw [h]
    exact hc c x hx

/-- The gradient of the perturbation of auxiliary data is not a choice: a 2-form that represents
the derivative of the perturbation at a connection is the variation at that connection. -/
theorem variation_eq_of_isVariation (a : AuxData Γ A₀) {B ν : Form}
    (hν : IsVariation Γ.complement a.perturbation B ν) :
    variation Γ.complement a.perturbation B = ν :=
  PerturbationSanity.variation_eq Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter hν

/-- The equation of the trajectories does not depend on the 2-forms chosen to represent the
derivative of the perturbation: a trajectory of auxiliary data satisfies
`* ∂A/∂t + F_A + ν = 0` on the complement of the link and the arc for every 2-form `ν` that
represents the derivative of the perturbation at `A(t)`. -/
theorem flowLine_equation_of_isVariation (a : AuxData Γ A₀) {α β : Form} {A : ℝ → Form}
    (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A) (t : ℝ) {ν : Form}
    (hν : IsVariation Γ.complement a.perturbation (A t) ν) (c : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    starOne a.metric (fun c y => deriv (fun s => A s c y) t) c x + curvatureForm (A t) c x +
      ν c x = 0 := by
  rw [← variation_eq_of_isVariation a hν]
  exact h.1 t c x hx

/-- The Hessian of the perturbed functional does not depend on the 2-forms chosen to represent
the derivative of the perturbation: for every family `ν s` of 2-forms that represent it along
the line `B + s b`, the Hessian of auxiliary data at `B` carries `(γ, b)` to the extended
Hessian of `B` on `(γ, b)` plus the derivative of `* ν s` at `s = 0`. -/
theorem perturbedHessian_eq_of_isVariation (a : AuxData Γ A₀) (B : Form) (u : Pair)
    {ν : ℝ → Form} (hν : ∀ s, IsVariation Γ.complement a.perturbation (B + s • u.2) (ν s)) :
    perturbedHessian Γ.complement a.metric a.perturbation B u =
      extendedHessian a.metric B u +
        (0, starTwo a.metric fun c x => deriv (fun s : ℝ => ν s c x) 0) := by
  have e : ∀ s, variation Γ.complement a.perturbation (B + s • u.2) = ν s :=
    fun s => variation_eq_of_isVariation a (hν s)
  simp only [perturbedHessian, e]

/-- The perturbation of auxiliary data only depends on the connection over the complement of
the link and the arc. -/
theorem perturbation_congr (a : AuxData Γ A₀) {B B' : Form}
    (h : ∀ c, ∀ x ∈ Γ.complement, B c x = B' c x) : a.perturbation B = a.perturbation B' :=
  isHolonomyPerturbation_congr a.isAdmissible.2.2.2.1 h

/-- The perturbation of auxiliary data is invariant under the gauge group, at every connection:
the holonomies around the closed curves of a cylinder function start at one point, so that a
gauge transformation conjugates them by one unit quaternion. -/
theorem perturbation_gaugeTransform (a : AuxData Γ A₀) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup Γ.complement) (B : Form) :
    a.perturbation (gaugeTransform g B) = a.perturbation B :=
  a.isAdmissible.2.2.2.1.gaugeTransform_eq Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter hg B

/-- What fails: a component of the connection at a point of the complement of the link and the
arc is the perturbation of no auxiliary data, since it is not gauge invariant: the gauge
transformation `x ↦ x` carries the zero connection to `θ`, whose first component is `i`. -/
theorem not_exists_auxData_perturbation_imI {x₀ : ℍ[ℝ]} (hx₀ : x₀ ∈ Γ.complement) :
    ¬ ∃ a : AuxData Γ A₀, a.perturbation = fun B => (B 0 x₀).imI := by
  rintro ⟨a, h⟩
  have h1 := perturbation_gaugeTransform a
    (id_mem_gaugeGroup fun x hx => mem_sphere_zero_iff_norm.2 hx.1) 0
  rw [h] at h1
  have h2 : (gaugeTransform (fun y => y) 0 0 x₀).imI = ((0 : Form) 0 x₀).imI := h1
  rw [TrajectorySanity.gaugeTransform_id_zero_eq_theta 0 hx₀.1] at h2
  have h3 : (imUnit 0).imI = 1 := rfl
  rw [h3] at h2
  simp at h2

/-- The critical set of auxiliary data is invariant under the gauge group: a connection of the
configuration space that is, on the complement of the link and the arc, the image of a critical
point under a gauge transformation is a critical point.  The curvature and the 2-form that
represents the derivative of the perturbation are both conjugated, and a connection at which
the derivative has no such 2-form is carried to another one of that kind, so that the value
zero of a gradient that does not exist does no harm. -/
theorem mem_criticalSet_of_gaugeTransform (a : AuxData Γ A₀) {β B : Form}
    (hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation)
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup Γ.complement)
    (h : ∀ c, ∀ x ∈ Γ.complement, B c x = gaugeTransform g β c x) :
    B ∈ criticalSet Γ.complement a.metric A₀ a.perturbation := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hf := a.isAdmissible.2.2.2.1
  refine ⟨hB, fun c x hx => ?_⟩
  have hF := curvatureForm_eq_of_mem_gaugeGroup hU hV hg
    (smoothOn_of_mem_configurationSpace a hβ.1) h c hx
  have hcrit := hβ.2 c x hx
  by_cases hex : ∃ ν, IsVariation Γ.complement a.perturbation β ν
  · obtain ⟨ν, hν⟩ := hex
    rw [PerturbationSanity.variation_eq hU hV hν] at hcrit
    rw [PerturbationSanity.variation_eq hU hV (hν.gaugeTransform hU hV hf hg h), hF]
    show star (g x) * curvatureForm β c x * g x + star (g x) * ν c x * g x = 0
    rw [← add_mul, ← mul_add, hcrit, mul_zero, zero_mul]
  · have hex' : ¬∃ ν, IsVariation Γ.complement a.perturbation B ν := by
      rintro ⟨ν, hν⟩
      have hβ' : ∀ c, ∀ x ∈ Γ.complement,
          β c x = gaugeTransform (fun y => star (g y)) B c x := fun c x hx => by
        rw [gaugeTransform_congr (h c x hx), gaugeTransform_star_gaugeTransform hU hV hg β c hx]
      exact hex ⟨_, hν.gaugeTransform hU hV hf (star_mem_gaugeGroup hg) hβ'⟩
    have e1 : variation Γ.complement a.perturbation β = 0 := by rw [variation, dif_neg hex]
    have e2 : variation Γ.complement a.perturbation B = 0 := by rw [variation, dif_neg hex']
    rw [e1, Pi.zero_apply, Pi.zero_apply, add_zero] at hcrit
    rw [e2, hF, hcrit, mul_zero, zero_mul, Pi.zero_apply, Pi.zero_apply, add_zero]

/-- The flow goes down.  Along a trajectory of auxiliary data, the pairing of the 2-form
`F_A + ν_A`, which represents the derivative of the perturbed Chern-Simons functional, with the
velocity `∂A/∂t` is non-positive at every time and at every point of the complement of the link
and the arc: the equation is `∂A/∂t = - * (F_A + ν_A)`, and `⟨* b ∧ b⟩` is non-negative. -/
theorem sum_inner_gradient_deriv_nonpos (a : AuxData Γ A₀) {α β : Form} {A : ℝ → Form}
    (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A) (t : ℝ) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    ∑ c, ⟪curvatureForm (A t) c x + variation Γ.complement a.perturbation (A t) c x,
      deriv (fun s => A s c x) t⟫ ≤ 0 := by
  have he : ∀ c, curvatureForm (A t) c x + variation Γ.complement a.perturbation (A t) c x =
      -starOne a.metric (fun c y => deriv (fun s => A s c y) t) c x := fun c => by
    have h1 := h.1 t c x hx
    rw [add_assoc] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have h2 := sum_inner_starOne_nonneg (metric_posDef a hx)
    fun c y => deriv (fun s => A s c y) t
  simp only [he, inner_neg_left, Finset.sum_neg_distrib]
  linarith

/-- Along a trajectory of auxiliary data, the pairing of `F_A + ν_A` with the velocity
`∂A/∂t` vanishes, at a point of the complement of the link and the arc, only when the velocity
vanishes there. -/
theorem deriv_eq_zero_of_sum_inner_gradient_deriv_eq_zero (a : AuxData Γ A₀) {α β : Form}
    {A : ℝ → Form} (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A) (t : ℝ)
    {x : ℍ[ℝ]} (hx : x ∈ Γ.complement)
    (h0 : ∑ c, ⟪curvatureForm (A t) c x + variation Γ.complement a.perturbation (A t) c x,
      deriv (fun s => A s c x) t⟫ = 0) (c : Fin 3) : deriv (fun s => A s c x) t = 0 := by
  have he : ∀ c, curvatureForm (A t) c x + variation Γ.complement a.perturbation (A t) c x =
      -starOne a.metric (fun c y => deriv (fun s => A s c y) t) c x := fun c => by
    have h1 := h.1 t c x hx
    rw [add_assoc] at h1
    exact eq_neg_of_add_eq_zero_right h1
  simp only [he, inner_neg_left, Finset.sum_neg_distrib, neg_eq_zero] at h0
  exact eq_zero_of_sum_inner_starOne_eq_zero (metric_posDef a hx)
    (b := fun c y => deriv (fun s => A s c y) t) h0 c

/-- The constant path at a connection of the configuration space of auxiliary data is a
trajectory exactly when the connection is a critical point. -/
theorem isFlowLine_const_iff_mem_criticalSet (a : AuxData Γ A₀) {β : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.metric A₀) :
    IsFlowLine Γ.complement a.metric A₀ a.perturbation β β (fun _ => β) ↔
      β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation := by
  rw [isFlowLine_const_iff (smoothOn_of_mem_configurationSpace a hβ) hβ]
  exact ⟨fun h => ⟨hβ, h⟩, fun h => h.2⟩

/-- The constant trajectory at a critical point `β` of auxiliary data is regular: the equation
`du/dt + K_β u = w` on the cylinder over the complement of the link and the arc, with a smooth
decaying right-hand side, has a smooth decaying solution. -/
theorem exists_timeDeriv_add_perturbedHessian_eq (a : AuxData Γ A₀) {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation) {w : PairPath}
    (hw : w ∈ sections Γ.complement a.metric A₀) :
    ∃ u ∈ sections Γ.complement a.metric A₀, ∀ t,
      restrict Γ.complement
        (timeDeriv u t + perturbedHessian Γ.complement a.metric a.perturbation β (u t)) = w t := by
  obtain ⟨u, hu, e⟩ := exists_linearizedOperator_eq a hβ hβ
    ((isFlowLine_const_iff_mem_criticalSet a hβ.1).2 hβ) hw
  exact ⟨u, hu, fun t => congrFun e t⟩

/-- Regularity is a real condition on auxiliary data: the constant trajectory at a critical
point of auxiliary data is a regular path, whereas on the round sphere with the zero model
connection and no perturbation the constant path at the trivial connection, which is a
trajectory from a critical point to itself, is not a regular path. -/
theorem isRegularPath_const_and_not_isRegularPath_round (a : AuxData Γ A₀) {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.metric A₀ a.perturbation) :
    IsRegularPath Γ.complement a.metric A₀ a.perturbation (fun _ => β) ∧
      IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 0 (fun _ => 0) ∧
      ¬ IsRegularPath (sphere 0 1) 1 0 (fun _ => 0) fun _ => 0 :=
  ⟨a.isAdmissible.2.1 β hβ β hβ _ ((isFlowLine_const_iff_mem_criticalSet a hβ.1).2 hβ),
    isFlowLine_const_zero, not_isRegularPath_const_zero⟩

/-- A trajectory of auxiliary data converges, at every point of the complement of the link and
the arc, to its starting point for `t → -∞` and to its end for `t → +∞`. -/
theorem tendsto_of_isFlowLine (a : AuxData Γ A₀) {α β : Form} {A : ℝ → Form}
    (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A) (c : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    Filter.Tendsto (fun t => A t c x) Filter.atBot (nhds (α c x)) ∧
      Filter.Tendsto (fun t => A t c x) Filter.atTop (nhds (β c x)) :=
  ⟨h.tendsto_atBot_of_posDef c hx (metric_posDef a hx),
    h.tendsto_atTop_of_posDef c hx (metric_posDef a hx)⟩

/-- A path is a trajectory of auxiliary data between at most one pair of ends, up to their
values on the link and the arc. -/
theorem ends_eq_of_isFlowLine (a : AuxData Γ A₀) {α β α' β' : Form} {A : ℝ → Form}
    (h : IsFlowLine Γ.complement a.metric A₀ a.perturbation α β A)
    (h' : IsFlowLine Γ.complement a.metric A₀ a.perturbation α' β' A) (c : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) : α c x = α' c x ∧ β c x = β' c x :=
  ⟨tendsto_nhds_unique (tendsto_of_isFlowLine a h c hx).1 (tendsto_of_isFlowLine a h' c hx).1,
    tendsto_nhds_unique (tendsto_of_isFlowLine a h c hx).2 (tendsto_of_isFlowLine a h' c hx).2⟩

/-! ### The singular bundle data of the model connection -/

/-- The zero connection is not a model singular connection of the Hopf link with its arc: its
holonomy around the small circles that link the arc is `1`, not `-1`. -/
theorem not_isSingularModel_greatHopf_zero : ¬ IsSingularModel greatHopf 0 := by
  intro h
  obtain ⟨r₀, hr₀, hr⟩ := h.holonomyAround_arcDisc
  have h1 := hr (r₀ / 2) (by positivity) (by linarith) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [holonomyAround_zero_form] at h1
  have h2 : (1 : ℝ) = -1 := congrArg (fun q : ℍ[ℝ] => q.re) h1
  norm_num at h2

/-- The Hopf link with its arc has a model singular connection: the flat connection made of two
abelian pieces, with values in the lines of `j` and of `i`, whose holonomies around the two
circles are quarter turns, so that their commutator `-1` is the holonomy around the arc. -/
theorem exists_isSingularModel_greatHopf : ∃ A, IsSingularModel greatHopf A :=
  ⟨hopfModel, isSingularModel_hopfModel⟩

/-- For that model connection the Hopf link with its arc has all the data of auxiliary data
before the perturbation is chosen: an orbifold metric with cone angle `π`, the model connection
and a base point of the configuration space modulo gauge. -/
theorem exists_metric_model_basepoint_greatHopf :
    ∃ G A₀, IsOrbifoldMetric greatHopf G ∧ IsSingularModel greatHopf A₀ ∧
      A₀ ∈ configurationSpace greatHopf.complement G A₀ :=
  ⟨coneMetric hopfFn, hopfModel, isOrbifoldMetric_coneMetric_hopfFn, isSingularModel_hopfModel,
    mem_configurationSpace_self _ _ _⟩

/-- Proposition 3.2 of the source for the Hopf link with its arc: the configuration space of
the flat model and the cone metric contains no reducible connection, although the zero
connection, which lacks the bundle data of the arc, is reducible. -/
theorem isIrreducible_configurationSpace_greatHopf :
    (∀ B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel,
      IsIrreducible greatHopf.complement B) ∧ ¬ IsIrreducible greatHopf.complement 0 :=
  ⟨fun _ hB => isIrreducible_of_mem_configurationSpace_hopfModel hB,
    not_isIrreducible_zero ⟨_, nearPoint_mem_complement (r := Real.pi / 4) (by positivity)
      (by linarith [Real.pi_pos])⟩⟩

/-- So, for the Hopf link with its arc, the model connection is irreducible, and so is every
critical point, whatever the perturbation is. -/
theorem isIrreducible_criticalSet_greatHopf (f : Form → ℝ) :
    IsIrreducible greatHopf.complement hopfModel ∧
      ∀ β ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel f,
        IsIrreducible greatHopf.complement β :=
  ⟨isIrreducible_of_mem_configurationSpace_hopfModel (mem_configurationSpace_self _ _ _),
    fun _ hβ => isIrreducible_of_mem_configurationSpace_hopfModel hβ.1⟩

/-- The Hopf link with its arc has no auxiliary data whose model connection is the trivial
connection: the bundle of the singular bundle data of the arc is not trivial around the arc. -/
theorem isEmpty_auxData_greatHopf_zero : IsEmpty (AuxData greatHopf 0) :=
  ⟨fun a => not_isSingularModel_greatHopf_zero a.isAdmissible.2.2.2.2.2.1⟩

/-- The model connection of auxiliary data for the Hopf link with its arc has holonomy `-1`
around the small circles that link the arc: the circles of radius about `r` around the point
`(cos (π s / 2), 0, sin (π s / 2), 0)` of the arc, in the plane of `i` and `k`, which is normal
to the arc there. -/
theorem holonomyAround_model_arc (a : AuxData greatHopf A₀) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      holonomyAround A₀ (fun τ => (1 + r ^ 2 / 4)⁻¹ •
        (⟨(1 - r ^ 2 / 4) * Real.cos (Real.pi / 2 * s), r * Real.cos τ,
          (1 - r ^ 2 / 4) * Real.sin (Real.pi / 2 * s), r * Real.sin τ⟩ : ℍ[ℝ])) = -1 := by
  obtain ⟨r₀, hr₀, h⟩ := a.isAdmissible.2.2.2.2.2.1.holonomyAround_arcDisc
  refine ⟨r₀, hr₀, fun r hr hr' s hs => ?_⟩
  have h1 := h r hr hr' s hs
  simp only [arcDisc_circle] at h1
  exact h1

/-- The model connection of auxiliary data for the Hopf link with its arc has holonomy of real
part zero and of square `-1`, a conjugate of `i`, around the small circles that link the first
circle: the circles of radius about `r` around its point `i = (0, 1, 0, 0)`, in the plane of `j`
and `k`, which is normal to the circle there. -/
theorem holonomyAround_model_link (a : AuxData greatHopf A₀) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      (holonomyAround A₀ fun τ => (1 + r ^ 2 / 4)⁻¹ •
        (⟨0, 1 - r ^ 2 / 4, r * Real.cos τ, r * Real.sin τ⟩ : ℍ[ℝ])).re = 0 ∧
      (holonomyAround A₀ fun τ => (1 + r ^ 2 / 4)⁻¹ •
          (⟨0, 1 - r ^ 2 / 4, r * Real.cos τ, r * Real.sin τ⟩ : ℍ[ℝ])) *
        (holonomyAround A₀ fun τ => (1 + r ^ 2 / 4)⁻¹ •
          (⟨0, 1 - r ^ 2 / 4, r * Real.cos τ, r * Real.sin τ⟩ : ℍ[ℝ])) = -1 := by
  obtain ⟨r₀, hr₀, h⟩ := a.isAdmissible.2.2.2.2.2.1.re_holonomyAround_linkDisc
  obtain ⟨r₁, hr₁, h'⟩ := a.isAdmissible.2.2.2.2.2.1.holonomyAround_linkDisc_mul_self
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr hr' => ?_⟩
  have h1 := h r hr (hr'.trans_le (min_le_left _ _))
  have h2 := h' r hr (hr'.trans_le (min_le_right _ _))
  simp only [linkDisc_circle] at h1 h2
  exact ⟨h1, h2⟩

/-- The holonomy of the model connection of auxiliary data around a closed curve in the
complement of the link and the arc is a unit quaternion: the bundle of the singular bundle data
has the structure group `SU(2)` there. -/
theorem norm_holonomyAround_model (a : AuxData Γ A₀) {c : ℝ → ℍ[ℝ]}
    (hc : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), c τ ∈ Γ.complement) : ‖holonomyAround A₀ c‖ = 1 :=
  a.isAdmissible.2.2.2.2.2.1.norm_holonomyAround hc

/-- The model connection of auxiliary data for the Hopf link with its arc is not bounded on the
complement of the two circles and the arc: it is singular along the arc, since a bounded
connection has holonomy near `1` around small circles. -/
theorem not_bounded_model (a : AuxData greatHopf A₀) :
    ¬ ∃ C : ℝ, ∀ b, ∀ x ∈ greatHopf.complement, ‖A₀ b x‖ ≤ C :=
  a.isAdmissible.2.2.2.2.2.1.not_bounded

/-- The holonomies alone do not make a model singular connection: a link of three circles with an
arc between two of them has a connection, smooth and with imaginary values, that has the
holonomies of a model connection around all small discs and is not flat near the third circle, so
that it is not a model connection.  Near the two circles that the arc joins flatness follows from
the holonomy around the arc. -/
theorem exists_holonomies_and_not_isSingularModel :
    ∃ (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) (A : Form),
      ((∀ a, SmoothOn (A a) Γ.complement) ∧ (∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0) ∧
        ∃ ε > 0, ∀ δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ], ContDiff ℝ ∞ δ →
          (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖δ y‖ = 1 ∧ δ y ∈ thickening ε Γ.singularSet ∧ (y ≠ 0 → δ y ∉ Γ.singularSet)) →
          (∀ i t, δ 0 = toQuaternion (Γ.link i t) →
            LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
              fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
              toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)] →
            (holonomyAround A fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0) ∧
          ∀ s ∈ Set.Ioo (0 : ℝ) 1, δ 0 = toQuaternion (Γ.arcCoe s) →
            LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
              fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv Γ.arcCoe s)] →
            holonomyAround A (fun τ => δ !₂[Real.cos τ, Real.sin τ]) = -1) ∧
      ¬ IsSingularModel Γ A := by
  obtain ⟨Γ, A, h, hcurved⟩ := exists_curved_near_circle
  refine ⟨Γ, A, h, fun ⟨_, _, ε, hε, hflat, _⟩ => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hcurved ε hε
  exact hx' (hflat 0 x hx)

/-- The source's data give auxiliary data: an orbifold metric, an element of a Banach space of
perturbations whose function has a gradient, and a connection of the configuration
space, for which the critical points are non-degenerate and irreducible and the trajectories are
regular, are the metric, the perturbation and the base point of auxiliary data. -/
theorem exists_auxData_of_mem {G : Gram} {F : ℕ → Form → ℝ} {C π : ℕ → ℝ} {θ₀ : Form}
    (hG : IsOrbifoldMetric Γ G) (hP : IsPerturbationSpace Γ.complement G A₀ F C)
    (hπ : π ∈ perturbationSequences C)
    (hgrad : HasDifferentiableGradient Γ.complement G A₀ fun B => ∑' i, π i * F i B)
    (hA₀ : IsSingularModel Γ A₀) (hθ₀ : θ₀ ∈ configurationSpace Γ.complement G A₀)
    (hcrit : ∀ β ∈ criticalSet Γ.complement G A₀ (fun B => ∑' i, π i * F i B),
      HasInjectiveHessian Γ.complement G A₀ (fun B => ∑' i, π i * F i B) β ∧
        IsIrreducible Γ.complement β)
    (hreg : ∀ α ∈ criticalSet Γ.complement G A₀ (fun B => ∑' i, π i * F i B),
      ∀ β ∈ criticalSet Γ.complement G A₀ (fun B => ∑' i, π i * F i B), ∀ A : ℝ → Form,
      IsFlowLine Γ.complement G A₀ (fun B => ∑' i, π i * F i B) α β A →
        IsRegularPath Γ.complement G A₀ (fun B => ∑' i, π i * F i B) A) :
    ∃ a : AuxData Γ A₀, a.metric = G ∧ a.perturbation = (fun B => ∑' i, π i * F i B) ∧
      a.basepoint = θ₀ :=
  ⟨⟨G, fun B => ∑' i, π i * F i B, θ₀, hcrit, hreg, hG,
    ⟨F, C, hP, π, hπ, rfl⟩, hgrad, hA₀, hθ₀⟩, rfl, rfl, rfl⟩

/-- The perturbation of auxiliary data is bounded on the configuration space, as for every
element of the Banach space of perturbations. -/
theorem exists_abs_perturbation_le (a : AuxData Γ A₀) :
    ∃ K, ∀ B ∈ configurationSpace Γ.complement a.metric A₀, |a.perturbation B| ≤ K :=
  exists_abs_le_of_isHolonomyPerturbation a.isAdmissible.2.2.2.1

/-- The perturbation of auxiliary data is smooth along the lines of the configuration space. -/
theorem contDiff_perturbation_line (a : AuxData Γ A₀) {B b : Form}
    (hline : ∀ s : ℝ, B + s • b ∈ configurationSpace Γ.complement a.metric A₀)
    (hb : IsOrbifoldSmooth Γ.complement a.metric A₀ (0, b))
    (hb1 : HasHessianBound Γ.complement a.metric A₀ 0 1 (0, b)) :
    ContDiff ℝ ∞ fun s : ℝ => a.perturbation (B + s • b) :=
  contDiff_line_of_isHolonomyPerturbation a.isAdmissible.2.2.2.1 hline hb hb1

/-- An example with a critical point: the Hopf link of two great circles with its arc has auxiliary
data with the cone metric and the flat model as base point.  The model is a critical point, which is
non-degenerate and irreducible, the constant trajectory at it is regular, and every critical point
is gauge equivalent to it. -/
theorem exists_auxData_greatHopf : ∃ a : AuxData greatHopf hopfModel,
    a.metric = coneMetric hopfFn ∧ a.basepoint = hopfModel ∧
      hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
      HasInjectiveHessian greatHopf.complement a.metric hopfModel a.perturbation hopfModel ∧
      IsIrreducible greatHopf.complement hopfModel ∧
      IsRegularPath greatHopf.complement a.metric hopfModel a.perturbation (fun _ => hopfModel) ∧
      ∀ β ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation,
        ∃ g ∈ gaugeGroup greatHopf.complement, ∀ b, ∀ x ∈ greatHopf.complement,
          β b x = gaugeTransform g hopfModel b x := by
  obtain ⟨a, hG, hθ, -, h0, h1⟩ := FurtherNotions.HopfInstanton.exists_auxData_greatHopf
  exact ⟨a, hG, hθ, h0, (a.isAdmissible.1 _ h0).1, (a.isAdmissible.1 _ h0).2,
    (isRegularPath_const_and_not_isRegularPath_round a h0).1, h1⟩

/-- Every link with an arc has auxiliary data, for each orbifold metric and each model
connection. -/
theorem exists_auxData_metric {G : Gram} (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) :
    ∃ a : AuxData Γ A₀, a.metric = G ∧ a.basepoint = A₀ :=
  let ⟨f, _, h⟩ := hG.exists_isTame hA
  ⟨⟨G, f, A₀, h⟩, rfl, rfl⟩

/-- An example: two unlinked circles with an arc between them have auxiliary data, with the
cone metric, no perturbation and a model connection as base point.  There are no critical
points: a great sphere between the circles meets the arc once, and a bundle with this `w₂` has
no flat connection. -/
theorem exists_auxData_split :
    ∃ a : AuxData splitArcLink splitModel, a.metric = coneMetric splitFn ∧
      a.perturbation = (fun _ => 0) ∧
      criticalSet splitArcLink.complement a.metric splitModel a.perturbation = ∅ := by
  have hU := splitArcLink.isClosed_singularSet.isOpen_compl
  have hV := splitArcLink.complement_eq_inter
  have he : criticalSet splitArcLink.complement (coneMetric splitFn) splitModel (fun _ => 0) = ∅ :=
    Set.eq_empty_of_forall_notMem fun B hB =>
      not_flat_of_mem_configurationSpace_splitModel hB.1 fun a x hx => by
        simpa [PerturbationSanity.variation_const hU hV 0] using hB.2 a x hx
  refine ⟨⟨coneMetric splitFn, fun _ => 0, splitModel, fun β hβ => ?_, fun α hα => ?_,
    isOrbifoldMetric_coneMetric isDefiningFunction_splitFn, isHolonomyPerturbation_zero hU hV,
    fun B _ => ⟨⟨0, PerturbationSanity.isVariation_const _ 0 B⟩, fun u _ c x _ => ?_⟩,
    isSingularModel_splitModel, mem_configurationSpace_self _ _ _⟩, rfl, rfl, he⟩
  · rw [he] at hβ
    exact hβ.elim
  · rw [he] at hα
    exact hα.elim
  · simp only [PerturbationSanity.variation_const hU hV 0]
    exact differentiableAt_const _

end AuxData

end HomologySanity

end SingularInstanton
