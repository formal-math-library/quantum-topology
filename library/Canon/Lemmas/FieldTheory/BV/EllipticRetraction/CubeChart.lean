/-
Coordinates at a point into the open unit cube, with a smooth inverse on the whole space.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates into the cube

Near every point of an `n`-manifold there are coordinates with values in the open unit cube, a
smooth map from all of coordinate space that inverts them, and a cut-off function with which
smooth functions of the coordinates become smooth functions on the manifold.

## Main definitions

* `BVTheory.CubeChart`: the data.
* `BVTheory.CubeChart.lift`: a function of the coordinates as a function on the manifold.

## Main results

* `BVTheory.exists_cubeChart`: existence inside a given open set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

/-- Coordinates on an open `source` with values in the open unit cube. -/
structure CubeChart (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- Where the coordinates count. -/
  source : Set M
  /-- It is open. -/
  isOpen_source : IsOpen source
  /-- Their values. -/
  target : Set (Fin n → ℝ)
  /-- It is open. -/
  isOpen_target : IsOpen target
  /-- It lies in the cube. -/
  target_subset : target ⊆ EllipticTorus.openCube (Fin n)
  /-- The coordinates. -/
  coord : M → Fin n → ℝ
  /-- The inverse, extended to the whole space. -/
  param : (Fin n → ℝ) → M
  /-- On the source they are the coordinates of a chart, translated. -/
  exists_chart_eq : ∃ (x₀ : M) (v : Fin n → ℝ), source ⊆ (extChartAt (𝓡 n) x₀).source ∧
    ∀ y ∈ source, coord y = EuclideanSpace.equiv (Fin n) ℝ (extChartAt (𝓡 n) x₀ y) + v
  /-- The coordinates are smooth. -/
  contMDiffOn_coord : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ coord source
  /-- The inverse is smooth. -/
  contMDiff_param : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ param
  /-- The coordinates take the source to the target. -/
  coord_mem : ∀ y ∈ source, coord y ∈ target
  /-- The inverse takes the target to the source. -/
  param_mem : ∀ z ∈ target, param z ∈ source
  /-- It is a left inverse. -/
  param_coord : ∀ y ∈ source, param (coord y) = y
  /-- It is a right inverse. -/
  coord_param : ∀ z ∈ target, coord (param z) = z
  /-- The cut-off. -/
  cutoff : M → ℝ
  /-- It is one on the source. -/
  cutoff_eq_one : ∀ y ∈ source, cutoff y = 1
  /-- With it functions of the coordinates are smooth everywhere. -/
  contMDiff_cutoff_mul : ∀ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => cutoff y * g (coord y)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

namespace CubeChart

variable (e : CubeChart n M) {N : ℕ}

/-- A function of the coordinates, cut off. -/
def lift {W : Type*} [SMul ℝ W] (g : (Fin n → ℝ) → W) (y : M) : W := e.cutoff y • g (e.coord y)

/-- The lift of a smooth function is smooth. -/
theorem contMDiff_lift {g : (Fin n → ℝ) → Fin N → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (e.lift g) :=
  contMDiff_pi_space.2 fun a => e.contMDiff_cutoff_mul _ (contDiff_pi.1 hg a)

/-- On the target the lift is the function. -/
theorem lift_param {W : Type*} [AddCommGroup W] [Module ℝ W] (g : (Fin n → ℝ) → W)
    {z : Fin n → ℝ} (hz : z ∈ e.target) : e.lift g (e.param z) = g z := by
  rw [lift, e.cutoff_eq_one _ (e.param_mem z hz), e.coord_param z hz, one_smul]

/-- Near a point of the source a map is the lift of its coordinate expression. -/
theorem lift_eventuallyEq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : M → W) {y : M} (hy : y ∈ e.source) :
    e.lift (fun z => u (e.param z)) =ᶠ[𝓝 y] u :=
  (e.isOpen_source.eventually_mem hy).mono fun w hw => by
    rw [lift, e.cutoff_eq_one w hw, e.param_coord w hw, one_smul]

end CubeChart

/-- **Coordinates into the cube** near a point, inside an open set. -/
theorem exists_cubeChart [T2Space M] [IsManifold (𝓡 n) ∞ M] {U : Set M} (hU : IsOpen U) {x₀ : M}
    (hx₀ : x₀ ∈ U) : ∃ e : CubeChart n M, x₀ ∈ e.source ∧ e.source ⊆ U := by
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set e := extChartAt (𝓡 n) x₀
  let z₀ : Fin n → ℝ := fun _ => 1 / 2
  let κ : M → Fin n → ℝ := fun y => L (e y) - L (e x₀) + z₀
  let γ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z => L.symm (z - z₀ + L (e x₀))
  have hγ : ContDiff ℝ ∞ γ :=
    L.symm.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hγκ : ∀ y, γ (κ y) = e y := fun y => by simp [γ, κ]
  have hcube : IsOpen (EllipticTorus.openCube (Fin n)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hz₀ : z₀ ∈ γ ⁻¹' e.target ∩ EllipticTorus.openCube (Fin n) :=
    ⟨by simp [γ, e], fun i _ => by constructor <;> norm_num [z₀]⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    (((isOpen_extChartAt_target (I := 𝓡 n) x₀).preimage hγ.continuous).inter hcube) z₀ hz₀
  obtain ⟨b, hb⟩ : ∃ b : ContDiffBump z₀, b.rIn = R / 4 ∧ b.rOut = R / 2 :=
    ⟨⟨R / 4, R / 2, by positivity, by linarith⟩, rfl, rfl⟩
  let q : (Fin n → ℝ) → Fin n → ℝ := fun z => z₀ + b z • (z - z₀)
  have hq : ∀ z, q z ∈ Metric.ball z₀ R := fun z => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖z - z₀‖ R with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm, hb.2]; linarith), zero_mul]
      exact hR
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  let ρ : (Fin n → ℝ) → M := fun z => e.symm (γ (q z))
  have hρ : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ ρ :=
    (contMDiffOn_extChartAt_symm x₀).comp_contMDiff (hγ.comp hqs).contMDiff
      fun z => (hball (hq z)).1
  have hq1 : ∀ z ∈ Metric.ball z₀ (R / 4), q z = z := fun z hz => by
    have h1 : b z = 1 := b.one_of_mem_closedBall (by
      rw [hb.1]; exact Metric.ball_subset_closedBall hz)
    simp [q, h1]
  have hκρ : ∀ z ∈ Metric.ball z₀ (R / 4), κ (ρ z) = z := fun z hz => by
    have h3 : γ z ∈ e.target := (hball (hq1 z hz ▸ hq z)).1
    simp only [ρ, κ, hq1 z hz, e.right_inv h3]
    simp [γ]
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction (𝓡 n) x₀) := inferInstance
  set S := (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source
  have hκs : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ κ S :=
    ((L.contDiff.sub contDiff_const).add contDiff_const).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  let O₁ : Set M := interior {y | χ y = 1} ∩ S ∩ U
  let O : Set M := O₁ ∩ κ ⁻¹' Metric.ball z₀ (R / 4)
  have hO : IsOpen O :=
    (hκs.continuousOn.mono (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage
      ((isOpen_interior.inter (chartAt _ x₀).open_source).inter hU) Metric.isOpen_ball
  have hOρ : ∀ y ∈ O, ρ (κ y) = y := fun y hy => by
    simp only [ρ, hq1 _ hy.2, hγκ]
    exact e.left_inv (by rw [extChartAt_source]; exact hy.1.1.2)
  refine ⟨{
    source := O
    isOpen_source := hO
    target := Metric.ball z₀ (R / 4) ∩ ρ ⁻¹' O
    isOpen_target := Metric.isOpen_ball.inter (hO.preimage hρ.continuous)
    target_subset := fun z hz => (hball (Metric.ball_subset_ball (by linarith) hz.1)).2
    coord := κ
    param := ρ
    exists_chart_eq := ⟨x₀, z₀ - L (e x₀),
      fun y hy => by rw [extChartAt_source]; exact hy.1.1.2, fun y _ => by
        show L (e y) - L (e x₀) + z₀ = L (e y) + (z₀ - L (e x₀))
        abel⟩
    contMDiffOn_coord := hκs.mono fun y hy => hy.1.1.2
    contMDiff_param := hρ
    coord_mem := fun y hy => ⟨hy.2, show ρ (κ y) ∈ O by rwa [hOρ y hy]⟩
    param_mem := fun z hz => hz.2
    param_coord := hOρ
    coord_param := fun z hz => hκρ z hz.1
    cutoff := χ
    cutoff_eq_one := fun y hy => interior_subset (s := {w | χ w = 1}) hy.1.1.1
    contMDiff_cutoff_mul := fun g hg =>
      χ.contMDiff_smul (hg.contMDiff.comp_contMDiffOn hκs) }, ⟨⟨⟨?_, mem_chart_source _ x₀⟩, hx₀⟩,
        ?_⟩, fun y hy => hy.1.2⟩
  · exact mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one
  · show κ x₀ ∈ Metric.ball z₀ (R / 4)
    simp [κ, hR]

end BVTheory
