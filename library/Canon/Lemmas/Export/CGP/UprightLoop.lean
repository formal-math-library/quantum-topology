/-
Upright loops of any radius and drawings in the model cube.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Skein.Module.RibbonCoefficients
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Test graphs of space

The upright loop of radius `ρ` is the round circle of the cube of diagrams mapped onto the circle
`y² + z² = ρ²` of the plane `x = 0`; a diagram without ends is drawn in the model cube `[-1, 1]³`
by the affine map of the cubes.

## Main definitions

* `Export.uprightLoop`: the loop of radius `ρ`.
* `Export.inModelCube`: the drawing of a diagram in the model cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The affine map that stands the round circle up and gives it the radius `ρ`. -/
def standUpBy (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (4 * ρ * (p.2.2 - 1 / 2), 4 * ρ * (p.1 - 1 / 2), 4 * ρ * (p.2.1 - 1 / 2))

theorem preserves_standUpBy {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (fun q => ofCoords3 (standUpBy ρ q)) p := by
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (4 * ρ) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hd : HasFDerivAt (standUpBy ρ) A p := by
    have h : standUpBy ρ = fun q => A q + (-(2 * ρ), -(2 * ρ), -(2 * ρ)) := by
      funext q
      simp [standUpBy, A, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [h]
    exact A.hasFDerivAt.add_const _
  refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
    (preservesAt_space_of_det3_pos (f := standUpBy ρ) (q := p) ?_)
    (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
    (hd.differentiableAt.mdifferentiableAt)
  rw [hd.fderiv]
  simp [A, det3]
  positivity

/-- The upright loop of radius `ρ`, coloured `X`. -/
def uprightLoop (ρ : ℝ) (hρ : 0 < ρ) (X : C) :
    InManifold C (Manifold.Orientation.euclidean 3) :=
  (InManifold.Drawing.mk (Diagram.roundAnnulus X true) univ (fun q => ofCoords3 (standUpBy ρ q))
    isOpen_univ (subset_univ _)
    (contMDiff_iff_contDiff.2 ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).contDiff.comp
      (by unfold standUpBy; fun_prop))).contMDiffOn
    (fun p _ q _ h => by
      have h' := injective_ofCoords3 h
      simp [standUpBy, hρ.ne'] at h'
      exact Prod.ext h'.2.1 (Prod.ext h'.2.2 h'.1))
    fun p _ => preserves_standUpBy hρ p).graph

/-- Every point of the upright loop lies on its circle. -/
theorem mem_support_uprightLoop {ρ : ℝ} (hρ : 0 < ρ) {X : C} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (uprightLoop ρ hρ X).support) : x 0 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 := by
  rw [InManifold.support_eq_figure] at hx
  rcases hx with ⟨_, ⟨_, ⟨_, s, _, a, _, b, _, c, rfl⟩, rfl⟩, rfl⟩ | hx
  · change ofCoords3 (standUpBy ρ (roundStrand s)) 0 = 0 ∧
      ofCoords3 (standUpBy ρ (roundStrand s)) 1 ^ 2 +
        ofCoords3 (standUpBy ρ (roundStrand s)) 2 ^ 2 = ρ ^ 2
    rw [ofCoords3_apply]
    refine ⟨by simp [standUpBy, roundStrand], ?_⟩
    simp [standUpBy, roundStrand]
    ring_nf
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  · obtain ⟨w, hw, -⟩ := mem_iUnion₂.1 hx
    obtain ⟨_, ⟨e, -⟩, -⟩ := hw
    exact e.elim0

/-- The upright loop has a strand of its colour over every angle. -/
theorem exists_strand_uprightLoop {ρ : ℝ} (hρ : 0 < ρ) (X : C) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ z ∈ (uprightLoop ρ hρ X).strands,
      z.1 = !₂[0, ρ * Real.cos θ, ρ * Real.sin θ] ∧ z.2.2.2 = X := by
  have hs : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1 (by positivity), (div_le_one (by positivity)).2 hθ.2⟩
  refine ⟨_, ⟨_, ⟨(⟨0, Nat.one_pos⟩ : Fin 1), θ / (2 * Real.pi), hs, 1, one_pos, 1, one_pos, 0,
    rfl⟩, rfl⟩, ?_, rfl⟩
  show ofCoords3 (standUpBy ρ (roundStrand (θ / (2 * Real.pi)))) = _
  rw [ofCoords3_apply]
  have h : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  ext i
  fin_cases i <;> simp [standUpBy, roundStrand, h] <;> ring

/-- The affine map `(x, y, t) ↦ (2x - 1, 2y - 1, 2t - 1)` of the cubes. -/
def ontoModelCube (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords3 (2 * p.1 - 1, 2 * p.2.1 - 1, 2 * p.2.2 - 1)

theorem preserves_ontoModelCube (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) ontoModelCube p := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (2 * q.1 - 1, 2 * q.2.1 - 1, 2 * q.2.2 - 1)
  have hd : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
    have h : f = fun q => ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q + (-1, -1, -1) := by
      funext q
      simp [f, sub_eq_add_neg, Prod.ext_iff]
    rw [h]
    exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.add_const _
  refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
    (preservesAt_space_of_det3_pos (f := f) (q := p) ?_)
    (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
    (hd.differentiableAt.mdifferentiableAt)
  rw [hd.fderiv]
  norm_num [det3]

/-- The drawing of a diagram in the model cube. -/
def inModelCube (E : RibbonGraphB.Diagram (Boundary.empty (C := C)) Boundary.empty) :
    InManifold C (Manifold.Orientation.euclidean 3) :=
  (InManifold.Drawing.mk E univ ontoModelCube isOpen_univ (subset_univ _)
    (contMDiff_iff_contDiff.2 ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).contDiff.comp
      (by fun_prop))).contMDiffOn
    (fun p _ q _ h => by
      have h' := injective_ofCoords3 h
      simp at h'
      exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2))
    fun p _ => preserves_ontoModelCube p).graph

/-- A drawn diagram without ends lies in the open cube. -/
theorem abs_lt_one_of_mem_support_inModelCube (E : RibbonGraphB.Diagram (Boundary.empty (C := C)) Boundary.empty) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (inModelCube E).support)
    (i : Fin 3) : |x i| < 1 := by
  rw [show (inModelCube E).support = _ from InManifold.Drawing.support_graph _] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := support_subset_openCube_of_pts_eq_empty E rfl rfl hq
  show |ontoModelCube q i| < 1
  rw [ontoModelCube, ofCoords3_apply, abs_lt]
  fin_cases i <;> simp <;> constructor <;> linarith

/-- The figure of a drawn diagram without ends in the closed cube is the whole image. -/
theorem part_inModelCube (E : RibbonGraphB.Diagram (Boundary.empty (C := C)) Boundary.empty) :
    ManifoldFigure.part (inModelCube E).figure {p | ∀ i, |p i| ≤ 1} =
      Figure.image (𝓡 3) ontoModelCube E.figure := by
  refine Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, fun i => ?_⟩⟩)
    (Set.ext fun w => ⟨And.left, fun h => ⟨h, w.1 ⟨(0, 0), by simp [unitSquare]⟩,
      mem_range_self _, fun i => ?_⟩⟩)
  · refine (abs_lt_one_of_mem_support_inModelCube E ?_ i).le
    rw [InManifold.support_eq_figure]
    exact .inl ⟨z, h, rfl⟩
  · refine (abs_lt_one_of_mem_support_inModelCube E ?_ i).le
    rw [InManifold.support_eq_figure]
    exact .inr (mem_iUnion₂.2 ⟨w, h, mem_range_self _⟩)

end Export

end
