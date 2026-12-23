/-
The Hirzebruch defect is an integer.
-/
import Canon.Lemmas.Bordism.P1.BoundingCoframes
import Canon.Lemmas.Bordism.P1.BoundingDensity
import Canon.Lemmas.Bordism.P1.DefectData
import Canon.Lemmas.Bordism.P1.FrameIntegral
import Canon.Lemmas.Bordism.P1.IntegralConnection

/-!
# The Hirzebruch defect is an integer

The complexified tangent bundle of a filling has two complex frames of equal determinants, each over
an open set, the first of them the given trivialisation near the boundary.  The connection between
them has an integral first Pontryagin number, and the number of the filling does not depend on the
connection.

## Main results

* `BordismB.exists_int_integral_eq`: the relative Pontryagin number of a filling.
* `BordismB.IsHirzebruchDefect.exists_int_eq`: the defect.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β : P1Lift o 0} {s : ℝ}

section Filling

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- A smooth p₁-structure has a parallel connection whose Pontryagin number is an integer. -/
theorem exists_isParallelP1_integral_eq (W : Bounding (𝓡 3) M o) (hβ : IsSmoothP1 β) :
    ∃ (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x))
      (B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
        TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x) (k : ℤ),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsSmoothBilinear B ∧
      IsParallelP1 W β cov B ∧
      integral boundingCorners W.orientation (complexPontryaginForm cov B) = k := by
  obtain ⟨ν, hν0, hν, hνβ⟩ := exists_boundingDensity W hβ
  obtain ⟨T, T', O, O', l, hO, hO', -, hT, hT', hd, hd', hl, hlO, hlO', ε, hε, hc⟩ :=
    W.exists_coframe_pair hβ (ν := fun x => (ν x : ℂ)) (fun x => by
      refine (Complex.ofRealCLM.contDiff.comp_contMDiffAt (hν x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      simp) (fun x => Complex.ofReal_ne_zero.2 (hν0 x)) hνβ
  have h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0 := fun x hx => by
    rw [hd x hx]
    exact Complex.ofReal_ne_zero.2 (hν0 x)
  have h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0 := fun x hx => by
    rw [hd' x hx]
    exact Complex.ofReal_ne_zero.2 (hν0 x)
  have hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)) := fun x hx =>
    (inverse_matrixEnd (h0 x (hlO hx))).1
  have hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x)) := fun x hx =>
    (inverse_matrixEnd (h0' x (hlO' hx))).1
  have hcov := (blendData hT hT' hl hu hu').contMDiffCovariantDerivative_connection
  have hB : IsSmoothBilinear (turnField (blendData hT hT' hl hu hu') mulIBoth) :=
    isSmoothBilinear_turnField
  obtain ⟨k, hk⟩ := exists_int_integral_complexPontryaginForm (W := W) hcov hB hT hT' hl hO hO'
    hlO hlO' (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := W.boundary_eq ▸ hx
      exact (hc p (by rw [hp]; exact hε)).1) h0 h0'
    (fun x hx => (hd' x hx.2).trans (hd x hx.1).symm) (complexForm_blend hT hT' hl hu hu')
  exact ⟨_, _, k, hcov, hB, isParallelP1_blend hT hT' hl hu hu' hε fun p hp =>
    ⟨(hc p hp).1.self_of_nhds, (hc p hp).2⟩, hk⟩

/-- **The relative Pontryagin number of a filling is an integer**, for every parallel connection. -/
theorem exists_int_integral_eq {W : Bounding (𝓡 3) M o} (hβ : IsSmoothP1 β)
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x)}
    {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    (h : IsParallelP1 W β cov B) :
    ∃ k : ℤ, integral boundingCorners W.orientation (complexPontryaginForm cov B) = k := by
  obtain ⟨cov', B', k, hcov', hB', ⟨ε', hε', h'⟩, hk⟩ := exists_isParallelP1_integral_eq W hβ
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨m, D, hD⟩ := Manifold.exists_isAdapted W (isSmoothFamily_const hβ) (max ε ε')
  refine ⟨k, ?_⟩
  rw [← hk, IsParallelUpTo.integral_complexPontryaginForm_eq h hε
      (hD.congr (isSmoothFamily_const hβ) (le_max_left ε ε') fun _ _ => rfl) hcov hB,
    IsParallelUpTo.integral_complexPontryaginForm_eq h' hε'
      (hD.congr (isSmoothFamily_const hβ) (le_max_right ε ε') fun _ _ => rfl) hcov' hB']

end Filling

/-- **The Hirzebruch defect is an integer.** -/
theorem IsHirzebruchDefect.exists_int_eq [T2Space M] (h : IsHirzebruchDefect α s) :
    ∃ n : ℤ, s = n := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have _ : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨β, W, m, cov, B, -, hβ, -, hcov, hB, hp, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_int_integral_eq hβ hcov hB hp
  exact ⟨k - 3 * m, by rw [hk]; push_cast; ring⟩

end BordismB

end
