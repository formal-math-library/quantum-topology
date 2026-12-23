/-
The 3-sphere as a closed bordism with a p₁-structure.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.Bordism.P1.Pullback
import Canon.Lemmas.Manifold.P1Sphere
import Canon.Lemmas.Manifold.QuaternionFrame

/-!
# A p₁-structure of the 3-sphere

The quaternion frame of the 3-sphere gives a p₁-structure on the closed bordism
`BordismB.sphere 2`, with real values. Turning a p₁-structure on a manifold without boundary by
the diagonal matrix `(i, -i, 1)` changes the values, but not the homotopy class: a homotopic
structure need not be real.

## Main results

* `BordismB.sphereStructure`: the p₁-structure of the 3-sphere, real by
  `BordismB.im_sphereStructure`.
* `Manifold.P1Lift.homotopic_twist_turn`: a p₁-structure is homotopic to the turned one, and
  by `Manifold.P1Lift.exists_im_twist_turn_ne` they are not both real.
* `BordismB.isGluing_emptyBordism`: the empty bordism is a unit for gluing.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {k : ℕ}

/-- On a manifold without boundary a p₁-structure is homotopic to the one turned by the diagonal
matrix `(i, -i, 1)`. -/
theorem homotopic_twist_turn [BoundarylessManifold I M] (φ : P1Lift o k) :
    φ.Homotopic (φ.twist (fun _ => P1Sphere.turn) continuous_const
      fun _ => P1Sphere.hasPosDet_turn) := by
  let A : unitInterval → Matrix (Fin 3) (Fin 3) ℂ := fun t => Matrix.diagonal fun i =>
    Complex.exp ((![1, -1, 0] : Fin 3 → ℂ) i * ((Real.pi / 2 * t : ℝ) * Complex.I))
  have hA : Continuous A := Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop)
  have hdet (t : unitInterval) : HasPosDet (A t) := ⟨1, one_pos, by
    rw [Matrix.det_diagonal, ← Complex.exp_sum, Fin.sum_univ_three]
    simp⟩
  have h0 : A 0 = 1 := by
    rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by simp)
  have h1 : A 1 = P1Sphere.turn := by
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    have h : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    fin_cases i <;> simp [h, Complex.exp_neg]
  refine ⟨fun t => φ.twist (fun _ => A t) continuous_const fun _ => hdet t,
    ext_toFun (funext fun x => LinearMap.ext fun u => ?_),
    ext_toFun (funext fun x => LinearMap.ext fun u => ?_), ?_, fun t x hx => ?_⟩
  · rw [twist_toFun, h0, Matrix.one_mulVec]
  · rw [twist_toFun, twist_toFun, h1]
  · exact (hA.comp continuous_fst).matrix_mulVec (φ.continuous_toFun.comp continuous_snd)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- A p₁-structure that is real at a point is not real there when it is turned by the diagonal
matrix `(i, -i, 1)`. -/
theorem exists_im_twist_turn_ne (φ : P1Lift o k) (x : M)
    (h : ∀ u i, (φ.toFun x u i).im = 0) :
    ∃ u i, ((φ.twist (fun _ => P1Sphere.turn) continuous_const
      fun _ => P1Sphere.hasPosDet_turn).toFun x u i).im ≠ 0 := by
  by_contra! h'
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  obtain ⟨r, hr, -, hdet⟩ := φ.det_sign x b
  have hrow (u : (Fin k → ℝ) × TangentSpace I x) : φ.toFun x u 0 = 0 := by
    have h₀ := h' u 0
    rw [twist_toFun, P1Sphere.turn, Matrix.mulVec_diagonal] at h₀
    exact Complex.ext (by simpa using h₀) (h u 0)
  rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun j => hrow _] at hdet
  exact hr (Complex.ofReal_eq_zero.1 hdet.symm)

end Manifold.P1Lift

namespace BordismB

open Manifold

/-- The p₁-structure of the 3-sphere given by its quaternion frame. -/
def sphereStructure : P1Lift (sphere 2).orientation 0 :=
  (P1Lift.ofFraming isFraming_quatFrame).comap
    (ModelChange.preserves_equiv_symm _ _ (sphereOrientation 3))
    ((OverHalfSpace.diffeomorph 3 _ ∞).symm.contMDiff.of_le (by simp)) (by simp)

/-- The p₁-structure of the 3-sphere is real. -/
theorem im_sphereStructure (x : (sphere 2).carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x)
    (i : Fin 3) : (sphereStructure.toFun x u i).im = 0 :=
  Complex.ofReal_im _

/-- The p₁-structure of the 3-sphere is homotopic to one that is not real. -/
theorem exists_homotopic_sphereStructure : ∃ θ : P1Lift (sphere 2).orientation 0,
    sphereStructure.Homotopic θ ∧ ∃ x u i, (θ.toFun x u i).im ≠ 0 := by
  have : BoundarylessManifold (𝓡∂ 3) (sphere 2).carrier := inferInstanceAs (BoundarylessManifold
    (𝓡∂ 3) (OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  obtain ⟨x⟩ := nonempty_sphere_carrier 2
  exact ⟨_, sphereStructure.homotopic_twist_turn, x,
    sphereStructure.exists_im_twist_turn_ne x (im_sphereStructure x)⟩

/-- A bordism out of an empty manifold is a gluing of the empty bordism and itself. -/
theorem isGluing_emptyBordism {m : ℕ} {M P : ClosedOrientedManifold m} [IsEmpty M.carrier]
    (W : BordismB M P) :
    BordismB.IsGluing (emptyBordism M M) W W (fun w => isEmptyElim w) id :=
  .mk continuous_of_discreteTopology continuous_id (fun w => isEmptyElim w) Function.injective_id
    (by simp) (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => W.orientation.preservesAt_id w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩

end BordismB
