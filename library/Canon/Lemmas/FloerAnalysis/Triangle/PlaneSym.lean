/-
The plane and the torus of two angles as their first symmetric products, for tests of triangles.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTriangle
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# Triangles of the plane and of the torus in first symmetric products

## Main results

* `FloerAnalysis.TriangleModel.symDisk`: a disk of the plane in the first symmetric product.
* `FloerAnalysis.TriangleModel.lineAngle_lines`: the angles between the three lines.
* `FloerAnalysis.TriangleModel.isBoundaryAngle_torus`, `isCornerAngle_torus`: boundary and corner
  angles of the straight circles.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FloerAnalysis

namespace TriangleModel

open PlaneTriangle

/-- The family of the one set `A`. -/
def single {S : Type*} (A : Set S) : Fin 1 → Set S := fun _ => A

/-- The plane and its first symmetric product. -/
def planeSym : (Fin 1 → ℂ) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 :=
  CoefficientDiffeomorph.plane 1

/-- A point of the plane as a point of the first symmetric product. -/
def pt (w : ℂ) : SymmetricProductSpace ℂ 1 := SymmetricProductSpace.mk fun _ => w

/-- A disk of the plane as a disk of the first symmetric product. -/
def symDisk (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1) :=
  (planeSym.toHomeomorph : C(Fin 1 → ℂ, SymmetricProductSpace ℂ 1)).comp (planeDisk u)

/-- The value of `symDisk`. -/
theorem symDisk_apply (u : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1) :
    symDisk u z = pt (u z) :=
  CoefficientDiffeomorph.plane_apply 1 _

/-- The quotient map is the diffeomorphism. -/
theorem planeSym_comp : (planeSym : (Fin 1 → ℂ) → _) ∘ (fun p : Fin 1 → ℂ => p) =
    SymmetricProductSpace.mk :=
  funext (CoefficientDiffeomorph.plane_apply 1)

/-- Every disk of the first symmetric product comes from the plane. -/
theorem exists_eq_symDisk (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)) :
    ∃ u, symDisk u = U := by
  refine ⟨⟨fun z => planeSym.symm (U z) 0, (continuous_apply 0).comp
    (planeSym.symm.continuous.comp U.continuous)⟩, ContinuousMap.ext fun z => ?_⟩
  rw [symDisk_apply, pt, ← CoefficientDiffeomorph.plane_apply 1]
  refine (congrArg planeSym (funext fun k => ?_)).trans (planeSym.apply_symm_apply (U z))
  rw [Subsingleton.elim k 0]
  rfl

/-- A point lies on the torus of one set exactly when it lies in the set. -/
theorem mk_mem_torus_single_iff {S : Type*} [TopologicalSpace S] {A : Set S} (p : Fin 1 → S) :
    SymmetricProductSpace.mk p ∈ torus (single A) ↔ p 0 ∈ A := by
  constructor
  · rintro ⟨q, hq, h⟩
    rw [← TorusModel.mk_injective h]
    exact hq 0
  · intro h
    refine ⟨p, fun k => ?_, rfl⟩
    rw [Subsingleton.elim k 0]
    exact h

/-- Multiplicities in the first symmetric product of the plane are those in the plane. -/
theorem hasMultiplicity_symDisk_iff {w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {n : ℤ} :
    HasMultiplicity SymmetricProductSpace.mk w (symDisk u) n ↔
      HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk u) n :=
  ComplexTransport.hasMultiplicity_comp_iff planeSym.toHomeomorph.injective
    (fun p => congrFun planeSym_comp p) w _ n

/-- A line of constant tangent direction: its tangent vectors are the real multiples of `v`. -/
theorem tangent_lines {p τ : ℂ} :
    (p ∈ horizontal → IsTangentVector horizontal p τ → ∃ r : ℝ, τ = r * 1) ∧
      (p ∈ vertical → IsTangentVector vertical p τ → ∃ r : ℝ, τ = r * I) ∧
      (p ∈ oblique → IsTangentVector oblique p τ →
        ∃ r : ℝ, τ = r * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (I - 1))) := by
  refine ⟨fun hp h => (isTangentVector_horizontal_iff hp).1 h,
    fun hp h => (isTangentVector_vertical_iff hp).1 h, fun hp h => ?_⟩
  obtain ⟨r, rfl⟩ := (isTangentVector_oblique_iff hp).1 h
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨r * Real.sqrt 2, ?_⟩
  rw [← mul_assoc, ← ofReal_mul, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- The squares of the unit vectors of the three lines. -/
theorem sq_unit_vectors : (1 : ℂ) ^ 2 = Complex.exp ((0 : ℝ) * I) ∧
    I ^ 2 = Complex.exp ((π : ℝ) * I) ∧
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (I - 1)) ^ 2 = Complex.exp ((3 * π / 2 : ℝ) * I) := by
  refine ⟨by simp, by simp, ?_⟩
  have he : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [← coe_circlePt, coe_circlePt_three_pi_div_two]
  rw [he, mul_pow, ← ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  apply Complex.ext <;> norm_num [pow_two]

/-- The angles between the directions of the three lines. -/
theorem lineAngle_lines : lineAngle 1 I = π / 2 ∧ lineAngle I (I - 1) = π / 4 ∧
    lineAngle 1 (I - 1) = 3 * π / 4 ∧ lineAngle (I - 1) I = 3 * π / 4 := by
  have hne : ((1 : ℂ) / (I - 1)).im ≠ 0 := by simp [Complex.normSq_apply]
  have hne' : ((I - 1 : ℂ) / I).im ≠ 0 := by simp
  have e1 := isCornerAngle_one (Θ := lineAngle (I - 1) 1)
  rw [isCornerAngle_iff_of (va := I - 1) (vb := 1) (by simp [oblique])
    (fun τ => isTangentVector_oblique_iff (by simp [oblique]))
    (fun τ => isTangentVector_horizontal_iff (by simp [horizontal])) hne] at e1
  have e2 := PlaneTriangle.isCornerAngle_I (Θ := lineAngle I (I - 1))
  rw [isCornerAngle_iff_of (va := I) (vb := I - 1) (by simp [vertical])
    (fun τ => isTangentVector_vertical_iff (by simp [vertical]))
    (fun τ => isTangentVector_oblique_iff (by simp [oblique])) hne'] at e2
  exact ⟨lineAngle_one_I, e2.1 rfl, by linarith [lineAngle_add_lineAngle hne, e1.1 rfl],
    by linarith [lineAngle_add_lineAngle hne', e2.1 rfl]⟩

/-- The angles at the vertices in the other order. -/
theorem isCornerAngle_reverse :
    (∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single horizontal) (single oblique)
        (fun _ => (1 : ℂ)) Θ ↔ Θ = 3 * π / 4) ∧
      ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single oblique) (single vertical)
        (fun _ => I) Θ ↔ Θ = 3 * π / 4 := by
  obtain ⟨-, -, h1, h2⟩ := lineAngle_lines
  refine ⟨fun Θ => ?_, fun Θ => ?_⟩ <;> unfold single
  · rw [isCornerAngle_iff_of (va := 1) (vb := I - 1) (by simp [horizontal])
      (fun τ => isTangentVector_horizontal_iff (by simp [horizontal]))
      (fun τ => isTangentVector_oblique_iff (by simp [oblique])) (by simp), h1]
  · rw [isCornerAngle_iff_of (va := I - 1) (vb := I) (by simp [oblique])
      (fun τ => isTangentVector_oblique_iff (by simp [oblique]))
      (fun τ => isTangentVector_vertical_iff (by simp [vertical]))
      (by simp [Complex.div_im, Complex.normSq_apply]), h2]

section Torus

open TorusTriangle AngleTorus

/-- The torus of two angles and its first symmetric product. -/
def torusSym : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
    SymmetricProductSpace AngleTorus 1 :=
  ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
    TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩

/-- The point of the torus over `w`, in the first symmetric product. -/
def torusPt (w : ℂ) : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ => proj w

/-- A constant tangent direction along an arc gives a constant boundary angle. -/
theorem isBoundaryAngle_torus {A : Set AngleTorus} {t₀ t₁ g : ℝ} {w : ℂ} (hw : w ≠ 0)
    {W : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hmem : ∀ t ∈ Icc t₀ t₁, W (circlePt t) 0 ∈ A) (htan : ∀ p ∈ A, IsTangentVector A p w)
    (hsq : w ^ 2 = ((‖w‖ : ℂ) ^ 2) * Complex.exp (g * I)) :
    IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (single A) W
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ fun _ => g := by
  refine ⟨continuousOn_const, fun t => W (circlePt t), fun _ _ => w, fun _ => w,
    fun t ht => ⟨?_, fun k => ?_, ?_, hw, by rw [hsq]; push_cast; ring⟩⟩
  · have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  · rw [Subsingleton.elim k 0]
    exact ⟨hmem t ht, htan _ (hmem t ht)⟩
  · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (Complex.exp (t * I)) (W (circlePt t)) fun _ => w).trans (by simp [scalar])).symm

/-- A corner angle of two circles at a common point is the angle of their tangent lines. -/
theorem isCornerAngle_torus {A B : Set AngleTorus} {p : AngleTorus} {va vb : ℂ} (hp : p ∈ A)
    (ha : IsTangentVector A p va) (ha0 : va ≠ 0) (hb : IsTangentVector B p vb) (hb0 : vb ≠ 0) :
    IsCornerAngle (fun q : Fin 1 → AngleTorus => q) (single A) (single B) (fun _ => p)
      (lineAngle va vb) :=
  ⟨fun _ => p, fun _ => va, fun _ => vb, rfl,
    fun _ => ⟨hp, ha, ha0, by show IsTangentVector (⋃ _ : Fin 1, B) p vb; rwa [iUnion_const], hb0⟩, by simp⟩

end Torus

end TriangleModel

end FloerAnalysis
