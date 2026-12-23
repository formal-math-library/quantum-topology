/-
The complex structure and the pin structure for branes in the cotangent bundle of the line.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.ZeroSection
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Line

/-!
# The complex structure of the cotangent bundle of the line

## Main definitions

* `ComplementaryLemmas.LineBrane.conjEtaSq`: the square of the form `dx + i dξ`.
* `ComplementaryLemmas.LineBrane.linePin`: the pin structure of the line.

## Main results

* `ComplementaryLemmas.LineBrane.compatible_mulI`: the multiplication by `i` is compatible with the
  canonical symplectic form.
* `ComplementaryLemmas.LineBrane.squaredPhase_line`: a trivialization that takes the value `1` at the
  vectors `∂/∂x` has the squared phase `1` on the zero section.
-/

open Function Manifold MicrolocalSheaf Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The complex coordinate of a tangent vector. -/
theorem complexEquiv_apply (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    complexEquiv v = v.1 - v.2 1 * Complex.I := by
  apply Complex.ext <;> simp [complexEquiv, planeEquiv]

/-- The multiplication by `i` takes `(a, b dx)` to `(b, -a dx)`. -/
theorem mulI_apply (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    mulI v = (v.2 1, -v.1 • ContinuousLinearMap.id ℝ ℝ) := by
  apply complexEquiv.injective
  rw [complexEquiv_mulI, complexEquiv_apply, complexEquiv_apply]
  apply Complex.ext <;> simp

/-- The canonical symplectic form of the line. -/
theorem cotangentSymplecticForm_line (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) (u v : ℝ × (ℝ →L[ℝ] ℝ)) :
    (cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun p ![u, v] = v.1 * u.2 1 - u.1 * v.2 1 := by
  have h (ξ : ℝ →L[ℝ] ℝ) (a : ℝ) : ξ a = a * ξ 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [cotangentSymplecticForm_apply, h, h v.2]

/-- The multiplication by `i` is compatible with the canonical symplectic form. -/
theorem compatible_mulI (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) (u v : ℝ × (ℝ →L[ℝ] ℝ)) :
    (cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun p ![mulI u, mulI v] =
        (cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun p ![u, v] ∧
      (u ≠ 0 → 0 < (cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun p ![u, mulI u]) := by
  have h1 (a : ℝ) : (a • ContinuousLinearMap.id ℝ ℝ) 1 = a := mul_one a
  simp only [cotangentSymplecticForm_line, mulI_apply, h1]
  refine ⟨by ring, fun hu => ?_⟩
  by_contra h
  have h2 : u.1 = 0 := by nlinarith
  have h3 : u.2 1 = 0 := by nlinarith
  exact hu (Prod.ext h2 (ContinuousLinearMap.ext_ring h3))

/-- A trivialization that takes the value `1` at the vectors `∂/∂x` has the squared phase `1` on the
zero section. -/
theorem squaredPhase_line
    {η : QuadraticVolumeForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (CotangentBundle 𝓘(ℝ, ℝ) ℝ) 1} {x : ℝ}
    (h : η.toFun ⟨x, 0⟩ (fun _ => ((1, 0) : ℝ × (ℝ →L[ℝ] ℝ))) = 1) :
    squaredPhaseFunction (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (𝓘(ℝ, ℝ).transContinuousLinearEquiv lineEquiv.symm) η
        (fun y => (⟨y, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) x = 1 := by
  unfold squaredPhaseFunction squaredPhase
  rw [(hasMFDerivAt_transContinuousLinearEquiv lineEquiv.symm (hasMFDerivAt_zeroSection x)).mfderiv]
  have h1 (j : Fin 1) : lineEquiv (EuclideanSpace.single j 1) = 1 := by
    fin_cases j
    simp [lineEquiv]
  have h2 : (fun j : Fin 1 => ((lineEquiv (EuclideanSpace.single j 1), 0) : ℝ × (ℝ →L[ℝ] ℝ))) =
      fun _ => (1, 0) := funext fun j => Prod.ext (h1 j) rfl
  exact (congrArg (fun v => Circle.exp (Complex.arg (η.toFun ⟨x, 0⟩ v))) h2).trans (by simp [h])

/-- The form `dx - i dξ` takes the value `1` at the vectors `∂/∂x`. -/
theorem complexEquiv_one : complexEquiv (1, 0) = 1 := by
  rw [complexEquiv_apply]
  simp

/-- The square of the conjugate form `dx + i dξ`. -/
def conjEtaSq :
    QuadraticVolumeForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (CotangentBundle 𝓘(ℝ, ℝ) ℝ) 1 where
  toFun _ v := Complex.conjCLE (complexEquiv (v 0)) ^ 2
  complexStructure _ := -mulI
  complexStructure_sq _ v := by
    refine (congrArg Neg.neg (map_neg mulI (mulI v))).trans ((neg_neg _).trans (mulI_mulI v))
  finrank_eq := etaSq.finrank_eq
  exists_sq _ := by
    have h0 (u : ℝ × (ℝ →L[ℝ] ℝ)) : Complex.conjCLE (complexEquiv (-mulI u)) =
        Complex.I * Complex.conjCLE (complexEquiv u) := by
      rw [map_neg, complexEquiv_mulI]
      simp
    refine ⟨AlternatingMap.ofSubsingleton ℝ _ ℂ 0
      (complexEquiv.trans Complex.conjCLE).toLinearMap, fun h => ?_, fun v j => ?_, fun _ => rfl⟩
    · have h1 := DFunLike.congr_fun h ![complexEquiv.symm 1]
      change Complex.conjCLE (complexEquiv (complexEquiv.symm 1)) = 0 at h1
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      simp at h1
    · fin_cases j
      exact h0 (v 0)
  contDiffWithinAt x v := by
    simp only [mfderivWithin_extChartAt_symm]
    exact contDiffWithinAt_const

/-- The pin structure of the line. -/
def linePin : RelativePinStructure (𝓘(ℝ, ℝ).transContinuousLinearEquiv lineEquiv.symm) one
    (id : ℝ → ℝ) where
  U _ := univ
  isOpen_U _ := isOpen_univ
  mem_U _ := mem_univ _
  chart a := achart _ a
  U_subset _ := by simp [one, chartAt_self_eq]
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  transition _ _ _ := 1
  continuousOn_transition _ _ := @continuousOn_const _ _ (_) (_) _ _
  twistedAd a b y _ _ := by
    rw [pinPlusTwistedAd_one, inv_one, Units.val_one, one_mul, mul_one]
    ext r s
    have h := congrFun (congrArg WithLp.ofLp ((tangentBundleCore
      (𝓘(ℝ, ℝ).transContinuousLinearEquiv lineEquiv.symm) ℝ).coordChange_self (achart _ a) y
        (by simp [chartAt_self_eq]) (EuclideanSpace.single s 1))) r
    refine Eq.trans ?_ h.symm
    simp [Matrix.one_apply]
  twisted_cocycle _ _ _ _ _ _ _ := by simp [one]

end ComplementaryLemmas.LineBrane
