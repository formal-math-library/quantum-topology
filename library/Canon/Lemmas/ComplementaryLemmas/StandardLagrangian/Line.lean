/-
Plane curves as Lagrangian submanifolds and as branes of the cotangent bundle of the line.
-/
import Canon.Geometry.Manifold.CotangentBundle.SymplecticForm
import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.ComplementaryLemmas.Cotangent.ModelEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Plane curves in the cotangent bundle of the line

The cotangent bundle of the line is the plane with the coordinates `x, ξ`. A smooth plane curve
whose velocity does not vanish, and which is a homeomorphism onto its image, is a Lagrangian
submanifold. It is a brane for the square of `dx - i dξ`: its grading is the angle of the velocity,
divided by `-π`.

## Main definitions

* `ComplementaryLemmas.LineBrane.curve c`: the plane curve `c` in the cotangent bundle of the line.
* `ComplementaryLemmas.LineBrane.etaSq`: the square of the form `dx - i dξ`.
* `ComplementaryLemmas.LineBrane.one`: the cocycle that is constantly `1`.
* `ComplementaryLemmas.LineBrane.braneStructure`: the brane structure of a plane curve.

## Main results

* `ComplementaryLemmas.LineBrane.isSmoothEmbedding_curve`: the curve is smoothly embedded.
* `ComplementaryLemmas.LineBrane.isLagrangianEmbedding_curve`: it is Lagrangian.
-/

open Function Manifold MicrolocalSheaf Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The plane curve `c` as a curve in the cotangent bundle of the line: the point `(x, ξ)` of the
plane is the covector `ξ dx` at `x`. -/
def curve (c : ℝ → ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 1)) : CotangentBundle 𝓘(ℝ, ℝ) ℝ :=
  ofPair ((c (v 0)).1, (c (v 0)).2 • ContinuousLinearMap.id ℝ ℝ)

/-- The plane as the product of the line and its dual space. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] ℝ × (ℝ →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, p.2 • ContinuousLinearMap.id ℝ ℝ)
      invFun := fun q => (q.1, q.2 1)
      map_add' := fun p q => by rw [Prod.snd_add, add_smul]; rfl
      map_smul' := fun a p => by rw [Prod.smul_snd, smul_assoc]; rfl
      left_inv := fun p => Prod.ext rfl (mul_one p.2)
      right_inv := fun q => Prod.ext rfl (ContinuousLinearMap.ext_ring (mul_one (q.2 1))) }

/-- The Euclidean space of dimension one as the line. -/
def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The derivative of a plane curve whose velocity is `p`. -/
def curveDeriv (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ) :=
  (lineEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight (planeEquiv p)

/-- The derivative is injective when the velocity is not zero. -/
theorem injective_curveDeriv {p : ℝ × ℝ} (hp : p ≠ 0) : Injective (curveDeriv p) :=
  (smul_left_injective ℝ ((map_ne_zero_iff _ planeEquiv.injective).2 hp)).comp lineEquiv.injective

variable {c : ℝ → ℝ × ℝ}

/-- The derivative of a plane curve, read in the product of the line and its dual space. -/
theorem hasFDerivAt_planeEquiv_comp {v : EuclideanSpace ℝ (Fin 1)} {p : ℝ × ℝ}
    (hc : HasDerivAt c p (v 0)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => planeEquiv (c (v 0))) (curveDeriv p) v :=
  (planeEquiv.hasFDerivAt.comp v (hc.hasFDerivAt.comp v lineEquiv.hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun w => map_smul planeEquiv (w 0) p)

/-- The derivative of the curve in the cotangent bundle. -/
theorem hasMFDerivAt_curve {v : EuclideanSpace ℝ (Fin 1)} {p : ℝ × ℝ}
    (hc : HasDerivAt c p (v 0)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (curve c) v
      (curveDeriv p) :=
  hasMFDerivAt_ofPair (hasFDerivAt_planeEquiv_comp hc)

/-- A smooth plane curve whose velocity does not vanish, and which is a homeomorphism onto its
image, is smoothly embedded in the cotangent bundle of the line. -/
theorem isSmoothEmbedding_curve (hc : ContDiff ℝ ∞ c) (hd : ∀ u, deriv c u ≠ 0)
    (he : Topology.IsEmbedding c) : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ (curve c) := by
  refine isSmoothEmbedding_ofPair (g := fun v : EuclideanSpace ℝ (Fin 1) => planeEquiv (c (v 0)))
    (planeEquiv.contDiff.comp (hc.comp lineEquiv.contDiff)) (fun v => ?_)
    (planeEquiv.toHomeomorph.isEmbedding.comp (he.comp lineEquiv.toHomeomorph.isEmbedding))
  rw [(hasFDerivAt_planeEquiv_comp (hc.differentiable (by simp) (v 0)).hasDerivAt).fderiv]
  exact injective_curveDeriv (hd (v 0))

/-- Such a curve is a Lagrangian submanifold of the cotangent bundle of the line. -/
theorem isLagrangianEmbedding_curve (hc : ContDiff ℝ ∞ c) (hd : ∀ u, deriv c u ≠ 0)
    (he : Topology.IsEmbedding c) : (cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).IsLagrangianEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (curve c) := by
  have h (v : EuclideanSpace ℝ (Fin 1)) := (hasMFDerivAt_curve
    (hc.differentiable (by simp) (v 0)).hasDerivAt).mfderiv
  refine ⟨⟨(isSmoothEmbedding_curve hc hd he).isEmbedding,
    (isSmoothEmbedding_curve hc hd he).contMDiff, fun v => ?_⟩, ?_, fun v a b => ?_⟩
  · rw [h v]
    exact injective_curveDeriv (hd (v 0))
  · rw [← planeEquiv.toLinearEquiv.finrank_eq]
    simp
  · rw [h v]
    refine (extDeriv_cotangentOneForm 𝓘(ℝ, ℝ) _ (curveDeriv (deriv c (v 0)) a)
      (curveDeriv (deriv c (v 0)) b)).trans ?_
    change lineEquiv a * ((deriv c (v 0)).2 * (lineEquiv b * (deriv c (v 0)).1)) -
      lineEquiv b * ((deriv c (v 0)).2 * (lineEquiv a * (deriv c (v 0)).1)) = 0
    ring

/-- The tangent spaces of the plane as the complex line: the vector `(a, b dx)` is `a - i b`. -/
def complexEquiv : (ℝ × (ℝ →L[ℝ] ℝ)) ≃L[ℝ] ℂ :=
  planeEquiv.symm.trans (Complex.equivRealProdCLM.symm.trans Complex.conjCLE)

/-- Multiplication by `i` on the tangent spaces of the plane. -/
def mulI : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ) :=
  (complexEquiv.symm : ℂ →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ)) ∘L
    (Complex.I • (complexEquiv : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℂ))

/-- In the complex coordinate the map is the multiplication by `i`. -/
theorem complexEquiv_mulI (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    complexEquiv (mulI v) = Complex.I * complexEquiv v :=
  complexEquiv.apply_symm_apply _

/-- The square of the multiplication by `i` is `-1`. -/
theorem mulI_mulI (v : ℝ × (ℝ →L[ℝ] ℝ)) : mulI (mulI v) = -v := by
  apply complexEquiv.injective
  rw [complexEquiv_mulI, complexEquiv_mulI, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]

/-- The inverse of a chart of the cotangent bundle of the line has the identity as derivative. -/
theorem mfderivWithin_extChartAt_symm (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (y v : ℝ × (ℝ →L[ℝ] ℝ)) :
    mfderivWithin 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) p).symm
      (range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))) y v = v := by
  have h1 : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) = univ := by simp
  have h2 : ((extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) p).symm :
      ℝ × (ℝ →L[ℝ] ℝ) → CotangentBundle 𝓘(ℝ, ℝ) ℝ) = fun z => ofPair (id z) :=
    funext fun z => chartAt_cotangentModel_symm_apply p z
  rw [h1, mfderivWithin_univ, h2, (hasMFDerivAt_ofPair (hasFDerivAt_id y)).mfderiv]
  rfl

/-- The square of the form `dx - i dξ` on the cotangent bundle of the line. -/
def etaSq : QuadraticVolumeForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (CotangentBundle 𝓘(ℝ, ℝ) ℝ) 1 where
  toFun _ v := complexEquiv (v 0) ^ 2
  complexStructure _ := mulI
  complexStructure_sq _ v := mulI_mulI v
  finrank_eq := complexEquiv.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex
  exists_sq _ := by
    refine ⟨AlternatingMap.ofSubsingleton ℝ _ ℂ 0 complexEquiv.toLinearMap, fun h => ?_,
      fun v j => ?_, fun _ => rfl⟩
    · have h1 := DFunLike.congr_fun h ![complexEquiv.symm 1]
      change complexEquiv (complexEquiv.symm 1) = 0 at h1
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      exact one_ne_zero h1
    · fin_cases j
      exact complexEquiv_mulI (v 0)
  contDiffWithinAt x v := by
    simp only [mfderivWithin_extChartAt_symm]
    exact contDiffWithinAt_const

/-- The squared phase of a plane curve is minus twice the angle of its velocity. -/
theorem squaredPhaseFunction_curve {v : EuclideanSpace ℝ (Fin 1)} {θ r : ℝ} (hr : 0 < r)
    (hc : HasDerivAt c (r * Real.cos θ, r * Real.sin θ) (v 0)) :
    squaredPhaseFunction (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) etaSq
      (curve c) v = Circle.exp (2 * -θ) := by
  set p : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ) with hp
  have h1 : complexEquiv (curveDeriv p (EuclideanSpace.single 0 1)) =
      Complex.conjCLE (Complex.equivRealProdCLM.symm p) :=
    (congrArg complexEquiv (one_smul ℝ (planeEquiv p))).trans (congrArg (fun q =>
      Complex.conjCLE (Complex.equivRealProdCLM.symm q)) (planeEquiv.symm_apply_apply p))
  have h2 : Complex.conjCLE (Complex.equivRealProdCLM.symm p) =
      r * Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [hp, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have h3 : complexEquiv (curveDeriv p (EuclideanSpace.single 0 1)) ^ 2 =
      (r ^ 2 : ℝ) * (Circle.exp (2 * -θ) : ℂ) := by
    rw [h1, h2, mul_pow, ← Complex.exp_nat_mul, Circle.coe_exp]
    push_cast
    ring_nf
  have h4 : squaredPhaseFunction (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      etaSq (curve c) v = Circle.exp (Complex.arg (complexEquiv
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (curve c) v
          (EuclideanSpace.single 0 1)) ^ 2)) := rfl
  rw [h4, (hasMFDerivAt_curve hc).mfderiv]
  refine (congrArg (fun z => Circle.exp (Complex.arg z)) h3).trans ?_
  rw [Complex.arg_real_mul _ (pow_pos hr 2), Circle.exp_arg]

/-- The angle of the velocity of a plane curve, divided by `-π`, is a grading of the curve. -/
def grading {θ r : ℝ → ℝ} (hθ : Continuous θ) (hr : ∀ u, 0 < r u)
    (hc : ∀ u, HasDerivAt c (r u * Real.cos (θ u), r u * Real.sin (θ u)) u) :
    Grading (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) etaSq (curve c) where
  toFun v := -θ (v 0) / Real.pi
  continuous_toFun := (hθ.comp lineEquiv.continuous).neg.div_const _
  exp_eq v := by
    rw [squaredPhaseFunction_curve (hr (v 0)) (hc (v 0)), mul_assoc,
      mul_div_cancel₀ _ Real.pi_ne_zero]

/-- The cocycle that is constantly `1`. -/
def one {M : Type*} [TopologicalSpace M] : CechTwoCocycle M where
  V _ := univ
  isOpen_V _ := isOpen_univ
  mem_V _ := mem_univ _
  toFun _ _ _ _ := 1
  continuousOn _ _ _ := continuousOn_const
  cocycle _ _ _ _ _ _ _ _ _ := rfl

/-- The unit of the pin group covers the identity matrix. -/
theorem pinPlusTwistedAd_one (n : ℕ) : pinPlusTwistedAd n 1 = 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ext r s
  change ExteriorAlgebra.ιInv (R := ℝ) (CliffordAlgebra.equivExterior
    (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))
      (CliffordAlgebra.involute 1 * CliffordAlgebra.ι _ (Pi.single s 1) * (1⁻¹ : _ˣ).val)) r = _
  have h (w : Fin n → ℝ) : CliffordAlgebra.equivExterior
      (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)) (CliffordAlgebra.ι _ w) =
      ExteriorAlgebra.ι ℝ w := by
    simp [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv]
  rw [map_one, one_mul, inv_one, Units.val_one, mul_one, h]
  refine (congrFun (ExteriorAlgebra.ι_leftInverse _) r).trans ?_
  simp [Matrix.one_apply, Pi.single_apply]

/-- The trivial pin structure of a Euclidean space that is mapped to a space `M`. -/
def pin {n : ℕ} {M : Type*} [TopologicalSpace M] (i : EuclideanSpace ℝ (Fin n) → M) :
    RelativePinStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) one i where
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
    simp [tangentCoordMatrix, Matrix.one_apply]
  twisted_cocycle _ _ _ _ _ _ _ := by
    simp [one]

/-- A plane curve with a continuous angle `θ` of its velocity is a brane. -/
def braneStructure {θ r : ℝ → ℝ} (hθ : Continuous θ) (hr : ∀ u, 0 < r u)
    (hc : ∀ u, HasDerivAt c (r u * Real.cos (θ u), r u * Real.sin (θ u)) u) :
    BraneStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) etaSq one
      (curve c) :=
  ⟨grading hθ hr hc, pin (curve c)⟩

/-- A plane curve that moves to the right is a brane, graded by the angle between `-π/2` and `π/2`
of its velocity. -/
def braneStructureOfPos {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (h : ∀ u, 0 < a u)
    (hc : ∀ u, HasDerivAt c (a u, b u) u) :
    BraneStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) etaSq one
      (curve c) :=
  braneStructure (θ := fun u => Real.arctan (b u / a u))
    (r := fun u => a u * √(1 + (b u / a u) ^ 2))
    (Real.continuous_arctan.comp (hb.div ha fun u => (h u).ne'))
    (fun u => mul_pos (h u) (Real.sqrt_pos.2 (by positivity)))
    fun u => by
      have h1 : √(1 + (b u / a u) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have h2 := (h u).ne'
      refine (hc u).congr_deriv (Prod.ext ?_ ?_)
      · rw [Real.cos_arctan]
        field_simp
      · rw [Real.sin_arctan]
        field_simp

end ComplementaryLemmas.LineBrane
