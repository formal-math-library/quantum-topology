/-
Existence of framing representations of compact Lie groups.
-/
import Canon.Lemmas.ChernSimons.Universal.Representation
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.Manifold.LieGroupModel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Compact Lie groups have framing representations

A compact Lie group has a faithful unitary representation, whose differential identifies the Lie
algebra with skew-adjoint operators.  The orthogonal projection for `Re tr (X^* Y)` onto them,
followed by the inverse of the differential, is equivariant, kills the self-adjoint operators and
stays injective after multiplication by a positive invertible operator, since
`Re tr (ξ^* P ξ)` vanishes only at zero.

## Main results

* `ChernSimons.Universal.exists_projection`: the projection.
* `ChernSimons.Universal.exists_frameRep`: a framing representation of a compact Lie group.
-/

open ContinuousLinearMap LieGroup LieGroup.ChartCalculus Matrix
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace ChernSimons.Universal

variable {n : ℕ}

/-- The real inner product `Re tr (X^* Y)` of operators on `ℂ^n`. -/
def traceForm : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →ₗ[ℝ]
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Y => (Matrix.trace ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (star X * Y))).re)
    (fun X X' Y => by
      erw [star_add, add_mul, map_add, trace_add, Complex.add_re])
    (fun c X Y => by
      rw [star_smul, star_trivial, smul_mul_assoc, ← Complex.coe_smul, map_smul, trace_smul]
      simp)
    (fun X Y Y' => by simp [mul_add])
    (fun c X Y => by
      rw [mul_smul_comm, ← Complex.coe_smul, map_smul, trace_smul]
      simp)

/-- The value of `traceForm`. -/
theorem traceForm_apply (X Y : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    traceForm X Y =
      (Matrix.trace ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (star X * Y))).re :=
  rfl

/-- The matrix of the adjoint is the conjugate transpose. -/
theorem toMatrix_star (X : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (star X) =
      ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm X)ᴴ :=
  ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.map_star' X).trans (star_eq_conjTranspose _)

/-- The form `traceForm` is definite. -/
theorem eq_zero_of_traceForm_self {X : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (h : traceForm X X = 0) : X = 0 := by
  rw [traceForm_apply, map_mul, toMatrix_star] at h
  set M := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm X with hM
  have h0 : 0 ≤ Matrix.trace (Mᴴ * M) := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have h1 : Matrix.trace (Mᴴ * M) = 0 := Complex.ext h (Complex.nonneg_iff.1 h0).2.symm
  rw [trace_conjTranspose_mul_self_eq_zero_iff] at h1
  exact (map_eq_zero_iff _ (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.injective).1 (hM ▸ h1)

/-- A skew-adjoint and a self-adjoint operator are orthogonal. -/
theorem traceForm_skew_selfAdjoint {X Y : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hX : star X = -X) (hY : IsSelfAdjoint Y) : traceForm X Y = 0 := by
  set M := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm X
  set N := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm Y
  have hM : Mᴴ = -M := by rw [← toMatrix_star, hX, map_neg]
  have hN : Nᴴ = N := by rw [← toMatrix_star, hY.star_eq]
  have h : star (Matrix.trace (-M * N)) = -Matrix.trace (-M * N) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_neg, hM, hN, neg_neg,
      trace_mul_comm, neg_mul, trace_neg, neg_neg]
  rw [traceForm_apply, hX, map_mul, map_neg]
  have h' := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h'
  show (Matrix.trace (-M * N)).re = 0
  linarith

/-- The form `traceForm` is unchanged by conjugation with a unitary. -/
theorem traceForm_conj {u v : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hu : star u = v) (X Y : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    traceForm X (u * Y * v) = traceForm (v * X * u) Y := by
  have hv : star v = u := by rw [← hu, star_star]
  rw [traceForm_apply, traceForm_apply, star_mul, star_mul, hu, hv, ← mul_assoc, map_mul,
    trace_mul_comm, ← map_mul]
  simp only [mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The differential at one of a curve of unitaries is skew-adjoint. -/
theorem star_eq_neg_of_unitary {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    [ContinuousStar A] [StarModule ℝ A] {f : E → A} {D : E →L[ℝ] A} {x : E}
    (h : HasFDerivAt f D x) (hx : f x = 1) (hu : ∀ a, star (f a) * f a = 1) (ξ : E) :
    star (D ξ) = -D ξ := by
  have h1 := ((HasFDerivAt.star h).mul' h).unique
    ((hasFDerivAt_const (1 : A) x).congr_of_eventuallyEq (Filter.Eventually.of_forall hu))
  have h2 := DFunLike.congr_fun h1 ξ
  simp [hx] at h2
  exact eq_neg_of_add_eq_zero_right h2

/-- The orthogonal projection to an injected space of skew-adjoint operators. -/
theorem exists_projection {D : E →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hD : Function.Injective D) (hskew : ∀ ξ, star (D ξ) = -D ξ) :
    ∃ p : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] E,
      (∀ ξ, p (D ξ) = ξ) ∧ (∀ X, IsSelfAdjoint X → p X = 0) ∧
      (∀ P, IsStrictlyPositive P → Function.Injective fun ξ => p (P * D ξ)) ∧
      ∀ (u v : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (A B : E → E),
        star u = v → (∀ ξ, D (A ξ) = u * D ξ * v) → (∀ ξ, D (B ξ) = v * D ξ * u) →
          ∀ X, p (u * X * v) = A (p X) := by
  let b : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →ₗ[ℝ] Module.Dual ℝ E :=
    (traceForm.comp D.toLinearMap).flip
  have hinj : Function.Injective (b.comp D.toLinearMap) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
    exact (map_eq_zero_iff _ hD).1 (eq_zero_of_traceForm_self (LinearMap.congr_fun h ξ))
  let e := LinearEquiv.ofBijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  let p : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →ₗ[ℝ] E :=
    e.symm.toLinearMap.comp b
  have hp : ∀ X η, traceForm (D η) (D (p X)) = traceForm (D η) X := fun X η =>
    LinearMap.congr_fun (e.apply_symm_apply (b X)) η
  have hchar : ∀ X ζ, (∀ η, traceForm (D η) (D ζ) = traceForm (D η) X) → p X = ζ := fun X ζ h => by
    refine hinj (LinearMap.ext fun η => ?_)
    exact (hp X η).trans (h η).symm
  refine ⟨LinearMap.toContinuousLinearMap p, fun ξ => hchar _ _ fun η => rfl,
    fun X hX => hchar _ _ fun η => ?_, fun P hP => ?_, fun u v A B hu hA hB X => ?_⟩
  · rw [map_zero, map_zero, traceForm_skew_selfAdjoint (hskew η) hX]
  · intro ξ ξ' hξ
    refine sub_eq_zero.1 ?_
    generalize hζ : ξ - ξ' = ζ
    have h0 : p (P * D ζ) = 0 := by
      rw [← hζ, map_sub, mul_sub, map_sub]
      exact sub_eq_zero.2 hξ
    obtain ⟨a, ha, hPa⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP
    have h1 : traceForm (a * D ζ) (a * D ζ) = 0 := by
      rw [traceForm_apply, star_mul, mul_assoc, ← mul_assoc (star a), ← hPa, ← traceForm_apply,
        ← hp, h0, map_zero, map_zero]
    exact (map_eq_zero_iff _ hD).1
      (ha.mul_right_eq_zero.1 (eq_zero_of_traceForm_self h1))
  · show p (u * X * v) = A (p X)
    refine hchar _ _ fun η => ?_
    rw [hA, traceForm_conj hu, traceForm_conj hu, ← hB, hp]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type) [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]

/-- **A compact Lie group has a framing representation.** -/
theorem exists_frameRep : Nonempty (FrameRep I G) := by
  let := modelChartedSpace I G
  have := isManifold_model I G
  have := lieGroup_model I G
  obtain ⟨n, ι, hι, hinj, hu⟩ := exists_injective_unitary_representation E G
  let T : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ]
    EuclideanSpace ℂ (Fin n)) := toEuclideanCLM
  let φ : G →* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    (MonoidHomClass.toMonoidHom T).comp ι
  have hTc : Continuous T := T.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hφ : Continuous φ := hTc.comp hι
  have hφi : Function.Injective φ := T.injective.comp hinj
  have hstar : ∀ g, star (φ g) * φ g = 1 := fun g => by
    show star (T (ι g)) * T (ι g) = 1
    rw [← map_star, ← map_mul, mem_unitaryGroup_iff'.1 (hu g), map_one]
  have hinv : ∀ g, star (φ g) = φ g⁻¹ := fun g => left_inv_eq_right_inv (hstar g)
    (by rw [← map_mul, mul_inv_cancel, map_one])
  let D : E →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := repDeriv φ
  have hskew : ∀ ξ, star (D ξ) = -D ξ :=
    star_eq_neg_of_unitary (hasFDerivAt_rep_param (E := E) hφ) (by rw [param_origin, map_one])
      fun a => hstar _
  have hD : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) φ 1
      D := by
    have h : HasMFDerivAt 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) φ 1 D :=
      ⟨hφ.continuousAt, (hasFDerivAt_rep_param hφ).hasFDerivWithinAt⟩
    have hm := (((contMDiff_comp_model_iff I G).1 (contMDiff_rep (E := E) hφ)).mdifferentiableAt
      (x := 1) (by simp)).hasMFDerivAt
    rw [← mfderiv_comp_model I G] at hm
    rwa [h.mfderiv] at hm
  have hAd : ∀ g (ξ : E), D (@id E (LieGroup.adjoint I G g ξ)) = φ g * D ξ * φ g⁻¹ := fun g ξ => by
    rw [← repDeriv_chartAd hφ g ξ]
    exact congrArg (fun A : E →L[ℝ] E => D (A ξ))
      ((adjoint_model I G g).symm.trans (mfderiv_conj_eq_chartAd 𝓘(ℝ, E) g))
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := exists_projection (repDeriv_injective hφ hφi) hskew
  exact ⟨{
    n := n
    rep := φ
    contMDiff_rep := (contMDiff_comp_model_iff I G).1 (contMDiff_rep (E := E) hφ)
    injective := hφi
    star_mul_self := hstar
    deriv := D
    hasMFDerivAt_rep := hD
    deriv_adjoint := hAd
    proj := p
    proj_deriv := hp1
    proj_conj := fun g X => hp4 (φ g) (φ g⁻¹) (fun ξ => LieGroup.adjoint I G g ξ)
      (fun ξ => LieGroup.adjoint I G g⁻¹ ξ) (hinv g) (hAd g)
      (fun ξ => (hAd g⁻¹ ξ).trans (by rw [inv_inv])) X
    proj_selfAdjoint := hp2
    proj_mul_injective := hp3 }⟩

end ChernSimons.Universal
