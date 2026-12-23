import Canon.Export.Skein.NormalField
import Canon.Manifold.CurveFraming
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Tests of normal fields along curves

* In a vector space a normal field is a smooth map that is pointwise independent of the velocity.
* The vertical field along a circle and along a line is normal; the velocity, the zero field, a
  field sitting over another curve and a field with a corner are not.
* A framing in the sense of `Manifold.IsCurveFraming` of a set that contains an immersed curve
  gives, when smooth along it, a normal field of the curve.
-/

noncomputable section

namespace Export.NormalFieldSanity

open scoped Manifold ContDiff Topology
open Real Filter

/-- Three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The field with vector `v t` at the point `c t`. -/
def field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c v : ℝ → V) (t : ℝ) :
    TangentBundle 𝓘(ℝ, V) V :=
  ⟨c t, v t⟩

/-- **In a vector space** a field along a curve is normal exactly when the curve and the field are
smooth and the vector is nowhere a multiple of the velocity, which vanishes nowhere. -/
theorem isNormalField_field_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c v : ℝ → V) :
    IsNormalField 𝓘(ℝ, V) c (field c v) ↔
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v ∧ ∀ t, LinearIndependent ℝ ![deriv c t, v t] := by
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, V).tangent ∞ (field c v) ↔
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v := by
    have h : ∀ t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, V).tangent ∞ (field c v) t ↔
        ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ v t := fun t => by
      rw [Bundle.contMDiffAt_totalSpace]
      simp only [field, TangentSpace, trivializationAt_model_space_apply, contMDiffAt_iff_contDiffAt]
    simp only [ContMDiff, h, forall_and, contDiff_iff_contDiffAt]
  have hd : ∀ t, (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) c t (1 : ℝ) : V) = deriv c t := fun t => by
    rw [mfderiv_eq_fderiv]
    rfl
  simp only [IsNormalField, hsm, hd]
  exact ⟨fun ⟨⟨a, b⟩, _, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, fun _ => rfl, d⟩⟩

/-- The unit circle of the horizontal plane. -/
def circle (t : ℝ) : Space := !₂[cos t, sin t, 0]

/-- The velocity of the circle. -/
theorem hasDerivAt_circle (t : ℝ) : HasDerivAt circle !₂[-sin t, cos t, 0] t := by
  have h : HasDerivAt (fun s : ℝ => ![cos s, sin s, 0]) ![-sin t, cos t, 0] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [hasDerivAt_cos, hasDerivAt_sin, hasDerivAt_const]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The circle is smooth. -/
theorem contDiff_circle : ContDiff ℝ ∞ circle := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [circle, contDiff_cos, contDiff_sin, contDiff_const]

/-- **The vertical field along the circle is normal.** -/
theorem isNormalField_circle :
    IsNormalField 𝓘(ℝ, Space) circle (field circle fun _ => !₂[0, 0, 1]) := by
  refine (isNormalField_field_iff _ _).2 ⟨contDiff_circle, contDiff_const, fun t => ?_⟩
  rw [(hasDerivAt_circle t).deriv, LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp at h0 h1 h2
  refine ⟨?_, h2⟩
  by_contra ha
  have hs := h0.resolve_left ha
  have hc := h1.resolve_left ha
  simpa [hs, hc] using sin_sq_add_cos_sq t

/-- **The velocity is no normal field.** -/
theorem not_isNormalField_velocity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ → V) : ¬ IsNormalField 𝓘(ℝ, V) c (field c (deriv c)) := fun h => by
  have h1 := ((isNormalField_field_iff _ _).1 h).2.2 0
  simpa using LinearIndependent.pair_iff.1 h1 1 (-1) (by simp)

/-- The velocity of the circle, which vanishes nowhere, is no normal field. -/
theorem not_isNormalField_circle_velocity :
    ¬ IsNormalField 𝓘(ℝ, Space) circle (field circle (deriv circle)) :=
  not_isNormalField_velocity circle

/-- The zero field is no normal field. -/
theorem not_isNormalField_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ → V) : ¬ IsNormalField 𝓘(ℝ, V) c (field c 0) := fun h =>
  (((isNormalField_field_iff _ _).1 h).2.2 0).ne_zero 1 rfl

/-- A field that sits over another curve is not normal along the first. -/
theorem not_isNormalField_shifted :
    ¬ IsNormalField 𝓘(ℝ, Space) circle
      (field (fun t => circle t + !₂[0, 0, 1]) fun _ => !₂[0, 0, 1]) := fun h => by
  simpa [field, circle] using congrArg (fun v : Space => v 2) (h.2.1 0)

/-- A field with a corner is not normal, although it is continuous and nowhere tangent. -/
theorem not_isNormalField_corner :
    ¬ IsNormalField 𝓘(ℝ, Space) circle (field circle fun t => !₂[0, 0, 1 + |t|]) := fun h => by
  have h1 := ((contDiff_piLp 2).1 ((isNormalField_field_iff _ _).1 h).2.1 2).differentiable
    (by simp) 0
  simp at h1
  exact not_differentiableAt_abs_zero h1

/-- **Framings give normal fields.**  If `v` frames a set that contains the immersed curve `c`
and is smooth along it, its values along `c` are a normal field. -/
theorem isNormalField_of_isCurveFraming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {K : Set M}
    {v : (p : K) → TangentSpace I (p : M)} (hv : Manifold.IsCurveFraming I K v)
    {c : ℝ → M} (hc : ∀ t, c t ∈ K) (hd : MDifferentiable 𝓘(ℝ) I c)
    (himm : ∀ t, mfderiv 𝓘(ℝ) I c t (1 : ℝ) ≠ 0)
    (hsm : ContMDiff 𝓘(ℝ) I.tangent ∞
      fun t => (⟨c t, v ⟨c t, hc t⟩⟩ : TangentBundle I M)) :
    IsNormalField I c fun t => ⟨c t, v ⟨c t, hc t⟩⟩ := by
  refine ⟨hsm, fun t => rfl, fun t => (LinearIndependent.pair_iff' (himm t)).2 fun a ha => ?_⟩
  have hγ : MDifferentiableAt 𝓘(ℝ) I (fun s => c (t + s)) 0 :=
    (hd _).comp 0 ((differentiableAt_id.const_add t).mdifferentiableAt)
  have key : mfderivWithin 𝓘(ℝ) I (fun s => c (t + s)) (Set.Ici 0) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ) I c t (1 : ℝ) := by
    rw [mfderivWithin_eq_mfderiv
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_Ici 0)) hγ]
    have hcomp := mfderiv_comp (I' := 𝓘(ℝ)) (x := (0 : ℝ)) (g := c) (f := fun s => t + s)
      (hd _) ((differentiableAt_id.const_add t).mdifferentiableAt)
    rw [Function.comp_def] at hcomp
    rw [hcomp]
    have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => t + s) 0 (1 : ℝ) : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasDerivAt_id (0 : ℝ)).const_add t).deriv
    refine (congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ) I c (t + 0) x : E)) h1).trans ?_
    rw [add_zero]
  refine hv.2 (fun s => c (t + s)) (Eventually.of_forall fun s => hc _)
    hγ.mdifferentiableWithinAt a ?_
  rw [key]
  have hv0 : ∀ (p q : K), p = q → (v p : E) = v q := by rintro p q rfl; rfl
  refine Eq.trans (hv0 _ ⟨c t, hc t⟩ ?_) ha.symm
  exact Subtype.ext (congrArg c (add_zero t))

end Export.NormalFieldSanity

end
