/-
Fields near the tubes in the coefficients of the quaternion frame.
-/
import Canon.Lemmas.EulerStructure.Locus.PlaneTurn
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.PositiveTube
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Profile

/-!
# Coefficients of vector fields of the sphere

The quaternion frame turns a field of the 3-sphere into a map to `ℝ³`, and the vectors of a tube
into linear functions of their coordinates.

## Main definitions

* `CGP.ExteriorCharge.coeff`, `CGP.ExteriorCharge.tubeVec`

## Main results

* `CGP.ExteriorCharge.continuous_coeff`, `CGP.ExteriorCharge.continuous_tubeVec`
* `CGP.ExteriorCharge.linearIndependent_tubeVec`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace CGP.ExteriorCharge

open Knot SmoothEulerStructure.Locus

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The coefficients of a tangent vector of the sphere in the quaternion frame. -/
def coeff (x : S3) (a : TangentSpace (𝓡 3) x) : EuclideanSpace ℝ (Fin 3) :=
  (Manifold.quatFrame x).symm a

@[simp] theorem quatFrame_coeff (x : S3) (a : TangentSpace (𝓡 3) x) :
    Manifold.quatFrame x (coeff x a) = a :=
  (Manifold.quatFrame x).apply_symm_apply a

@[simp] theorem coeff_quatFrame (x : S3) (c : EuclideanSpace ℝ (Fin 3)) :
    coeff x (Manifold.quatFrame x c) = c :=
  (Manifold.quatFrame x).symm_apply_apply c

theorem continuous_coeff :
    Continuous fun a : TangentBundle (𝓡 3) S3 => coeff a.1 a.2 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have e : (fun a : TangentBundle (𝓡 3) S3 => coeff a.1 a.2) = fun a => WithLp.toLp 2 fun i =>
      inner ℝ (mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) a.1 a.2)
        (Manifold.quatMul (a.1 : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) := by
    funext a
    ext i
    exact Manifold.quatFrame_symm_apply a.1 a.2 i
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (HigherTangle.continuous_mvfderiv_apply (contMDiff_coe_sphere (m := ∞) (n := 3))).inner
      (Manifold.continuous_quatMul.comp ((continuous_subtype_val.comp
        (FiberBundle.continuous_proj _ _)).prodMk continuous_const)))

variable {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L)

/-- The vector with the coordinates `d` at the point `T i p`, in coefficients. -/
def tubeVec (i : Fin n) (p d : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  coeff (T i p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p d)

/-- The coordinates of a vector as a linear map. -/
def tubeVecₗ (i : Fin n) (p : ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Manifold.quatFrame (T i p)).symm.toLinearMap ∘ₗ
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p).toLinearMap

theorem tubeVec_eq (i : Fin n) (p d : ℝ × ℂ) : tubeVec T i p d = tubeVecₗ T i p d := rfl

theorem tubeVec_injective (i : Fin n) (p : ℝ × ℂ) : Function.Injective (tubeVecₗ T i p) :=
  (Manifold.quatFrame (T i p)).symm.injective.comp (T.mfderiv_injective i p)

theorem tubeVec_ne_zero (i : Fin n) (p : ℝ × ℂ) {d : ℝ × ℂ} (hd : d ≠ 0) : tubeVec T i p d ≠ 0 :=
  fun e => hd ((tubeVec_injective T i p) (e.trans (map_zero _).symm))

theorem continuous_tubeVec {Z : Type*} [TopologicalSpace Z] (i : Fin n) {q d : Z → ℝ × ℂ}
    (hq : Continuous q) (hd : Continuous d) : Continuous fun z => tubeVec T i (q z) (d z) := by
  have h := Continuous.comp (g := fun a : TangentBundle (𝓡 3) S3 => coeff a.1 a.2)
    continuous_coeff (T.continuous_tangent_apply i hq hd)
  exact h

theorem tubeVec_periodic (i : Fin n) (t : ℝ) (z : ℂ) (d : ℝ × ℂ) :
    tubeVec T i (t + 2 * Real.pi, z) d = tubeVec T i (t, z) d := by
  have h : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t + 2 * Real.pi, z) d :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, z) d := by
    have h := T.mfderiv_add_int_mul i t 1 z d
    rwa [Int.cast_one, one_mul] at h
  have key : ∀ x y : S3, x = y → ∀ a : EuclideanSpace ℝ (Fin 3), coeff x a = coeff y a := by
    rintro x _ rfl a
    rfl
  exact (key _ _ (T.periodic i t z) _).trans (congrArg (coeff (T i (t, z))) h)

theorem linearIndependent_tubeVec (i : Fin n) (p : ℝ × ℂ) {d d' : ℝ × ℂ}
    (h : LinearIndependent ℝ ![d, d']) :
    LinearIndependent ℝ ![tubeVec T i p d, tubeVec T i p d'] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b e
  simp only [tubeVec_eq, ← map_smul, ← map_add] at e
  exact h a b (tubeVec_injective T i p (e.trans (map_zero _).symm))

end CGP.ExteriorCharge
