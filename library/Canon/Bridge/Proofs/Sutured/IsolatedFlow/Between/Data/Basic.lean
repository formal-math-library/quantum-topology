/-
Turn rates of maps to the circle.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Turn rates of maps to the circle

* `Canon.Sutured.turnRate`
* `Canon.Sutured.rateAlong_add_smul_right`: the rate along a sum of a field and a multiple of
  another.
* `Canon.Sutured.turnRate_add_smul`: the turn rate is affine in the field.
* `Canon.Sutured.rateAlong_mul`: the rate of a product.
* `Canon.Sutured.rateAlong_add`: the rate of a sum.
* `Canon.Sutured.rateAlong_comp`: the rate of a composite with a function of a variable in a normed
  space.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Complex

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The rate at which a field turns a map to the circle. -/
def turnRate (X : N → EuclideanSpace ℝ (Fin 3)) (φ : N → ℂ) (x : N) : ℝ :=
  (φ x).re * rateAlong X (fun y => (φ y).im) x - (φ x).im * rateAlong X (fun y => (φ y).re) x

/-- The rate along a sum of a field and a multiple of another. -/
theorem rateAlong_add_smul_right (X Y : N → EuclideanSpace ℝ (Fin 3)) (a : N → ℝ) (u : N → ℝ) (x : N) :
    rateAlong (fun y => X y + a y • Y y) u x = rateAlong X u x + a x * rateAlong Y u x := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show L (X x + a x • Y x) = L (X x) + a x * L (Y x)
  rw [map_add, map_smul, smul_eq_mul]

/-- The turn rate is affine in the field. -/
theorem turnRate_add_smul (X Y : N → EuclideanSpace ℝ (Fin 3)) (a : N → ℝ) (φ : N → ℂ) (x : N) :
    turnRate (fun y => X y + a y • Y y) φ x = turnRate X φ x + a x * turnRate Y φ x := by
  simp only [turnRate, rateAlong_add_smul_right]
  ring

/-- The rate of a product. -/
theorem rateAlong_mul (X : N → EuclideanSpace ℝ (Fin 3)) {u v : N → ℝ} {x : N}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x) :
    rateAlong X (fun y => u y * v y) x = u x * rateAlong X v x + v x * rateAlong X u x := by
  have h := (hu.hasMFDerivAt.mul hv.hasMFDerivAt).mfderiv
  simp only [rateAlong]
  rw [show (fun y => u y * v y) = u * v from rfl, h]
  rfl

/-- The rate of a sum. -/
theorem rateAlong_add (X : N → EuclideanSpace ℝ (Fin 3)) {u v : N → ℝ} {x : N}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x) :
    rateAlong X (fun y => u y + v y) x = rateAlong X u x + rateAlong X v x := by
  have h := (hu.hasMFDerivAt.add hv.hasMFDerivAt).mfderiv
  simp only [rateAlong]
  rw [show (fun y => u y + v y) = u + v from rfl, h]
  rfl

/-- The rate of a composite with a function of a variable in a normed space. -/
theorem rateAlong_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : N → EuclideanSpace ℝ (Fin 3)) {u : N → V} {f : V → ℝ} {x : N}
    (hf : DifferentiableAt ℝ f (u x)) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) u x) :
    rateAlong X (fun y => f (u y)) x =
      fderiv ℝ f (u x) (mfderiv (𝓡 3) 𝓘(ℝ, V) u x (X x)) := by
  rw [rateAlong, show (fun y => f (u y)) = f ∘ u from rfl, mfderiv_comp x hf.mdifferentiableAt hu,
    mfderiv_eq_fderiv]
  rfl

end Canon.Sutured
