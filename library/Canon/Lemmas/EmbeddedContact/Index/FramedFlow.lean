/-
The linearised Reeb flow in a frame of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Index.FrameCoord
import Canon.Lemmas.EmbeddedContact.ReebFlow

/-!
# The linearised flow in a frame

In a frame of the contact planes the linearised Reeb flow along a closed orbit is a continuous path
of injective plane linear maps.  Another frame changes it by multiplications.

## Main definition

* `EmbeddedContact.frameVector J ψ y`: the vector at `y` with given coordinates.

## Main results

* `EmbeddedContact.frameVector_framedFlow`: the framed flow is the linearised flow in coordinates.
* `EmbeddedContact.frameCoord_mul_framedFlow`: the framed flow in another frame.
* `EmbeddedContact.framedFlow_add`, `EmbeddedContact.injective_framedFlow`,
  `EmbeddedContact.continuous_framedFlow`.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {φ : ℝ → M → M}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {C : Set M} {x y : M}

/-- The vector at `y` with the coordinates `a + b i` in the frame `(ψ, J ψ)`. -/
def frameVector (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (ψ : (x : M) → TangentSpace (𝓡 3) x) (y : M) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from ψ y) +
    Complex.imCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from J y (ψ y))

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

theorem framedFlow_apply (t : ℝ) (z : ℂ) : framedFlow α J ψ φ x t z =
    frameCoord α J ψ (φ t x) (flowDifferential φ t x (frameVector J ψ x z)) :=
  (frameCoord_eq ..).symm

section Coordinates

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hψ : IsFrameOn α ψ C)
  (hy : y ∈ C)
include hα hJ hψ hy

theorem frameCoord_frameVector (z : ℂ) : frameCoord α J ψ y (frameVector J ψ y z) = z := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  have h₁ := h.planeCoord_add ((hA _).symm.trans (hψ y hy).1) (hψ y hy).2 z.re z.im 0
  rw [zero_smul, add_zero] at h₁
  exact (frameCoord_eq ..).trans h₁

theorem apply_frameVector (z : ℂ) : α y (fun _ => frameVector J ψ y z) = 0 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  have h₁ {w w' : EuclideanSpace ℝ (Fin 3)} (hw : A w = 0) (hw' : A w' = 0) :
      A (z.re • w + z.im • w') = 0 := by
    rw [map_add, map_smul, map_smul, hw, hw', smul_zero, smul_zero, add_zero]
  exact (hA _).trans (h₁ ((hA _).symm.trans (hψ y hy).1) (h.apply_structure _))

/-- A vector of `ker α` is given by its coordinates. -/
theorem frameVector_frameCoord {v : EuclideanSpace ℝ (Fin 3)} (hv : α y (fun _ => v) = 0) :
    frameVector J ψ y (frameCoord α J ψ y v) = v := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  obtain ⟨p, q, e⟩ := h.exists_eq_add ((hA _).symm.trans (hψ y hy).1) (hψ y hy).2 v
  obtain rfl : v = frameVector J ψ y ⟨p, q⟩ := by
    refine e.trans ?_
    rw [show A v = 0 from (hA v).symm.trans hv, zero_smul, add_zero]
    rfl
  rw [frameCoord_frameVector hα hJ hψ hy]

/-- A change of the frame is a multiplication. -/
theorem frameVector_eq (hψ' : IsFrameOn α ψ' C) (z : ℂ) :
    frameVector J ψ' y z = frameVector J ψ y (frameCoord α J ψ y (ψ' y) * z) := by
  have h := apply_frameVector hα hJ hψ' hy z
  rw [← frameVector_frameCoord hα hJ hψ hy h, frameCoord_mul hα hJ (hψ y hy) (hψ' y hy) h,
    frameCoord_frameVector hα hJ hψ' hy]

end Coordinates

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hφ : IsReebFlow α φ)
  (hψ : IsFrameOn α ψ C)
include hα hJ hφ hψ

/-- The framed flow is the linearised flow in coordinates. -/
theorem frameVector_framedFlow {t : ℝ} (hx : x ∈ C) (hy : φ t x ∈ C) (z : ℂ) :
    frameVector J ψ (φ t x) (framedFlow α J ψ φ x t z) =
      flowDifferential φ t x (frameVector J ψ x z) := by
  rw [framedFlow_apply, frameVector_frameCoord hα hJ hψ hy
    ((apply_flowDifferential hα hφ t x _).trans (apply_frameVector hα hJ hψ hx z))]

/-- The linearised flow in another frame. -/
theorem frameCoord_mul_framedFlow (hψ' : IsFrameOn α ψ' C) {t : ℝ} (hx : x ∈ C) (hy : φ t x ∈ C)
    (z : ℂ) : frameCoord α J ψ (φ t x) (ψ' (φ t x)) * framedFlow α J ψ' φ x t z =
      framedFlow α J ψ φ x t (frameCoord α J ψ x (ψ' x) * z) := by
  rw [framedFlow_apply (ψ := ψ), ← frameVector_eq hα hJ hψ hx hψ',
    ← frameVector_framedFlow hα hJ hφ hψ' hx hy, frameVector_eq hα hJ hψ hy hψ',
    frameCoord_frameVector hα hJ hψ hy]

variable (hx : ∀ t, φ t x ∈ C)
include hx

/-- The linearised flow from a later point on. -/
theorem framedFlow_add [T2Space M] (t s : ℝ) (z : ℂ) :
    framedFlow α J ψ φ x (t + s) z =
      framedFlow α J ψ φ (φ s x) t (framedFlow α J ψ φ x s z) := by
  rw [framedFlow_apply, flowDifferential_add hα hφ, flow_add hα hφ, framedFlow_apply,
    frameVector_framedFlow hα hJ hφ hψ (hφ.2.1 x ▸ hx 0) (hx s)]

theorem injective_framedFlow [T2Space M] (t : ℝ) :
    Function.Injective (framedFlow α J ψ φ x t) := by
  have hx0 : x ∈ C := hφ.2.1 x ▸ hx 0
  have h (z : ℂ) : framedFlow α J ψ φ (φ t x) (-t) (framedFlow α J ψ φ x t z) = z := by
    rw [← framedFlow_add hα hJ hφ hψ hx, neg_add_cancel, framedFlow_apply, flowDifferential,
      show φ 0 = id from funext hφ.2.1, mfderiv_id]
    exact frameCoord_frameVector hα hJ hψ hx0 z
  exact fun z w hzw => by rw [← h z, hzw, h]

/-- The linearised flow in a continuous frame is continuous. -/
theorem continuous_framedFlow
    (hψc : ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) C) :
    Continuous (framedFlow α J ψ φ x) := by
  refine continuous_clm_apply.2 fun z => continuous_iff_continuousAt.2 fun t => ?_
  have h : Continuous fun t => (⟨φ t x, ψ (φ t x)⟩ : TangentBundle (𝓡 3) M) :=
    hψc.comp_continuous (hφ.2.2 x).1.continuous hx
  simp only [framedFlow_apply]
  rw [← continuousWithinAt_univ]
  exact continuousWithinAt_frameCoord hα hJ h.continuousWithinAt
    (continuous_flowDifferential hφ x _).continuousWithinAt (hψ _ (hx t))

end EmbeddedContact
