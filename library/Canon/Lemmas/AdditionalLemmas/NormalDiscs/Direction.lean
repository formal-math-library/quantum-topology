import Canon.Lemmas.AdditionalLemmas.InstantonFloer.SurfaceNormal
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.UnitNormal

/-!
# Directions normal to a surface

A map `F` of `W × P` to `W` with `F (x, 0) = x` moves the points of `W` in directions of `P`.  The
files here use such maps with many parameters in place of geodesics.  This one reads in a chart the
velocities with which the points leave a surface.

## Main results

* `AdditionalLemmas.NormalDiscs.isNormalVector_velocity_iff`: the directions normal to the surface.
* `AdditionalLemmas.NormalDiscs.isUnitNormal_iff`: the unit vector orthogonal to the other directions and
  to a given normal one.
* `AdditionalLemmas.NormalDiscs.spans_iff`: the velocities span the normal plane.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The velocity at `x` with which the point `F (x, c)` leaves `x` in the direction `c`. -/
def velocity (F : W × P → W) (x : W) (c : P) : TangentSpace (𝓡∂ (3 + 1)) x :=
  (mfderiv 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0 c : E₄)

variable {F : W × P → W} {Φ : PartialDiffeomorph (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) W E₄ ∞} {x : W}

/-- The velocity in a chart. -/
theorem mfderiv_velocity (hF : MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0)
    (hF0 : F (x, 0) = x) (hx : x ∈ Φ.source) (c : P) :
    mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) Φ x (velocity F x c) =
      fderiv ℝ (fun c => Φ (F (x, c))) 0 c := by
  have key : ∀ y, y = x → HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) Φ y
      (show E₄ →L[ℝ] E₄ from mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) Φ x) := by
    rintro _ rfl
    exact (Φ.mdifferentiableAt (by simp) hx).hasMFDerivAt
  let A : E₄ →L[ℝ] E₄ := mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) Φ x
  let B : P →L[ℝ] E₄ := mfderiv 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0
  have h : HasFDerivAt (fun c => Φ (F (x, c))) (A.comp B) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((key _ hF0).comp (0 : P) hF.hasMFDerivAt)
  rw [h.fderiv]
  rfl

/-- A unit vector `m` of directions is orthogonal to the directions in which the points leave `x`
along the surface or with a multiple of the velocity of `e`. -/
def IsUnitNormal (S : Set W) (F : W × P → W) (e : P) (x : W) (m : P) : Prop :=
  ‖m‖ = 1 ∧ ∀ c, ⟪m, c⟫_ℝ = 0 ↔
    ∃ t : ℝ, ¬ IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x (c - t • e))

/-- In a chart in which the surface is straight, the velocity of `c` is normal to it exactly when
the last two coordinates do not vanish together. -/
theorem isNormalVector_velocity_iff {S : Set W}
    (hS : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 ∧ Φ y 3 = 0)
    (hF : MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0) (hF0 : F (x, 0) = x)
    (hx : x ∈ Φ.source) (hxS : x ∈ S) (c : P) :
    IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x c) ↔
      ¬(fderiv ℝ (fun c => Φ (F (x, c))) 0 c 2 = 0 ∧
        fderiv ℝ (fun c => Φ (F (x, c))) 0 c 3 = 0) := by
  let L : E₄ →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)
  rw [isNormalVector_iff_of_flat (L := L) (fun y hy => (hS y hy).trans Prod.mk_eq_zero.symm) hx hxS,
    mfderiv_velocity hF hF0 hx]
  exact Prod.mk_eq_zero.not

/-- In such a chart the unit vector is that of the derivative of `F`. -/
theorem isUnitNormal_iff {S : Set W} (hS : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 ∧ Φ y 3 = 0)
    (hF : MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0) (hF0 : F (x, 0) = x)
    (hx : x ∈ Φ.source) (hxS : x ∈ S) {e : P}
    (he : IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x e)) {m : P} :
    IsUnitNormal S F e x m ↔
      ‖m‖ = 1 ∧ ∀ c, ⟪m, c⟫_ℝ = 0 ↔ slope (fderiv ℝ (fun c => Φ (F (x, c))) 0) e c = 0 := by
  have h := isNormalVector_velocity_iff hS hF hF0 hx hxS
  simp only [IsUnitNormal, slope_eq_zero_iff ((h e).1 he), h, not_not]

/-- The velocities at `x` span the normal plane of the surface `S`. -/
def Spans (S : Set W) (F : W × P → W) (x : W) : Prop :=
  ∀ v : TangentSpace (𝓡∂ (3 + 1)) x, ∃ c, ¬ IsNormalVector (𝓡∂ (3 + 1)) S x (v - velocity F x c)

/-- In such a chart the last two coordinates of the velocities take all values. -/
theorem spans_iff {S : Set W} (hS : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 ∧ Φ y 3 = 0)
    (hF : MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0) (hF0 : F (x, 0) = x)
    (hx : x ∈ Φ.source) (hxS : x ∈ S) :
    Spans S F x ↔ ∀ w : E₄, ∃ c, fderiv ℝ (fun c => Φ (F (x, c))) 0 c 2 = w 2 ∧
      fderiv ℝ (fun c => Φ (F (x, c))) 0 c 3 = w 3 := by
  let L : E₄ →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)
  let A : E₄ →L[ℝ] E₄ := mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) Φ x
  have h : ∀ (v : TangentSpace (𝓡∂ (3 + 1)) x) (c : P),
      ¬ IsNormalVector (𝓡∂ (3 + 1)) S x (v - velocity F x c) ↔
        fderiv ℝ (fun c => Φ (F (x, c))) 0 c 2 = A v 2 ∧
          fderiv ℝ (fun c => Φ (F (x, c))) 0 c 3 = A v 3 := by
    intro v c
    rw [isNormalVector_iff_of_flat (L := L) (fun y hy => (hS y hy).trans Prod.mk_eq_zero.symm) hx
      hxS, map_sub, mfderiv_velocity hF hF0 hx, not_not]
    show ((A v - fderiv ℝ (fun c => Φ (F (x, c))) 0 c) 2,
      (A v - fderiv ℝ (fun c => Φ (F (x, c))) 0 c) 3) = 0 ↔ _
    rw [Prod.mk_eq_zero, PiLp.sub_apply, PiLp.sub_apply, sub_eq_zero, sub_eq_zero, eq_comm,
      @eq_comm _ (A v 3)]
  simp only [Spans, h]
  refine ⟨fun hs w => ?_, fun hs v => hs (A v)⟩
  obtain ⟨c, hc⟩ := hs (Manifold.flatLift Φ x w)
  rw [show A (Manifold.flatLift Φ x w) = w from Manifold.mfderiv_flatLift hx w] at hc
  exact ⟨c, hc⟩

end AdditionalLemmas.NormalDiscs
