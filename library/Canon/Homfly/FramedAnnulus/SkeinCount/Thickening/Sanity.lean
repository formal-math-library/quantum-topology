import Canon.Homfly.AnnulusStack
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Tests for thickened surfaces
-/

noncomputable section

open Module Set
open scoped Manifold

namespace SkeinCount.ThickeningSanity

/-- The thickened surface is the product of the interior of `F` with the line. -/
def homeomorph (F : Set ℂ) : thickening F ≃ₜ interior F × ℝ where
  toFun p := (⟨Homfly.shadow p, p.2⟩, p.1 2)
  invFun q := ⟨!₂[q.1.1.re, q.1.1.im, q.2], q.1.2⟩
  left_inv p := Subtype.ext (by
    ext k
    fin_cases k <;> rfl)
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous Homfly.shadow := Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))
    exact ((h.comp continuous_subtype_val).subtype_mk _).prodMk (by fun_prop)
  continuous_invFun := by fun_prop

/-- The thickened annulus lies between two cylinders. -/
theorem mem_thickening_region (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ thickening Homfly.Annulus.region ↔
      p 0 ^ 2 + p 1 ^ 2 < 4 ∧ 1 < p 0 ^ 2 + p 1 ^ 2 := by
  have h : p ∈ thickening Homfly.Annulus.region ↔
      Homfly.shadow p ∈ interior Homfly.Annulus.region := Iff.rfl
  have hs : ‖Homfly.shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Homfly.shadow]
    ring
  have h0 := norm_nonneg (Homfly.shadow p)
  rw [h, Homfly.Annulus.region, sdiff_eq, interior_inter, interior_compl,
    interior_closedBall _ two_ne_zero, closure_ball _ one_ne_zero, mem_inter_iff, mem_compl_iff,
    mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, ← hs]
  constructor
  · exact fun h => ⟨by nlinarith, by nlinarith⟩
  · exact fun h => ⟨by nlinarith, by nlinarith⟩

/-- The second coordinate of space is the imaginary part in the plane: the thickened upper half-plane
is the half-space on which that coordinate is positive. -/
theorem mem_thickening_upper (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ thickening {z | 0 < z.im} ↔ 0 < p 1 := by
  have h : interior {z : ℂ | 0 < z.im} = {z | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).interior_eq
  change Homfly.shadow p ∈ interior {z : ℂ | 0 < z.im} ↔ _
  rw [h]
  rfl

/-- The first coordinate of space is the real part in the plane, not its negative: the thickened right
half-plane is the half-space on which that coordinate is positive. -/
theorem mem_thickening_right (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ thickening {z | 0 < z.re} ↔ 0 < p 0 := by
  have h : interior {z : ℂ | 0 < z.re} = {z | 0 < z.re} :=
    (isOpen_lt continuous_const Complex.continuous_re).interior_eq
  change Homfly.shadow p ∈ interior {z : ℂ | 0 < z.re} ↔ _
  rw [h]
  rfl

/-- There is nothing over a puncture of the plane. -/
theorem zero_notMem_thickening : (0 : EuclideanSpace ℝ (Fin 3)) ∉ thickening {0}ᶜ := fun h =>
  interior_subset h rfl

/-- A frame of a thickened surface is positive when its determinant is. -/
theorem orientation_eq_thickeningOrientation_iff (F : Set ℂ) (p : thickening F)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3))) :
    b.orientation = (thickeningOrientation F).toFun p ↔
      0 < (Matrix.of fun k l : Fin 3 =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm l) k).det :=
  Manifold.orientation_eq_euclidean_iff b p

/-- A thickened surface has the product orientation: that of the plane, then that of the line. -/
theorem preserves_thickeningOrientation_prod (F : Set ℂ) :
    (thickeningOrientation F).Preserves
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine)
      fun p : thickening F => ((!₂[p.1 0, p.1 1] : EuclideanSpace ℝ (Fin 2)), p.1 2) :=
  fun p => .comp (Skein.preserves_splitEuclidean p.1)
    (Manifold.Orientation.restrictOpens_preserves _ _ p)
    (Skein.hasMFDerivAt_splitEuclidean p.1).mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-- The reflection of a thickened surface in the plane. -/
def reflection (F : Set ℂ) (p : thickening F) : thickening F := ⟨!₂[p.1 0, p.1 1, -p.1 2], p.2⟩

/-- The reflection of a thickened surface in the plane reverses its orientation. -/
theorem reverses_reflection (F : Set ℂ) :
    (thickeningOrientation F).Reverses (thickeningOrientation F) (reflection F) := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : e ≠ 0 := by simp [e]
  have h (p : EuclideanSpace ℝ (Fin 3)) :
      (!₂[p 0, p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) = (Submodule.span ℝ {e})ᗮ.reflection p := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    ext k
    fin_cases k <;> simp [e, EuclideanSpace.inner_single_left]
    ring
  have h1 : ContMDiff (𝓡 3) (𝓡 3) 1 (Submodule.span ℝ {e})ᗮ.reflection :=
    (LinearIsometryEquiv.contDiff _).contMDiff
  have h2 := Manifold.Orientation.preserves_restrictOpens_of_eq (U := thickening F)
    (V := thickening F) (ψ := reflection F) h1
    (fun p => Manifold.Orientation.euclidean_reverses_reflection e he p) fun p => h p
  exact h2

end SkeinCount.ThickeningSanity

end
