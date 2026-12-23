/-
Standard spheres with any number of holes.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# Standard spheres exist

For every `n` the Riemann sphere without the open discs of radius `1/2` about the first `n` even
numbers is a standard sphere with `n` holes.

## Main results

* `BordismPresentation.GenusZero.exists_standardSphere`.
-/

open Set Metric
open BordismB BordismB.ParametrizedSurface

namespace BordismPresentation.GenusZero

/-- Discs of radius `1/2` about different even numbers are apart. -/
theorem two_mul_add_half_ne {j k : ℕ} (hjk : j ≠ k) {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (2 * j + v / 2 : ℂ) ≠ 2 * k + w / 2 := fun h => by
  have e := congrArg Complex.re h
  have hv' := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have hw' := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.natCast_re, zero_mul, sub_zero] at e
  have h1 : (j : ℝ) < k + 1 := by linarith
  have h2 : (k : ℝ) < j + 1 := by linarith
  norm_cast at h1 h2
  omega

/-- There is a standard sphere with any number of holes. -/
theorem exists_standardSphere (n : ℕ) : ∃ S, Nonempty (StandardSphere S n) :=
  ⟨{ toExtendedSurface := StereoSphere.extended
     index := Fin n
     disc := fun k w => StereoSphere.model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)
     continuousOn_disc := fun _ => (StereoSphere.model.continuous.comp
       (OnePoint.continuous_coe.comp (by fun_prop))).continuousOn
     injOn_disc := fun _ _ _ _ _ h => (div_left_inj' (two_ne_zero (α := ℂ))).1
       (add_right_injective _ (OnePoint.coe_injective (StereoSphere.model.injective h)))
     disjoint_disc := fun _ _ hij => disjoint_left.2 fun _ ⟨_, hv, e⟩ ⟨_, hw, e'⟩ =>
       two_mul_add_half_ne (Fin.val_ne_of_ne hij) (mem_closedBall_zero_iff.1 hv)
         (mem_closedBall_zero_iff.1 hw)
         (OnePoint.coe_injective (StereoSphere.model.injective (e.trans e'.symm)))
     preserves_disc := fun k z _ => (StereoSphere.preservesOrientationAt_model _).comp_right
       (g := fun w : ℂ => 2 * (k : ℕ) + w / 2)
       ((isOrientationPreservingAt_affine (inv_ne_zero two_ne_zero) (2 * (k : ℕ)) z).congr
         (Filter.Eventually.of_forall fun w => by ring)) },
   ⟨{ order := Equiv.refl _
      model := StereoSphere.model
      preserves := StereoSphere.preservesOrientationAt_model
      disc_eq := fun _ _ _ => rfl }⟩⟩

end BordismPresentation.GenusZero
