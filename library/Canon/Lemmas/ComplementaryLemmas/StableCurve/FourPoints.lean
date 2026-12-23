/-
The space of four-pointed spheres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ForgetFibration

/-!
# The space of four-pointed spheres is a sphere

Forgetting the last of four points leaves the sphere with three points, which has no automorphism
but the identity and is the only curve of its type.  So a stable curve of genus zero with four
points is given by a point of the sphere, the position of the last one.

## Main results

* `ComplementaryLemmas.StableCurve.nonempty_homeomorph_onePoint`: `M̄_{0,4} ≅ ℙ¹`.
-/

open Function StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.StableCurve

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **The space of stable four-pointed curves of genus zero is the sphere.** -/
theorem nonempty_homeomorph_onePoint :
    Nonempty (StableNodalCurve.Moduli 0 4 ≃ₜ OnePoint ℂ) := by
  have hinj : Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨C, e, hC, -⟩ := exists_smooth_of_connected (g := 0)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))) (by norm_num) _ hinj
  have := subsingleton_moduli_zero_three
  exact ⟨((biholHomeomorph e).trans ((homeomorphFibre (m := 2) (by norm_num) hC
    (automorphisms_eq_bot_of_two_mul_add_two_lt C hC (by norm_num)).1).trans
    ((Homeomorph.setCongr (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _)).trans
      (Homeomorph.Set.univ _)))).symm⟩

end ComplementaryLemmas.StableCurve

end
