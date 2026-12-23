import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Constant

/-!
# The family of four points on the sphere

The points `0`, `x`, `1`, `∞` of the Riemann sphere, for `x` in the upper half plane, are a family
of pointed surfaces.
-/

open CFT OnePoint TopologicalSpace
open scoped Manifold Topology ContDiff
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.Plumbing

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The four points `0`, `x`, `1`, `∞`. -/
def standard (x : ℂ) : Fin 4 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), (x : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]

/-- The upper half plane, as an open set of parameters. -/
def upperHalf : Opens (Fin 1 → ℂ) :=
  ⟨{x | 0 < (x 0).im}, isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_apply 0))⟩

/-- The points `0`, `x`, `1`, `∞` are different if `x` is neither `0` nor `1`. -/
theorem injective_standard {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ 1) : Function.Injective (standard x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [standard, eq_comm]

/-- A number with a positive imaginary part is neither `0` nor `1`. -/
theorem ne_of_im_pos {x : ℂ} (hx : 0 < x.im) : x ≠ 0 ∧ x ≠ 1 :=
  ⟨fun h => by simp [h] at hx, fun h => by simp [h] at hx⟩

/-- The parameter is a holomorphic function on the upper half plane. -/
theorem mdifferentiable_parameter :
    MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) fun x : upperHalf => x.1 0 :=
  (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0).mdifferentiable.comp
    ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp))

/-- **The family of four points** `0`, `x`, `1`, `∞` of the sphere, for `x` in the upper half
plane. -/
def fourPoints : ConfigurationFamily 0 4 1 :=
  productFamily Surface.isOfType_onePoint_complex upperHalf (fun k x => standard (x.1 0) k)
    (fun k => by
      fin_cases k
      · exact mdifferentiable_const
      · exact mdifferentiable_coe_onePoint.comp mdifferentiable_parameter
      · exact mdifferentiable_const
      · exact mdifferentiable_const)
    fun x => injective_standard (ne_of_im_pos x.2).1 (ne_of_im_pos x.2).2

end ComplementaryLemmas.Plumbing
