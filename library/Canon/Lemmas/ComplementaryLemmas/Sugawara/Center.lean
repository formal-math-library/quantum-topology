/-
The Segal-Sugawara elements in the centre of the category of smooth modules of critical level.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Critical
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The Segal–Sugawara elements of the centre

For a semisimple Lie algebra `𝔤` the operators of the vector fields on the formal disc form a linear
map from vector fields to the centre of the category of smooth modules of critical level.

## Main definitions

* `ComplementaryLemmas.Sugawara.centralElement`: the element of the centre given by a vector field.

## Main results

* `ComplementaryLemmas.Sugawara.centralElement_app_vacuum`: it acts by zero on the vacuum module.
-/

universe u v w

open scoped ModuleCat
open CategoryTheory LieAlgebra FormalAffineKacMoody LieModule.Cohomology PowerSeries

noncomputable section

namespace ComplementaryLemmas.Sugawara

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g] (hκ : (kacMoodyForm k g).lieInvariant g)
  (hκs : (kacMoodyForm k g).IsSymm)

/-- **The Segal–Sugawara element** of the vector field `f ∂ₜ` in the centre at the critical level,
linear in `f`. -/
def centralElement : k⟦X⟧ →ₗ[k] CompletedCenter k g (kacMoodyForm k g) hκ hκs where
  toFun f :=
    { app M := ⟨ModuleCat.ofHom (criticalOperator M.property f)⟩
      naturality M N φ := by
        ext v
        exact (criticalOperator_natural M.property N.property φ.hom.hom f v).symm }
  map_add' f f' := by
    refine CatCenter.ext _ _ fun M => ?_
    ext v
    exact LinearMap.congr_fun ((vectorFieldSum (currents M.property) kacMoodyForm_nondegenerate
      (Module.finBasis k g) hκs).map_add f f') v
  map_smul' c f := by
    refine CatCenter.ext _ _ fun M => ?_
    ext v
    exact LinearMap.congr_fun ((vectorFieldSum (currents M.property) kacMoodyForm_nondegenerate
      (Module.finBasis k g) hκs).map_smul c f) v

/-- The Segal–Sugawara element acts on every smooth module by the operator of the vector field. -/
theorem centralElement_app (f : k⟦X⟧)
    (M : SmoothModule.{u, v, max u v} k g (kacMoodyForm k g) hκ hκs) (v : M.obj) :
    ((centralElement k g hκ hκs f).app M).hom v = criticalOperator M.property f v :=
  rfl

/-- **The Segal–Sugawara elements act by zero on the vacuum module.** -/
theorem centralElement_app_vacuum (f : k⟦X⟧)
    (hV : IsSmooth k g (kacMoodyForm k g) hκ hκs (VacuumModule k g (kacMoodyForm k g) hκ hκs)) :
    (centralElement k g hκ hκs f).app ⟨ModuleCat.of _ (VacuumModule k g _ hκ hκs), hV⟩ = 0 := by
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext ?_)
  exact criticalOperator_eq_zero (M := ModuleCat.of _ (VacuumModule k g _ hκ hκs)) hV f
    (fun _ => loop_smul_vacuum) (span_vacuum _ hκ hκs)

end ComplementaryLemmas.Sugawara
