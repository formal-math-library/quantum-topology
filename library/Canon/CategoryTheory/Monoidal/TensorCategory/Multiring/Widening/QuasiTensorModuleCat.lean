import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace CategoryTheory.QuasiTensorFunctorOverModuleCat

open MonoidalCategory Limits

/-- The category of rational vector spaces is not locally finite: `Hom(ℚ, ℚ^(ℕ)) ≅ ℚ^(ℕ)`
is infinite-dimensional. -/
theorem not_isLocallyFiniteAbelian_moduleCat_rat :
    ¬IsLocallyFiniteAbelian ℚ (ModuleCat.{0} ℚ) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv
    ((ModuleCat.homLinearEquiv (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ (ℕ →₀ ℚ))
      (S := ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ (ℕ →₀ ℚ)))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- The category of rational vector spaces is not a multiring category. -/
theorem not_isMultiringCategory_moduleCat_rat : ¬IsMultiringCategory ℚ (ModuleCat.{0} ℚ) :=
  fun h => not_isLocallyFiniteAbelian_moduleCat_rat h.toIsLocallyFiniteAbelian

/-- The forgetful functor from all rational representations of `ℤ/2` to all rational vector
spaces, exact, faithful and `ℚ`-linear, with `J` its tensorator `μ` and `𝟙 ≅ F 𝟙` its unit
isomorphism `ε`, is a quasi-tensor functor. -/
noncomputable def forgetRepZModTwo :
    QuasiTensorFunctor ℚ (Action (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2)))
      (ModuleCat.{0} ℚ) where
  toFunctor := Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2))
  tensorIso := NatIso.ofComponents
    (fun X => Functor.Monoidal.μIso (Action.forget (ModuleCat.{0} ℚ) _) X.1 X.2)
    (fun f => by
      simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
        Functor.prod_map, tensor_map, Functor.Monoidal.μIso_hom]
      exact Functor.LaxMonoidal.μ_natural _ _ _)
  unitIso := Functor.Monoidal.εIso _

/-- Width (EGNO Definition 4.2.5(i) states quasi-tensor functors between multiring categories):
there is a quasi-tensor functor from all rational representations of `ℤ/2` to all rational
vector spaces, the forgetful functor, and its target is not a multiring category. -/
theorem forgetRepZModTwo_and_not_isMultiringCategory :
    forgetRepZModTwo.toFunctor = Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2)) ∧
      ¬IsMultiringCategory ℚ (ModuleCat.{0} ℚ) :=
  ⟨rfl, not_isMultiringCategory_moduleCat_rat⟩

end CategoryTheory.QuasiTensorFunctorOverModuleCat
