/-
Tests for admissible decorated cobordisms.
-/
import Canon.DGGPR.AdmissibleCobordism
import Canon.Lemmas.DGGPR.AdmissibleFunctor
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DGGPR.VectSetting

/-!
# Tests for admissible decorated cobordisms

* The 3-sphere without a graph is admissible exactly if every object of the category is projective, so
  it is over the finite-dimensional vector spaces.
* Over a category with an object that is not projective the condition is the one on the edges.
-/

open CategoryTheory BordismB

universe v u

namespace DGGPR.AdmissibleCobordismTest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The 3-sphere without a graph** is admissible exactly over a semisimple category. -/
theorem isAdmissibleCobordism_sphere_iff (n : ℤ) :
    (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
      rfl rfl (BordismB.sphere 2) n).IsAdmissibleCobordism ↔ ∀ X : C, Projective X := by
  refine ⟨fun h => h.resolve_right fun H => ?_, .inl⟩
  obtain ⟨_, ρ, _⟩ := H (CGP.SphereUnknot.chart (0, 0, 0)) (by
    rw [Set.disjoint_right]
    rintro _ ⟨y, rfl⟩
    exact isEmptyElim (α := (DecoratedSurface.empty (C := C)).surface.carrier) y)
  exact ρ.elim0

/-- Over vector spaces the 3-sphere without a graph is admissible. -/
theorem isAdmissibleCobordism_sphere_vect (n : ℤ) :
    (DecoratedCobordism.plain (C := FGModuleCat.{0} ℂ) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) n).IsAdmissibleCobordism :=
  (isAdmissibleCobordism_sphere_iff n).2 fun X => FGModuleCat.projective ℂ X

/-- If some object is not projective, the condition is the one on the edges. -/
theorem isAdmissibleCobordism_iff {S S' : DecoratedSurface C} (M : DecoratedCobordism S S') {X : C}
    (hX : ¬ Projective X) : M.IsAdmissibleCobordism ↔ M.IsAdmissible :=
  ⟨fun h => h.resolve_left fun H => hX (H X), .inr⟩

end DGGPR.AdmissibleCobordismTest
