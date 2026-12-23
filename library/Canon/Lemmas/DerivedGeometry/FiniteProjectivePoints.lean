import Canon.Lemmas.DerivedGeometry.EtaleLift.FiniteProjectiveRetract
import Canon.Lemmas.DerivedGeometry.FreeModuleRetracts

/-!
# Finitely generated projective modules on components

If a connective module over an animated algebra is finitely generated projective, so is the
ordinary module of its components over the components of the algebra.  An ordinary module, seen as
a connective one, is finitely generated projective exactly if it is so in the ordinary sense.

## Main results

* `DerivedGeometry.animatedModules.IsFiniteProjective.finite_and_projective`.
* `DerivedGeometry.animatedModules.isFiniteProjective_of_discrete`.
* `DerivedGeometry.animatedModules.isFiniteProjective_ofModule_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry.animatedModules

open PolynomialModuleCat

variable {k : Type u} [CommRing k] {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
  [Module A M]

/-- **The components of a finitely generated projective module are finitely generated
projective.** -/
theorem IsFiniteProjective.finite_and_projective {X : (animatedModules k) _⦋0⦌}
    (h : IsFiniteProjective X) (e : animatedModules.components X ≅ points A M) :
    Module.Finite A M ∧ Module.Projective A M := by
  obtain ⟨m, i, r, ⟨c⟩⟩ := h
  exact finite_and_projective_of_retract ((Cotangent.pairTriangle c).ofEq rfl rfl
    (congrArg SSet.Edge.edge (SSet.Edge.map_id _ _))) e

/-- **A pair with discrete values and finitely generated projective components** is finitely
generated projective. -/
theorem isFiniteProjective_of_discrete [Module.Finite A M] [Module.Projective A M]
    {X : (animatedModules k) _⦋0⦌}
    (hX : ∃ w, X.1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w)
    (e : animatedModules.components X ≅ points A M) : IsFiniteProjective X := by
  obtain ⟨m, i, r, hi, hr, hir⟩ := exists_free_retract hX e
  exact isFiniteProjective_of_retract i r hi hr hir

variable (k A M) in
/-- **An ordinary module** is finitely generated projective as a connective module exactly if it is
so in the ordinary sense. -/
theorem isFiniteProjective_ofModule_iff :
    IsFiniteProjective (ofModule (k := k) A M) ↔ Module.Finite A M ∧ Module.Projective A M :=
  ⟨fun h => h.finite_and_projective (componentsOfModuleIso A M), fun ⟨_, _⟩ =>
    isFiniteProjective_of_discrete (exists_ofModule_eq_valueDiscrete A M)
      (componentsOfModuleIso A M)⟩

end DerivedGeometry.animatedModules
