import Canon.Lemmas.ClassicalLanglands.DModule.Inequality

/-!
# Holonomicity is local

A coherent D-module is holonomic as soon as every point has one affine neighbourhood with
coordinates on which the sections have a characteristic variety no bigger than the number of
coordinates.

## Main results

* `ClassicalLanglands.isHolonomicDModule_of_forall_exists`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Holonomicity is checked on one chart around each point.** -/
theorem isHolonomicDModule_of_forall_exists (hM : IsCoherentDModule M)
    (h : ∀ x : X.left, ∃ (U : X.left.affineOpens) (m : ℕ)
      (c : CoordinateSystem k Γ(X.left, U.1) (Fin m)), x ∈ U.1 ∧
        (differentialFrameOn X U.2 c).HasCharDimLE (dSections M U.1) m) :
    IsHolonomicDModule M :=
  isHolonomicDModule_of_topologicalKrullDim_le hM fun x =>
    let ⟨U, m, c, hxU, hd⟩ := h x
    ⟨U, m, c, hxU, (hasCharDimLE_iff_topologicalKrullDim_le hM c).1 hd⟩

end ClassicalLanglands
