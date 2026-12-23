import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Irreducible

/-!
# The integral closed subscheme on the closure of a point

The reduced closed subscheme carried by the closure of a point of a scheme is integral.

## Main results

* `AlgebraicGeometry.Scheme.exists_isClosedImmersion_range_eq_closure`.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The subscheme of a vanishing ideal is reduced. -/
theorem isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := IdealSheafData.vanishingIdeal Z
  have (U : X.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) := by
      rw [← Ideal.isRadical_iff_quotient_reduced, IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    exact inferInstanceAs (IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U))))
  exact @IsReduced.of_openCover _ I.subschemeCover.openCover this

/-- The closure of a point carries an integral closed subscheme. -/
theorem exists_isClosedImmersion_range_eq_closure (η : X) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X),
      IsClosedImmersion i ∧ IsIntegral Z ∧ Set.range i = closure {η} := by
  let I := IdealSheafData.vanishingIdeal (X := X) (Closeds.closure {η})
  have hrange : Set.range I.subschemeι = closure {η} := by
    rw [IdealSheafData.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsReduced I.subscheme := isReduced_subscheme_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := by
    have h := I.subschemeι.isEmbedding.toHomeomorph.symm
    have : IrreducibleSpace (Set.range I.subschemeι) :=
      Subtype.irreducibleSpace (hrange ▸ isIrreducible_singleton.closure)
    exact h.surjective.irreducibleSpace h.continuous
  exact ⟨_, I.subschemeι, inferInstance, isIntegral_of_irreducibleSpace_of_isReduced _, hrange⟩

end AlgebraicGeometry.Scheme
