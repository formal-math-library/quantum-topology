/-
The laws of decorated cobordisms coloured by a category hold.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.LawsHold.GluingAssoc
import Canon.Lemmas.DGGPR.LawsHold.Natural
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder
import Canon.Lemmas.DGGPR.LawsHold.UnionGluing
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.DGGPR.Universal.Laws

/-!
# The laws of decorated cobordisms

Gluing, disjoint union and mapping cylinders of decorated cobordisms coloured by a category
satisfy the laws of a symmetric monoidal category up to diffeomorphism.

## Main results

* `DGGPR.cobordismLaws`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace DGGPR

open DecoratedCobordism

/-- **Decorated cobordisms coloured by a category satisfy the laws.** -/
theorem cobordismLaws (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    CobordismLaws C where
  exists_cylinder := exists_isMappingCylinder
  exists_union M M' hM hM' :=
    have ⟨U, hA, hU⟩ := exists_isDisjointUnion M M'
    ⟨U, hA hM hM', hU⟩
  cylinder_congr _ _ _ h h' := h.isDiffeomorphic h'
  gluing_congr _ _ _ _ _ _ hM hN h h' := h.isDiffeomorphic_congr hM hN h'
  union_congr _ _ _ _ _ _ a b c d := c.isDiffeomorphic_congr a b d
  gluing_assoc _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ := (h₁.assoc h₂ h₃).isDiffeomorphic h₄
  refl_gluing _ _ _ hI h := refl_gluing hI h
  gluing_refl _ _ _ hI h := gluing_refl hI h
  cylinder_gluing _ _ _ _ _ _ hA hB hX hY := hA.isDiffeomorphic_gluing hB hX hY
  cylinder_union _ _ _ _ _ _ a b c d := c.isDiffeomorphic_cylinder a b d
  union_gluing _ _ _ _ _ _ _ _ _ _ a b c d e f := a.isDiffeomorphic_union b c d e f
  assoc_natural _ _ _ _ _ _ _ _ _ _ _ a b c d e f g h := assoc_natural a b c d e f g h
  comm_natural _ _ _ _ _ _ _ _ a b c d e f := comm_natural a b c d e f
  empty_natural _ _ _ _ _ _ _ a b c d e f := empty_natural a b c d e f

end DGGPR
