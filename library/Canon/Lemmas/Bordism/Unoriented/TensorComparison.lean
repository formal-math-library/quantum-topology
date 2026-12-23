/-
The comparison 2-morphisms of the disjoint union do not depend on a choice.
-/
import Canon.Bordism.Unoriented.TensorCells

/-!
# The comparison 2-morphisms of the disjoint union

The comparison of the disjoint union with identities is the class of every isomorphism of
cylinders that keeps the coordinates, and the one with composites is the class of every isomorphism
of gluings that respects the four pieces. There is one isomorphism of each kind.

## Main results

* `Unoriented.CobBicat.eq_tensorMapId_hom_iff`, `Unoriented.CobBicat.eq_tensorMapComp_inv_iff`.
-/

open CategoryTheory

namespace Unoriented.CobBicat

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

variable {m : ℕ}

/-- The comparison with identities is the class of the isomorphism of cylinders that keeps the
coordinates. -/
theorem eq_tensorMapId_hom_iff {X Y : CobBicat m}
    {φ : (show X.sum Y ⟶ X.sum Y from (cylinder X).sum (cylinder Y)) ⟶ cylinder (X.sum Y)} :
    φ = (tensorMapId X Y).hom ↔ ∃ p, IsSumCylinder X Y p ∧ φ = Class.ofDiffeo p := by
  refine ⟨fun h => ⟨_, isSumCylinder_cylinderSumIso X Y, h.trans (tensorMapId_hom X Y)⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  rw [tensorMapId_hom, (isSumCylinder_cylinderSumIso X Y).eq hp]

/-- The inverse of the comparison with composites is the class of the isomorphism of gluings that
respects the four pieces. -/
theorem eq_tensorMapComp_inv_iff {X Y Z X' Y' Z' : CobBicat m} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {φ : (show X.sum X' ⟶ Z.sum Z' from glue (BordismB.sum f f') (BordismB.sum g g')) ⟶
      (glue f g).sum (glue f' g')} :
    φ = (tensorMapComp f g f' g').inv ↔ ∃ p, IsSumGluing f g f' g' p ∧ φ = Class.ofDiffeo p := by
  have h₀ : IsSumGluing f g f' g' (sumGlueDiffeo f f' g g') :=
    Classical.choose_spec (exists_sumGlueDiffeo f f' g g')
  refine ⟨fun h => ⟨_, h₀, h.trans (tensorMapComp_inv f g f' g')⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  rw [tensorMapComp_inv, h₀.eq hp]

end Unoriented.CobBicat
