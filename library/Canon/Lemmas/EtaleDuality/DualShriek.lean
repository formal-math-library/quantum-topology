import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.DerivedRightAdjoint
import Canon.Lemmas.CategoryTheory.Monoidal.InternalHomRestriction
import Canon.Lemmas.EtaleDuality.Dual
import Canon.Lemmas.EtaleDuality.Tensor.Derived

/-!
# Duals of extensions by zero

Let `j : U ⟶ X` be an étale morphism. We show that the dual of the extension by zero of a complex on
`U` is the derived direct image of the dual.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ] {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The dual of an extension by zero is the derived direct image of the dual. -/
theorem nonempty_push_iso_dual_shriek {K L : EtaleComplex κ U}
    (e : L.obj ≅ (dual κ U).obj (op K.obj)) :
    Nonempty (((EtaleComplex.push κ j).obj L).obj ≅
      (dual κ X).obj (op ((EtaleComplex.shriek κ j).obj K).obj)) := by
  obtain ⟨c, hc⟩ := (EtaleSheaf.pullPushAdj κ j).exists_bijective_map_comp L
  let i : L.obj ≅ (ihom K.obj).obj ((EtaleSheaf.pull κ j).mapDerivedCategory.obj (𝟙_ _)) :=
    e ≪≫ (ihom K.obj).mapIso (Functor.Monoidal.εIso _)
  refine nonempty_iso_ihom_leftAdjoint (EtaleSheaf.shriekPullAdj κ j).mapDerived
    (fun K' ↦ isUniversalArrowTo_derivedPull j K' K.obj) (c ≫ i.hom) fun N ↦ ?_
  simp_rw [← Category.assoc]
  exact i.homToEquiv.bijective.comp (hc N)

end EtaleDuality
