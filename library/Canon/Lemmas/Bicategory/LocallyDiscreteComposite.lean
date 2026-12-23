/-
The composite of the homomorphisms of two braided functors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Canon.Lemmas.Bicategory.SymBicatInverse

/-!
# The composite of the homomorphisms of two braided functors

Between symmetric monoidal categories, seen as locally discrete symmetric monoidal bicategories,
the composite of the homomorphisms of two braided functors is equivalent to the homomorphism of
their composite, by a transformation with identity components.

## Main results

* `CategoryTheory.LocallyDiscrete.comp_isEquivalentTo_comp`: the comparison of the two.
* `CategoryTheory.LocallyDiscrete.comp_χ_as`, `comp_ι_as`: the comparisons of the composite.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Bicategory MonoidalCategory Functor.LaxMonoidal
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.LocallyDiscrete

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]
  (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

/-- The tensorator of the composite homomorphism is that of the composite functor. -/
theorem comp_χ_as (X Y : C) :
    (((symmetricMonoidalHomomorphism F).comp (symmetricMonoidalHomomorphism G)).χ.hom.app
        (⟨X⟩, ⟨Y⟩)).as = μ (F ⋙ G) X Y :=
  rfl

/-- The unit comparison of the composite homomorphism is that of the composite functor. -/
theorem comp_ι_as :
    ((symmetricMonoidalHomomorphism F).comp (symmetricMonoidalHomomorphism G)).ι.hom.as =
      ε (F ⋙ G) :=
  rfl

/-- The composite of the homomorphisms of two braided functors is equivalent to the homomorphism
of their composite. -/
theorem comp_isEquivalentTo_comp :
    ((symmetricMonoidalHomomorphism F).comp (symmetricMonoidalHomomorphism G)).IsEquivalentTo
      (symmetricMonoidalHomomorphism (F ⋙ G)) := by
  let θ : SymmetricMonoidalTransformation
      ((symmetricMonoidalHomomorphism F).comp (symmetricMonoidalHomomorphism G))
      (symmetricMonoidalHomomorphism (F ⋙ G)) :=
    { toStrongTrans := transOfNat (fun a => 𝟙 (G.obj (F.obj a.as)))
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
      tensorMod := fun A B => isoOfEq (by
        change (𝟙 (G.obj (F.obj A.as)) ⊗ₘ 𝟙 (G.obj (F.obj B.as))) ≫ μ (F ⋙ G) A.as B.as =
          μ (F ⋙ G) A.as B.as ≫ 𝟙 (G.obj (F.obj (A.as ⊗ B.as)))
        simp)
      tensorMod_naturality := fun _ _ => (subsingleton2Hom _ _).elim _ _
      unitMod := isoOfEq (by
        change ε (F ⋙ G) ≫ 𝟙 (G.obj (F.obj (𝟙_ C))) = ε (F ⋙ G)
        simp)
      bta1 := fun _ _ => (subsingleton2Hom _ _).elim _ _
      mbta1 := fun _ _ _ => (subsingleton2Hom _ _).elim _ _
      mbta2 := fun _ => (subsingleton2Hom _ _).elim _ _
      mbta3 := fun _ => (subsingleton2Hom _ _).elim _ _ }
  refine ⟨θ, (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).2
    fun a => ?_⟩
  exact ⟨equivOfIso (Iso.refl (G.obj (F.obj a.as))), rfl⟩

end CategoryTheory.LocallyDiscrete
