import Canon.Lemmas.CategoryTheory.Monoidal.InternalHomRestriction
import Canon.Lemmas.EtaleDuality.Dual
import Canon.Lemmas.EtaleDuality.ReflexiveLocal
import Canon.Lemmas.EtaleDuality.Tensor.Derived

/-!
# Duals of complexes of étale sheaves, locally

The inverse image of complexes along an étale morphism takes duals to duals. So biduality is local
for the étale topology.

## Main definitions and results

* `EtaleDuality.pullDualIso`: the inverse image of the dual.
* `EtaleDuality.isIso_map_toBidual_iff`: the morphism to the dual of the dual.
* `EtaleDuality.isReflexive_pull`, `EtaleDuality.isReflexive_of_pull`: reflexive complexes.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ] {X : Scheme.{u}}

section

variable {U : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- Inverse images along étale morphisms take duals to duals. -/
def pullDualIso : dual κ X ⋙ (EtaleSheaf.pull κ j).mapDerivedCategory ≅
    (EtaleSheaf.pull κ j).mapDerivedCategory.op ⋙ dual κ U :=
  have (K : (DerivedCategory (EtaleSheaf κ X))ᵒᵖ) :
      IsIso ((internalHomComparison (EtaleSheaf.pull κ j).mapDerivedCategory (𝟙_ _)).app K) :=
    isIso_internalHomComparison (EtaleSheaf.shriekPullAdj κ j).mapDerived
      (isUniversalArrowTo_derivedPull j K.unop) (𝟙_ _)
  have := NatIso.isIso_of_isIso_app
    (internalHomComparison (EtaleSheaf.pull κ j).mapDerivedCategory (𝟙_ _))
  asIso (internalHomComparison (EtaleSheaf.pull κ j).mapDerivedCategory (𝟙_ _)) ≪≫
    Functor.isoWhiskerLeft _ (internalHom.flip.mapIso
      (Functor.Monoidal.εIso (EtaleSheaf.pull κ j).mapDerivedCategory).symm)

/-- The morphism from a complex to the dual of its dual is local for the étale topology. -/
theorem isIso_map_toBidual_iff (K : DerivedCategory (EtaleSheaf κ X)) :
    IsIso ((EtaleSheaf.pull κ j).mapDerivedCategory.map ((toBidual κ X).app K)) ↔
      IsIso ((toBidual κ U).app ((EtaleSheaf.pull κ j).mapDerivedCategory.obj K)) :=
  MonoidalClosed.isIso_map_toBidual_iff (EtaleSheaf.shriekPullAdj κ j).mapDerived
    (isUniversalArrowTo_derivedPull j) K
    (Functor.Monoidal.εIso (EtaleSheaf.pull κ j).mapDerivedCategory).symm

/-- The inverse image of a reflexive complex along an étale morphism is reflexive. -/
theorem isReflexive_pull [Finite κ] [IsLocallyNoetherian X] [IsNoetherian U]
    {K : DerivedCategory (EtaleSheaf κ X)} (hK : isReflexive isConstructible (toBidual κ X) K) :
    isReflexive isConstructible (toBidual κ U) ((EtaleSheaf.pull κ j).mapDerivedCategory.obj K) :=
  isReflexive_obj (D := dual κ X) (D' := dual κ U) (EtaleSheaf.pull κ j).mapDerivedCategory
    (fun K ↦ ⟨(pullDualIso j).app (op K)⟩)
    (fun K _ ↦ (isIso_map_toBidual_iff j K).1 inferInstance) (fun _ ↦ isConstructible_pull j) hK

end

/-- A complex is reflexive if its inverse images along finitely many jointly surjective étale
morphisms are. -/
theorem isReflexive_of_pull {I : Type*} [Finite I] {U : I → Scheme.{u}} (j : ∀ i, U i ⟶ X)
    [∀ i, Etale (j i)] (hj : ∀ x, ∃ i, x ∈ Set.range (j i)) {K : DerivedCategory (EtaleSheaf κ X)}
    (hK : ∀ i, isReflexive isConstructible (toBidual κ (U i))
      ((EtaleSheaf.pull κ (j i)).mapDerivedCategory.obj K)) :
    isReflexive isConstructible (toBidual κ X) K :=
  isReflexive_of_jointlyReflectIsomorphisms (D := dual κ X) (D' := fun i ↦ dual κ (U i))
    (EtaleSheaf.jointlyReflectIsomorphisms_pull κ j hj).mapDerivedCategory
    (fun i K ↦ ⟨(pullDualIso (j i)).app (op K)⟩) (fun i K ↦ (isIso_map_toBidual_iff (j i) K).2)
    (fun _ ↦ isConstructible_of_pull j hj) hK

end EtaleDuality
