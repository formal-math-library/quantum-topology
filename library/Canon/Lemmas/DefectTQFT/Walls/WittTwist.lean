/-
The twist of the dolphin functor and of its restriction to a component.
-/
import Canon.Lemmas.DefectTQFT.Walls.ComponentTwist
import Canon.Lemmas.DefectTQFT.Walls.DolphinTwist
import Canon.Lemmas.DefectTQFT.Walls.WittFunctor
import Canon.TensorCat.ProdTwist

/-!
# The twists of the local modules and of the centre of a component

* `DefectTQFT.Walls.isProdTwist_dolFunctor`: for duals and pivotal isomorphisms of the bimodules
  over those of the ambient category, the dolphin functor carries `θ` on local modules over `A`
  and `θ⁻¹` on those over `B` to the twist of the centre.
* `DefectTQFT.Walls.isProdTwist_wittFunctor`: so does its restriction to a component.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory Limits TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped MonObj ComonObj
open TensorCat.ComponentPivotalModels (componentPivotal)

universe v u

attribute [local instance] componentRigidCategory componentPivotal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [RigidCategory E] [RigidCategory (BimodulesOverPair hA hB)]
  [PivotalCategoryB (BimodulesOverPair hA hB)] {θ : 𝟭 E ≅ 𝟭 E} (hθ : IsRibbon θ)
  (c : (under hA hB).obj (𝟙_ (BimodulesOverPair hA hB)) ⟶ 𝟙_ E)
  (e : ∀ X : BimodulesOverPair hA hB,
    (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≅ (((under hA hB).obj X)ᘁ : E))
  (hev : ∀ X : BimodulesOverPair hA hB,
    proj hA hB (Xᘁ : BimodulesOverPair hA hB) X ≫
        (under hA hB).map (ε_ X (Xᘁ : BimodulesOverPair hA hB)) ≫ c =
      (e X).hom ▷ (under hA hB).obj X ≫ ε_ ((under hA hB).obj X) (((under hA hB).obj X)ᘁ : E))
  (hpiv : letI : PivotalCategoryB E := twistPivotal θ hθ.1
    ∀ X : BimodulesOverPair hA hB,
    (under hA hB).map (pivotalIso X).hom ▷ (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
        proj hA hB ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)
          (Xᘁ : BimodulesOverPair hA hB) ≫
        (under hA hB).map (ε_ (Xᘁ : BimodulesOverPair hA hB)
          ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)) ≫ c =
      (pivotalIso ((under hA hB).obj X)).hom ▷
          (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
        _ ◁ (e X).hom ≫
          ε_ (((under hA hB).obj X)ᘁ : E) ((((under hA hB).obj X)ᘁ : E)ᘁ : E))
  {θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)} {θB : 𝟭 (LocalMod B) ≅ 𝟭 (LocalMod B)}
  (hθA : ∀ N : LocalMod A, (θA.hom.app N).1 = θ.hom.app N.X)
  (hθB : ∀ N : LocalMod B, (θB.hom.app N).1 = θ.hom.app N.X)

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
include hev hpiv hθA hθB in
/-- The dolphin functor carries the twists to the twist of the centre of the bimodules. -/
theorem isProdTwist_dolFunctor :
    IsProdTwist (dolFunctor hA hB) θA θB.symm
      (pivotalTwist (DrinfeldCenter (BimodulesOverPair hA hB)) pivotalIso
        pivotalIso_naturality) := by
  intro N K
  apply DrinfeldCenter.hom_ext
  apply hom_ext_underlying
  let _ : PivotalCategoryB E := twistPivotal θ hθ.1
  refine (map_pivotalTwist_eq (under hA hB) (proj hA hB) c
    (fun f Q => (Functor.LaxMonoidal.μ_natural_left (F := under hA hB) f Q).symm)
    (dolCentre hA hB N K) (dolHB N K) (e _)
    ((isCentralLift_dol hA hB N K).proj_braidHom _) (hev _) (hpiv _)).trans ?_
  refine (forget_pivotalTwist_dolObj hθ N K).trans ?_
  have hK : (θB.inv.app K).1 = θ.inv.app K.X := by
    rw [← cancel_mono (θ.hom.app K.X), Iso.inv_hom_id_app]
    have h := congrArg (fun t : K ⟶ K => t.1) (θB.inv_hom_id_app K)
    rw [← hθB]
    exact h
  rw [← hθA N, ← hK]
  rfl

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
include hev hpiv hθA hθB in
/-- The functor to the centre of a component carries the twists to its twist. -/
theorem isProdTwist_wittFunctor {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) :
    IsProdTwist (wittFunctor hA hB R) θA θB.symm
      (pivotalTwist
        (DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
        pivotalIso pivotalIso_naturality) := fun N K =>
  (componentCenter_map_pivotalTwist R ((dolFunctor hA hB).obj (N, K))).symm.trans
    (congrArg (componentCenter R).map
      (isProdTwist_dolFunctor hA hB hθ c e hev hpiv hθA hθB N K))

end DefectTQFT.Walls

end
