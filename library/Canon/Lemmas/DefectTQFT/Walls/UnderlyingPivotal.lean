/-
The natural pivotal structure of bimodules over a pair is the underlying one.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Pivotal
import Canon.TensorCat.SurfaceDefects.BimodulesOverPairPivotal

/-!
# The underlying pivotal structure of bimodules over a pair

* `DefectTQFT.Walls.isUnderlyingPivotal_pivotalCategory`: for symmetric algebras the natural
  duals and pivotal structure of bimodules over the pair are those of the underlying category.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
  (hB : Δ[B] ≫ μ[B] = 𝟙 B) (sA : TensorCat.IsDeltaSeparableSymmetric A)
  (sB : TensorCat.IsDeltaSeparableSymmetric B)

/-- The natural structure is the underlying one. -/
theorem isUnderlyingPivotal_pivotalCategory :
    IsUnderlyingPivotal (pivotalCategory hA hB sA sB) := by
  intro P
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  refine ⟨Iso.refl _, ?_, ?_⟩
  · exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (proj_evalHom_counit hA hB X).symm
  · refine ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).trans ?_
    symm
    change proj hA hB X (pairDual X) ≫ ((tensorMap hA hB (pivotalBimodIso sA sB X).hom
      (𝟙 (pairDual X))).hom ≫ (evalHom hA hB (pairDual X)).hom) ≫
        ((ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom :
          (pairUnit A B).X ⟶ 𝟙_ E) = _
    rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, proj_evalHom_counit]
    rfl

end DefectTQFT.Walls
