/-
The inclusion of a product over a pair into the product underneath.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Inclusion
import Canon.Lemmas.DefectTQFT.Walls.Labels.Projector
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# The inclusion of a product over a pair

The chosen sections of the projections make the underlying functor of bimodules over a pair
oplax monoidal, compatibly with the projections.

* `DefectTQFT.Walls.tensorMap_incl`: naturality.
* `DefectTQFT.Walls.assocIso_incl`: coassociativity.
* `DefectTQFT.Walls.incl_proj_whiskerLeft`, `DefectTQFT.Walls.incl_proj_whiskerRight`: the
  compatibility with the projections.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The inclusion is natural. -/
@[reassoc]
theorem tensorMap_incl {X X' Y Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorMap hA hB f g).hom ≫ incl hA hB X' Y' = incl hA hB X Y ≫ (f.hom ⊗ₘ g.hom) := by
  rw [← cancel_epi (proj hA hB X Y), proj_tensorMap_assoc, proj_incl, proj_incl_assoc,
    pairProjector_natural]

variable (X Y L : Bimod (Mon.mk A) (Mon.mk B))

/-- The inclusion respects the action of `B` moved to the first factor. -/
theorem incl_actRightFst :
    (tensor hA hB X Y).actRight ≫ incl hA hB X Y = incl hA hB X Y ▷ B ≫ pairRightFst X Y := by
  rw [← cancel_epi (proj hA hB X Y ▷ B), ← comp_whiskerRight_assoc, proj_incl,
    pairProjector_actRightFst, (pairProjector_balanced X Y).2]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (proj_actRight hA hB X Y))).trans
    ((Category.assoc _ _ _).trans (congrArg (pairRightSnd X Y ≫ ·) (proj_incl hA hB X Y)))

/-- Including the first pair and projecting the last is projecting, regrouping, including. -/
@[reassoc]
theorem incl_proj_whiskerLeft :
    incl hA hB X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ proj hA hB Y L =
      proj hA hB (tensor hA hB X Y) L ≫ (assocIso hA hB X Y L).hom.hom ≫
        incl hA hB X (tensor hA hB Y L) := by
  rw [← cancel_epi (proj hA hB X Y ▷ L.X), ← comp_whiskerRight_assoc, proj_incl,
    proj_assocIso_assoc, proj_incl,
    pairProjector_comp_whiskerLeft X Y L _ (proj_balanced hA hB Y L) (proj_actLeft hA hB Y L)
      (proj_actRight hA hB Y L), Category.assoc]

/-- Including the last pair and projecting the first is projecting, regrouping, including. -/
@[reassoc]
theorem incl_proj_whiskerRight :
    X.X ◁ incl hA hB Y L ≫ (α_ X.X Y.X L.X).inv ≫ proj hA hB X Y ▷ L.X =
      proj hA hB X (tensor hA hB Y L) ≫ (assocIso hA hB X Y L).inv.hom ≫
        incl hA hB (tensor hA hB X Y) L := by
  have h : X.X ◁ proj hA hB Y L ≫ proj hA hB X (tensor hA hB Y L) ≫
      (assocIso hA hB X Y L).inv.hom =
        (α_ X.X Y.X L.X).inv ≫ proj hA hB X Y ▷ L.X ≫ proj hA hB (tensor hA hB X Y) L := by
    rw [Iso.eq_inv_comp, ← proj_assocIso_assoc hA hB X Y L, ← Bimod.comp_hom', Iso.hom_inv_id,
      Bimod.id_hom', Category.comp_id]
  rw [← cancel_epi (X.X ◁ proj hA hB Y L), ← whiskerLeft_comp_assoc, proj_incl,
    reassoc_of% h, proj_incl,
    pairProjector_comp_whiskerRight X Y L _ (proj_balanced hA hB X Y) (proj_actLeft hA hB X Y)
      (proj_actRight hA hB X Y), Category.assoc]

/-- The inclusion is coassociative. -/
@[reassoc]
theorem assocIso_incl :
    (assocIso hA hB X Y L).hom.hom ≫ incl hA hB X (tensor hA hB Y L) ≫ X.X ◁ incl hA hB Y L =
      incl hA hB (tensor hA hB X Y) L ≫ incl hA hB X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom := by
  rw [← cancel_mono (α_ X.X Y.X L.X).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₁ : incl hA hB X (tensor hA hB Y L) ≫ X.X ◁ incl hA hB Y L ≫ (α_ X.X Y.X L.X).inv =
      (incl hA hB X (tensor hA hB Y L) ≫ X.X ◁ incl hA hB Y L ≫ (α_ X.X Y.X L.X).inv) ≫
        pairProjector X Y ▷ L.X := by
    conv_lhs => rw [← incl_proj_assoc hA hB X (tensor hA hB Y L) (incl _ _ _ _ ≫ _),
      proj_incl_assoc, whiskerLeft_comp_pairProjector X Y L _ (incl_actLeft hA hB Y L)
        (incl_actRightFst hA hB Y L)]
    simp only [Category.assoc]
  rw [h₁, ← proj_incl hA hB X Y, comp_whiskerRight]
  simp only [Category.assoc]
  rw [incl_proj_whiskerRight_assoc, incl_proj_assoc]
  rw [← Category.assoc (assocIso hA hB X Y L).hom.hom, ← Bimod.comp_hom', Iso.hom_inv_id,
    Bimod.id_hom', Category.id_comp]

end DefectTQFT.Walls
