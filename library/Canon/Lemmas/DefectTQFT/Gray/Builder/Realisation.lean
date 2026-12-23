import Canon.Lemmas.DefectTQFT.Gray.Builder.GrayDataOfOperations
import Canon.Lemmas.DefectTQFT.Gray.BuilderTranslate

/-!
# Coherent operations form a linear Gray category

The Gray category built from coherent operations has the same cells, and all its identities,
composites and tensorators are the given ones. So a construction from a field theory yields a
linear Gray category once the equations of `DefectTQFT.GrayOperations.IsCoherent` hold.

## Main results

* `DefectTQFT.GrayOperations.IsCoherent.isLinearGrayCategory`: coherent operations form a linear
  Gray category.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace DefectTQFT

namespace GrayData

variable (G : GrayData.{w, v, u, u₀}) {a b c : G.Obj}

/-- The Gray product of two 2-morphisms in the Gray category of `GrayData`. -/
theorem grayProduct_eq {f f' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    G.grayCategory.grayProduct X Y = G.rmap X g ≫ G.lmap f' Y := by
  show (G.rmap X g ≫ G.lmap f' (𝟙 g)) ≫ G.rmap (𝟙 f') g ≫ G.lmap f' Y = _
  simp [G.rmap_id, G.lmap_id]

/-- The Gray product of two 3-morphisms in the Gray category of `GrayData`. -/
theorem grayProduct₂_heq {f f' : G.Hom a b} {g g' : G.Hom b c} {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') : HEq (G.grayCategory.grayProduct₂ φ ψ)
      (G.rmap₂ φ g ▷ G.lmap f' Y ≫ G.rmap X' g ◁ G.lmap₂ f' ψ) := by
  show HEq ((G.rmap₂ φ g ▷ G.lmap f' (𝟙 g) ≫ G.rmap X' g ◁ G.lmap₂ f' (𝟙 (𝟙 g))) ▷
        (G.rmap (𝟙 f') g ≫ G.lmap f' Y) ≫
      (G.rmap X' g ≫ G.lmap f' (𝟙 g)) ◁
        (G.rmap₂ (𝟙 (𝟙 f')) g ▷ G.lmap f' Y ≫ G.rmap (𝟙 f') g ◁ G.lmap₂ f' ψ)) _
  simp only [G.rmap₂_id, G.lmap₂_id, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    Category.id_comp]
  rw [Pasting.whiskerRight_congr (G.rmap₂ φ g) (G.lmap_id f' g),
    Pasting.whiskerRight_congr _ (show G.rmap (𝟙 f') g ≫ G.lmap f' Y = G.lmap f' Y by
      simp [G.rmap_id]),
    Pasting.whiskerLeft_congr (show G.rmap X' g ≫ G.lmap f' (𝟙 g) = G.rmap X' g by
      simp [G.lmap_id]),
    Pasting.whiskerLeft_congr (G.rmap_id f' g) (G.lmap₂ f' ψ)]
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact (heq_of_eq (Category.assoc _ _ _).symm).trans (comp_eqToHom_heq _ _)

/-- The tensorator of the Gray category of `GrayData` is the interchange. -/
theorem tensorator_heq {f f' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    HEq (G.grayCategory.tensorator X Y).hom (G.tens X Y).hom := by
  rw [G.tensorator_hom X Y]
  exact Pasting.conj_eqToHom_heq _ _ _

end GrayData

namespace GrayOperations.IsCoherent

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False}

/-- The realisation of coherent operations by the Gray category of their whiskering data. -/
noncomputable def realisation [hO : Fact O.IsCoherent] : O.Realisation := by
  refine {
    G := (grayData O).grayCategory
    preadditive := fun _ _ _ _ => cellPreadditive
    linear := fun _ _ _ _ => cellLinear
    e₀ := Equiv.refl _
    e₁ := Equiv.refl _
    e₂ := Equiv.refl _
    e₃ := LinearEquiv.refl k _
    map_id₁ := fun _ => rfl
    map_comp₁ := fun _ _ => rfl
    map_id₂ := fun _ => rfl
    map_comp₂ := fun _ _ => rfl
    map_box₂ := ?_
    map_id₃ := fun _ => rfl
    map_comp₃ := fun _ _ => rfl
    map_hcomp₃ := ?_
    map_box₃ := ?_
    map_tensorator := ?_ }
  · intro a b c f f' g g' X Y
    refine heq_of_eq ?_
    exact (hO.out.box₂_eq X Y).trans (GrayData.grayProduct_eq (grayData O) X Y).symm
  · intro a b f g i X X' Y Y' φ ψ
    refine heq_of_eq ?_
    show O.hcomp₃ φ ψ = O.comp₃ (O.hcomp₃ φ (O.id₃ Y)) (O.hcomp₃ (O.id₃ X') ψ)
    rw [← hO.out.interchange, hO.out.comp₃_id, hO.out.id_comp₃]
  · intro a b c f f' g g' X X' Y Y' φ ψ
    refine HEq.trans ?_ (GrayData.grayProduct₂_heq (grayData O) φ ψ).symm
    refine (hO.out.box₃_eq φ ψ).trans (heq_of_eq ?_)
    show _ = O.comp₃ (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.id₃ _))
      (O.hcomp₃ (O.id₃ _) (O.box₃ (O.id₃ (O.id₂ f')) ψ))
    rw [← hO.out.interchange, hO.out.comp₃_id, hO.out.id_comp₃]
  · intro a b c f f' g g' X Y
    refine HEq.symm ?_
    exact GrayData.tensorator_heq (grayData O) X Y

/-- Coherent operations form a linear Gray category. -/
theorem isLinearGrayCategory (h : O.IsCoherent) : O.IsLinearGrayCategory := by
  have : Fact O.IsCoherent := ⟨h⟩
  exact ⟨realisation⟩

end GrayOperations.IsCoherent

end DefectTQFT
