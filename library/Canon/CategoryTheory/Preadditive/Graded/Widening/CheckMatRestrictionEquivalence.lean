import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Mat

universe v u

open CategoryTheory Limits

namespace CategoryTheory.PreadditiveGradedWidening

/-- Agreement (additive closure): for `C` preadditive and `D` preadditive with finite
biproducts, restriction along `Mat_.embedding C`, from additive functors `Mat_ C ⥤ D` to
additive functors `C ⥤ D`, is an equivalence of categories: Rouquier's sentence (§2.2.1, p. 6)
that restriction from the additive closure gives such an equivalence, said of the library's model
`Mat_ C`. `D` lies in the universes of `C`. -/
theorem mat_restriction_isEquivalence (C : Type u) [Category.{v} C] [Preadditive C]
    (D : Type u) [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D] :
    ((additiveFunctor C D).lift
      (AdditiveFunctor.forget (Mat_ C) D ⋙
        (Functor.whiskeringLeft C (Mat_ C) D).obj (Mat_.embedding C))
      (fun F => (inferInstance : (Mat_.embedding C ⋙ F.obj).Additive))).IsEquivalence := by
  have key : ∀ (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) {Z : D} (f g : F.obj M ⟶ Z),
      (∀ i, F.map (biproduct.ι _ i ≫ M.isoBiproductEmbedding.inv) ≫ f =
        F.map (biproduct.ι _ i ≫ M.isoBiproductEmbedding.inv) ≫ g) → f = g := by
    intro F _ M Z f g h
    rw [← Iso.hom_inv_id_assoc (Mat_.additiveObjIsoBiproduct F M) f,
      ← Iso.hom_inv_id_assoc (Mat_.additiveObjIsoBiproduct F M) g]
    congr 1
    refine biproduct.hom_ext' _ _ fun i => ?_
    simpa only [Mat_.ι_additiveObjIsoBiproduct_inv_assoc] using h i
  have incl : ∀ {X Y : C} (h : (Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj Y),
      h = (Mat_.embedding C).map (h PUnit.unit PUnit.unit) := by
    intro X Y h
    funext ⟨⟩ ⟨⟩
    rfl
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · refine ⟨fun {F G} α β h => ?_⟩
    ext M
    have hX : ∀ X : C,
        α.hom.app ((Mat_.embedding C).obj X) = β.hom.app ((Mat_.embedding C).obj X) :=
      fun X => NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) X
    refine key F.obj M _ _ fun i => ?_
    rw [α.hom.naturality, β.hom.naturality, hX]
  · refine ⟨fun {F G} β => ?_⟩
    let α : F.obj ⟶ G.obj :=
      { app := fun M => (Mat_.additiveObjIsoBiproduct F.obj M).hom ≫
          biproduct.map (fun i => β.hom.app (M.X i)) ≫ (Mat_.additiveObjIsoBiproduct G.obj M).inv
        naturality := fun M N f => by
          simp only [Mat_.additiveObjIsoBiproduct_naturality_assoc, Category.assoc,
            Mat_.additiveObjIsoBiproduct_naturality', biproduct.matrix_map_assoc,
            biproduct.map_matrix_assoc]
          congr 2
          ext j k
          simp only [biproduct.matrix_π, biproduct.ι_desc]
          erw [biproduct.matrix_π, biproduct.ι_desc]
          exact β.hom.naturality (f k j) }
    refine ⟨ObjectProperty.homMk α, ?_⟩
    ext X
    change α.app ((Mat_.embedding C).obj X) = β.hom.app X
    simp only [α]
    rw [← cancel_epi (Mat_.additiveObjIsoBiproduct F.obj ((Mat_.embedding C).obj X)).inv,
      Iso.inv_hom_id_assoc]
    refine biproduct.hom_ext' _ _ fun i => ?_
    simp only [biproduct.ι_map_assoc, Mat_.ι_additiveObjIsoBiproduct_inv_assoc]
    erw [Mat_.ι_additiveObjIsoBiproduct_inv G.obj]
    rw [incl (biproduct.ι (fun i => (Mat_.embedding C).obj (((Mat_.embedding C).obj X).X i)) i ≫
      ((Mat_.embedding C).obj X).isoBiproductEmbedding.inv)]
    exact (β.hom.naturality _).symm
  · exact ⟨fun G => ⟨⟨Mat_.lift G.obj, (inferInstance : (Mat_.lift G.obj).Additive)⟩,
      ⟨ObjectProperty.isoMk (P := additiveFunctor C D) (Mat_.embeddingLiftIso G.obj)⟩⟩⟩

end CategoryTheory.PreadditiveGradedWidening
