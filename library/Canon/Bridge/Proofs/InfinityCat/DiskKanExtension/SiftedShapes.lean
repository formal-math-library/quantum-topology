/-
Shapes along which a sifted-complete symmetric monoidal infinity-category keeps colimits.
-/
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.ProductColimits
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Shapes along which a good infinity-category keeps colimits

A shape with a small sifted right anodyne part is sifted.  In the straightening of a good
symmetric monoidal infinity-category diagrams on such shapes have colimits, kept by tensoring
with an object, and the shapes are closed under finite products.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.6; *Higher algebra*,
Definition 5.5.2.2.

## Main definitions and results

* `InfinityCat.Rectification.IsSmallSiftedShape`
* `InfinityCat.Rectification.exists_isColimitCylinder_underlying_of_isGood`
* `InfinityCat.Rectification.isGoodShapes_isSmallSiftedShape`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.Rectification

variable {K L : SSet.{u + 1}} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A shape with a small sifted right anodyne part. -/
def IsSmallSiftedShape (K : SSet.{u + 1}) : Prop :=
  ∃ (K' : SSet.{u + 1}) (i : K' ⟶ K),
    (∀ m, Small.{u} (K'.obj m)) ∧ IsSifted_o K' ∧ SSet.rightAnodyne i

/-- A shape with a small sifted right anodyne part is sifted. -/
theorem IsSmallSiftedShape.isSifted (h : IsSmallSiftedShape K) : IsSifted_o K := by
  obtain ⟨K', i, -, hK', hi⟩ := h
  exact hK'.of_rightAnodyne hi

/-- A shape isomorphic to one with a small sifted right anodyne part has one. -/
theorem IsSmallSiftedShape.of_iso (e : K ≅ L) (h : IsSmallSiftedShape K) :
    IsSmallSiftedShape L := by
  obtain ⟨K', i, hs, hK', hi⟩ := h
  exact ⟨K', i ≫ e.hom, hs, hK', MorphismProperty.comp_mem SSet.rightAnodyne i e.hom hi
    (SSet.rightAnodyne.of_isIso e.hom)⟩

/-- A finite product of shapes with small sifted right anodyne parts has one. -/
theorem IsSmallSiftedShape.pi {n : ℕ} (L : Fin n → SSet.{u + 1})
    (h : ∀ i, IsSmallSiftedShape (L i)) : IsSmallSiftedShape (∏ᶜ L) := by
  choose K' g hs hK' hg using h
  refine ⟨∏ᶜ K', Limits.Pi.map g, fun m ↦ ?_, IsSifted_o.pi K' hK', rightAnodyne_piMap g hg⟩
  have := fun i ↦ hs i m
  exact small_of_injective (f := fun x i ↦ (Pi.π K' i).app m x) fun x y e ↦
    Concrete.isLimit_ext _ (isLimitOfPreserves ((evaluation _ _).obj m) (productIsProduct K'))
      x y fun ⟨j⟩ ↦ congrFun e j

/-- A good symmetric monoidal infinity-category is compatible with the colimits of shapes with
small sifted right anodyne parts. -/
theorem IsSmallSiftedShape.compatible (hq : IsGood q) (h : IsSmallSiftedShape K) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q := by
  obtain ⟨K', i, hs, hK', hi⟩ := h
  have := hq.isSymmetricMonoidal.isCoCartesianFibration.1
  exact IsCompatibleWithColimitsOfShape.of_rightAnodyne hi
    (hq.compatible K' hs ⟨hK'.1, (Export.isCofinal_iff_o _).2 hK'.2⟩)

/-- Diagrams on shapes with small sifted right anodyne parts have colimits in the underlying
value of the straightening of a good symmetric monoidal infinity-category. -/
theorem exists_isColimitCylinder_underlying_of_isGood (hq : IsGood q) (hK : IsSmallSiftedShape K)
    (d : K ⟶ (symmetricMonoidal hq.isSymmetricMonoidal).underlying) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z :=
  exists_isColimitCylinder_straighten hq.isSymmetricMonoidal (hK.compatible hq) (m := 1) d

/-- The shapes with small sifted right anodyne parts are good for the straightening of a good
symmetric monoidal infinity-category. -/
theorem isGoodShapes_isSmallSiftedShape (hq : IsGood q) :
    (symmetricMonoidal hq.isSymmetricMonoidal).IsGoodShapes IsSmallSiftedShape.{u} where
  const hK _ x := by
    have := (symmetricMonoidal hq.isSymmetricMonoidal).isQuasicategory
    exact hK.isSifted.isColimitCylinder_const x
  tensor {K} hK G hG y d := by
    let S := symmetricMonoidal hq.isSymmetricMonoidal
    have := S.isQuasicategory
    rw [← Category.assoc]
    refine PreservesColimitOf.comp (S.preservesColimitOf_of_proj fun i ↦ ?_)
      (preservesColimitOf_straighten_map _ (hK.compatible hq) hK.isSifted _ _)
    rw [Category.assoc]
    have hc : PreservesColimitOf (SSet.const y : S.underlying ⟶ S.underlying) d :=
      fun k z _ hk ↦ by
        rw [comp_const, app_vertex_const]
        exact hK.isSifted.isColimitCylinder_const y
    have hi : PreservesColimitOf (𝟙 S.underlying) d := fun k z _ hk ↦ by
      rw [Category.comp_id]
      exact hk
    fin_cases i
    · exact hc.congr_map ((AreEquivalentMaps.of_eq
        (lift_fst (SSet.const y) (𝟙 S.underlying)).symm).trans
          (hG.1.precomp (lift (SSet.const y) (𝟙 S.underlying))).symm)
    · exact hi.congr_map ((AreEquivalentMaps.of_eq
        (lift_snd (SSet.const y) (𝟙 S.underlying)).symm).trans
          (hG.2.precomp (lift (SSet.const y) (𝟙 S.underlying))).symm)
  prod L hL := IsSmallSiftedShape.pi L hL

end InfinityCat.Rectification
