import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PointFamilies
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PushedDiagrams
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestackProduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.CurveClassifying

/-!
# The sections of a map given on pairs of points

A map from a product `V × Y` of prestacks in groupoids to a prestack is a map from `V` to the maps
from `Y`.  Its sections over a diagram of points of `Y` are the values at the pairs that points of
`V` and of the diagram give over the tensor products.

## Main results

* `DerivedGeometry.DiagramValues.exists_mapOfPairs`: the map to the maps from `Y`.
* `DerivedGeometry.DiagramValues.isPointFamily_of_pairs`: its sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction
open DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry.DiagramValues

section Products

variable {k : Type u} [CommRing k] {V Y : ClassicalPrestack k}

/-- The first coordinate of a pair in the product of the extensions. -/
theorem toPrestackProd_fst :
    ((V.prod Y).toPrestackUnit ≫ (toPrestackProd V Y).hom).left ≫ pullback.fst _ _ =
      nerveMap (fiberProductFst V.toFinal Y.toFinal).toFunctor ≫ V.toPrestackUnit.left :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    (congrArg CommaMorphism.left (toPrestackUnit_naturality _)))

/-- The second coordinate of a pair in the product of the extensions. -/
theorem toPrestackProd_snd :
    ((V.prod Y).toPrestackUnit ≫ (toPrestackProd V Y).hom).left ≫ pullback.snd _ _ =
      nerveMap (fiberProductSnd V.toFinal Y.toFinal).toFunctor ≫ Y.toPrestackUnit.left :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
    (congrArg CommaMorphism.left (toPrestackUnit_naturality _)))

end Products

variable {k : Type u} [Field k] {V Y : ClassicalPrestack k} {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ Y.obj} {P : V.obj × J ⥤ V.obj} {Q : V.obj × J ⥤ Y.obj}
  (hP : P ⋙ V.p = V.p.prod (D ⋙ Y.p) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
  (hQ : Q ⋙ Y.p = V.p.prod (D ⋙ Y.p) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
  (a : CategoryTheory.Prod.fst V.obj J ⟶ P) (b : CategoryTheory.Prod.snd V.obj J ⋙ D ⟶ Q)
  (ha : ∀ s, HEq (V.p.map (a.app s)) ((tensorLeft k).app ((V.p.prod (D ⋙ Y.p)).obj s)))
  (hb : ∀ s, HEq (Y.p.map (b.app s)) ((tensorRight k).app ((V.p.prod (D ⋙ Y.p)).obj s)))

include a b ha hb in
/-- The paths from pairs of points to pairs over the tensor products. -/
theorem exists_paths_pairs :
    ∃ (x : (nerve V.obj ⊗ nerve J) ⊗ Δ[1] ⟶ V.toPrestack.obj.left)
      (y : (nerve V.obj ⊗ nerve J) ⊗ Δ[1] ⟶ Y.toPrestack.obj.left)
      (h : (SSet.ι₁ ≫ x) ≫ V.toPrestack.obj.hom = (SSet.ι₁ ≫ y) ≫ Y.toPrestack.obj.hom),
      (SSet.ι₀ ≫ x = fst _ _ ≫ V.toPrestackUnit.left ∧ x ≫ V.toPrestack.obj.hom =
        toHomotopy (tensorArrows (nerveMap V.p) (D ⋙ Y.p) (tensorLeft k))) ∧
      (SSet.ι₀ ≫ y = snd _ _ ≫ nerveMap D ≫ Y.toPrestackUnit.left ∧ y ≫ Y.toPrestack.obj.hom =
        toHomotopy (tensorArrows (nerveMap V.p) (D ⋙ Y.p) (tensorRight k))) ∧
      pullback.lift (SSet.ι₁ ≫ x) (SSet.ι₁ ≫ y) h =
        (nerveProdIso _ _).inv ≫ nerveMap (prodDiagram P Q (hP.trans hQ.symm)) ≫
          ((V.prod Y).toPrestackUnit ≫ (toPrestackProd V Y).hom).left := by
  let C := V.obj
  let x := (nerveProdIso C J).inv ▷ Δ[1] ≫ nerveHomotopy a ≫ V.toPrestackUnit.left
  let y := (nerveProdIso C J).inv ▷ Δ[1] ≫ nerveHomotopy b ≫ Y.toPrestackUnit.left
  have hfst : (nerveProdIso C J).inv ≫ nerveMap (CategoryTheory.Prod.fst C J) = fst _ _ :=
    (Iso.inv_comp_eq _).2 rfl
  have hsnd : (nerveProdIso C J).inv ≫ nerveMap (CategoryTheory.Prod.snd C J) = snd _ _ :=
    (Iso.inv_comp_eq _).2 rfl
  have hx := LanglandsSpectral.nerveHomotopy_comp_eq_toHomotopy_tensorArrows
    V.p (D ⋙ Y.p) (tensorLeft k) a V.p rfl hP ha V.toPrestackUnit.left _ (Over.w _)
  have hy := LanglandsSpectral.nerveHomotopy_comp_eq_toHomotopy_tensorArrows
    V.p (D ⋙ Y.p) (tensorRight k) b Y.p rfl hQ hb Y.toPrestackUnit.left _ (Over.w _)
  refine ⟨x, y, ?_, ⟨?_, hx⟩, ⟨?_, hy⟩, ?_⟩
  · exact ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) hx).trans
      (comp_target _).symm)).trans ((tensorArrows_common_target _ _).symm.trans
        ((comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) hy).symm.trans
            (Category.assoc _ _ _).symm)))
  · exact (SSet.ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₀_nerveHomotopy_assoc a _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.toPrestackUnit.left) hfst)))
  · exact (SSet.ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₀_nerveHomotopy_assoc b _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.toPrestackUnit.left)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap D) hsnd))).trans
          (Category.assoc _ _ _))))
  · refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ((SSet.ι₁_comp_assoc _ _).trans
        ((congrArg (_ ≫ ·) (ι₁_nerveHomotopy_assoc a _)).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (_ ≫ ·) toPrestackProd_fst).symm)
      exact (congrArg (· ≫ V.toPrestackUnit.left) (show nerveMap P = nerveMap (prodDiagram P Q _) ≫
        nerveMap (fiberProductFst V.toFinal Y.toFinal).toFunctor from rfl)).trans
          (Category.assoc _ _ _)
    · refine (pullback.lift_snd _ _ _).trans ((SSet.ι₁_comp_assoc _ _).trans
        ((congrArg (_ ≫ ·) (ι₁_nerveHomotopy_assoc b _)).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (_ ≫ ·) toPrestackProd_snd).symm)
      exact (congrArg (· ≫ Y.toPrestackUnit.left) (show nerveMap Q = nerveMap (prodDiagram P Q _) ≫
        nerveMap (fiberProductSnd V.toFinal Y.toFinal).toFunctor from rfl)).trans
          (Category.assoc _ _ _)

variable [CharZero k] {T : ClassicalPrestack k} {Z : Prestack k}
  {ρ : arrowTriples Y.toPrestack.obj.hom (𝟙 _) ⟶ Y.toPrestack.obj.left}
  {hρ : ρ ≫ Y.toPrestack.obj.hom = arrowTriples.hom Y.toPrestack.obj.hom (𝟙 _)}

/-- **A map from a product is a map to a mapping prestack.** -/
theorem exists_mapOfPairs (φ : (V.prod Y).toPrestack ⟶ Z) :
    ∃ β : V.toPrestack ⟶ LanglandsStatement.maps Y.toPrestack Z, AreNaturallyEquivalentOver Z.proj
      ((toPrestackProd V Y).hom ≫ uncurry β.hom).left φ.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := (isLocalAlong_toPrestackProd (X := V) (Y := Y) (fun _ => inferInstance)
    Z.property).exists_comp_areNaturallyEquivalentOver Z.property φ.hom
  obtain ⟨e, rfl⟩ := exists_uncurry_eq V.toPrestack.property f
  exact ⟨ObjectProperty.homMk e, hf⟩

omit [CharZero k] in
include a b ha hb in
/-- **The sections of a map given on pairs** are the values at the pairs over the tensor
products. -/
theorem isPointFamily_of_pairs
    (hρc : constTriple Y.toPrestack.obj.hom (𝟙 _) ≫ ρ =
      pullback.fst Y.toPrestack.obj.hom (𝟙 _))
    (G : (V.prod Y).toBasedCategory ⥤ᵇ T.toBasedCategory) (j : T.toPrestack ⟶ Z)
    {β : V.toPrestack ⟶ LanglandsStatement.maps Y.toPrestack Z}
    (hβ : AreNaturallyEquivalentOver Z.proj ((toPrestackProd V Y).hom ≫ uncurry β.hom).left
      (toPrestackMap G ≫ j).hom.left)
    {u' : Over.mk (nerveMap (D ⋙ Y.p) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.toPrestack.obj}
    (hu' : u'.left = nerveMap D ≫ Y.toPrestackUnit.left) :
    IsPointFamily V.p (D ⋙ Y.p) (T.toPrestackUnit ≫ j.hom) ρ hρ u'
      (prodDiagram P Q (hP.trans hQ.symm) ⋙ G.toFunctor) (V.toPrestackUnit ≫ β.hom) := by
  have := animatedAlgebras.quasicategory k
  have hq := Z.property.isCoCartesianFibration
  obtain ⟨x, y, h, ⟨hx₀, hx⟩, ⟨hy₀, hy⟩, hlift⟩ := exists_paths_pairs hP hQ a b ha hb
  have e₁ := LanglandsSpectral.areNaturallyEquivalentOver_sectionsAdjunct_comp
    (T := V.animatedPoints) ρ hρ u'
    (tensorArrows (nerveMap V.p) (D ⋙ Y.p) (tensorLeft k))
    (tensorArrows (nerveMap V.p) (D ⋙ Y.p) (tensorRight k))
    (tensorArrows_left_source _ _) (tensorArrows_right_source _ _)
    (tensorArrows_common_target _ _) Z.property hρc V.toPrestackUnit β.hom x hx₀ hx y
    (hy₀.trans (congrArg (snd _ _ ≫ ·) hu'.symm)) hy h
  replace e₁ := (congrArg (fun z => AreNaturallyEquivalentOver Z.obj.hom _
    (z ≫ (uncurry β.hom).left)) hlift).mp e₁
  let i := (nerveProdIso V.obj J).inv ≫ nerveMap (prodDiagram P Q (hP.trans hQ.symm))
  have e₂ : AreNaturallyEquivalentOver Z.obj.hom
      (((nerveProdIso V.obj J).inv ≫ nerveMap (prodDiagram P Q (hP.trans hQ.symm)) ≫
        ((V.prod Y).toPrestackUnit ≫ (toPrestackProd V Y).hom).left) ≫ (uncurry β.hom).left)
      (pairedPoints (T.toPrestackUnit ≫ j.hom)
        (prodDiagram P Q (hP.trans hQ.symm) ⋙ G.toFunctor)) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
      (i ≫ (V.prod Y).toPrestackUnit.left) hβ
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h₁
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (uncurry β.hom).left)
          (Category.assoc _ _ _))))
    · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j.hom.left) (congrArg CommaMorphism.left
          (toPrestackUnit_naturality G))).trans (Category.assoc _ _ _)))).trans ?_)
      exact Category.assoc _ _ _
  obtain ⟨-, K, h₀, h₁, hK, -⟩ := CatTransfer.areNaturallyEquivalentOver_trans hq e₁ e₂
  refine ⟨K, h₀, h₁, hK.trans (congrArg (fst _ _ ≫ ·) ?_)⟩
  exact (sectionsAdjunct_hom ρ hρ u' _ _ _ _ _ (V.toPrestackUnit ≫ β.hom)).trans
    (tensorArrows_target _ _ _)

end DerivedGeometry.DiagramValues

end
