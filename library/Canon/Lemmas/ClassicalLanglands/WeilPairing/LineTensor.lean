import Canon.Lemmas.ClassicalLanglands.Picard.TensorMapUnique
import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreLine
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PairTensor

/-!
# The Weil line respects tensor products

The Weil pairing of a line bundle `E` with a tensor product `M ⊗ N` is the tensor product of its
Weil pairings with `M` and `N`, for the universal line bundles on the triple product of the Picard
stack.

## Main results

* `ClassicalLanglands.nonempty_weilLine_tensor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry AlgebraicGeometry
  AlgebraicGeometry.DetCohomology AlgebraicGeometry.LineBundleTensor
open AlgebraicGeometry.Scheme.Modules (tensorObj tensorPullback tensorMap IsPullbackSquare
  pullbackCongr)
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.LineBundleTensor

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison map of a tensor product is the product of the comparison maps. -/
theorem isPullbackSquare_moduleHom {R S : D} (φ : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
    {x' y' : (points F H).obj ⟨S⟩} (v : ((points F H).map φ.toLoc).toFunctor.obj x ⟶ x')
    (w : ((points F H).map φ.toLoc).toFunctor.obj y ⟶ y') :
    IsPullbackSquare (LineBundleTensor.baseMap (F := F) (H := H) φ)
      (𝟙 (tensorObj x.of.obj y.of.obj)) (𝟙 (tensorObj x'.of.obj y'.of.obj))
      (moduleHom (F := F) (H := H) (tensorFiberHom φ v w)) (tensorPullback _ _ _ ≫
        tensorMap (moduleHom (F := F) (H := H) v) (moduleHom (F := F) (H := H) w)) :=
  (congrArg (IsPullbackSquare (LineBundleTensor.baseMap (F := F) (H := H) φ)
    (𝟙 (tensorObj x.of.obj y.of.obj)) (𝟙 (tensorObj x'.of.obj y'.of.obj))
      (moduleHom (F := F) (H := H) (tensorFiberHom φ v w))) (moduleHom_tensorFiberHom φ v w)).mp
    (Scheme.Modules.isPullbackSquare_id _ _)

end AlgebraicGeometry.LineBundleTensor

namespace ClassicalLanglands

open LanglandsStatement FurtherTheory FurtherTheory.PairProduct DerivedGeometry.ClassicalPrestack
open LanglandsStatement.StackLine (familyAlong spectra)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The points of the stack of line bundles along `S ↦ X × S`. -/
private abbrev linePoints : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  points (tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k))) (algSpec (CommRingCat.of k)).rightOp

section

variable {R S : CommAlgCat.{u} k} (φ : R ⟶ S)

/-- The map `X_S ⟶ X_R` of a map of algebras. -/
private def lineBase : Total X.hom ((algSpec (CommRingCat.of k)).obj (op S)) ⟶
    Total X.hom ((algSpec (CommRingCat.of k)).obj (op R)) :=
  LineBundleTensor.baseMap (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) φ

private theorem totalMap_eq_lineBase :
    totalMap X.hom ((algSpec (CommRingCat.of k)).map φ.op) = lineBase X φ :=
  Autoduality.totalMap_eq_whiskerLeft _

/-- The comparison map of the line bundles of two points. -/
private def lineMap {x : (linePoints X).obj ⟨R⟩} {x' : (linePoints X).obj ⟨S⟩}
    (v : ((linePoints X).map φ.toLoc).toFunctor.obj x ⟶ x') :
    (Scheme.Modules.pullback (lineBase X φ)).obj
        ((picardFamily X).obj (op (⟨R, x⟩ : Pseudofunctor.Grothendieck (linePoints X)))) ⟶
      (picardFamily X).obj (op (⟨S, x'⟩ : Pseudofunctor.Grothendieck (linePoints X))) :=
  moduleHom (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) v

private theorem picardFamily_map {a b : (ofPseudofunctor (linePoints X) fun R =>
    isGroupoid_picardPoints X R).obj} (g : a ⟶ b) :
    ((picardFamily X).map g.op).hom = (pullbackCongr (totalMap_eq_lineBase X g.base)).hom.app
      ((picardFamily X).obj (op a)) ≫ lineMap X g.base g.fiber :=
  rfl

private theorem lineMap_tensor {x y : (linePoints X).obj ⟨R⟩} {x' y' : (linePoints X).obj ⟨S⟩}
    (v : ((linePoints X).map φ.toLoc).toFunctor.obj x ⟶ x')
    (w : ((linePoints X).map φ.toLoc).toFunctor.obj y ⟶ y') :
    IsPullbackSquare (lineBase X φ) (𝟙 _) (𝟙 _)
      (lineMap X φ (x := tensorFiber x y) (x' := tensorFiber x' y') (tensorFiberHom φ v w))
      (tensorPullback _ _ _ ≫ tensorMap (lineMap X φ v) (lineMap X φ w)) :=
  isPullbackSquare_moduleHom φ v w

end

/-- The line bundles of the products of pairs are the tensor products. -/
private theorem isTensor_picardFamily (hΦ : ∀ R, IsGroupoid ((linePoints X).obj R))
    {U : BundleFamily X.hom (spectra (ofPseudofunctor (linePoints X) hΦ))}
    (hU : U = picardFamily X) :
    BundleFamily.IsTensor (familyAlong U (tensorOfPairs _ _ hΦ))
      (familyAlong U (fiberProductFst _ _)) (familyAlong U (movedMapOfPairs hΦ)) := by
  subst hU
  exact isTensor_tensorOfPairs (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) (B := lineBase X) (lineMap X)
    (totalMap_eq_lineBase X) (picardFamily_map X) (fun x y => Iso.refl _) (lineMap_tensor X)

variable [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

open SatakeTheory.MainEquivalence (prodSecondMap)

/-- **The Weil line respects tensor products**: its inverse image along the tensor product of the
second and third line bundles is the tensor product of its inverse images for each of them. -/
theorem nonempty_weilLine_tensor
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m) :
    Nonempty (((weilLine X).pullback (prodSecondMap (picardPrestack X) m)).Iso
      (((weilLine X).pullback (prodSecondMap (picardPrestack X) (picardSquareFst X))).tensor
        ((weilLine X).pullback (prodSecondMap (picardPrestack X) (picardSquareSnd X))))) := by
  obtain ⟨i⟩ := hm.nonempty_iso (isTensorMap_picardTensor X)
  obtain ⟨j⟩ := StackLine.nonempty_pullback_prodSecondMap_iso_tensor (L := weilLine X)
    (U := picardFamily X) (nonempty_pullback_weilLine_iso X) (isInvertible_picardFamily X)
    (isTensor_picardFamily X (fun R => isGroupoid_picardPoints X R) rfl)
  exact ⟨((weilLine X).pullbackSecondIso i).trans (j.trans (StackLine.Iso.tensor
    ((weilLine X).pullbackSecondIso (CategoryTheory.Iso.refl _))
    ((weilLine X).pullbackSecondIso (fiberProductSndIso _).symm)))⟩

end ClassicalLanglands

end
