import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.NaturalProducts
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Stack
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.TensorFibres
import Canon.Lemmas.ClassicalLanglands.Picard.TensorMapUnique

/-!
# Tensor products of line bundles after a change of the base ring

Line bundles on products of `X` with spectra of algebras over `K` are those on products of `X_K`.
This holds for pairs of line bundles as well, and is compatible with their tensor products.

## Main definitions

* `ClassicalLanglands.picardSquareFieldChange K X`: pairs of line bundles.

## Main results

* `ClassicalLanglands.IsTensorMap.nonempty_fieldChange`: the tensor product of line bundles is
  compatible with the change of the base ring.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.LineBundleTensor
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open CommAlgCat (restrictScalarsAlgebraMap)

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (X : Over (Spec (CommRingCat.of k)))

/-- The square of the Picard stack of `X_K` as the restriction of that of `X`. -/
def picardSquareFieldChange : (picardSquare (fieldChange K X)).toBasedCategory ⥤ᵇ
    ((picardSquare X).restrictField K).toBasedCategory :=
  restrictPair ((picardSquareFst (fieldChange K X)).comp (picardFieldChange K X))
    ((picardSquareSnd (fieldChange K X)).comp (picardFieldChange K X))

/-- The first line bundles of pairs are changed as line bundles are. -/
theorem picardSquareFieldChange_comp_fst :
    (picardSquareFieldChange K X).comp (restrictFieldMap K (picardSquareFst X)) =
      (picardSquareFst (fieldChange K X)).comp (picardFieldChange K X) :=
  restrictPair_comp_fst

/-- The second line bundles of pairs are changed as line bundles are. -/
theorem picardSquareFieldChange_comp_snd :
    (picardSquareFieldChange K X).comp (restrictFieldMap K (picardSquareSnd X)) =
      (picardSquareSnd (fieldChange K X)).comp (picardFieldChange K X) :=
  restrictPair_comp_snd

variable {A B : CommAlgCat.{u} (CommRingCat.of K)}

variable {X} in
/-- The inverse image of a line bundle on the product of `X_K` with a spectrum. -/
def lineChange (L : (picardPoints (fieldChange K X)).obj ⟨A⟩) :
    (picardPoints X).obj ⟨(restrictScalarsAlgebraMap k K).obj A⟩ :=
  changeFiber (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (H := (algSpec (CommRingCat.of K)).rightOp) (F' := tensorLeft X ⋙ Over.forget _)
    (H' := (algSpec (CommRingCat.of k)).rightOp) (productChange K X) L

variable {X} in
/-- The inverse image of an isomorphism of line bundles over a map of algebras. -/
def lineChangeHom (f : A ⟶ B) {L : (picardPoints (fieldChange K X)).obj ⟨A⟩}
    {M : (picardPoints (fieldChange K X)).obj ⟨B⟩} (u : bundlePullback f L ⟶ M) :
    bundlePullback ((restrictScalarsAlgebraMap k K).map f) (lineChange K L) ⟶ lineChange K M :=
  changeFiberHom (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (H := (algSpec (CommRingCat.of K)).rightOp) (F' := tensorLeft X ⋙ Over.forget _)
    (H' := (algSpec (CommRingCat.of k)).rightOp) (productChange K X)
      (productChange_naturality K X) f u

variable {X} {L M : (picardPoints (fieldChange K X)).obj ⟨A⟩}
  {L' M' : (picardPoints (fieldChange K X)).obj ⟨B⟩}

/-- The tensor product of line bundles. -/
def tensorLine {κ : CommRingCat.{u}} {Y : Over (Spec κ)} {R : CommAlgCat.{u} κ}
    (L M : (picardPoints Y).obj ⟨R⟩) : (picardPoints Y).obj ⟨R⟩ :=
  tensorFiber (F := tensorLeft Y ⋙ Over.forget (Spec κ)) (H := (algSpec κ).rightOp) L M

/-- The tensor product of isomorphisms of line bundles. -/
def tensorLineHom {κ : CommRingCat.{u}} {Y : Over (Spec κ)} {R S : CommAlgCat.{u} κ} (f : R ⟶ S)
    {L M : (picardPoints Y).obj ⟨R⟩} {L' M' : (picardPoints Y).obj ⟨S⟩}
    (u : bundlePullback f L ⟶ L') (v : bundlePullback f M ⟶ M') :
    bundlePullback f (tensorLine L M) ⟶ tensorLine L' M' :=
  tensorFiberHom (F := tensorLeft Y ⋙ Over.forget (Spec κ)) (H := (algSpec κ).rightOp) f u v

variable (L M) in
/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
def lineChangeTensor :
    lineChange K (tensorLine L M) ⟶ tensorLine (lineChange K L) (lineChange K M) :=
  changeFiberTensor (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (H := (algSpec (CommRingCat.of K)).rightOp) (F' := tensorLeft X ⋙ Over.forget _)
    (H' := (algSpec (CommRingCat.of k)).rightOp) (productChange K X) L M

theorem lineChangeTensor_natural (f : A ⟶ B) (u : bundlePullback f L ⟶ L')
    (v : bundlePullback f M ⟶ M') :
    ((picardPoints X).map ((restrictScalarsAlgebraMap k K).map f).toLoc).toFunctor.map
        (lineChangeTensor K L M) ≫
      tensorLineHom (κ := .of k) (Y := X) ((restrictScalarsAlgebraMap k K).map f)
        (lineChangeHom K f u) (lineChangeHom K f v) =
    lineChangeHom K f (tensorLineHom f u v) ≫ lineChangeTensor K L' M' :=
  changeFiberTensor_natural (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (H := (algSpec (CommRingCat.of K)).rightOp) (F' := tensorLeft X ⋙ Over.forget _)
    (H' := (algSpec (CommRingCat.of k)).rightOp) (productChange K X) (productChange_naturality K X)
      f u v

variable {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m' : (picardSquare (fieldChange K X)).toBasedCategory ⥤ᵇ
    (picardPrestack (fieldChange K X)).toBasedCategory}

open FurtherTheory.PairProduct (IsNaturalProduct)

/-- A tensor product map as a natural product of points. -/
theorem IsTensorMap.isNaturalProduct (hm : IsTensorMap m) :
    IsNaturalProduct (picardPoints X)
      (ofPseudofunctor (picardPoints X) (isGroupoid_picardPoints X)) (picardSquare X) m
      (@pairPoint (CommRingCat.of k) X) (@pairPointHom (CommRingCat.of k) X)
      (fun x y => pointAt (isGroupoid_picardPoints X) (tensorLine x y))
      (fun f _ _ _ _ u v => homAt (isGroupoid_picardPoints X) f (tensorLineHom f u v)) :=
  show IsNaturalProduct (picardPoints X) (picardPrestack X) (picardSquare X) m
    (@pairPoint (CommRingCat.of k) X) (@pairPointHom (CommRingCat.of k) X)
    (@tensorPoint (CommRingCat.of k) X) (@tensorPointHom (CommRingCat.of k) X) from hm

/-- **Tensor products after a change of the base ring**: on algebras over `K` the tensor product of
line bundles on products with `X` is that of line bundles on products with `X_K`. -/
theorem IsTensorMap.nonempty_fieldChange (hm : IsTensorMap m) (hm' : IsTensorMap m') :
    Nonempty (m'.comp (picardFieldChange K X) ⟶
      (picardSquareFieldChange K X).comp (restrictFieldMap K m)) :=
  nonempty_comp_restrictFieldMap <| IsNaturalProduct.exists_natTrans
    (isGroupoid_picardPoints (fieldChange K X)) (isGroupoid_picardPoints X) hm'.isNaturalProduct
    hm.isNaturalProduct exists_eq_pairPoint exists_eq_pairPointHom
    (comp_forgetScalars_comp (picardFieldChange K X)) (o := lineChange K) (oh := lineChangeHom K)
    (fun _ => rfl) (fun _ _ _ _ => HEq.rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => HEq.rfl)
    (lineChangeTensor K) fun f _ _ _ _ u v => lineChangeTensor_natural K f u v

end ClassicalLanglands

end
