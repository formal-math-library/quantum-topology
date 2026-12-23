import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerAdjunction
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tensor products and transposes of adjunctions

Adjunctions in two factors tensor to an adjunction.  Transposition along two pairings, which
sends a 1-morphism to the one which bends to it, carries a right adjoint to a left adjoint of the
transpose.

## Main results

* `CobordismLow.DimensionTwo.DualPart.TensorObj.nonempty_adjunction_tensor`
* `CobordismLow.DimensionTwo.DualPart.TensorObj.flipIso`: the symmetry, between named pairs.
* `CobordismLow.DimensionTwo.DualPart.TensorObj.nonempty_adjunction_of_transpose`
* `CobordismLow.DimensionTwo.DualPart.TensorObj.nonempty_iso_id_of_transpose`: transposes of
  inverse 1-morphisms are inverse.
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart.TensorObj

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b c a' b' c' : LabelBicat hC oneLabel}

/-- Pairs with the same object over two labels are equal. -/
theorem ext_pair {v v' : TensorObj hC a b c} (h : v.pair = v'.pair) : v = v' := by
  cases v
  cases v'
  subst h
  rfl

/-- The tensor product of 1-morphisms in the opposite order, between pairs which are the
exchanged ones. -/
def flipIso (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') {v : TensorObj hC b a c}
    {v' : TensorObj hC b' a' c'} (hv : (labelMap hC swapLabel).obj w.pair = v.pair)
    (hv' : (labelMap hC swapLabel).obj w'.pair = v'.pair) (f : a ⟶ a') (g : b ⟶ b') :
    (tensor w w').obj (f, g) ≅ (tensor v v').obj (g, f) := by
  obtain rfl : w.swap = v := ext_pair hv
  obtain rfl : w'.swap = v' := ext_pair hv'
  exact (swapIso w w').app (f, g)

/-- **The tensor product of two adjunctions is an adjunction.** -/
theorem nonempty_adjunction_tensor (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')
    {f : a ⟶ a'} {f' : a' ⟶ a} {g : b ⟶ b'} {g' : b' ⟶ b} (adj : f ⊣ f') (adj' : g ⊣ g') :
    Nonempty ((tensor w w').obj (f, g) ⊣ (tensor w' w).obj (f', g')) := by
  obtain ⟨p, rfl, rfl, rfl⟩ := w
  obtain ⟨q, rfl, rfl, rfl⟩ := w'
  let P := (labelMap hC fstLabel).pairing (labelMap hC sndLabel)
  have hP (r s : LabelBicat hC twoLabel) : (P.mapFunctor r s).IsEquivalence :=
    isEquivalence_mapFunctor_pairing hC _ _ (isWeakEquivalence_lift_segalMorphism hC) r s
  have := hP p p
  have := hP q q
  have := hP p q
  have := hP q p
  let w : TensorObj hC _ _ _ := ⟨p, rfl, rfl, rfl⟩
  let w' : TensorObj hC _ _ _ := ⟨q, rfl, rfl, rfl⟩
  have := isEquivalence_pairFun w w'
  have := isEquivalence_pairFun w' w
  let F := (pairFun w w').objPreimage (f, g)
  let G := (pairFun w' w).objPreimage (f', g')
  let i : P.map F ≅ (show P.obj p ⟶ P.obj q from f ×ₘ g) :=
    (pairFun w w').objObjPreimageIso (f, g)
  let j : P.map G ≅ (show P.obj q ⟶ P.obj p from f' ×ₘ g') :=
    (pairFun w' w).objObjPreimageIso (f', g')
  let prodAdj : Bicategory.Adjunction (show P.obj p ⟶ P.obj q from f ×ₘ g)
      (show P.obj q ⟶ P.obj p from f' ×ₘ g') :=
    CategoryTheory.Bicategory.Adjunction.prod adj adj'
  obtain ⟨A, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map P
    ((prodAdj.ofIsoLeft i.symm).ofIsoRight j.symm)
  have fold := (labelMap hC gammaFold).mapAdjunction A
  exact ⟨(fold.ofIsoLeft ((pairIso w w').app F).symm |>.ofIsoLeft ((tensor w w').mapIso i)
    ).ofIsoRight (((pairIso w' w).app G).symm ≪≫ (tensor w' w).mapIso j)⟩

variable {s t o : LabelBicat hC oneLabel}

/-- Tensoring an adjunction with an identity on the left gives an adjunction. -/
theorem nonempty_adjunction_tensor_left (w : TensorObj hC s a c) (w' : TensorObj hC s a' c')
    {f : a ⟶ a'} {f' : a' ⟶ a} (adj : f ⊣ f') :
    Nonempty ((tensor w w').obj (𝟙 s, f) ⊣ (tensor w' w).obj (𝟙 s, f')) :=
  nonempty_adjunction_tensor w w' (Bicategory.Adjunction.id s) adj

/-- Tensoring an adjunction with an identity on the right gives an adjunction. -/
theorem nonempty_adjunction_tensor_right (w : TensorObj hC a s c) (w' : TensorObj hC a' s c')
    {f : a ⟶ a'} {f' : a' ⟶ a} (adj : f ⊣ f') :
    Nonempty ((tensor w w').obj (f, 𝟙 s) ⊣ (tensor w' w).obj (f', 𝟙 s)) :=
  nonempty_adjunction_tensor w w' adj (Bicategory.Adjunction.id s)

variable {x x' y y' m n e d : LabelBicat hC oneLabel} {qx : TensorObj hC x' x m}
  {qy : TensorObj hC y' y n} {w₁ : TensorObj hC y' x e} {w₂ : TensorObj hC x' y d}
  {kx : m ⟶ o} {ky : n ⟶ o}

/-- Bending what is followed by a transpose is bending, then preceding by the 1-morphism. -/
def transposeIso {F : x ⟶ y} {h : y' ⟶ x'}
    (hh : (tensor w₁ qx).obj (h, 𝟙 x) ≫ kx ≅ (tensor w₁ qy).obj (𝟙 y', F) ≫ ky) :
    (Bicategory.postcomposing x' y' x').obj h ⋙ bendBefore qx qx kx ≅
      bendBefore w₂ qy ky ⋙ (Bicategory.precomposing m d o).obj
        ((tensor qx w₂).obj (𝟙 x', F)) :=
  let K {p p' : LabelBicat hC oneLabel} (f : p ⟶ p') := (Functor.const (x' ⟶ y')).obj f
  NatIso.ofComponents (F := (Bicategory.postcomposing x' y' x').obj h ⋙ bendBefore qx qx kx)
      (G := Bicategory.compose
        (tensorAt qx qx ((Bicategory.postcomposing x' y' x').obj h) (K (𝟙 x))) (K kx))
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Bicategory.composeCongr
      (tensorCongr ((Functor.leftUnitor _).symm ≪≫ (Bicategory.composeConstRight (𝟭 _) h).symm)
          (Bicategory.composeIdRight (K (𝟙 x))).symm ≪≫
        (tensorCompose (w' := w₁) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (Iso.refl _) (tensorConst h (𝟙 x))) (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeCongr (Iso.refl _)
      (Bicategory.composeConst _ kx ≪≫ (Functor.const _).mapIso hh ≪≫
        (Bicategory.composeConst _ ky).symm) ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeCongr
      (Bicategory.composeCongr (Iso.refl _) (tensorConst (𝟙 y') F).symm ≪≫
        tensorCompose (w' := w₁) _ _ _ _ ≪≫
        tensorCongr (Bicategory.composeIdRight _ ≪≫ (Bicategory.composeIdLeft _).symm)
          (Bicategory.composeIdLeft (K F) ≪≫ (Bicategory.composeIdRight (K F)).symm) ≪≫
        (tensorCompose (w' := w₂) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (tensorConst (𝟙 x') F) (Iso.refl _)) (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeConstLeft _ _

/-- **The transpose of a right adjoint is left adjoint to the transpose.** -/
theorem nonempty_adjunction_of_transpose [(bendBefore qx qx kx).IsEquivalence]
    [(bendBefore w₂ qy ky).IsEquivalence] {F : x ⟶ y} {R : y ⟶ x} (adj : F ⊣ R)
    {h : y' ⟶ x'} (hh : (tensor w₁ qx).obj (h, 𝟙 x) ≫ kx ≅ (tensor w₁ qy).obj (𝟙 y', F) ≫ ky)
    {g : x' ⟶ y'} (hg : (tensor w₂ qy).obj (g, 𝟙 y) ≫ ky ≅ (tensor w₂ qx).obj (𝟙 x', R) ≫ kx)
    {g₀ : x' ⟶ y'} (adj₀ : g₀ ⊣ h) : Nonempty (g ⊣ h) := by
  obtain ⟨adjF⟩ := nonempty_adjunction_tensor_left qx w₂ adj
  let X := (bendBefore qx qx kx).asEquivalence
  let Y := (bendBefore w₂ qy ky).asEquivalence
  let A := (X.toAdjunction.comp (adjF.precompAdj o)).comp Y.symm.toAdjunction
  let i : Bicategory.postcomp x' h ≅ bendBefore w₂ qy ky ⋙
      Bicategory.precomp o ((tensor qx w₂).obj (𝟙 x', F)) ⋙ X.inverse :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ X.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (transposeIso hh) X.inverse ≪≫
      Functor.associator _ _ _
  let u := (A.leftAdjointUniq ((adj₀.postcompAdj x').ofNatIsoRight i)).app (𝟙 x')
  let v : g₀ ≅ g := (Bicategory.leftUnitor g₀).symm ≪≫ u.symm ≪≫
    (bendBefore w₂ qy ky).preimageIso (Y.counitIso.app _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso (idIso qx) kx ≪≫
        Bicategory.leftUnitor kx) ≪≫ hg.symm)
  exact ⟨adj₀.ofIsoLeft v⟩

/-- **The transpose of an inverse is an inverse of the transpose**, on one side. -/
theorem nonempty_iso_id_of_transpose [(bendBefore qx qx kx).IsEquivalence] {F : x ⟶ y} {R : y ⟶ x}
    (i : F ≫ R ≅ 𝟙 x) {h : y' ⟶ x'}
    (hh : (tensor w₁ qx).obj (h, 𝟙 x) ≫ kx ≅ (tensor w₁ qy).obj (𝟙 y', F) ≫ ky)
    {g : x' ⟶ y'}
    (hg : (tensor w₂ qy).obj (g, 𝟙 y) ≫ ky ≅ (tensor w₂ qx).obj (𝟙 x', R) ≫ kx) :
    Nonempty (g ≫ h ≅ 𝟙 x') :=
  ⟨(bendBefore qx qx kx).preimageIso ((transposeIso (w₂ := w₂) hh).app g ≪≫
    Bicategory.whiskerLeftIso _ hg ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (interchangeApp qx w₂ qx _ _ _ _ ≪≫
      tensorConstCongr (Bicategory.leftUnitor (𝟙 x')) i) kx)⟩

end CobordismLow.DimensionTwo.DualPart.TensorObj
