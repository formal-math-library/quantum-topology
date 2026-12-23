/-
Images in the models of 1-morphisms over the regular boundary.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj
import Canon.FusionFieldTheory.Proofs.LaxCoslice.RepinnedSquares

/-!
# Images over the regular boundary in the models

Let a map of targets carry a 1-morphism `f` to a read bimodule category between invertible
1-morphisms. In the models the image of `f`, as an object under the image of its source, is the
conjugated boundary of that bimodule category, read through an invertible 1-morphism to the
conjugated source. When the latter is the image of the source and is the unit of tensor products,
the boundary absorbs the invertible 1-morphism.

## Main results

* `FusionFieldTheory.exists_invertible_comm`: invertible endomorphisms of a unit commute with
  boundaries.
* `FusionFieldTheory.exists_regularImage`: **the image as a conjugated boundary.**
* `FusionFieldTheory.nonempty_regularImage_iso`: the same under one unit.
-/

open CategoryTheory HigherCat
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Extension (targetMap modelMap toModel)
open FusionFieldTheory.Dualizable
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

/-- **Invertible endomorphisms of a unit commute with boundaries** up to invertible
endomorphisms of their ends. -/
theorem exists_invertible_comm {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hT : IsSymmetricMonoidalComplete T} {p q : LabelBicat hT oneLabel} (we : TensorObj hT p p p)
    (wx : TensorObj hT p q q)
    (hr : TensorObj.tensorAt we we (𝟭 (p ⟶ p)) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
    (hl : TensorObj.tensorAt we wx ((Functor.const (p ⟶ q)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
    {H : p ⟶ p} (hH : IsInvertible H) (u : p ⟶ q) :
    ∃ J : q ⟶ q, IsInvertible J ∧ Nonempty (H ≫ u ≅ u ≫ J) :=
  ⟨(TensorObj.tensor wx wx).obj (H, 𝟙 q),
    TensorObj.isInvertible_tensor hH ⟨𝟙 q, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩,
    ⟨Bicategory.whiskerRightIso (hr.app H).symm u ≪≫
      Bicategory.whiskerLeftIso _ (hl.app u).symm ≪≫
      TensorObj.interchangeApp we we wx H (𝟙 p) (𝟙 p) u ≪≫
      (TensorObj.tensor we wx).mapIso
        (Iso.prod (ρ_ H ≪≫ (λ_ H).symm) (λ_ u ≪≫ (ρ_ u).symm)) ≪≫
      (TensorObj.interchangeApp we wx wx (𝟙 p) u H (𝟙 q)).symm ≪≫
      Bicategory.whiskerRightIso (hl.app u) _⟩⟩

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : C ⟶ C') (R : TCReading k (LabelBicat hC' oneLabel))

/-- **The image as a conjugated boundary**: a 1-morphism over a read bimodule category between
invertible 1-morphisms has as image in the models, under the image of its source, the conjugated
bimodule category read through an invertible 1-morphism. -/
theorem exists_regularImage {a a' : LabelBicat hC oneLabel} {f : a ⟶ a'}
    {S B : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k S B}
    {i : (targetMap hC hC' F oneLabel).obj a ⟶ R.pt S}
    {j : R.pt B ⟶ (targetMap hC hC' F oneLabel).obj a'} (hi : IsInvertible i)
    (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅ i ≫ R.one M ≫ j))
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hM' oneLabel}
    (e : ∀ D, Bicategory.Equivalence ((toModelReading hM' R).pt D) (x D))
    {u : x S ⟶ x B} (hu : u = ((toModelReading hM' R).conj e).one M) :
    ∃ (H : (targetMap hM hM' (modelMap F) oneLabel).obj
        ((targetMap hC hM (toModel C) oneLabel).obj a) ⟶ x S) (_ : IsInvertible H),
      Nonempty ((BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) rfl).obj
          ((BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) rfl).obj ⟨a', f⟩) ≅
        (BicatCoslice.precomp H).obj ⟨x B, u⟩) := by
  obtain ⟨φ⟩ := hf
  subst hu
  let T' := targetMap hC' hM' (toModel C') oneLabel
  obtain ⟨n⟩ := Extension.nonempty_modelMap_iso (hC := hC) (hC' := hC') (hM := hM) (hM' := hM') F
    (x := a) (y := a') (f := f) rfl rfl φ
  -- read between the images of the ends
  have key : ∀ {p p' q q' : LabelBicat hM' oneLabel} (h : p = q) (h' : p' = q') (v : p ⟶ p')
      (w : q ⟶ q'), (v ≫ eqToHom h' ≅ eqToHom h ≫ w) →
      Nonempty (v ≅ eqToHom h ≫ w ≫ eqToHom h'.symm) := by
    rintro p p' _ _ rfl rfl v w t
    exact ⟨(ρ_ v).symm ≪≫ t ≪≫ Bicategory.whiskerLeftIso _ (ρ_ w).symm⟩
  obtain ⟨t⟩ := key _ _ _ _ n
  obtain ⟨J', ⟨η⟩, ⟨η'⟩⟩ := (isInvertible_map T' hj).comp
    (isInvertible_eqToHom (Extension.targetMap_modelMap_obj (hM := hM) F a').symm)
  let T₁ := targetMap hC hM (toModel C) oneLabel
  let Φ := targetMap hM hM' (modelMap F) oneLabel
  let H₀ := eqToHom (Extension.targetMap_modelMap_obj (hC := hC) (hM := hM) F a) ≫ T'.map i
  let J := T'.map j ≫ eqToHom (Extension.targetMap_modelMap_obj (hC := hC) (hM := hM) F a').symm
  let m : Φ.map (T₁.map f) ≅ H₀ ≫ (toModelReading hM' R).one M ≫ J :=
    t ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso
      (T'.mapComp i _ ≪≫ Bicategory.whiskerLeftIso _ (T'.mapComp _ j)) _ ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _)) ≪≫ (α_ _ _ _).symm
  let cell : ((H₀ ≫ (e S).hom) ≫ ((toModelReading hM' R).conj e).one M) ≫ (e B).inv ≫ J ≅
      H₀ ≫ (toModelReading hM' R).one M ≫ J :=
    α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (Bicategory.whiskerLeftIso _ (α_ _ _ _) ≪≫ TCReading.cancelIso (e S) _ ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (TCReading.cancelIso (e B) J))
  refine ⟨H₀ ≫ (e S).hom, ((isInvertible_eqToHom _).comp (isInvertible_map T' hi)).comp
    (isInvertible_iff_exists_equivalence.2 ⟨e S, rfl⟩), ?_⟩
  have hL : IsInvertible ((e B).inv ≫ J) :=
    (show IsInvertible (e B).inv from
      ⟨(e B).hom, ⟨(e B).counit.symm⟩, ⟨(e B).unit.symm⟩⟩).comp ⟨J', ⟨η⟩, ⟨η'⟩⟩
  obtain ⟨L', ⟨θ⟩, ⟨θ'⟩⟩ := hL
  have hiso := @BicatCoslice.isIso_homMk _ _ _
    ((BicatCoslice.precomp (H₀ ≫ (e S).hom)).obj
      ⟨x B, ((toModelReading hM' R).conj e).one M⟩)
    ((BicatCoslice.map Φ rfl).obj ((BicatCoslice.map T₁ rfl).obj ⟨a', f⟩))
    ((e B).inv ≫ J) L' θ.symm θ' (cell ≪≫ m.symm).hom (cell ≪≫ m.symm).isIso_hom
  exact ⟨(@asIso _ _ _ _ _ hiso).symm⟩

/-- **The image as a conjugated boundary under one unit**: when the image of the source is the
conjugated source, a unit of tensor products, the invertible 1-morphism is absorbed. -/
theorem nonempty_regularImage_iso {a a' : LabelBicat hC oneLabel} {f : a ⟶ a'}
    {S B : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k S B}
    {i : (targetMap hC hC' F oneLabel).obj a ⟶ R.pt S}
    {j : R.pt B ⟶ (targetMap hC hC' F oneLabel).obj a'} (hi : IsInvertible i)
    (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅ i ≫ R.one M ≫ j))
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hM' oneLabel}
    (e : ∀ D, Bicategory.Equivalence ((toModelReading hM' R).pt D) (x D))
    {u : x S ⟶ x B} (hu : u = ((toModelReading hM' R).conj e).one M)
    (we : TensorObj hM' (x S) (x S) (x S)) (wx : TensorObj hM' (x S) (x B) (x B))
    (hr : TensorObj.tensorAt we we (𝟭 (x S ⟶ x S)) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
    (hl : TensorObj.tensorAt we wx ((Functor.const (x S ⟶ x B)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
    (h : (targetMap hM hM' (modelMap F) oneLabel).obj
      ((targetMap hC hM (toModel C) oneLabel).obj a) = x S) :
    Nonempty ((BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) h).obj
        ((BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) rfl).obj ⟨a', f⟩) ≅
      ⟨x B, u⟩) := by
  obtain ⟨H, hH, ⟨κ⟩⟩ := exists_regularImage (hM := hM) F R hi hj hf e hu
  let Φ := targetMap hM hM' (modelMap F) oneLabel
  have key : ∀ {o : LabelBicat hM oneLabel} {p q : LabelBicat hM' oneLabel} (h : Φ.obj o = p)
      {X : BicatCoslice o} (H : Φ.obj o ⟶ p) (v : p ⟶ q), IsInvertible H →
      (∀ G : p ⟶ p, IsInvertible G → ∃ J : q ⟶ q, IsInvertible J ∧ Nonempty (G ≫ v ≅ v ≫ J)) →
      ((BicatCoslice.map Φ rfl).obj X ≅ (BicatCoslice.precomp H).obj ⟨q, v⟩) →
      Nonempty ((BicatCoslice.map Φ h).obj X ≅ ⟨q, v⟩) := by
    rintro o _ q rfl X H v hH hcomm κ
    obtain ⟨J, ⟨J', ⟨η⟩, ⟨η'⟩⟩, ⟨c⟩⟩ := hcomm H hH
    let c' : (H ≫ v) ≫ J' ≅ v :=
      Bicategory.whiskerRightIso c J' ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso v η.symm ≪≫ ρ_ v
    exact ⟨κ ≪≫ @asIso _ _ _ _ _ (@BicatCoslice.isIso_homMk _ _ _
      ((BicatCoslice.precomp H).obj ⟨q, v⟩) ⟨q, v⟩ J' J η' η.symm c'.hom c'.isIso_hom)⟩
  exact key h H u hH (fun G hG => exists_invertible_comm we wx hr hl hG u) κ

end FusionFieldTheory
