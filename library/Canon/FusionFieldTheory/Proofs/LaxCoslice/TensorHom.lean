/-
Tensor products of arrows under objects and folds of arrows over two labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.TensorTriangle
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Tensor products of arrows under objects

Two lax triangles over one label have a tensor product, the interchange followed by the tensor
product of their cells; it only depends on their arrows. An arrow over two labels has a fold and
two components, its images under the three maps of labels; the fold is the tensor product of the
components, up to the comparison of a fold with the tensor product of components.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.adjustHom`: the arrow of a cell between 1-morphisms out of the
  base with the same end.
* `FusionFieldTheory.BicatCoslice.labelImage`: the image of an arrow under a map of labels,
  between named objects.
* `FusionFieldTheory.BicatCoslice.tensorHom`: the tensor product of two arrows.
* `FusionFieldTheory.BicatCoslice.labelImage_fold`: the fold of an arrow over two labels is the
  tensor product of its components.
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

section Adjust

variable {B : Type u} [Bicategory.{w, v} B] {o x : B}

/-- A cell between two 1-morphisms from the base to `x`, as an arrow under the base. -/
abbrev adjustHom {f f' : o ⟶ x} (i : f ⟶ f') : (⟨x, f⟩ : BicatCoslice o) ⟶ ⟨x, f'⟩ :=
  homMk (𝟙 x) ((ρ_ f).hom ≫ i)

/-- An arrow followed by such a cell. -/
theorem homMk_comp_adjustHom {X : BicatCoslice o} {f f' : o ⟶ x} (g : X.obj ⟶ x)
    (a : X.hom ≫ g ⟶ f) (i : f ⟶ f') :
    (homMk g a : X ⟶ ⟨x, f⟩) ≫ adjustHom i = homMk (Y := ⟨x, f'⟩) g (a ≫ i) := by
  rw [homMk_comp]
  refine homMk_eq (ρ_ g) ?_
  simp

/-- An arrow after such a cell. -/
theorem adjustHom_comp_homMk {Y : BicatCoslice o} {f f' : o ⟶ x} (g : x ⟶ Y.obj)
    (a : f' ≫ g ⟶ Y.hom) (i : f ⟶ f') :
    adjustHom i ≫ (homMk g a : (⟨x, f'⟩ : BicatCoslice o) ⟶ Y) =
      homMk (X := ⟨x, f⟩) g (i ▷ g ≫ a) := by
  rw [homMk_comp]
  refine homMk_eq (λ_ g) ?_
  simp

/-- Two comparisons undone. -/
private theorem cancel_isos {z : B} {f f' : o ⟶ x} (i : f ≅ f') {g g' : x ⟶ z} (j : g ≅ g')
    {h k : o ⟶ z} (X : f' ≫ g' ⟶ h) (R : h ⟶ k) :
    f' ◁ j.inv ≫ i.inv ▷ g ≫ i.hom ▷ g ≫ (f' ◁ j.hom ≫ X) ≫ R = X ≫ R := by
  simp

end Adjust

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- The image of an arrow under a map of labels, between named images of the objects. -/
def labelImage {k k' : SegalGamma} (g : k ⟶ k') {x y z : LabelBicat hC k}
    {a b c : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    (hz : (labelMap hC g).obj z = c) {F : x ⟶ y} {G : x ⟶ z}
    (r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩) :
    (⟨b, (labelHom hC g hx hy).obj F⟩ : BicatCoslice a) ⟶ ⟨c, (labelHom hC g hx hz).obj G⟩ := by
  subst hx hy hz
  exact (map (labelMap hC g) rfl).map r

/-- The image of the arrow of a triangle. -/
theorem labelImage_homMk {k k' : SegalGamma} (g : k ⟶ k') {x y z : LabelBicat hC k}
    {a b c : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    (hz : (labelMap hC g).obj z = c) {F : x ⟶ y} {G : x ⟶ z} (θ : y ⟶ z) (α : F ≫ θ ⟶ G) :
    labelImage g hx hy hz (homMk (X := ⟨y, F⟩) (Y := ⟨z, G⟩) θ α) =
      homMk (X := ⟨b, (labelHom hC g hx hy).obj F⟩) (Y := ⟨c, (labelHom hC g hx hz).obj G⟩)
        ((labelHom hC g hy hz).obj θ)
        ((labelHomCompNat hC g hx hy hz).inv.app (F, θ) ≫ (labelHom hC g hx hz).map α) := by
  subst hx hy hz
  rfl

variable {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
  (w' : TensorObj hC a' b' c') (w'' : TensorObj hC a'' b'' c'')

/-- The object of two objects under the components of a pair, under its fold. -/
abbrev tensorPoint (f₁ : a ⟶ a') (f₂ : b ⟶ b') : BicatCoslice c :=
  ⟨c', (TensorObj.tensor w w').obj (f₁, f₂)⟩

/-- The tensor product of two lax triangles. -/
abbrev tensorTriangle {f₁ : a ⟶ a'} {g₁ : a ⟶ a''} {f₂ : b ⟶ b'} {g₂ : b ⟶ b''}
    (p : Triangle (⟨a', f₁⟩ : BicatCoslice a) ⟨a'', g₁⟩)
    (q : Triangle (⟨b', f₂⟩ : BicatCoslice b) ⟨b'', g₂⟩) :
    Triangle (tensorPoint w w' f₁ f₂) (tensorPoint w w'' g₁ g₂) :=
  ⟨(TensorObj.tensor w' w'').obj (p.map, q.map),
    (TensorObj.interchangeApp w w' w'' f₁ f₂ p.map q.map).hom ≫
      (TensorObj.tensor w w'').map (Prod.mkHom p.cell q.cell)⟩

/-- The interchange is natural in the second 1-morphisms. -/
theorem whiskerLeft_tensor_interchangeApp {f₁ : a ⟶ a'} {f₂ : b ⟶ b'} {g₁ g₁' : a' ⟶ a''}
    {g₂ g₂' : b' ⟶ b''} (φ₁ : g₁ ⟶ g₁') (φ₂ : g₂ ⟶ g₂') :
    (TensorObj.tensor w w').obj (f₁, f₂) ◁ (TensorObj.tensor w' w'').map (Prod.mkHom φ₁ φ₂) ≫
        (TensorObj.interchangeApp w w' w'' f₁ f₂ g₁' g₂').hom =
      (TensorObj.interchangeApp w w' w'' f₁ f₂ g₁ g₂).hom ≫
        (TensorObj.tensor w w'').map (Prod.mkHom (f₁ ◁ φ₁) (f₂ ◁ φ₂)) := by
  refine Eq.trans ?_ (((TensorObj.interchange w w' w'').hom.naturality
    (X := ((f₁, f₂), (g₁, g₂))) (Y := ((f₁, f₂), (g₁', g₂')))
    ((𝟙 _, 𝟙 _), (φ₁, φ₂))).trans ?_)
  · change _ = ((TensorObj.tensor w w').map (𝟙 (f₁, f₂)) ▷ _ ≫
      _ ◁ (TensorObj.tensor w' w'').map (Prod.mkHom φ₁ φ₂)) ≫ _
    simp
    rfl
  · change _ ≫ (TensorObj.tensor w w'').map
      (Prod.mkHom (𝟙 f₁ ▷ g₁ ≫ f₁ ◁ φ₁) (𝟙 f₂ ▷ g₂ ≫ f₂ ◁ φ₂)) = _
    simp
    rfl

/-- The tensor product of two arrows under the components of a pair. -/
def tensorHom {f₁ : a ⟶ a'} {g₁ : a ⟶ a''} {f₂ : b ⟶ b'} {g₂ : b ⟶ b''}
    (r : (⟨a', f₁⟩ : BicatCoslice a) ⟶ ⟨a'', g₁⟩) (s : (⟨b', f₂⟩ : BicatCoslice b) ⟶ ⟨b'', g₂⟩) :
    tensorPoint w w' f₁ f₂ ⟶ tensorPoint w w'' g₁ g₂ :=
  Quot.map₂ (tensorTriangle w w' w'')
    (fun p q q' ⟨θ, hθ⟩ ↦ by
      refine ⟨(TensorObj.tensor w' w'').mapIso (Iso.prod (Iso.refl p.map) θ), ?_⟩
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (whiskerLeft_tensor_interchangeApp w w' w'' (𝟙 p.map) θ.hom)).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine ((TensorObj.tensor w w'').map_comp _ _).symm.trans (congrArg _ (Prod.ext ?_ hθ))
      simp)
    (fun p p' q ⟨θ, hθ⟩ ↦ by
      refine ⟨(TensorObj.tensor w' w'').mapIso (Iso.prod θ (Iso.refl q.map)), ?_⟩
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (whiskerLeft_tensor_interchangeApp w w' w'' θ.hom (𝟙 q.map))).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine ((TensorObj.tensor w w'').map_comp _ _).symm.trans (congrArg _ (Prod.ext hθ ?_))
      simp)
    r s

/-- The tensor product of the arrows of two triangles. -/
theorem tensorHom_homMk {f₁ : a ⟶ a'} {g₁ : a ⟶ a''} {f₂ : b ⟶ b'} {g₂ : b ⟶ b''}
    (θ₁ : a' ⟶ a'') (α₁ : f₁ ≫ θ₁ ⟶ g₁) (θ₂ : b' ⟶ b'') (α₂ : f₂ ≫ θ₂ ⟶ g₂) :
    tensorHom w w' w'' (homMk (X := ⟨a', f₁⟩) (Y := ⟨a'', g₁⟩) θ₁ α₁)
        (homMk (X := ⟨b', f₂⟩) (Y := ⟨b'', g₂⟩) θ₂ α₂) =
      homMk (X := tensorPoint w w' f₁ f₂) (Y := tensorPoint w w'' g₁ g₂)
        ((TensorObj.tensor w' w'').obj (θ₁, θ₂))
        ((TensorObj.interchangeApp w w' w'' f₁ f₂ θ₁ θ₂).hom ≫
          (TensorObj.tensor w w'').map (Prod.mkHom α₁ α₂)) :=
  rfl

/-- The cell of a fold and the tensor product of the components. -/
private theorem fold_cell {F : w.pair ⟶ w'.pair} {θ : w'.pair ⟶ w''.pair} {G : w.pair ⟶ w''.pair}
    (α : F ≫ θ ⟶ G) :
    (labelHom hC gammaFold w.fold_eq w'.fold_eq).obj F ◁ (TensorObj.pairIso w' w'').inv.app θ ≫
        (TensorObj.pairIso w w').inv.app F ▷
            (TensorObj.tensor w' w'').obj ((TensorObj.pairFun w' w'').obj θ) ≫
          (TensorObj.interchangeApp w w' w'' ((labelHom hC fstLabel w.fst_eq w'.fst_eq).obj F)
              ((labelHom hC sndLabel w.snd_eq w'.snd_eq).obj F)
              ((labelHom hC fstLabel w'.fst_eq w''.fst_eq).obj θ)
              ((labelHom hC sndLabel w'.snd_eq w''.snd_eq).obj θ)).hom ≫
            (TensorObj.tensor w w'').map (Prod.mkHom
              ((labelHomCompNat hC fstLabel w.fst_eq w'.fst_eq w''.fst_eq).inv.app (F, θ) ≫
                (labelHom hC fstLabel w.fst_eq w''.fst_eq).map α)
              ((labelHomCompNat hC sndLabel w.snd_eq w'.snd_eq w''.snd_eq).inv.app (F, θ) ≫
                (labelHom hC sndLabel w.snd_eq w''.snd_eq).map α)) =
      (labelHomCompNat hC gammaFold w.fold_eq w'.fold_eq w''.fold_eq).inv.app (F, θ) ≫
        (labelHom hC gammaFold w.fold_eq w''.fold_eq).map α ≫
          (TensorObj.pairIso w w'').inv.app G := by
  have h₂ := (Iso.comp_inv_eq ((TensorObj.pairIso w w'').app G)).2
    ((Extension.tensor_triangle w w' w'' α).trans (Category.assoc _ _ _).symm)
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) h₂.symm).trans ?_
  simp only [Extension.foldComp, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  exact cancel_isos ((TensorObj.pairIso w w').app F) ((TensorObj.pairIso w' w'').app θ) _ _

/-- **The fold of an arrow over two labels is the tensor product of its components.** -/
theorem labelImage_fold {F : w.pair ⟶ w'.pair} {G : w.pair ⟶ w''.pair}
    (r : (⟨w'.pair, F⟩ : BicatCoslice w.pair) ⟶ ⟨w''.pair, G⟩) :
    labelImage gammaFold w.fold_eq w'.fold_eq w''.fold_eq r ≫
        adjustHom ((TensorObj.pairIso w w'').inv.app G) =
      adjustHom ((TensorObj.pairIso w w').inv.app F) ≫
        tensorHom w w' w'' (labelImage fstLabel w.fst_eq w'.fst_eq w''.fst_eq r)
          (labelImage sndLabel w.snd_eq w'.snd_eq w''.snd_eq r) := by
  obtain ⟨θ, α, rfl⟩ := exists_homMk r
  change w'.pair ⟶ w''.pair at θ
  change F ≫ θ ⟶ G at α
  rw [labelImage_homMk, labelImage_homMk, labelImage_homMk, tensorHom_homMk]
  refine (homMk_comp_adjustHom _ _ _).trans (Eq.trans ?_ (adjustHom_comp_homMk _ _ _).symm)
  refine homMk_eq ((TensorObj.pairIso w' w'').app θ).symm ?_
  exact (fold_cell w w' w'' α).trans (Category.assoc _ _ _).symm

end FusionFieldTheory.BicatCoslice
