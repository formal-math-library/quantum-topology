/-
Arrows over two labels read through named components.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorHom

/-!
# Reading arrows over two labels

If the two components of an arrow over two labels are two given arrows, up to cells out of the
components of its ends, then its fold is their tensor product, up to the readings of the folds of
its ends as tensor products.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.foldReading`: a fold read as a tensor product.
* `FusionFieldTheory.BicatCoslice.labelImage_fold_reading`: the fold of an arrow with given
  components.
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

section Adjust

variable {B : Type u} [Bicategory.{w, v} B] {o x : B}

/-- Cells used as arrows compose as cells. -/
theorem adjustHom_comp {f f' f'' : o ⟶ x} (i : f ⟶ f') (j : f' ⟶ f'') :
    adjustHom i ≫ adjustHom j = adjustHom (i ≫ j) :=
  (homMk_comp_adjustHom _ _ _).trans (congrArg
    (homMk (X := ⟨x, f⟩) (Y := ⟨x, f''⟩) (𝟙 x)) (Category.assoc _ _ _))

/-- The identity cell as an arrow is the identity. -/
theorem adjustHom_id (f : o ⟶ x) : adjustHom (𝟙 f) = 𝟙 (⟨x, f⟩ : BicatCoslice o) := by
  simp [adjustHom, id_eq_homMk]

end Adjust

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
  (w' : TensorObj hC a' b' c') (w'' : TensorObj hC a'' b'' c'')

/-- The fold of a 1-morphism of pairs read as a tensor product, along cells out of its
components. -/
abbrev foldReading (F : w.pair ⟶ w'.pair) {f₁ : a ⟶ a'} {f₂ : b ⟶ b'}
    (i₁ : (labelHom hC fstLabel w.fst_eq w'.fst_eq).obj F ⟶ f₁)
    (i₂ : (labelHom hC sndLabel w.snd_eq w'.snd_eq).obj F ⟶ f₂) :
    (labelHom hC gammaFold w.fold_eq w'.fold_eq).obj F ⟶ (TensorObj.tensor w w').obj (f₁, f₂) :=
  (TensorObj.pairIso w w').inv.app F ≫ (TensorObj.tensor w w').map (Prod.mkHom i₁ i₂)

/-- The interchange is natural in the first 1-morphisms. -/
theorem whiskerRight_tensor_interchangeApp {f₁ f₁' : a ⟶ a'} {f₂ f₂' : b ⟶ b'} {g₁ : a' ⟶ a''}
    {g₂ : b' ⟶ b''} (φ₁ : f₁ ⟶ f₁') (φ₂ : f₂ ⟶ f₂') :
    (TensorObj.tensor w w').map (Prod.mkHom φ₁ φ₂) ▷ (TensorObj.tensor w' w'').obj (g₁, g₂) ≫
        (TensorObj.interchangeApp w w' w'' f₁' f₂' g₁ g₂).hom =
      (TensorObj.interchangeApp w w' w'' f₁ f₂ g₁ g₂).hom ≫
        (TensorObj.tensor w w'').map (Prod.mkHom (φ₁ ▷ g₁) (φ₂ ▷ g₂)) := by
  refine Eq.trans ?_ (((TensorObj.interchange w w' w'').hom.naturality
    (X := ((f₁, f₂), (g₁, g₂))) (Y := ((f₁', f₂'), (g₁, g₂)))
    ((φ₁, φ₂), (𝟙 _, 𝟙 _))).trans ?_)
  · change _ = ((TensorObj.tensor w w').map (Prod.mkHom φ₁ φ₂) ▷ _ ≫
      _ ◁ (TensorObj.tensor w' w'').map (𝟙 (g₁, g₂))) ≫ _
    simp
    rfl
  · change _ ≫ (TensorObj.tensor w w'').map
      (Prod.mkHom (φ₁ ▷ g₁ ≫ f₁' ◁ 𝟙 g₁) (φ₂ ▷ g₂ ≫ f₂' ◁ 𝟙 g₂)) = _
    simp
    rfl

/-- Cells before two arrows go out of their tensor product. -/
theorem tensorHom_adjustHom_comp {f₁ f₁' : a ⟶ a'} {g₁ : a ⟶ a''} {f₂ f₂' : b ⟶ b'} {g₂ : b ⟶ b''}
    (i₁ : f₁ ⟶ f₁') (i₂ : f₂ ⟶ f₂')
    (p : (⟨a', f₁'⟩ : BicatCoslice a) ⟶ ⟨a'', g₁⟩)
    (q : (⟨b', f₂'⟩ : BicatCoslice b) ⟶ ⟨b'', g₂⟩) :
    tensorHom w w' w'' (adjustHom i₁ ≫ p) (adjustHom i₂ ≫ q) =
      adjustHom ((TensorObj.tensor w w').map (Prod.mkHom i₁ i₂)) ≫ tensorHom w w' w'' p q := by
  obtain ⟨θ₁, α₁, rfl⟩ := exists_homMk p
  obtain ⟨θ₂, α₂, rfl⟩ := exists_homMk q
  change a' ⟶ a'' at θ₁
  change b' ⟶ b'' at θ₂
  rw [tensorHom_homMk]
  refine (congrArg₂ (tensorHom w w' w'') (adjustHom_comp_homMk _ _ _)
    (adjustHom_comp_homMk _ _ _)).trans ((tensorHom_homMk _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (adjustHom_comp_homMk _ _ _).symm))
  refine congrArg (homMk _) ?_
  rw [reassoc_of% (whiskerRight_tensor_interchangeApp w w' w'' i₁ i₂), ← Functor.map_comp]
  rfl

/-- Cells after two arrows go out of their tensor product. -/
theorem tensorHom_comp_adjustHom {f₁ : a ⟶ a'} {g₁ g₁' : a ⟶ a''} {f₂ : b ⟶ b'} {g₂ g₂' : b ⟶ b''}
    (p : (⟨a', f₁⟩ : BicatCoslice a) ⟶ ⟨a'', g₁⟩)
    (q : (⟨b', f₂⟩ : BicatCoslice b) ⟶ ⟨b'', g₂⟩) (j₁ : g₁ ⟶ g₁') (j₂ : g₂ ⟶ g₂') :
    tensorHom w w' w'' (p ≫ adjustHom j₁) (q ≫ adjustHom j₂) =
      tensorHom w w' w'' p q ≫ adjustHom ((TensorObj.tensor w w'').map (Prod.mkHom j₁ j₂)) := by
  obtain ⟨θ₁, α₁, rfl⟩ := exists_homMk p
  obtain ⟨θ₂, α₂, rfl⟩ := exists_homMk q
  change a' ⟶ a'' at θ₁
  change b' ⟶ b'' at θ₂
  rw [tensorHom_homMk]
  refine (congrArg₂ (tensorHom w w' w'') (homMk_comp_adjustHom _ _ _)
    (homMk_comp_adjustHom _ _ _)).trans ((tensorHom_homMk _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (homMk_comp_adjustHom _ _ _).symm))
  refine congrArg (homMk _) ?_
  rw [Category.assoc, ← Functor.map_comp]
  rfl

/-- **The fold of an arrow with given components.** -/
theorem labelImage_fold_reading {F : w.pair ⟶ w'.pair} {G : w.pair ⟶ w''.pair}
    (r : (⟨w'.pair, F⟩ : BicatCoslice w.pair) ⟶ ⟨w''.pair, G⟩) {f₁ : a ⟶ a'} {g₁ : a ⟶ a''}
    {f₂ : b ⟶ b'} {g₂ : b ⟶ b''} {p : (⟨a', f₁⟩ : BicatCoslice a) ⟶ ⟨a'', g₁⟩}
    {q : (⟨b', f₂⟩ : BicatCoslice b) ⟶ ⟨b'', g₂⟩}
    {i₁ : (labelHom hC fstLabel w.fst_eq w'.fst_eq).obj F ⟶ f₁}
    {i₂ : (labelHom hC sndLabel w.snd_eq w'.snd_eq).obj F ⟶ f₂}
    {j₁ : (labelHom hC fstLabel w.fst_eq w''.fst_eq).obj G ⟶ g₁}
    {j₂ : (labelHom hC sndLabel w.snd_eq w''.snd_eq).obj G ⟶ g₂}
    (h₁ : labelImage fstLabel w.fst_eq w'.fst_eq w''.fst_eq r ≫ adjustHom j₁ = adjustHom i₁ ≫ p)
    (h₂ : labelImage sndLabel w.snd_eq w'.snd_eq w''.snd_eq r ≫ adjustHom j₂ =
      adjustHom i₂ ≫ q) :
    labelImage gammaFold w.fold_eq w'.fold_eq w''.fold_eq r ≫
        adjustHom (foldReading w w'' G j₁ j₂) =
      adjustHom (foldReading w w' F i₁ i₂) ≫ tensorHom w w' w'' p q := by
  refine (congrArg (_ ≫ ·) (adjustHom_comp _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (labelImage_fold w w' w'' r)).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ((tensorHom_comp_adjustHom w w' w'' _ _ j₁ j₂).symm.trans
    ((congrArg₂ (tensorHom w w' w'') h₁ h₂).trans
      (tensorHom_adjustHom_comp w w' w'' i₁ i₂ p q)))) ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (adjustHom_comp _ _))

end FusionFieldTheory.BicatCoslice
