import Canon.CobordismGeneral.Values.Proofs.Exchange.Composite
import Canon.CobordismGeneral.Values.Proofs.Exchange.Interchange
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Whiskering in a third direction

Composing with the identity of a fixed object of the third direction is a functor on the
1-morphisms and cells.  It commutes with composition of 1-morphisms, slides past a 1-morphism of
the other factor, and whiskering twice is whiskering by the composite.

## Main definitions and results

* `CobordismGeneral.Exchange.CompObj.whiskRight`, `whiskLeft`
* `CompObj.whiskRightPost`, `whiskRightPre`, `whiskRightComp`, `whiskLeftPost`, `whiskLeftPre`,
  `whiskLeftComp`
* `CompObj.slideRight`, `slideLeft`
* `CompObj.isInvertible_whiskRight`, `isInvertible_whiskLeft`
* `TripleObj.whiskRightTwice`, `whiskLeftTwice`, `assocHead`, `assocMiddle`, `assocLast`
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {hY : IsSegalFamily Y}
  {A B D : K} {s : ShapePair Y A B D}

namespace CompObj

section Right

variable {a a' a'' : ShapeBicat hY A} {b : ShapeBicat hY B} {d d' d'' : ShapeBicat hY D}
  (w : CompObj hY s a b d) (w' : CompObj hY s a' b d') (w'' : CompObj hY s a'' b d'')

/-- Whiskering by the identity of the second factor. -/
abbrev whiskRight : (a ⟶ a') ⥤ (d ⟶ d') :=
  atRight (comp w w')

/-- Whiskering on the right commutes with composing afterwards. -/
def whiskRightPost (g : a' ⟶ a'') :
    (Bicategory.postcomposing a a' a'').obj g ⋙ whiskRight w w'' ≅
      whiskRight w w' ⋙
        (Bicategory.postcomposing d d' d'').obj ((whiskRight w' w'').obj g) :=
  atRightPostIso (interchange w w' w'') g

/-- Whiskering on the right commutes with composing first. -/
def whiskRightPre (g : a ⟶ a') :
    (Bicategory.precomposing a a' a'').obj g ⋙ whiskRight w w'' ≅
      whiskRight w' w'' ⋙
        (Bicategory.precomposing d d' d'').obj ((whiskRight w w').obj g) :=
  atRightPreIso (interchange w w' w'') g

/-- Whiskering on the right carries composites to composites. -/
def whiskRightComp (f : a ⟶ a') (g : a' ⟶ a'') :
    (whiskRight w w').obj f ≫ (whiskRight w' w'').obj g ≅ (whiskRight w w'').obj (f ≫ g) :=
  ((whiskRightPost w w' w'' g).app f).symm

end Right

section Left

variable {a : ShapeBicat hY A} {b b' b'' : ShapeBicat hY B} {d d' d'' : ShapeBicat hY D}
  (w : CompObj hY s a b d) (w' : CompObj hY s a b' d') (w'' : CompObj hY s a b'' d'')

/-- Whiskering by the identity of the first factor. -/
abbrev whiskLeft : (b ⟶ b') ⥤ (d ⟶ d') :=
  atLeft (comp w w')

/-- Whiskering on the left commutes with composing afterwards. -/
def whiskLeftPost (g : b' ⟶ b'') :
    (Bicategory.postcomposing b b' b'').obj g ⋙ whiskLeft w w'' ≅
      whiskLeft w w' ⋙ (Bicategory.postcomposing d d' d'').obj ((whiskLeft w' w'').obj g) :=
  atLeftPostIso (interchange w w' w'') g

/-- Whiskering on the left commutes with composing first. -/
def whiskLeftPre (g : b ⟶ b') :
    (Bicategory.precomposing b b' b'').obj g ⋙ whiskLeft w w'' ≅
      whiskLeft w' w'' ⋙ (Bicategory.precomposing d d' d'').obj ((whiskLeft w w').obj g) :=
  atLeftPreIso (interchange w w' w'') g

/-- Whiskering on the left carries composites to composites. -/
def whiskLeftComp (f : b ⟶ b') (g : b' ⟶ b'') :
    (whiskLeft w w').obj f ≫ (whiskLeft w' w'').obj g ≅ (whiskLeft w w'').obj (f ≫ g) :=
  ((whiskLeftPost w w' w'' g).app f).symm

end Left

section Slide

variable {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B} {d e d' e' : ShapeBicat hY D}
  (w : CompObj hY s a b d) (w' : CompObj hY s a' b d') (v : CompObj hY s a b' e)
  (v' : CompObj hY s a' b' e')

/-- A 1-morphism of the first factor slides past one of the second. -/
def slideRight (g : b ⟶ b') :
    whiskRight w w' ⋙ (Bicategory.postcomposing d d' e').obj ((whiskLeft w' v').obj g) ≅
      whiskRight v v' ⋙ (Bicategory.precomposing d e e').obj ((whiskLeft w v).obj g) :=
  slideRightIso (interchange w w' v') (interchange w v v') g

/-- A 1-morphism of the second factor slides past one of the first. -/
def slideLeft (g : a ⟶ a') :
    whiskLeft w v ⋙ (Bicategory.postcomposing d e e').obj ((whiskRight v v').obj g) ≅
      whiskLeft w' v' ⋙ (Bicategory.precomposing d d' e').obj ((whiskRight w w').obj g) :=
  slideLeftIso (interchange w v v') (interchange w w' v') g

end Slide

section Invertible

variable {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B} {d d' : ShapeBicat hY D}

/-- Whiskering by an idle second factor keeps invertibility. -/
theorem isInvertible_whiskRight (c : CompObj hY s a b d) (c' : CompObj hY s a' b d') {f : a ⟶ a'}
    (hf : IsInvertible f) : IsInvertible ((whiskRight c c').obj f) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨(whiskRight c' c).obj f',
    ⟨c.idIso.symm ≪≫ (whiskRight c c).mapIso i ≪≫ (whiskRightComp c c' c f f').symm⟩,
    ⟨whiskRightComp c' c c' f' f ≪≫ (whiskRight c' c').mapIso j ≪≫ c'.idIso⟩⟩

/-- Whiskering by an idle first factor keeps invertibility. -/
theorem isInvertible_whiskLeft (c : CompObj hY s a b d) (c' : CompObj hY s a b' d') {f : b ⟶ b'}
    (hf : IsInvertible f) : IsInvertible ((whiskLeft c c').obj f) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨(whiskLeft c' c).obj f',
    ⟨c.idIso.symm ≪≫ (whiskLeft c c).mapIso i ≪≫ (whiskLeftComp c c' c f f').symm⟩,
    ⟨whiskLeftComp c' c c' f' f ≪≫ (whiskLeft c' c').mapIso j ≪≫ c'.idIso⟩⟩

end Invertible

end CompObj

namespace TripleObj

variable {C E T : K} {sl : ShapePair Y A B D} {sol : ShapePair Y D C T} {sr : ShapePair Y B C E}
  {sor : ShapePair Y A E T} {τ : ShapeTriple Y sl sol sr sor}

section Head

variable {a a' : ShapeBicat hY A} {b : ShapeBicat hY B} {c : ShapeBicat hY C}
  {d d' : ShapeBicat hY D} {e : ShapeBicat hY E} {t t' : ShapeBicat hY T}
  {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t} {r : CompObj hY sr b c e}
  {or₀ : CompObj hY sor a e t} {l' : CompObj hY sl a' b d'} {ol' : CompObj hY sol d' c t'}
  {or₁ : CompObj hY sor a' e t'} (z : TripleObj hY τ l ol r or₀)
  (z' : TripleObj hY τ l' ol' r or₁)

include z z' in
/-- Whiskering twice is whiskering by the composite. -/
def whiskRightTwice :
    CompObj.whiskRight l l' ⋙ CompObj.whiskRight ol ol' ≅ CompObj.whiskRight or₀ or₁ :=
  restrictTwiceIso (assocIso z z') (CompObj.idIso r)

include z z' in
/-- Whiskering a first 1-morphism twice is whiskering by the composite. -/
def assocHead (m : a ⟶ a') :
    (CompObj.whiskRight or₀ or₁).obj m ≅
      (CompObj.whiskRight ol ol').obj ((CompObj.whiskRight l l').obj m) :=
  ((whiskRightTwice z z').app m).symm

end Head

section Tail

variable {a : ShapeBicat hY A} {b : ShapeBicat hY B} {c c' : ShapeBicat hY C}
  {d : ShapeBicat hY D} {e e' : ShapeBicat hY E} {t t' : ShapeBicat hY T}
  {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t} {r : CompObj hY sr b c e}
  {or₀ : CompObj hY sor a e t} {ol' : CompObj hY sol d c' t'}
  {r' : CompObj hY sr b c' e'} {or₁ : CompObj hY sor a e' t'}
  (z : TripleObj hY τ l ol r or₀) (z' : TripleObj hY τ l ol' r' or₁)

include z z' in
/-- Whiskering twice on the left is whiskering by the composite. -/
def whiskLeftTwice :
    CompObj.whiskLeft r r' ⋙ CompObj.whiskLeft or₀ or₁ ≅ CompObj.whiskLeft ol ol' :=
  restrictTwiceLeftIso (assocIso z z') (CompObj.idIso l)

end Tail

section Middle

variable {a : ShapeBicat hY A} {b b' : ShapeBicat hY B} {c : ShapeBicat hY C}
  {d d' : ShapeBicat hY D} {e e' : ShapeBicat hY E} {t t' : ShapeBicat hY T}
  {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t} {r : CompObj hY sr b c e}
  {or₀ : CompObj hY sor a e t} {l' : CompObj hY sl a b' d'} {ol' : CompObj hY sol d' c t'}
  {r' : CompObj hY sr b' c e'} {or₁ : CompObj hY sor a e' t'}
  (z : TripleObj hY τ l ol r or₀) (z' : TripleObj hY τ l' ol' r' or₁)

include z z' in
/-- Whiskering a middle 1-morphism on both sides, in either order. -/
def assocMiddle (m : b ⟶ b') :
    (CompObj.whiskRight ol ol').obj ((CompObj.whiskLeft l l').obj m) ≅
      (CompObj.whiskLeft or₀ or₁).obj ((CompObj.whiskRight r r').obj m) :=
  (assocIso z z').app (𝟙 a, m, 𝟙 c)

end Middle

section Last

variable {a : ShapeBicat hY A} {b : ShapeBicat hY B} {c c' : ShapeBicat hY C}
  {d : ShapeBicat hY D} {e e' : ShapeBicat hY E} {t t' : ShapeBicat hY T}
  {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t} {r : CompObj hY sr b c e}
  {or₀ : CompObj hY sor a e t} {ol' : CompObj hY sol d c' t'}
  {r' : CompObj hY sr b c' e'} {or₁ : CompObj hY sor a e' t'}
  (z : TripleObj hY τ l ol r or₀) (z' : TripleObj hY τ l ol' r' or₁)

include z z' in
/-- Whiskering a last 1-morphism twice is whiskering by the composite. -/
def assocLast (m : c ⟶ c') :
    (CompObj.whiskLeft ol ol').obj m ≅
      (CompObj.whiskLeft or₀ or₁).obj ((CompObj.whiskLeft r r').obj m) :=
  (CompObj.comp ol ol').mapIso (Iso.prod (CompObj.idIso l).symm (Iso.refl m)) ≪≫
    (assocIso z z').app (𝟙 a, 𝟙 b, m)

end Last

end TripleObj

end CobordismGeneral.Exchange
