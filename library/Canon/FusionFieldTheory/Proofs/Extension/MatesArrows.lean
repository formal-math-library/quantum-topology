/-
Transposing between named images of the objects of an adjunction.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates between named images

Let a pseudofunctor be given and an adjunction `l ⊣ r` in its source. Transposing along the
adjunction goes to transposing along its image, read between named images of the objects.

* `FusionFieldTheory.Extension.homImage`: the functor on 1-morphisms between named images.
* `FusionFieldTheory.Extension.transposeImage`, `homImage_map_homEquiv₂`: transposing between
  images.
* `FusionFieldTheory.Extension.unit_pasting_eq`: pastings with units.
-/

open CategoryTheory Bicategory

namespace FusionFieldTheory

namespace Extension

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u'} [Bicategory.{w', v'} D]
  (F : Pseudofunctor B D) {a b c : B} {a₀ b₀ c₀ : D}

/-- The functor of a pseudofunctor on 1-morphisms, between named images of the objects. -/
def homImage (ha : F.obj a = a₀) (hb : F.obj b = b₀) : (a ⟶ b) ⥤ (a₀ ⟶ b₀) := by
  subst ha hb
  exact F.mapFunctor a b

variable (ha : F.obj a = a₀) (hb : F.obj b = b₀) (hc : F.obj c = c₀)

/-- The image of a composite, between named images of the objects. -/
def homImageComp (g : a ⟶ b) (f : b ⟶ c) :
    (homImage F ha hc).obj (g ≫ f) ≅ (homImage F ha hb).obj g ≫ (homImage F hb hc).obj f := by
  subst ha hb hc
  exact F.mapComp g f

/-- The image of an identity, between named images of the objects. -/
def homImageId : (homImage F ha ha).obj (𝟙 a) ≅ 𝟙 a₀ := by
  subst ha
  exact F.mapId a

variable {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c}

/-- The image of an adjunction, between named images of the objects. -/
def homImageAdjunction : (homImage F hb hc).obj l ⊣ (homImage F hc hb).obj r := by
  subst hb hc
  exact F.mapAdjunction adj

/-- Transposing along the image of an adjunction, between images of 1-morphisms. -/
def transposeImage : ((homImage F ha hc).obj (g ≫ l) ⟶ (homImage F ha hc).obj h) ≃
    ((homImage F ha hb).obj g ⟶ (homImage F ha hb).obj (h ≫ r)) :=
  ((homImageComp F ha hb hc g l).homCongr (Iso.refl _)).trans
    ((homImageAdjunction F hb hc adj).homEquiv₂.trans
      ((Iso.refl _).homCongr (homImageComp F ha hc hb h r).symm))

/-- Transposes between images, written out. -/
theorem transposeImage_apply (p : (homImage F ha hc).obj (g ≫ l) ⟶ (homImage F ha hc).obj h) :
    transposeImage F ha hb hc adj p =
      (homImageAdjunction F hb hc adj).homEquiv₂ ((homImageComp F ha hb hc g l).inv ≫ p) ≫
        (homImageComp F ha hc hb h r).inv := by
  simp [transposeImage]

/-- The image of a transpose is the transpose of the image. -/
theorem homImage_map_homEquiv₂ (θ : g ≫ l ⟶ h) :
    (homImage F ha hb).map (adj.homEquiv₂ θ) =
      transposeImage F ha hb hc adj ((homImage F ha hc).map θ) := by
  rw [transposeImage_apply]
  subst ha hb hc
  show F.map₂ (adj.homEquiv₂ θ) = (F.mapAdjunction adj).homEquiv₂
    ((F.mapComp g l).inv ≫ F.map₂ θ) ≫ (F.mapComp h r).inv
  simp [Adjunction.homEquiv₂_apply, F.map₂_iso_inv]

/-- The transpose of the cell closing `(h ≫ r) ≫ l` by the counit is the identity. -/
theorem homEquiv₂_counit :
    adj.homEquiv₂ ((α_ h r l).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom) = 𝟙 (h ≫ r) :=
  adj.homEquiv₂.eq_symm_apply.1 (by simp [Adjunction.homEquiv₂_symm_apply])

/-- Closing by the unit and pasting is transposing the first cell, after the right unitor. -/
theorem unit_pasting_eq {f : a ⟶ b} {k : a ⟶ c} {k' : a ⟶ b} (φ : f ≫ l ⟶ k)
    (ψ : k ≫ r ⟶ k') :
    f ◁ adj.unit ≫ (α_ f l r).inv ≫ φ ▷ r ≫ ψ = (ρ_ f).hom ≫ adj.homEquiv₂ φ ≫ ψ := by
  simp [Adjunction.homEquiv₂_apply]

end Extension

end FusionFieldTheory
