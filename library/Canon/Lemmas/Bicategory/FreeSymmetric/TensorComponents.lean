/-
The laws of a tensor homomorphism `M × M ⥤ᵖ M` of bicategories, written on components.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# The laws of a tensor homomorphism, on components

For a homomorphism `T : M × M ⥤ᵖ M`, the laws of a pseudofunctor are stated in Mathlib for
cells of the product bicategory `M × M`. This file restates them for pairs of cells of `M`, in
terms of the tensorator of `T`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M] (T : M × M ⥤ᵖ M) {a b c d a' b' c' d' : M}

/-- The tensor product of two identity 2-cells is an identity. -/
theorem tensorMap₂_id (f : a ⟶ b) (f' : a' ⟶ b') :
    tensorMap₂ T (𝟙 f) (𝟙 f') = 𝟙 (T.map (f ×ₘ f')) :=
  T.map₂_id (a := (a, a')) (b := (b, b')) (f, f')

/-- The tensor product of 2-cells preserves vertical composition. -/
theorem tensorMap₂_comp {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} (η : f ⟶ g) (θ : g ⟶ h)
    (η' : f' ⟶ g') (θ' : g' ⟶ h') :
    tensorMap₂ T (η ≫ θ) (η' ≫ θ') = tensorMap₂ T η η' ≫ tensorMap₂ T θ θ' :=
  T.map₂_comp (a := (a, a')) (b := (b, b')) (f := (f, f')) (g := (g, g')) (h := (h, h'))
    (η, η') (θ, θ')

/-- The tensor product of two left whiskerings, through the tensorator. -/
theorem tensorMap₂_whiskerLeft (f : a ⟶ b) (f' : a' ⟶ b') {g h : b ⟶ c} {g' h' : b' ⟶ c'}
    (η : g ⟶ h) (η' : g' ⟶ h') :
    tensorMap₂ T (f ◁ η) (f' ◁ η') =
      (tensorator T f g f' g').inv ≫ T.map (f ×ₘ f') ◁ tensorMap₂ T η η' ≫
        (tensorator T f h f' h').hom :=
  T.map₂_whisker_left (a := (a, a')) (b := (b, b')) (c := (c, c')) (f, f') (g := (g, g'))
    (h := (h, h')) (η, η')

/-- The tensor product of two right whiskerings, through the tensorator. -/
theorem tensorMap₂_whiskerRight {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (η' : f' ⟶ g')
    (h : b ⟶ c) (h' : b' ⟶ c') :
    tensorMap₂ T (η ▷ h) (η' ▷ h') =
      (tensorator T f h f' h').inv ≫ tensorMap₂ T η η' ▷ T.map (h ×ₘ h') ≫
        (tensorator T g h g' h').hom :=
  T.map₂_whisker_right (a := (a, a')) (b := (b, b')) (c := (c, c')) (f := (f, f'))
    (g := (g, g')) (η, η') (h, h')

/-- The tensor product of two associators, through the tensorator. -/
theorem tensorMap₂_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (f' : a' ⟶ b') (g' : b' ⟶ c')
    (h' : c' ⟶ d') :
    tensorMap₂ T (α_ f g h).hom (α_ f' g' h').hom =
      (tensorator T (f ≫ g) h (f' ≫ g') h').inv ≫
        (tensorator T f g f' g').inv ▷ T.map (h ×ₘ h') ≫
          (α_ (T.map (f ×ₘ f')) (T.map (g ×ₘ g')) (T.map (h ×ₘ h'))).hom ≫
            T.map (f ×ₘ f') ◁ (tensorator T g h g' h').hom ≫
              (tensorator T f (g ≫ h) f' (g' ≫ h')).hom :=
  T.map₂_associator (a := (a, a')) (b := (b, b')) (c := (c, c')) (d := (d, d')) (f, f') (g, g')
    (h, h')

/-- The tensor product of two left unitors, through the tensorator and the unit comparison. -/
theorem tensorMap₂_leftUnitor (f : a ⟶ b) (f' : a' ⟶ b') :
    tensorMap₂ T (λ_ f).hom (λ_ f').hom =
      (tensorator T (𝟙 a) f (𝟙 a') f').inv ≫ (T.mapId (a, a')).hom ▷ T.map (f ×ₘ f') ≫
        (λ_ (T.map (f ×ₘ f'))).hom :=
  T.map₂_left_unitor (a := (a, a')) (b := (b, b')) (f, f')

/-- The tensor product of two right unitors, through the tensorator and the unit comparison. -/
theorem tensorMap₂_rightUnitor (f : a ⟶ b) (f' : a' ⟶ b') :
    tensorMap₂ T (ρ_ f).hom (ρ_ f').hom =
      (tensorator T f (𝟙 b) f' (𝟙 b')).inv ≫ T.map (f ×ₘ f') ◁ (T.mapId (b, b')).hom ≫
        (ρ_ (T.map (f ×ₘ f'))).hom :=
  T.map₂_right_unitor (a := (a, a')) (b := (b, b')) (f, f')

end CategoryTheory.Bicategory
