/-
The centre by right half-braidings, written out in the category itself.
-/
import Canon.CategoryTheory.Monoidal.Center.Right

/-!
# Objects and morphisms of the right centre

Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 7.13.1: an object of the centre
is an object `Z` with isomorphisms `γ_X : X ⊗ Z ≅ Z ⊗ X`, natural in `X`, for which one hexagon
commutes, and a morphism is a morphism of `C` that commutes with them.
`CategoryTheory.RightCenter` is written with the monoidal opposite.

## Main statements

* `Checks.RightCenter.exists_halfBraiding_iff`: a family `γ` gives an object of the right centre
  exactly when it is natural and makes the hexagon commute.
* `Checks.RightCenter.exists_hom_iff`: the morphisms of the right centre.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Checks.RightCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphisms `γ_X : X ⊗ Z ≅ Z ⊗ X` are the half-braiding of an object of the right centre
exactly when they are natural in `X` and the hexagon of `X`, `Y` and `Z` commutes. -/
theorem exists_halfBraiding_iff (Z : C) (γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X) :
    (∃ b : HalfBraiding (mop Z), ∀ X : C,
        ((mop ⟨mop Z, b⟩ : RightCenter C).unmop.2.β (mop X)).hom.unmop = (γ X).hom) ↔
      (∀ (X Y : C) (f : X ⟶ Y), f ▷ Z ≫ (γ Y).hom = (γ X).hom ≫ Z ◁ f) ∧
        ∀ X Y : C, X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y =
          (α_ X Y Z).inv ≫ (γ (X ⊗ Y)).hom ≫ (α_ Z X Y).inv := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun X Y f ↦ ?_, fun X Y ↦ ?_⟩
    · rw [← hb, ← hb]
      exact congrArg Quiver.Hom.unmop (b.naturality f.mop)
    · have h : (b.β (mop (X ⊗ Y))).hom.unmop = (α_ X Y Z).hom ≫ X ◁ (b.β (mop Y)).hom.unmop ≫
          (α_ X Z Y).inv ≫ (b.β (mop X)).hom.unmop ▷ Y ≫ (α_ Z X Y).hom :=
        congrArg Quiver.Hom.unmop (b.monoidal (mop Y) (mop X))
      rw [← hb, ← hb, ← hb, h]
      simp
  · rintro ⟨hnat, hhex⟩
    refine ⟨⟨fun X ↦ (γ X.unmop).mop, fun X Y ↦ ?_, fun f ↦ ?_⟩, fun X ↦ rfl⟩
    · have h : (γ (Y.unmop ⊗ X.unmop)).hom = (α_ Y.unmop X.unmop Z).hom ≫
          Y.unmop ◁ (γ X.unmop).hom ≫ (α_ Y.unmop Z X.unmop).inv ≫ (γ Y.unmop).hom ▷ X.unmop ≫
            (α_ Z Y.unmop X.unmop).hom := by simp [reassoc_of% hhex Y.unmop X.unmop]
      exact congrArg Quiver.Hom.mop h
    · exact congrArg Quiver.Hom.mop (hnat _ _ f.unmop)

/-- A morphism of `C` between the underlying objects is one of the right centre exactly when it
commutes with the half-braidings. -/
theorem exists_hom_iff (M N : RightCenter C) (f : M.unmop.1.unmop ⟶ N.unmop.1.unmop) :
    (∃ g : M ⟶ N, g.unmop.f.unmop = f) ↔
      ∀ X : C, X ◁ f ≫ (N.unmop.2.β (mop X)).hom.unmop =
        (M.unmop.2.β (mop X)).hom.unmop ≫ f ▷ X := by
  constructor
  · rintro ⟨g, rfl⟩ X
    exact congrArg Quiver.Hom.unmop (g.unmop.comm (mop X))
  · intro h
    exact ⟨Quiver.Hom.mop ⟨f.mop, fun X ↦ congrArg Quiver.Hom.mop (h X.unmop)⟩, rfl⟩

end Checks.RightCenter
