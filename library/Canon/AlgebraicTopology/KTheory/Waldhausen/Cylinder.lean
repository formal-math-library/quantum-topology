import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

universe v u v' u'

open CategoryTheory Limits

namespace HomotopicalAlgebra

/-- The restriction of a cylinder functor of a Waldhausen category to identity arrows: an
endofunctor `I` with natural inclusions `i₁, i₂ : X ⟶ IX` and a natural collapse `p : IX ⟶ X`
such that `p ∘ i₁ = p ∘ i₂ = 1_X`. This is the datum from which EKMM build cylinder objects.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-def-generalized-cylinder-object. -/
structure CylinderData (C : Type u) [Category.{v} C] where
  /-- the cylinder endofunctor `I` -/
  I : C ⥤ C
  /-- the first canonical inclusion `i₁ : X ⟶ IX` -/
  i₁ : 𝟭 C ⟶ I
  /-- the second canonical inclusion `i₂ : X ⟶ IX` -/
  i₂ : 𝟭 C ⟶ I
  /-- the collapse map `p : IX ⟶ X` -/
  p : I ⟶ 𝟭 C
  i₁_p : ∀ X : C, i₁.app X ≫ p.app X = 𝟙 X
  i₂_p : ∀ X : C, i₂.app X ≫ p.app X = 𝟙 X

namespace CylinderData

variable {C : Type u} [Category.{v} C] (c : CylinderData C)

/-- A generalized cylinder object of `X`: a precylinder `(W, j₁, j₂, q)` of `X` that is
(isomorphic to) a cylinder object `(IX, i₁, i₂, p)` or `(IX, i₂, i₁, p)`, or is glued from two
generalized cylinder objects `P`, `P'` as the pushout of `j₂ : X ⟶ P` and `j₁ : X ⟶ P'`, with
`j₁` from `P`, `j₂` from `P'`, and `q` the gluing of the two collapse maps. Iterating gives
the pushout, over alternate face maps, of a finite nonempty sequence of cylinder objects.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-def-generalized-cylinder-object. -/
inductive IsGeneralizedCylinder {X : C} : Precylinder X → Prop
  /-- a cylinder object `(IX, i₁, i₂, p)`, up to isomorphism -/
  | cylinder {P : Precylinder X} (e : c.I.obj X ≅ P.I) (h₀ : c.i₁.app X ≫ e.hom = P.i₀)
      (h₁ : c.i₂.app X ≫ e.hom = P.i₁) (hπ : e.hom ≫ P.π = c.p.app X) : IsGeneralizedCylinder P
  /-- a cylinder object with the inclusions in the order `(i₂, i₁)`, up to isomorphism -/
  | cylinderSymm {P : Precylinder X} (e : c.I.obj X ≅ P.I) (h₀ : c.i₂.app X ≫ e.hom = P.i₀)
      (h₁ : c.i₁.app X ≫ e.hom = P.i₁) (hπ : e.hom ≫ P.π = c.p.app X) : IsGeneralizedCylinder P
  /-- the pushout of two generalized cylinder objects along the second end of the first and the
  first end of the second -/
  | glue {P P' Q : Precylinder X} (h : IsGeneralizedCylinder P) (h' : IsGeneralizedCylinder P')
      {inl : P.I ⟶ Q.I} {inr : P'.I ⟶ Q.I} (po : IsPushout P.i₁ P'.i₀ inl inr)
      (h₀ : P.i₀ ≫ inl = Q.i₀) (h₁ : P'.i₁ ≫ inr = Q.i₁) (hl : inl ≫ Q.π = P.π)
      (hr : inr ≫ Q.π = P'.π) : IsGeneralizedCylinder Q

/-- Two maps `f₁, f₂ : X ⟶ Y` are homotopic if there are a generalized cylinder object
`(W, j₁, j₂, q)` of `X` and a map `φ : W ⟶ Y` with `φ ∘ j₁ = f₁` and `φ ∘ j₂ = f₂`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-def-homotopy-of-morphisms-in-a-waldhausen-category. -/
def Homotopic {X Y : C} (f₁ f₂ : X ⟶ Y) : Prop :=
  ∃ P : Precylinder X, c.IsGeneralizedCylinder P ∧ ∃ φ : P.I ⟶ Y, P.i₀ ≫ φ = f₁ ∧ P.i₁ ≫ φ = f₂

/-- A functor `F` preserving cylinder objects: a natural isomorphism
`α : F ∘ I ≅ I' ∘ F` with `α ∘ F(iₖ) = i'ₖ` for `k = 1, 2` and `p' ∘ α = F(p)`. EKMM ask `F`
to be exact between Waldhausen categories; exactness is a separate hypothesis, not imposed here.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-functor-preserving-cylinder-objects. -/
structure PreservesCylinders {D : Type u'} [Category.{v'} D] (c' : CylinderData D) (F : C ⥤ D)
    where
  /-- the comparison `α : F(IX) ≅ I'(FX)` -/
  α : c.I ⋙ F ≅ F ⋙ c'.I
  i₁_α : ∀ X : C, F.map (c.i₁.app X) ≫ α.hom.app X = c'.i₁.app (F.obj X)
  i₂_α : ∀ X : C, F.map (c.i₂.app X) ≫ α.hom.app X = c'.i₂.app (F.obj X)
  α_p : ∀ X : C, α.hom.app X ≫ c'.p.app (F.obj X) = F.map (c.p.app X)

end CylinderData

end HomotopicalAlgebra
