import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Triangulated

namespace CategoryTheory

open Limits

namespace Pretriangulated

section EndoTriangle

variable {C : Type*} [Category* C] (S : C ⥤ C)

/-- A triangle in a category `C` with respect to an endofunctor `S : C ⥤ C`: three objects
`A, B, D` and three composable morphisms `f : A ⟶ B`, `g : B ⟶ D`, `h : D ⟶ S A`, displayed
`A ⟶ B ⟶ D ⟶ S A`. Nothing else is required: `S` need not be an equivalence, `C` need not have
zero morphisms, and the composites need not vanish. For `S = shiftFunctor C 1` these are exactly
Mathlib's `Triangle C`.
See more: Schwede, *Symmetric spectra*, §2, p. 227 (prose, unnumbered).
Catalogue: ht-def-triangle-in-a-category-with-a-shift-functor. -/
structure EndoTriangle where
  /-- the first object `A` -/
  obj₁ : C
  /-- the second object `B` -/
  obj₂ : C
  /-- the third object `D` -/
  obj₃ : C
  /-- the first morphism `f : A ⟶ B` -/
  mor₁ : obj₁ ⟶ obj₂
  /-- the second morphism `g : B ⟶ D` -/
  mor₂ : obj₂ ⟶ obj₃
  /-- the third morphism `h : D ⟶ S A` -/
  mor₃ : obj₃ ⟶ S.obj obj₁

variable {S}

/-- A morphism from a triangle `(f, g, h)` to a triangle `(f', g', h')` with respect to `S`: a
triple `a, b, c` of morphisms between the corresponding vertices such that the three squares
commute, `f ≫ b = a ≫ f'`, `g ≫ c = b ≫ g'` and `h ≫ S a = c ≫ h'` (the last square closes up
through `S` applied to the first component). An isomorphism of triangles is an isomorphism in
the category `EndoTriangle S`.
See more: Schwede, *Symmetric spectra*, §2, p. 227 (prose, unnumbered).
Catalogue: ht-def-morphism-of-triangles. -/
@[ext]
structure EndoTriangle.Hom (T₁ T₂ : EndoTriangle S) where
  /-- the component `a` on the first vertices -/
  hom₁ : T₁.obj₁ ⟶ T₂.obj₁
  /-- the component `b` on the second vertices -/
  hom₂ : T₁.obj₂ ⟶ T₂.obj₂
  /-- the component `c` on the third vertices -/
  hom₃ : T₁.obj₃ ⟶ T₂.obj₃
  /-- the first square commutes -/
  comm₁ : T₁.mor₁ ≫ hom₂ = hom₁ ≫ T₂.mor₁
  /-- the second square commutes -/
  comm₂ : T₁.mor₂ ≫ hom₃ = hom₂ ≫ T₂.mor₂
  /-- the third square, through `S` applied to the first component, commutes -/
  comm₃ : T₁.mor₃ ≫ S.map hom₁ = hom₃ ≫ T₂.mor₃

/-- Triangles with respect to `S` and their morphisms form a category, with componentwise
identities and composition; its isomorphisms are the isomorphisms of triangles.
See more: Schwede, *Symmetric spectra*, §2, p. 227 (prose, unnumbered).
Catalogue: ht-def-morphism-of-triangles. -/
instance EndoTriangle.category : Category (EndoTriangle S) where
  Hom := EndoTriangle.Hom
  id T :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := 𝟙 _
      comm₁ := by rw [Category.comp_id, Category.id_comp]
      comm₂ := by rw [Category.comp_id, Category.id_comp]
      comm₃ := by rw [S.map_id, Category.comp_id, Category.id_comp] }
  comp f g :=
    { hom₁ := f.hom₁ ≫ g.hom₁
      hom₂ := f.hom₂ ≫ g.hom₂
      hom₃ := f.hom₃ ≫ g.hom₃
      comm₁ := by rw [reassoc_of% f.comm₁, g.comm₁, Category.assoc]
      comm₂ := by rw [reassoc_of% f.comm₂, g.comm₂, Category.assoc]
      comm₃ := by rw [S.map_comp, reassoc_of% f.comm₃, g.comm₃, Category.assoc] }
  id_comp f := EndoTriangle.Hom.ext (Category.id_comp f.hom₁) (Category.id_comp f.hom₂)
    (Category.id_comp f.hom₃)
  comp_id f := EndoTriangle.Hom.ext (Category.comp_id f.hom₁) (Category.comp_id f.hom₂)
    (Category.comp_id f.hom₃)
  assoc f g h := EndoTriangle.Hom.ext (Category.assoc f.hom₁ g.hom₁ h.hom₁)
    (Category.assoc f.hom₂ g.hom₂ h.hom₂) (Category.assoc f.hom₃ g.hom₃ h.hom₃)

end EndoTriangle

section OpShiftUnitIso

variable (C : Type*) [Category* C] [HasShift C ℤ]

open Pretriangulated.Opposite in
/-- The canonical natural isomorphism `ψ_A : A ≅ A⟦-1⟧⟦1⟧`: the unit of Mathlib's opposite
shift equivalence `opShiftFunctorEquivalence C 1`, read in `C`.
See more: Schwede, *Symmetric spectra*, Exercise E.II.5, p. 334.
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
def opShiftUnitIso : 𝟭 C ≅ shiftFunctor C (-1 : ℤ) ⋙ shiftFunctor C (1 : ℤ) :=
  NatIso.ofComponents
    (fun A => ((opShiftFunctorEquivalence C 1).unitIso.app (Opposite.op A)).unop.symm)
    (fun f => congrArg Quiver.Hom.unop
      ((opShiftFunctorEquivalence C 1).unitIso.inv.naturality f.op).symm)

end OpShiftUnitIso

section Distinguished

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- A triangle `(f, g, h)` in a pretriangulated category is *anti-distinguished* if the triangle
`(-f, -g, -h)` is distinguished in the given triangulation. (Negating any odd number of the three
maps gives the same class, and negating an even number gives back the distinguished
triangles.)
See more: Schwede, *Symmetric spectra*, Exercise E.II.4, p. 334.
Catalogue: ht-def-anti-distinguished-triangle. -/
def antiDistinguishedTriangles : Set (Triangle C) :=
  {T | Triangle.mk (-T.mor₁) (-T.mor₂) (-T.mor₃) ∈ distTriang C}

open Pretriangulated.Opposite in
/-- Schwede's *op-distinguished* triangles in `Cᵒᵖ`. A triangle `A ⟶ B ⟶ D ⟶ A⟦1⟧` in `Cᵒᵖ`,
with Mathlib's shift on `Cᵒᵖ` (so `A⟦1⟧` is `op (A.unop⟦-1⟧)`, i.e. `Σ⁻¹ = ⟦-1⟧`), is given in
`C` by `f : B ⟶ A`, `g : D ⟶ B` and `h : A⟦-1⟧ ⟶ D`. It is op-distinguished if the triangle
`A⟦-1⟧ ⟶ D ⟶ B ⟶ A⟦-1⟧⟦1⟧` with maps `h`, `g` and `f ≫ ψ_A` is distinguished in `C`. Here
`ψ : 𝟭 C ≅ ⟦-1⟧ ⋙ ⟦1⟧` is the source's chosen natural isomorphism `ψ_A : A ≅ Σ(Σ⁻¹A)`, taken as
an argument; the documented default is the canonical `opShiftUnitIso C`. The class depends on
`ψ`: no sign is introduced, as in the source, so for the canonical `ψ` this is not Mathlib's
triangulation of `Cᵒᵖ` but that triangulation's anti-distinguished class, while for
`-opShiftUnitIso C` it is Mathlib's triangulation.
See more: Schwede, *Symmetric spectra*, Exercise E.II.5, p. 334.
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
def opDistinguishedTriangles (ψ : 𝟭 C ≅ shiftFunctor C (-1 : ℤ) ⋙ shiftFunctor C (1 : ℤ)) :
    Set (Triangle Cᵒᵖ) :=
  {T | Triangle.mk T.mor₃.unop T.mor₂.unop (T.mor₁.unop ≫ ψ.hom.app T.obj₁.unop) ∈ distTriang C}

end Distinguished

end Pretriangulated

end CategoryTheory
