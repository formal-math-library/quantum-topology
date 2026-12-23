import Canon.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Triangulated.Functor

universe v u

namespace CategoryTheory

open Limits DirectSum

namespace Pretriangulated

section Exact

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- A functor `F : C ⥤ D` between (pre)triangulated categories together with a natural
isomorphism `τ : F ∘ Σ ≅ Σ ∘ F` form an *exact pair* if for every distinguished triangle
`A ⟶ B ⟶ D ⟶ A⟦1⟧` with maps `f, g, h` the triangle `F A ⟶ F B ⟶ F D ⟶ (F A)⟦1⟧` with maps
`F f`, `F g` and `F h ≫ τ_A` is distinguished. No sign is introduced. For
`τ = F.commShiftIso 1` this is Mathlib's `F.IsTriangulated`.
See more: Schwede, *Symmetric spectra*, Chapter II, Definition 3.13.
Catalogue: ht-def-exact-functor-3. -/
def IsExactPair (F : C ⥤ D) (τ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ)) :
    Prop :=
  ∀ T ∈ distTriang C,
    Triangle.mk (F.map T.mor₁) (F.map T.mor₂) (F.map T.mor₃ ≫ τ.hom.app T.obj₁) ∈ distTriang D

variable (C D) in
/-- An *exact functor* (triangulated functor) between (pre)triangulated categories: a functor
`F` together with a natural isomorphism `τ : F ∘ Σ ≅ Σ ∘ F` forming an exact pair. Exactness is
structure, not a property of `F`: the isomorphism `τ` is part of the data.
See more: Schwede, *Symmetric spectra*, Chapter II, Definition 3.13.
Catalogue: ht-def-exact-functor-3. -/
structure TriangulatedFunctor where
  /-- the underlying functor `F` -/
  functor : C ⥤ D
  /-- the isomorphism `τ : F ∘ Σ ≅ Σ ∘ F` -/
  commShiftIso : shiftFunctor C (1 : ℤ) ⋙ functor ≅ functor ⋙ shiftFunctor D (1 : ℤ)
  /-- `F` maps distinguished triangles to distinguished triangles through `τ` -/
  isExactPair : IsExactPair functor commShiftIso

/-- A contravariant functor `F : Cᵒᵖ ⥤ D` together with a natural isomorphism
`ψ_A : F A ≅ Σ F (Σ A)` form a *contravariant exact pair* if for every distinguished triangle
`A ⟶ B ⟶ D ⟶ A⟦1⟧` with maps `f, g, h` the triangle
`F (A⟦1⟧) ⟶ F D ⟶ F B ⟶ (F (A⟦1⟧))⟦1⟧` with maps `F h`, `F g` and `F f ≫ ψ_A` is
distinguished. No sign is introduced; for `D = Cᵒᵖ` with Mathlib's opposite triangulation the
identity is such a pair for `ψ` the negative of the canonical isomorphism.
See more: Schwede, *Symmetric spectra*, Chapter II, p. 247 (prose, unnumbered).
Catalogue: ht-def-contravariant-exact-functor. -/
def IsContravariantExactPair (F : Cᵒᵖ ⥤ D)
    (ψ : F ≅ (shiftFunctor C (1 : ℤ)).op ⋙ F ⋙ shiftFunctor D (1 : ℤ)) : Prop :=
  ∀ T ∈ distTriang C,
    Triangle.mk (F.map T.mor₃.op) (F.map T.mor₂.op)
      (F.map T.mor₁.op ≫ ψ.hom.app (Opposite.op T.obj₁)) ∈ distTriang D

variable (C D) in
/-- A *contravariant exact functor* from `C` to `D`: a functor `F : Cᵒᵖ ⥤ D` together with a
natural isomorphism `ψ_A : F A ≅ Σ F (Σ A)` forming a contravariant exact pair; `ψ` is data.
See more: Schwede, *Symmetric spectra*, Chapter II, p. 247 (prose, unnumbered).
Catalogue: ht-def-contravariant-exact-functor. -/
structure ContravariantTriangulatedFunctor where
  /-- the underlying contravariant functor `F` -/
  functor : Cᵒᵖ ⥤ D
  /-- the isomorphism `ψ_A : F A ≅ Σ F (Σ A)` -/
  shiftIso : functor ≅ (shiftFunctor C (1 : ℤ)).op ⋙ functor ⋙ shiftFunctor D (1 : ℤ)
  /-- `F` maps distinguished triangles to distinguished triangles through `ψ` -/
  isContravariantExactPair : IsContravariantExactPair functor shiftIso

end Exact

end Pretriangulated

section Generators

variable {C : Type u} [Category.{v} C]

/-- A class `P` of objects of a category with a `ℤ`-shift is a class of *weak generators* if an
object `X` such that every morphism `G⟦k⟧ ⟶ X`, for `G` in `P` and `k : ℤ`, is zero is a zero
object. Shifts of all integer degrees, positive and negative, are tested.
See more: Schwede, *Global homotopy theory*, Definition 4.4.2.
See more: Schwede, *Symmetric spectra*, Chapter II, Definition 5.1.
Catalogue: ht-def-weak-generator. -/
def ObjectProperty.IsWeakGenerator [HasZeroMorphisms C] [HasShift C ℤ]
    (P : ObjectProperty C) : Prop :=
  ∀ X : C, (∀ G : C, P G → ∀ (k : ℤ) (f : G⟦k⟧ ⟶ X), f = 0) → IsZero X

variable (C) in
/-- A (pre)triangulated category is compactly generated if it has all coproducts indexed by
`v`-small types and a `v`-small class `P` of weak generators consisting of compact objects.
Here compact means that for `X` in `P` and every family `Y : ι → C`, the canonical map
`⨁ᵢ (X ⟶ Y i) → (X ⟶ ∐ Y)`, `(gᵢ) ↦ ∑ gᵢ ≫ ιᵢ`, is bijective.
See more: Schwede, *Symmetric spectra*, Chapter II, Definition 5.18.
See more: Schwede, *Global homotopy theory*, Definition 4.4.2.
Catalogue: ht-def-compactly-generated-triangulated-category. -/
class Pretriangulated.IsCompactlyGenerated [Preadditive C] [HasShift C ℤ] : Prop where
  /-- `C` has all (infinite) sums -/
  hasCoproducts : HasCoproducts.{v} C
  /-- a small class of compact weak generators -/
  exists_compact_weakGenerator : ∃ P : ObjectProperty C, ObjectProperty.Small.{v} P ∧
    P.IsWeakGenerator ∧ ∀ X : C, P X → ∀ (ι : Type v) [DecidableEq ι] (Y : ι → C)
      [HasCoproduct Y], Function.Bijective
        (toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i) : (⨁ i, (X ⟶ Y i)) →+ _)

end Generators

end CategoryTheory
