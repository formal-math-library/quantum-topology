import Canon.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

universe w v u

open CategoryTheory Limits

namespace DerivedCategory.Minus

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The functor `singleFunctor C n` sending an object `X` to the complex which is `X` in degree
`n` and zero in every other degree, viewed in the bounded-above derived category. For `n = 0`
this is the embedding `D : M(U_θ) → D^-(U_θ)` of modules as complexes concentrated in degree `0`
(here for an arbitrary abelian category, an informal consequence, proved as
`singleFunctor_zero_embedding`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 38, prose
before Cor. 1.9.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0. -/
noncomputable def singleFunctor (n : ℤ) : C ⥤ Minus C :=
  TStructure.t.minus.lift (DerivedCategory.singleFunctor C n) (fun _ ↦ ⟨n, inferInstance⟩)

end DerivedCategory.Minus

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- A category is Artinian if every object `X` satisfies the descending chain condition on
subobjects: every descending chain in `Subobject X` stabilises. No smallness is required
(unlike Mathlib's `CategoryTheory.Artinian`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
class IsArtinianCategory : Prop where
  /-- Every object is Artinian. -/
  isArtinianObject (X : C) : IsArtinianObject X

/-- A category is Noetherian if every object `X` satisfies the ascending chain condition on
subobjects: every ascending chain in `Subobject X` stabilises. No smallness is required
(unlike Mathlib's `CategoryTheory.Noetherian`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
class IsNoetherianCategory : Prop where
  /-- Every object is Noetherian. -/
  isNoetherianObject (X : C) : IsNoetherianObject X

attribute [instance] IsArtinianCategory.isArtinianObject IsNoetherianCategory.isNoetherianObject

end CategoryTheory
