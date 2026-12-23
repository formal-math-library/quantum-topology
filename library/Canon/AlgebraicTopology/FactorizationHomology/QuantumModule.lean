import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.CategoryTheory.Monoidal.Frobenius

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory MonObj ComonObj

namespace Pr

variable {k : Type w} [CommRing k]

/-- A Kelly–Deligne tensor product `C ⊠ D` of locally finitely presentable `C D : Pr k` (Cooke's
`LFP_k`): a locally finitely presentable `pt` with a functor `ι : C ⥤ D ⥤ pt` (the bilinear
`S : C × D → C ⊠ D`), `k`-linear and cocontinuous in each variable, such that for every locally
finitely presentable `E` precomposition with `ι` is an equivalence of categories
`Cocont(C ⊠ D, E) ≃ Cocont(C, D; E)`, all natural transformations included: `precomp ι E` is full
and faithful, and every functor linear and cocontinuous in each variable is isomorphic to some
`ι ⋙ F`. Unlike `DeligneKellyTensor`, `E` ranges over `LFP_k` only and the equivalence is one of
hom-categories, not of their cores. The product `pt` and every test category `E` are taken in the
same universes as `C` and `D`. The structure is data: it records one chosen `pt` and `ι`, and no
uniqueness statement is declared here. The print's `S ∈ Cocont(A, B; C)` is read with target
`C ⊠ D`; `Cocont(C ⊠ D, E)` is taken `k`-linear where the print says only cocontinuous; the
printed `≅ Cocont(A, Cocont(B, C))` is currying, no field; `k` is any commutative ring.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.7.
Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
structure KellyDeligneTensor (C D : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} C]
    [IsLocallyFinitelyPresentable.{v} D] where
  /-- The tensor product `C ⊠ D`. -/
  pt : Pr.{w, v, u} k
  [isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{v} pt]
  /-- The universal bilinear functor `S : C × D → C ⊠ D`, curried. -/
  ι : C ⥤ D ⥤ pt
  isBilinearCocontinuous : IsBilinearCocontinuous k ι
  full (E : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} E] : (precomp ι E).Full
  faithful (E : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} E] : (precomp ι E).Faithful
  exists_iso (E : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} E] (G : C ⥤ D ⥤ E)
    (_ : IsBilinearCocontinuous k G) : ∃ F : pt ⟶ E, Nonempty ((precomp ι E).obj F ≅ G)

attribute [instance] KellyDeligneTensor.isLocallyFinitelyPresentable

end Pr

section Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A Frobenius object `X` of a symmetric monoidal category is an S¹-equivariant symmetric
Frobenius object if its counit `ε` factors as `π ≫ λ` through the cyclic bar construction
`X_c ⊗_{X ⊗ Xʳᵉᵛ} X_e`, the coequalizer `π` of `μ` and `β ≫ μ` (which must exist), by a trace
`λ` equivariant for the circle action. In a 1-category the circle acts on the cyclic bar
construction through `π₀(S¹)`, trivially, so equivariance imposes no further condition.

See more: Lurie, Higher Algebra, Remark 4.6.5.9.
Catalogue: qt-def-s-equivariant-symmetric-frobenius-algebra-variant-notion. -/
def IsCircleEquivariantSymmetricFrobeniusObj (X : C) [FrobeniusObj X] : Prop :=
  ∃ (c : Cofork μ[X] ((β_ X X).hom ≫ μ[X])) (_ : IsColimit c) (t : c.pt ⟶ 𝟙_ C),
    c.π ≫ t = ε[X]

end Frobenius

end CategoryTheory
