import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Yoneda

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- The class `{A c ⊠ w}` of the external products of the objects `A c` with the maps of a class
`W`: for every index `c` and every map `w : F ⟶ G` of `W`, the map `𝟙 (A c) ⊠ w` from `A c ⊠ F`
to `A c ⊠ G`, pulled back along `(P, Q) : J ⥤ K × K'`.  The object `A c` is the left factor, over
`K`, and the map `w` is the right factor, over `K'`: at an object `j` of `J` the member is
`A c (P j) ◁ w (Q j)`, a map from `A c (P j) ⊗ F (Q j)` to `A c (P j) ⊗ G (Q j)`.

Here `⊠` is the external product of functors, `(F ⊠ G)(k, k') = F k ⊗ G k'`, and all functors are
covariant: a presheaf on `C` with values in `V` is a functor on `K = Cᵒᵖ`, and its representable
`Y_c` is `coyoneda.obj (op (op c))` for `V = Type` and
`coyoneda.obj (op (op c)) ⋙ Functor.const _` for simplicial sets.

The sets `S_Δ`, `S_Γ`, `S_StCart` of the source are classes of this kind, with `A` the
representables `Y_c` of all factors but one, `W` the maps of the remaining factor (the Segal and
completeness maps of a simplicial direction, the maps `t_{κ,ℓ}` and `τ` of `Γ`, or the maps
`i_{U,V}` of `StCart`), and `(P, Q)` the rearrangement of the factors; `S_Δ` is the union of `d`
of them, one for each simplicial direction.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.1, p. 10; the product `⊠`
is their Definition 2.1.10.
Catalogue: qt-con-external-products-of-objects-with-a-class-of-maps. -/
def MorphismProperty.externalProducts {J K K' V : Type*} [Category* J] [Category* K]
    [Category* K'] [Category* V] [MonoidalCategory V] (P : J ⥤ K) (Q : J ⥤ K') {ι : Type*}
    (A : ι → K ⥤ V) (W : MorphismProperty (K' ⥤ V)) : MorphismProperty (J ⥤ V) :=
  .ofHoms fun p : ι × {f : Arrow (K' ⥤ V) // W f.hom} =>
    (P.prod' Q).whiskerLeft
      ((externalProductBifunctor K K' V).map (Prod.mkHom (𝟙 (A p.1)) p.2.1.hom))

namespace MonoidalCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃ u₄

open Limits Opposite
open scoped ExternalProduct

section Representable

variable {K : Type u₁} {K' : Type u₂} [Category.{v} K] [Category.{v} K']

/-- `Y_c ⊠ Y_b ≅ Y_(c,b)`: the external product, in types, of the functors represented by `c`
and by `b` is the functor represented by the pair `(c, b)`; a pair of maps `(c ⟶ x, b ⟶ y)` is a
map `(c, b) ⟶ (x, y)`.
Width: `V = Type`, covariant representables on `K` and `K'` (the source's presheaves are the
case `K = Cᵒᵖ`, `K' = Dᵒᵖ`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.1.10 (pdf p. 8). -/
@[simps!]
def externalProductCoyonedaIso (c : K) (b : K') :
    coyoneda.obj (op c) ⊠ coyoneda.obj (op b) ≅ coyoneda.obj (op ((c, b) : K × K')) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- `(P, Q)^*(Y_c ⊠ Y_b) ≅ (P, Q)^* Y_(c,b)`: the pull-back along `(P, Q) : J ⥤ K × K'` of the
isomorphism `externalProductCoyonedaIso`. -/
@[simps!]
def pullbackExternalProductCoyonedaIso {J : Type u₃} [Category.{v₃} J] (P : J ⥤ K)
    (Q : J ⥤ K') (c : K) (b : K') :
    P.prod' Q ⋙ coyoneda.obj (op c) ⊠ coyoneda.obj (op b) ≅
      P.prod' Q ⋙ coyoneda.obj (op ((c, b) : K × K')) :=
  Functor.isoWhiskerLeft _ (externalProductCoyonedaIso c b)

/-- `(P, Q)^*(Y_c ⊠ Y_b) ≅ Y_(c,b)` when `P` and `Q` are the two projections of `K × K'`: pulled
back along the projections, the external product of the representables is the representable of
the pair on the product itself. -/
@[simps!]
def projExternalProductCoyonedaIso (c : K) (b : K') :
    (Prod.fst K K').prod' (Prod.snd K K') ⋙ coyoneda.obj (op c) ⊠ coyoneda.obj (op b) ≅
      coyoneda.obj (op ((c, b) : K × K')) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- The levelwise discrete form of `Y_c ⊠ Y_b ≅ Y_(c,b)`, with values in a category of functors
`D ⥤ Type` (for `D = SimplexCategoryᵒᵖ`, simplicial sets): the external product of the constant
functors at the represented sets is the constant functor at the set represented by `(c, b)`.
Width: values in `D ⥤ Type`, the representables made levelwise discrete (constant in `D`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.1.10 (pdf p. 8),
for `V = sSet`. -/
@[simps!]
def externalProductDiscreteCoreprIso (D : Type u₄) [Category.{v₁} D] (c : K) (b : K') :
    (coyoneda.obj (op c) ⋙ Functor.const D) ⊠ (coyoneda.obj (op b) ⋙ Functor.const D) ≅
      coyoneda.obj (op ((c, b) : K × K')) ⋙ Functor.const D :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
    (by intros; rfl)

end Representable

section Cocontinuity

variable {K : Type u₂} {K' : Type u₃} {V : Type u₄} [Category.{v₂} K] [Category.{v₃} K']
  [Category.{v} V] [MonoidalCategory V] (L : Type v) [Category.{v} L]

/-- Cocontinuity in the second variable: for `V` closed with colimits of shape `L`, the functor
`F ↦ F₁ ⊠ F` preserves colimits of shape `L`. -/
theorem preservesColimitsOfShape_externalProduct_right [MonoidalClosed V]
    [HasColimitsOfShape L V] (F₁ : K ⥤ V) :
    PreservesColimitsOfShape L (Prod.sectR F₁ (K' ⥤ V) ⋙ externalProductBifunctor K K' V) := by
  refine preservesColimitsOfShape_of_evaluation _ L fun ⟨k₁, k₂⟩ => ?_
  have e : (evaluation K' V).obj k₂ ⋙ tensorLeft (F₁.obj k₁) ≅
      (Prod.sectR F₁ (K' ⥤ V) ⋙ externalProductBifunctor K K' V) ⋙ (evaluation _ V).obj (k₁, k₂) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      dsimp
      simp [externalProductBifunctor, externalProductBifunctorCurried, Functor.uncurry,
        Functor.postcompose₂, Functor.whiskeringLeft₂, curriedTensor, Prod.sectR])
  exact preservesColimitsOfShape_of_natIso e

/-- Cocontinuity in the first variable: for `V` braided and closed with colimits of shape `L`,
the functor `F ↦ F ⊠ F₂` preserves colimits of shape `L`. -/
theorem preservesColimitsOfShape_externalProduct_left [MonoidalClosed V] [BraidedCategory V]
    [HasColimitsOfShape L V] (F₂ : K' ⥤ V) :
    PreservesColimitsOfShape L (Prod.sectL (K ⥤ V) F₂ ⋙ externalProductBifunctor K K' V) := by
  refine preservesColimitsOfShape_of_evaluation _ L fun ⟨k₁, k₂⟩ => ?_
  have : PreservesColimitsOfShape L (tensorRight (F₂.obj k₂)) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (F₂.obj k₂))
  have e : (evaluation K V).obj k₁ ⋙ tensorRight (F₂.obj k₂) ≅
      (Prod.sectL (K ⥤ V) F₂ ⋙ externalProductBifunctor K K' V) ⋙ (evaluation _ V).obj (k₁, k₂) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      dsimp
      simp [externalProductBifunctor, externalProductBifunctorCurried, Functor.uncurry,
        Functor.postcompose₂, Functor.whiskeringLeft₂, curriedTensor, Prod.sectL])
  exact preservesColimitsOfShape_of_natIso e

end Cocontinuity

end MonoidalCategory

end CategoryTheory
