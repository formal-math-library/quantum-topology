import Canon.CategoryTheory.Monoidal.Center.Abelian
import Canon.CategoryTheory.Monoidal.Fusion.CategoryOver
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOver

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

namespace FusionCatOver

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- A fusion category over `E` (Definition 5.10) from the library's fusion category over `E` in
the sense of Drinfeld, Gelaki, Nikshych and Ostrik (`FusionCategoryOverSymmetric k E C`: a central
functor `E → Z(C)`, braided for the braiding of DGNO, whose composite `E → C` is additive and
`k`-linear) whose functor `E ⥤ Z(C)` is full and faithful: the carrier is `C`, `T` is that
central functor. `ofOverSymmetric_additive`, `ofOverSymmetric_linear` keep them;
`toOverSymmetric` asks them back.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
def ofOverSymmetric (C : FusionCat.{w, v, u} k) (F : FusionCategoryOverSymmetric k E C.carrier)
    [F.toFunctor.Full] [F.toFunctor.Faithful] : FusionCatOver.{w, v, u, v₁, u₁} k E where
  toFusionCat := C
  T := F.toCentralFunctor

/-- The composite `E → Z(C) → C` of `ofOverSymmetric C F` is additive (it is the one of `F`).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem ofOverSymmetric_additive (C : FusionCat.{w, v, u} k)
    (F : FusionCategoryOverSymmetric k E C.carrier) [F.toFunctor.Full] [F.toFunctor.Faithful] :
    ((ofOverSymmetric C F).T.toFunctor ⋙ Center.forget (ofOverSymmetric C F).carrier).Additive :=
  F.additive

/-- The composite `E → Z(C) → C` of `ofOverSymmetric C F` is `k`-linear (it is the one of `F`).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem ofOverSymmetric_linear (C : FusionCat.{w, v, u} k)
    (F : FusionCategoryOverSymmetric k E C.carrier) [F.toFunctor.Full] [F.toFunctor.Faithful] :
    ((ofOverSymmetric C F).T.toFunctor ⋙
      Center.forget (ofOverSymmetric C F).carrier).Linear k :=
  F.linear

/-- A fusion category `A` over `E` whose composite `E → Z(A) → A` is additive and `k`-linear, as
the library's `FusionCategoryOverSymmetric k E A`, with the same central functor `T`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
def toOverSymmetric (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k] :
    FusionCategoryOverSymmetric k E A.carrier where
  toCentralFunctor := A.T

/-- If the composite `E → Z(A) → A` is additive, so is `T : E ⥤ Z(A)`: a sum of morphisms of
`Z(A)` is computed in `A`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_additive (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive] : A.T.toFunctor.Additive where
  map_add {_ _ f g} :=
    Center.ext _ _ ((A.T.toFunctor ⋙ Center.forget A.carrier).map_add (f := f) (g := g))

/-- If the composite `E → Z(A) → A` is `k`-linear, so is `T : E ⥤ Z(A)`: a scalar multiple of
a morphism of `Z(A)` is computed in `A`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_linear (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k] :
    letI := A.T_additive
    A.T.toFunctor.Linear k :=
  letI := A.T_additive
  { map_smul := fun f r =>
      Center.ext _ _ (Functor.Linear.map_smul (R := k)
        (F := A.T.toFunctor ⋙ Center.forget A.carrier) f r) }

/-- The embedding `E ⥤ Z_{/E}(A)` is additive when the composite `E → Z(A) → A` is.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem centerOverη_additive (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive] : A.centerOverη.Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (Center.ext _ _ ((A.T.toFunctor ⋙ Center.forget A.carrier).map_add (f := f) (g := g)))

/-- The embedding `E ⥤ Z_{/E}(A)` is `k`-linear when the composite `E → Z(A) → A` is.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem centerOverη_linear (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k] :
    letI := A.centerOverη_additive
    A.centerOverη.Linear k :=
  letI := A.centerOverη_additive
  { map_smul := fun f r => ObjectProperty.hom_ext _
      (Center.ext _ _ (Functor.Linear.map_smul (R := k)
        (F := A.T.toFunctor ⋙ Center.forget A.carrier) f r)) }

/-- The embedding `η : E ↪ Z_{/E}(A)′` of the `/E`-centre, as the library records the embedding
of a braided fusion category over `E`: a `BraidedCategoryOver k E Z_{/E}(A)`, that is the functor
`centerOverη` (the lift of `T`), braided with the tensor structure of `T` for the braiding that
`Z_{/E}(A)` takes from `Z(A)` (`centerOverηBraided`), additive and `k`-linear, with every `η X`
transparent in `Z_{/E}(A)`. Not claimed:
`η` full or faithful (printed, Definition 3.10; no such field, not recorded here), nor
`Z_{/E}(A)` fusion, so this is not yet a `BraidedFusionCatOver k E`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
noncomputable def centerOverBraidedOver (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k] :
    BraidedCategoryOver k E A.CenterOver :=
  letI := A.centerOverη_additive
  { toFunctor := A.centerOverη
    braided := A.centerOverηBraided
    additive := A.centerOverη_additive
    linear := A.centerOverη_linear
    obj_mem_mugerCenter := A.isTransparent_centerOverη_obj }

end FusionCatOver

end CategoryTheory
