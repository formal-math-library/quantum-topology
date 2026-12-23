import Canon.CategoryTheory.Dagger.Monoidal
import Canon.CategoryTheory.Monoidal.Traced.Iteration
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

namespace CategoryTheory

open Limits

universe v u

variable (C : Type u) [Category.{v} C] [DaggerCategory C] [HasZeroMorphisms C]

/-- A *dagger biproduct category* structure on a dagger category: a chosen zero object and, for
every pair of objects, a chosen biproduct `X ⊕ Y` (projections `π₁, π₂`, injections `ι₁, ι₂`)
such that `π₁† = ι₁` and `π₂† = ι₂`.
See more: Selinger, A survey of graphical languages for monoidal categories, §7.6, unnumbered
definition (p. 56).
Catalogue: qt-def-dagger-biproduct-category. -/
structure DaggerBiproducts where
  /-- The chosen zero object, the nullary biproduct. -/
  zero : C
  /-- The chosen zero object is a zero object. -/
  isZero_zero : IsZero zero
  /-- The chosen biproduct `X ⊕ Y` with its projections and injections. -/
  biprod : ∀ X Y : C, BinaryBiproductData X Y
  /-- `π₁† = ι₁`. -/
  dagger_fst : ∀ X Y : C, (biprod X Y).bicone.fst† = (biprod X Y).bicone.inl
  /-- `π₂† = ι₂`. -/
  dagger_snd : ∀ X Y : C, (biprod X Y).bicone.snd† = (biprod X Y).bicone.inr

variable {C}

namespace DaggerBiproducts

variable (D : DaggerBiproducts C)

/-- The comparison isomorphism `X ⊕ Y ≅ X ⨿ Y` between the chosen biproduct of `D` and
Mathlib's chosen coproduct: the unique map commuting with the two injections.
See more: Selinger, A survey of graphical languages for monoidal categories, §7.6, p. 57, prose,
unnumbered.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
noncomputable def isoCoprod (X Y : C) [HasBinaryCoproduct X Y] :
    (D.biprod X Y).bicone.pt ≅ X ⨿ Y :=
  (D.biprod X Y).isBilimit.isColimit.coconePointUniqueUpToIso (colimit.isColimit (pair X Y))

/-- The trace of a coproduct trace `T`, transported to the chosen biproducts of `D`: for
`g : A ⊕ U ⟶ B ⊕ U`, `Tr^U g = T.trace (e_{A,U}⁻¹ ≫ g ≫ e_{B,U})` with `e = isoCoprod`.
See more: Selinger, A survey of graphical languages for monoidal categories, §7.6, p. 57, prose,
unnumbered.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
noncomputable def biprodTrace [HasFiniteCoproducts C] (T : CoproductTrace C) {A B U : C}
    (g : (D.biprod A U).bicone.pt ⟶ (D.biprod B U).bicone.pt) : A ⟶ B :=
  T.trace ((D.isoCoprod A U).inv ≫ g ≫ (D.isoCoprod B U).hom)

end DaggerBiproducts

variable (C) in
/-- A *dagger traced biproduct category* structure: a dagger biproduct category whose biproduct
monoidal structure carries a (symmetric) trace that is a dagger trace, `(Tr^U g)† = Tr^U (g†)`
for every `g : A ⊕ U ⟶ B ⊕ U` on the chosen dagger biproducts. The trace is a `CoproductTrace`
(a traced biproduct category), transported to the chosen biproducts by `biprodTrace`.
See more: Selinger, A survey of graphical languages for monoidal categories, §7.6, p. 57, prose,
unnumbered.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
structure DaggerTracedBiproducts [HasFiniteCoproducts C] where
  /-- The dagger biproduct structure. -/
  toDaggerBiproducts : DaggerBiproducts C
  /-- The trace, on Mathlib's coproducts. -/
  toCoproductTrace : CoproductTrace C
  /-- The dagger trace axiom (7.4) on the chosen dagger biproducts. -/
  dagger_biprodTrace : ∀ {A B U : C}
    (g : (toDaggerBiproducts.biprod A U).bicone.pt ⟶ (toDaggerBiproducts.biprod B U).bicone.pt),
    (toDaggerBiproducts.biprodTrace toCoproductTrace g)† =
      toDaggerBiproducts.biprodTrace toCoproductTrace g†

end CategoryTheory
