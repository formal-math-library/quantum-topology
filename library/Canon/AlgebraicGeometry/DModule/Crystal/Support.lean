import Canon.AlgebraicGeometry.DModule.Crystal
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- The open complement `U = X \ i(Y)` of a closed immersion `i : Y ↪ X` (BD's `U := X \ Y`,
with `j : U ↪ X` its inclusion `U.ι`).
See more: beilinson-drinfeld-hitchin, §7.10, unnumbered (introducing Lemma 7.10.11).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
def Hom.complementOpens (i : Y ⟶ X) [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

variable [IsLocallyNoetherian X] {sh : CommRingCat.UpperShriek.{u}} {k : CommRingCat.{u}}
  {π : X ⟶ Spec k}

variable (sh π) in
/-- The `!`-restriction `j^! : M_D(X) → M_D(U)` to the open complement `U = X \ Y` of a closed
immersion `i : Y ↪ X`, `U` over `Spec k` through `X`.
See more: beilinson-drinfeld-hitchin, §7.10, unnumbered (introducing Lemma 7.10.11).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
def DCrystal.restrictComplement (i : Y ⟶ X) [IsClosedImmersion i] :
    DCrystal sh X π ⥤ DCrystal sh i.complementOpens.toScheme (i.complementOpens.ι ≫ π) :=
  DCrystal.restrict i.complementOpens.ι rfl

variable (sh π) in
/-- A D-crystal `M` on `X` is supported on the closed subscheme `i : Y ↪ X` if `j^! M = 0` for
the complementary open `j : U ↪ X`: `(j^! M)_Ŝ = 0` for every `(S, Ŝ)` of `U_cr`.
See more: beilinson-drinfeld-hitchin, §7.10, unnumbered (introducing Lemma 7.10.11).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
def DCrystal.isSupportedOn (i : Y ⟶ X) [IsClosedImmersion i] : ObjectProperty (DCrystal sh X π) :=
  fun M => ∀ T : i.complementOpens.toScheme.Crystalline (i.complementOpens.ι ≫ π),
    Limits.IsZero (((DCrystal.restrictComplement sh π i).obj M).obj T)

variable (sh π) in
/-- BD's `M_D(X)_Y`: the full subcategory of `M_D(X)` of D-crystals supported on the closed
subscheme `i : Y ↪ X` (its inclusion into `M_D(X)` is `ObjectProperty.ι`).
See more: beilinson-drinfeld-hitchin, §7.10, unnumbered (introducing Lemma 7.10.11).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
abbrev DCrystal.SupportedOn (i : Y ⟶ X) [IsClosedImmersion i] : Type (u + 1) :=
  (DCrystal.isSupportedOn sh π i).FullSubcategory

end AlgebraicGeometry.Scheme
