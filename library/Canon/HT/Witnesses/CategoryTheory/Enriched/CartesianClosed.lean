import Canon.CategoryTheory.Enriched.CartesianClosed
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe u

open CategoryTheory MonoidalCategory Limits Opposite
open scoped MonoidalClosed

namespace HT.Witnesses.CategoryTheory.Enriched.CartesianClosed

/-- In `Type u` self-enriched, the enriched representable `Type(x, −)` is the corepresentable
`coyoneda.obj (op x)`. -/
def eCoyonedaIsoCoyoneda (x : Type u) :
    eCoyoneda (Type u) x ≅ coyoneda.obj (op x) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
    change eHomWhiskerLeft (Type u) x g ≫ 𝟙 _ = 𝟙 _ ≫ (ihom x).map g
    rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft, Category.comp_id,
      Category.id_comp]

/-- In `Type u` self-enriched, the enriched representable `Type(−, x)` is the representable
`yoneda.obj x`. -/
def eYonedaIsoYoneda (x : Type u) :
    (eHomFunctor (Type u) (Type u)).flip.obj x ≅ yoneda.obj x :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change eHomWhiskerRight (Type u) f.unop x ≫ 𝟙 _ = 𝟙 _ ≫ (yoneda.obj x).map f
    rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight, Category.comp_id,
      Category.id_comp]
    ext g
    rfl

/-- Every limit cone in `Type u` is a conical limit for the self-enrichment. -/
theorem isConicalLimit_of_isLimit {J : Type u} [SmallCategory J] {F : J ⥤ Type u} {c : Cone F}
    (hc : IsLimit c) : c.IsConicalLimit (Type u) where
  isLimit := ⟨hc⟩
  isLimit_eCoyoneda x :=
    ⟨(IsLimit.mapConeEquiv (eCoyonedaIsoCoyoneda x).symm) (isLimitOfPreserves _ hc)⟩

/-- Every colimit cocone in `Type u` is a conical colimit for the self-enrichment. -/
theorem isConicalColimit_of_isColimit {J : Type u} [SmallCategory J] {F : J ⥤ Type u}
    {c : Cocone F} (hc : IsColimit c) : c.IsConicalColimit (Type u) where
  isColimit := ⟨hc⟩
  isLimit_eYoneda x :=
    ⟨(IsLimit.mapConeEquiv (eYonedaIsoYoneda x).symm) (c.isColimitYonedaEquiv hc x)⟩

/-- MODEL (Riehl–Verity, §A.5, Definition A.5.2, with `V = Set` self-enriched): the cartesian
product `Bool × ℕ` with its two projections is a conical product of `Bool` and `ℕ` — the
hom-objects `Type(x, Bool × ℕ) ≅ Type(x, Bool) × Type(x, ℕ)` in `Set`.
Catalogue: ht-def-conical-limit-2. -/
theorem binaryProductCone_bool_nat_isConicalLimit :
    (Types.binaryProductCone Bool ℕ).IsConicalLimit (Type) :=
  isConicalLimit_of_isLimit (Types.binaryProductLimit Bool ℕ)

/-- Example (Riehl–Verity, §A.5, Definition A.5.2, with `V = Set` self-enriched): the disjoint
union `Bool ⊕ ℕ` with its two inclusions is a conical coproduct of `Bool` and `ℕ` — the
hom-objects `Type(Bool ⊕ ℕ, x) ≅ Type(Bool, x) × Type(ℕ, x)` in `Set`.
Catalogue: ht-def-conical-limit-2. -/
theorem binaryCoproductCocone_bool_nat_isConicalColimit :
    (Types.binaryCoproductCocone Bool ℕ).IsConicalColimit (Type) :=
  isConicalColimit_of_isColimit (Types.binaryCoproductColimit Bool ℕ)

end HT.Witnesses.CategoryTheory.Enriched.CartesianClosed

