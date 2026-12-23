import Canon.CobordismSingularities.Proofs.Assembly.Squares

/-!
# The square of the products with other sources

The square of the products into the bordisms with a singular stratum stays cocartesian for a
target when the sources of the products are replaced by equivalent ones, compatibly with the maps
between them.

## Main results

* `CobordismSingularities.Structured.isCocartesianFor_comp_source`: other sources of the products.
-/

open CategoryTheory HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {O O' B A : Diagram N} {t : O ⟶ B} {l : O ⟶ O'} {ι : B ⟶ A} {b : O' ⟶ A}

/-- **Equivalent sources.**  A square of products is cocartesian exactly when the one out of
equivalent sources is, the new products being the composites. -/
theorem isCocartesianFor_comp_source (hC : IsTarget C) {S S' : Diagram N} {l₀ : S ⟶ S'}
    {α : S ⟶ O} {ν : S' ⟶ O'} (hα : IsEquivFor C α) (hν : IsEquivFor C ν)
    (hl : l₀ ≫ ν = α ≫ l) (w : t ≫ ι = l ≫ b) :
    IsCocartesianFor C (α ≫ t) l₀ ι (ν ≫ b) ↔ IsCocartesianFor C t l ι b := by
  refine isCocartesianFor_iff_of_isEquivFor hα (β := 𝟙 B) (δ := 𝟙 A)
    (.of_isLocal (isLocal_of_isIso _) hC) hν (.of_isLocal (isLocal_of_isIso _) hC)
    (Category.comp_id _) hl ?_ (Category.comp_id _) ?_ w
  · rw [Category.id_comp, Category.comp_id]
  · rw [Category.assoc, w, reassoc_of% hl]

end CobordismSingularities.Structured
