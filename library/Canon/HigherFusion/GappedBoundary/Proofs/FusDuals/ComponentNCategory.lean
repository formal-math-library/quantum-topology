/-
Unions of components of an n-category.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap

/-!
# Unions of components of an n-category

## Main results

* `HigherFusion.isNCategory_of_componentInclusion`: a complete n-fold Segal space that is a union of
  components of an n-category is an n-category.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)
open HigherFusion.Condensation

namespace HigherFusion

variable {n : ℕ}

/-- A union of components can be cancelled after a truncated map. -/
theorem isTruncatedMap_of_postcomp_componentInclusion :
    ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {b : X ⟶ Y} {i : Y ⟶ Z},
      IsTruncatedMap (b ≫ i) → (∀ K, SSet.KanComplex (Z.obj K)) →
        (∀ K, IsComponentInclusion (i.app K)) → IsTruncatedMap b := by
  intro n
  induction n with
  | zero =>
    intro X Y Z b i h kZ hi T f g hfg
    have := kZ (op (zeroIndex 0))
    refine (hi _).homotopyClass_eq ?_
    simpa only [NatTrans.comp_app, Category.assoc] using h T f g hfg
  | succ n ih =>
    intro X Y Z b i h kZ hi p q
    have h' := h p q
    rw [homSpaceMap_comp b i p q] at h'
    exact ih h' (kanComplex_homSpace_obj kZ _ _)
      (FusionFieldTheory.isComponentInclusion_homSpaceMapOfEq hi rfl rfl)

/-- A complete n-fold Segal space that is a union of components of an n-category is one. -/
theorem isNCategory_of_componentInclusion {X Y : NUpleSimplicialSpace.{u} n} (i : X ⟶ Y)
    (hi : ∀ K, IsComponentInclusion (i.app K)) (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (h : IsNCategory Y) : IsNCategory X := by
  refine (isTruncatedMap_id_iff_isNCategory hX).1
    (isTruncatedMap_of_postcomp_componentInclusion (i := i) ?_ (fun K => hY.2.1 K.unop) hi)
  simpa only [Category.comp_id, Category.id_comp] using
    ((isTruncatedMap_id_iff_isNCategory hY).2 h).precomp i

end HigherFusion
