import Canon.HigherFusion.Condensation.Proofs.Existence.NerveMap
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.HigherFusion.Condensation.Proofs.Restriction.Transport
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent

/-!
# Subfamilies

A map of index sets gives an enriched functor from the category of the subfamily to that of the
family, and so a fully faithful map of the nerves of their underlying categories.  These nerves
are (n+1)-fold Segal spaces.

## Main definitions

* `HigherFusion.Condensation.reindexFunctor P e`: the functor of a map of index sets.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_enrichedNerve_underlying`
* `HigherFusion.Condensation.isFullyFaithful_reindex`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (IsInjectiveFibration IsInjectivelyFibrant MultiSimplicialSpace)

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {ι ι' : Type u} (P : ι → Over B)

/-- The functor from the category of a subfamily. -/
def reindexFunctor (e : ι' → ι) :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (FamilyOver fun i => P (e i)) (FamilyOver P) where
  obj i := e i
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, id_tensorHom_id]
    exact (Category.id_comp _).symm

variable {P} (hP : ∀ i, IsInjectiveFibration (P i).hom) (hB : IsInjectivelyFibrant B)

include hP hB

/-- The underlying morphisms of a family have Kan levels. -/
theorem kanComplex_enrichedHom_underlying (i j : Underlying (n := n) (FamilyOver P))
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((enrichedHom (n := n) i j).obj k) :=
  kanComplex_underlyingSegal_obj n _ (kanComplex_mapsAlongLevels_obj (x := P i) (hP j) hB) k

/-- **The nerve of the underlying category of a family is an (n+1)-fold Segal space.** -/
theorem isNFoldSegal_enrichedNerve_underlying
    (hPS : ∀ i, IsNUpleSegal (n := n + 1) (P i).left) (hBS : IsNUpleSegal (n := n + 1) B) :
    IsNFoldSegal (enrichedNerve (n := n) (Underlying (n := n) (FamilyOver P))) :=
  isNFoldSegal_enrichedNerve (kanComplex_enrichedHom_underlying hP hB) fun i j =>
    isNFoldSegal_underlyingSegal n _ (kanComplex_mapsAlongLevels_obj (x := P i) (hP j) hB)
      (isNUpleSegal_mapsAlongLevels (x := P i) (hP j) hB (hPS j) hBS)

/-- **The nerve of a subfamily is fully faithful in that of the family.** -/
theorem isFullyFaithful_reindex (e : ι' → ι) :
    IsFullyFaithful (enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) P e))) :=
  isFullyFaithful_enrichedNerveMap _
    (kanComplex_enrichedHom_underlying (fun i => hP (e i)) hB)
    (kanComplex_enrichedHom_underlying hP hB) fun i j k => by
      change IsWeakEquivalence (((underlyingSegal n).map (𝟙 _)).app k)
      rw [CategoryTheory.Functor.map_id]
      exact isWeakEquivalence_id _

end HigherFusion.Condensation
