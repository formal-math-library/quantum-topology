import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.Levels
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.AlgHom

/-!
# Families of algebras as families of sections

A family of chains of maps between algebras of a row is a family of chains of sections of the row,
and both are given by the same map of several variables.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.familyMap`: the map of three variables of a family of chains.
* `ComparisonTheorems.TCPresentation.exists_familyMap_eq_algHom`,
  `ComparisonTheorems.TCPresentation.exists_algHom_eq_familyMap`: the comparison.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open Supplements.AlgFamilies
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

section Families

variable {D V Q L : SSet.{u}} {S : ((ihom D).obj V).Subcomplex}

/-- A family of chains of maps in a part of all maps as a map of three variables. -/
abbrev familyMap (F : L ⟶ (core ((ihom Q).obj (S : SSet.{u})) : SSet.{u})) : (D ⊗ Q) ⊗ L ⟶ V :=
  totalMap (F ≫ (core _).ι ≫ (ihom Q).map S.ι)

/-- A family of chains of maps is determined by its map of three variables. -/
theorem familyMap_injective {F F' : L ⟶ (core ((ihom Q).obj (S : SSet.{u})) : SSet.{u})}
    (h : familyMap F = familyMap F') : F = F' := by
  have : Mono ((core ((ihom Q).obj (S : SSet.{u}))).ι ≫ (ihom Q).map S.ι) := mono_comp _ _
  exact (cancel_mono ((core _).ι ≫ (ihom Q).map S.ι)).1 (totalMap_injective h)

/-- The map of three variables is natural in the index of the family. -/
theorem familyMap_comp {L' : SSet.{u}} (f : L' ⟶ L)
    (F : L ⟶ (core ((ihom Q).obj (S : SSet.{u})) : SSet.{u})) :
    familyMap (f ≫ F) = (D ⊗ Q) ◁ f ≫ familyMap F := by
  rw [familyMap, Category.assoc, totalMap_comp]

end Families

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {L : SSet.{u}}

/-- The map of four variables of a family of chains of maps to a power. -/
theorem familyHom_eq_totalMap {Q : SSet.{u}} {I : Fin n → SimplexCategory}
    {l : Fin m → SimplexCategory}
    (x : L ⟶ (ihom Q).obj ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l))) :
    familyHom (N := NDelta.{u} n) x = totalMap (x ≫ (ihom Q).map (toRow 𝒱 k I l)) := by
  rw [familyHom, totalMap, totalMap, MonoidalClosed.uncurry_natural_right, uncurry_toRow,
    Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalCategory.pentagon_assoc]

/-- The map of four variables of a family of chains of sections. -/
theorem familyHom_sectionsIncl {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory}
    {j : SimplexCategory} (F : L ⟶ (core ((ihom (stdSimplex.{u}.obj j)).obj
      (rowSections π k I l : SSet.{u})) : SSet.{u})) :
    familyHom (N := NDelta.{u} n) (F ≫ sectionsIncl π k I l j) = familyMap F := by
  rw [familyHom_eq_totalMap, sectionsIncl, Category.assoc, Category.assoc, ← Functor.map_comp,
    Category.assoc, ofSections_ι_toRow]

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (hι : IsAlgRowsEmbedding π ι) {K : Fin (n + 1 + m) → SimplexCategory}

/-- The chains of sections at a multi-index. -/
abbrev sectionsLevel (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) : SSet.{u} :=
  core ((ihom (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
    (rowSections π k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) : SSet.{u}))

/-- The chains of sections at a multi-index among all chains of maps to the powers. -/
abbrev sectionsLevelIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    (K : Fin (n + 1 + m) → SimplexCategory) :
    sectionsLevel π (1 : ℕ) K ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K) :=
  sectionsIncl π (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K) ((takeFunctor (n + 1) m).obj K (Fin.last n))

include hι

/-- The chains of sections are the chains of algebras, among all chains of maps to the powers. -/
theorem range_eq_range_sectionsIncl : Subcomplex.range ((ι.app (1 : ℕ)).app (op K)) =
    Subcomplex.range (sectionsLevelIncl π K) :=
  (hι _ K).2.trans ((Subcomplex.range_comp _ _).symm.trans (range_sectionsIncl _ _ _).symm)

/-- Every family of chains of sections is one of chains of algebras. -/
theorem exists_algHom_eq_familyMap (F : L ⟶ sectionsLevel π (1 : ℕ) K) :
    ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K), algHom ι G = familyMap F := by
  have := (hι (1 : ℕ) K).1
  obtain ⟨G, hG⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono ((ι.app (1 : ℕ)).app (op K))
    (F ≫ sectionsLevelIncl π K) (by
      rw [range_eq_range_sectionsIncl hι]
      exact range_comp_le _ _)
  exact ⟨G, (congrArg levelHom hG).trans (familyHom_sectionsIncl F)⟩

/-- Every family of chains of algebras is one of chains of sections. -/
theorem exists_familyMap_eq_algHom (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    ∃ F : L ⟶ sectionsLevel π (1 : ℕ) K, familyMap F = algHom ι G := by
  have : Mono (sectionsLevelIncl π K) := mono_sectionsIncl _ _ _
  obtain ⟨F, hF⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono (sectionsLevelIncl π K)
    (G ≫ (ι.app (1 : ℕ)).app (op K)) (by
      rw [← range_eq_range_sectionsIncl hι]
      exact range_comp_le _ _)
  exact ⟨F, (familyHom_sectionsIncl F).symm.trans (congrArg levelHom hF)⟩

end ComparisonTheorems.TCPresentation
