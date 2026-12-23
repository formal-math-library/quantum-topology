import Canon.HigherCat.MappingSpace
import Canon.HigherCat.MoritaCell
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.BimoduleChains
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ZeroProducts
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects

/-!
# The recursion of the higher Morita category for one tensor product

Between the objects given by two algebras the morphisms of a higher Morita category form a complete
Segal space with a Dwyer–Kan equivalence from the classifying diagram of the infinity-category of
bimodules.  So they form a higher Morita category, with no tensor products, of the bimodules.

## Main results

* `Checks.MoritaMapping.exists_obj_of_isDeltaAlg`
* `Checks.MoritaMapping.isHigherMoritaCategory_mappingSpace`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace hiding core
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {X : NUpleSimplicialSpace.{u} 2}
  {A B : NDelta.{u} 1 ⟶ C}

/-- The space of arrows between two objects given by algebras is a completion of the classifying
diagram of the bimodules, for the uple space of algebras which are composite. -/
theorem exists_isCompletion_of_predUple (h : PredStable p (DeltaAlg.IsComposite p))
    (hp : IsDeltaMonoidal 1 p)
    (hg : ∀ (k : Fin 1) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p B)
    {c : (underlyingSegal 2).obj (predUple h) ⟶ X} (hc : IsCompletion c)
    {a b : ((underlyingSegal 2).obj (predUple h)).Obj}
    (ha : objMap ((underlyingSegalCounit 2).app (predUple h) ≫ predUpleIncl h) a = algObj A)
    (hb : objMap ((underlyingSegalCounit 2).app (predUple h) ≫ predUpleIncl h) b = algObj B) :
    ∃ i : ofSimplicial.obj (classifyingDiagram (bimodules p A B : SSet.{u})) ⟶
      X.mappingSpace (objMap c a) (objMap c b), IsCompletion i := by
  have : SSet.InnerFibration p := hp.isCoCartesianFibration.1
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_homSpace_underlyingSegal (predUple h) a b rfl rfl
    (bimoduleChains h hp hg A B) (fibration_endsAt_predUple h)
    (isPullback_bimoduleChains h hp hg ha hb)
  have hc' : IsCompletion (homSpaceMap c a b) :=
    ⟨hc.1.homSpace a b,
      FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hc.2.1 _ _, hc.2.2.2 a b⟩
  have := quasicategory_bimodules h hp hg hA hB
  exact ⟨φ ≫ homSpaceMap c a b, hc'.levelwise_comp
    (fun K => (isCompleteNFoldSegal_classifyingDiagram _).2.1 K.unop)
    (fun K => hc'.1.kanComplex_level K) hφ⟩

/-- A higher Morita category is a completion of the fold Segal space underlying the uple space of
all composite algebras, and every object of its presentation is one of that space. -/
theorem exists_isCompletion_predUple {n : ℕ} {p : C ⟶ NDelta.{u} n}
    {X : NUpleSimplicialSpace.{u} (n + 1)} (P : MoritaPresentation p X)
    (h : PredStable p (DeltaAlg.IsComposite p)) :
    ∃ c : (underlyingSegal (n + 1)).obj (predUple h) ⟶ X, IsCompletion c ∧
      ∀ a : ((underlyingSegal (n + 1)).obj P.uple).Obj, ∃ a', objMap c a' = objMap P.toCategory a ∧
        objMap ((underlyingSegalCounit (n + 1)).app (predUple h) ≫ predUpleIncl h) a' =
          objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) a := by
  have : ∀ K, Mono (P.toMaps.app K) := fun K => (P.isAlgEmbedding K.unop).1
  have : ∀ K, Mono ((predUpleIncl h).app K) := fun K => inferInstanceAs (Mono (predIncl p _ K.unop))
  obtain ⟨e, he⟩ := exists_iso_comp_eq_of_range_eq P.toMaps (predUpleIncl h) fun K =>
    (P.isAlgEmbedding K.unop).2.trans (range_predIncl_eq K.unop).symm
  let U := underlyingSegal.{u} (n + 1)
  refine ⟨U.map e.inv ≫ P.toCategory, P.isCompletion.levelwise_comp
    (fun K => (P.isCompletion.1.of_iso (U.mapIso e)).kanComplex_level K)
    (fun K => P.isCompletion.1.kanComplex_level K) fun K => isWeakEquivalence_of_isIso _,
    fun a => ⟨objMap (U.map e.hom) a, ?_, ?_⟩⟩
  · have hi : U.map e.hom ≫ U.map e.inv ≫ P.toCategory = P.toCategory := by
      rw [← Category.assoc, ← U.map_comp, e.hom_inv_id, U.map_id, Category.id_comp]
    exact congrArg (fun t => objMap t a) hi
  · have hu : U.map e.hom ≫ (underlyingSegalCounit (n + 1)).app (predUple h) ≫ predUpleIncl h =
        (underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps := by
      rw [← he, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) ((underlyingSegalCounit (n + 1)).naturality e.hom)
    exact congrArg (fun t => objMap t a) hu

/-- The space of arrows between two objects given by algebras is a completion of the classifying
diagram of the bimodules. -/
theorem exists_isCompletion_bimodules (P : MoritaPresentation p X)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p B)
    {a b : ((underlyingSegal 2).obj P.uple).Obj}
    (ha : objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) a = algObj A)
    (hb : objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) b = algObj B) :
    ∃ i : ofSimplicial.obj (classifyingDiagram (bimodules p A B : SSet.{u})) ⟶
      X.mappingSpace (objMap P.toCategory a) (objMap P.toCategory b), IsCompletion i := by
  have h := predStable_isComposite P.isAlgEmbedding
  obtain ⟨c, hc, hP⟩ := exists_isCompletion_predUple P h
  obtain ⟨a', ha', ha''⟩ := hP a
  obtain ⟨b', hb', hb''⟩ := hP b
  rw [← ha', ← hb']
  exact exists_isCompletion_of_predUple h P.isDeltaMonoidal P.hasGoodRelativeTensorProducts hA hB
    hc (ha''.trans ha) (hb''.trans hb)

/-- Every algebra gives an object of the fold Segal space underlying the composite algebras. -/
theorem exists_obj_of_isDeltaAlg (P : MoritaPresentation p X)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) :
    ∃ a : ((underlyingSegal 2).obj P.uple).Obj,
      objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) a = algObj A := by
  obtain ⟨y, hy⟩ := exists_vertex_of_isComposite p P.isAlgEmbedding (zeroIndex 2)
    (NDelta.overProj.{u} (zeroIndex 1) ≫ A)
    (FurtherTheory.isComposite_overProj_zero_comp_of_isDeltaAlg P.isDeltaMonoidal
      P.hasGoodRelativeTensorProducts hA)
  obtain ⟨a, rfl⟩ := objMap_underlyingSegalCounit_surjective 2 P.uple y
  exact ⟨a, hy⟩

/-- **The recursion of the higher Morita category for one tensor product.**  Between the objects
given by two algebras `A` and `B` the morphisms of the higher Morita category of `S` form a higher
Morita category, with no tensor products, of the infinity-category of `A`-`B`-bimodules. -/
theorem isHigherMoritaCategory_mappingSpace (S : SymmetricMonoidalInfinityCategory.{u})
    (P : MoritaPresentation S.deltaProj X) (A B : S.AssociativeAlgebraObject)
    {a b : ((underlyingSegal 2).obj P.uple).Obj}
    (ha : objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) a = algObj A.1)
    (hb : objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) b = algObj B.1)
    (q : (S.bimoduleCategory A B : SSet.{u}) ⟶ NDelta.{u} 0) :
    IsHigherMoritaCategory q (X.mappingSpace (objMap P.toCategory a) (objMap P.toCategory b)) := by
  have : Quasicategory (S.bimoduleCategory A B : SSet.{u}) :=
    quasicategory_bimodules (predStable_isComposite P.isAlgEmbedding) P.isDeltaMonoidal
      P.hasGoodRelativeTensorProducts A.2 B.2
  exact (isHigherMoritaCategory_zero_iff q).2 (exists_isCompletion_bimodules P A.2 B.2 ha hb)

end Checks.MoritaMapping

end
