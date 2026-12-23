import Canon.HigherCat.HigherMorita
import Canon.HigherCat.MappingSpace
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Composite
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Levels
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Recursion
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.UnderlyingHom
import Canon.Lemmas.HigherCat.Proofs.MoritaPresentation

/-!
# The recursion of the higher Morita category

Between the objects given by two algebras the morphisms of a higher Morita category form the higher
Morita category of the bimodules, with one tensor product less.

## Main results

* `Checks.MoritaMapping.exists_isCompletion_levels`
* `Checks.MoritaMapping.isHigherMoritaCategory_mappingSpace_deltaBimodules`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.NUpleSimplicialSpace hiding core
open CartesianMonoidalCategory (lift)

noncomputable section

namespace Checks.MoritaMapping

/-- Let the ends of the arrows of `Y` form a Kan fibration, and let `X` be a completion of its
underlying fold Segal space.  The space of arrows of `X` between the images of two objects is a
completion of the underlying fold Segal space of the arrows of `Y` with these ends. -/
theorem exists_isCompletion_mappingSpace {n : ℕ} {Y X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (kY : ∀ k, SSet.KanComplex (Y.obj k)) (hY : ∀ k, Fibration (endsAt Y.curry k))
    {c : (underlyingSegal (n + 1 + 1)).obj Y ⟶ X} (hc : IsCompletion c)
    {a b : ((underlyingSegal (n + 1 + 1)).obj Y).Obj} {x y : Y.Obj}
    (ha : objMap ((underlyingSegalCounit (n + 1 + 1)).app Y) a = x)
    (hb : objMap ((underlyingSegalCounit (n + 1 + 1)).app Y) b = y)
    {F : NUpleSimplicialSpace.{u} (n + 1)} (kF : ∀ k, SSet.KanComplex (F.obj k))
    (e : F ⟶ Y.curry _⦋1⦌)
    (h : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt Y.curry k)
      (lift ((Y.objPoint x).app k) ((Y.objPoint y).app k))) :
    ∃ i : (underlyingSegal (n + 1)).obj F ⟶ X.mappingSpace (objMap c a) (objMap c b),
      IsCompletion i := by
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_underlyingSegal_homSpace Y kY a b ha hb e hY h
  have hc' : IsCompletion (homSpaceMap c a b) :=
    ⟨hc.1.homSpace a b,
      FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hc.2.1 _ _, hc.2.2.2 a b⟩
  exact ⟨φ ≫ homSpaceMap c a b, hc'.levelwise_comp
    (kanComplex_underlyingSegal_obj (n + 1) _ kF) (fun K => hc'.1.kanComplex_level K) hφ⟩

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {X : NUpleSimplicialSpace.{u} (m + 1 + 1)}

/-- The space of arrows between two objects given by algebras is a completion of the fold Segal
space underlying the composite algebras in the bimodules, for the uple space of algebras which are
composite. -/
theorem exists_isCompletion_levels [SSet.InnerFibration p]
    [SSet.InnerFibration (deltaBimodules.proj p A B)] (h : PredStable p (DeltaAlg.IsComposite p))
    (hr : PredStable (deltaBimodules.proj p A B) (DeltaAlg.IsComposite (deltaBimodules.proj p A B)))
    (hd : ∀ (k : Fin (m + 1) → SimplexCategory)
      (M : NDelta.over.{u} ((initFunctor m).obj k) ⟶ (deltaBimodules p A B : SSet.{u})),
      M ≫ deltaBimodules.proj p A B = NDelta.overProj.{u} _ →
        (DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M ↔
          DeltaAlg.IsComposite p _ (inv (arrowPair.{u} k) ≫ family M)))
    {c : (underlyingSegal (m + 1 + 1)).obj (predUple h) ⟶ X} (hc : IsCompletion c)
    {a b : ((underlyingSegal (m + 1 + 1)).obj (predUple h)).Obj}
    (ha : objMap ((underlyingSegalCounit (m + 1 + 1)).app (predUple h) ≫ predUpleIncl h) a =
      algObj A)
    (hb : objMap ((underlyingSegalCounit (m + 1 + 1)).app (predUple h) ≫ predUpleIncl h) b =
      algObj B) :
    ∃ i : (underlyingSegal (m + 1)).obj (predUple hr) ⟶ X.mappingSpace (objMap c a) (objMap c b),
      IsCompletion i := by
  obtain ⟨e, he⟩ := exists_isPullback_levels hd h hr
    (x := objMap ((underlyingSegalCounit (m + 1 + 1)).app (predUple h)) a)
    (y := objMap ((underlyingSegalCounit (m + 1 + 1)).app (predUple h)) b) ha hb
  exact exists_isCompletion_mappingSpace (kanComplex_predUple_obj h) (fibration_endsAt_predUple h)
    hc rfl rfl (kanComplex_predUple_obj hr) e he

/-- **The recursion of the higher Morita category.**  Let the bimodules between the algebras `A` and
`B` have `m` compatible tensor products with good relative tensor products.  Then the morphisms
between the objects given by `A` and `B` in the higher Morita category of `p` form the higher Morita
category of the bimodules. -/
theorem isHigherMoritaCategory_mappingSpace_deltaBimodules (P : MoritaPresentation p X)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (hr : IsDeltaMonoidal m (deltaBimodules.proj p A B))
    (hg : ∀ (k : Fin m) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (deltaBimodules.proj p A B) k r → HasGoodRelativeTensorProducts r)
    {a b : ((underlyingSegal (m + 1 + 1)).obj P.uple).Obj}
    (ha : objMap ((underlyingSegalCounit (m + 1 + 1)).app P.uple ≫ P.toMaps) a = algObj A)
    (hb : objMap ((underlyingSegalCounit (m + 1 + 1)).app P.uple ≫ P.toMaps) b = algObj B) :
    IsHigherMoritaCategory (deltaBimodules.proj p A B)
      (X.mappingSpace (objMap P.toCategory a) (objMap P.toCategory b)) := by
  have h := predStable_isComposite P.isAlgEmbedding
  obtain ⟨X', ⟨Q⟩⟩ := exists_moritaPresentation hr hg
  have hq := predStable_isComposite Q.isAlgEmbedding
  obtain ⟨c, hc, hP⟩ := exists_isCompletion_predUple P h
  obtain ⟨a', ha', ha''⟩ := hP a
  obtain ⟨b', hb', hb''⟩ := hP b
  rw [← ha', ← hb']
  have := P.isDeltaMonoidal.isCoCartesianFibration.1
  have := hr.isCoCartesianFibration.1
  obtain ⟨i, hi⟩ := exists_isCompletion_levels h hq
    (fun _ _ hM => isComposite_proj_iff P.isDeltaMonoidal hr hA hB hM
      P.hasGoodRelativeTensorProducts hg) hc (ha''.trans ha) (hb''.trans hb)
  exact ⟨hr, hg, _, i, isAlgUple_predUple hq, hi⟩

end Checks.MoritaMapping

end
