import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Bridge.Proofs.Tangle.Higher.Tower.CellCocone
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.HigherFusion.Condensation.Proofs.Presheaves.NerveHom
import Canon.HigherFusion.Condensation.Proofs.Restriction.NerveDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.Pairs
import Canon.HigherFusion.Condensation.Proofs.Restriction.PrecompForget
import Canon.HigherFusion.Condensation.Proofs.Restriction.Transport
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.VertexPower

/-!
# When the pairs that agree are the category acting

Composition with a monomorphism over the base before is a levelwise fibration of spaces of
morphisms, and a levelwise weak equivalence when restriction along it is trivial. The pairs that
agree are then a homotopy fibre product, so the projection to the category acting is an
equivalence on underlying morphisms when restriction along every map of the family into every
target is one.

## Main results

* `HigherFusion.Condensation.fibration_mapsAlongLevels_precomp`
* `HigherFusion.Condensation.isWeakEquivalence_underlying_precomp`
* `HigherFusion.Condensation.Pairs.isDwyerKanEquivalence_fstFunctor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}

section Precomp

variable {x x' : Over B} (f : x ⟶ x') (z : Over B)

/-- Composition before at an index is a restriction of maps over the base, up to isomorphism. -/
theorem mapsAlongLevels.exists_arrowIso_precomp (k : (MultiSimplex n)ᵒᵖ) :
    ∃ w : (f.left ▷ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) ≫ alongBase x' k =
        alongBase x k,
      Nonempty (Arrow.mk ((mapsAlongLevels.precomp f z).app k) ≅
        Arrow.mk (restrictOver z.hom _ w)) := by
  refine ⟨by rw [alongBase, CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w],
    ⟨Arrow.isoMk ((isPullback_mapsAlongForget x' z k).isoIsPullback _ _
        (mapsOver.isPullback z.hom (alongBase x' k)))
      ((isPullback_mapsAlongForget x z k).isoIsPullback _ _
        (mapsOver.isPullback z.hom (alongBase x k))) (mapsOver.hom_ext z.hom ?_)⟩⟩
  simp only [Arrow.mk_hom, Category.assoc, restrictOver_forget,
    IsPullback.isoIsPullback_hom_fst, mapsAlongLevels.precomp_forget,
    IsPullback.isoIsPullback_hom_fst_assoc]

variable [Mono f.left] {z}

/-- **Composition with a monomorphism before is a levelwise fibration.** -/
theorem fibration_mapsAlongLevels_precomp (hz : IsInjectiveFibration z.hom)
    (k : (MultiSimplex n)ᵒᵖ) : Fibration ((mapsAlongLevels.precomp f z).app k) := by
  obtain ⟨w, ⟨e⟩⟩ := mapsAlongLevels.exists_arrowIso_precomp f z k
  have := Bridge.mono_whiskerRight f.left (mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have := fibration_restrictOver hz _ w
  rw [HomotopicalAlgebra.fibration_iff]
  exact ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff e).2
    (mem_fibrations _)

omit [Mono f.left] in
/-- Composition before with a map along whose products restriction is trivial is a levelwise weak
equivalence. -/
theorem isWeakEquivalence_mapsAlongLevels_precomp
    (hf : ∀ R, RestrictsTrivially z.hom (f.left ▷ R)) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((mapsAlongLevels.precomp f z).app k) := by
  obtain ⟨w, ⟨e⟩⟩ := mapsAlongLevels.exists_arrowIso_precomp f z k
  exact isWeakEquivalence_of_rlp_monomorphisms
    (((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
      ((hf _).rlp_restrictOver w))

omit [Mono f.left] in
/-- It is then one on underlying spaces of morphisms. -/
theorem isWeakEquivalence_underlying_precomp (hz : IsInjectiveFibration z.hom)
    (hB : IsInjectivelyFibrant B) (hf : ∀ R, RestrictsTrivially z.hom (f.left ▷ R))
    (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp f z)).app k) :=
  isWeakEquivalence_underlyingSegal_map_app n _ _ _ (kanComplex_mapsAlongLevels_obj hz hB)
    (kanComplex_mapsAlongLevels_obj hz hB) (isWeakEquivalence_mapsAlongLevels_precomp f hf) k

end Precomp

namespace Pairs

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] {x y : C → Over B}
  (φ : FamilyAction C x) (s : ∀ i, x i ⟶ y i) [∀ i, Mono (s i).left]
  (hy : ∀ j, IsInjectiveFibration (y j).hom) (hB : IsInjectivelyFibrant B)
  (hC : ∀ (i j : C) k, SSet.KanComplex ((enrichedHom (n := n) i j).obj k))

include hy hB hC

/-- The pairs that agree have Kan levels. -/
theorem kanComplex_hom (i j : C) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((pairsHom φ s i j).obj k) :=
  (isNUpleSegal_of_isPullback (fun k => (isPullback_app φ s i j k).flip)
    (fun k => fibration_mapsAlongLevels_precomp (s i) (hy j) k)
    (kanComplex_mapsAlongLevels_obj (x := y i) (hy j) hB) (hC i j)
    (kanComplex_mapsAlongLevels_obj (x := x i) (hy j) hB)).1 k

/-- **The projection is an equivalence on underlying morphisms** when restriction along the maps
of the family is one into every target. -/
theorem isWeakEquivalence_underlying_fst
    (hs : ∀ i j k, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (s i) (y j))).app k))
    (i j : C) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map ((fstFunctor φ s).map i j)).app k) := by
  have kP := (kanComplex_hom φ s hy hB hC i j)
  have kY : ∀ k, SSet.KanComplex ((mapsAlongLevels (y i) (y j)).obj k) :=
    kanComplex_mapsAlongLevels_obj (hy j) hB
  have kX : ∀ k, SSet.KanComplex ((mapsAlongLevels (x i) (y j)).obj k) :=
    kanComplex_mapsAlongLevels_obj (hy j) hB
  have sq : ∀ k, IsHomotopyPullback
      ((pullback.snd _ _ : pairsHom φ s i j ⟶ _).app k)
      ((pullback.fst _ _ : pairsHom φ s i j ⟶ _).app k)
      ((mapsAlongLevels.precomp (s i) (y j)).app k)
      ((φ.map i j ≫ mapsAlongLevels.postcomp (x i) (s j)).app k) := fun k => by
    have := kY k
    have := kX k
    have := hC i j k
    have := fibration_mapsAlongLevels_precomp (s i) (hy j) k
    exact .of_isWeakEquivalence_lift (isPullback_app φ s i j k).flip.w
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_app φ s i j k).flip)
  have hsq := Bridge.preservesHomotopyCartesian_underlyingSegal n pullback.condition.symm kP kY
    (hC i j) kX sq k
  have := kanComplex_underlyingSegal_obj n _ kY k
  have := kanComplex_underlyingSegal_obj n _ kX k
  have := kanComplex_underlyingSegal_obj n _ (hC i j) k
  have h := hsq.isWeakEquivalence_lift.comp (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (g := ((underlyingSegal n).map
      (φ.map i j ≫ mapsAlongLevels.postcomp (x i) (s j))).app k) (hs i j k))
  rwa [hoPullback.lift_snd] at h

/-- **The projection of nerves of underlying categories is a Dwyer–Kan equivalence.** -/
theorem isDwyerKanEquivalence_fstFunctor
    (hs : ∀ i j k, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (s i) (y j))).app k)) :
    IsDwyerKanEquivalence (enrichedNerveMap (underlyingFunctor (n := n) (fstFunctor φ s))) :=
  isDwyerKanEquivalence_enrichedNerveMap _ (fun i => ⟨i, rfl⟩)
    (fun i j => kanComplex_underlyingSegal_obj n _
      (kanComplex_hom φ s hy hB hC i j))
    (fun i j => kanComplex_underlyingSegal_obj n _ (hC i j))
    (isWeakEquivalence_underlying_fst φ s hy hB hC hs)

/-- The nerve of the underlying category of pairs is then an (n+1)-fold Segal space, when the
underlying objects of morphisms of the category acting are n-fold Segal spaces. -/
theorem isNFoldSegal_enrichedNerve
    (hCS : ∀ i j : C, IsNFoldSegal ((underlyingSegal n).obj (enrichedHom (n := n) i j)))
    (hs : ∀ i j k, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (s i) (y j))).app k)) :
    IsNFoldSegal (enrichedNerve (n := n) (Underlying (n := n) (Pairs φ s))) :=
  HigherFusion.isNFoldSegal_enrichedNerve
    (fun i j => kanComplex_underlyingSegal_obj n _
      (kanComplex_hom φ s hy hB hC i j))
    fun i j => (isNFoldSegal_iff_of_levelwise ((underlyingSegal n).map ((fstFunctor φ s).map i j))
      (kanComplex_underlyingSegal_obj n _ (kanComplex_hom φ s hy hB hC i j))
      (kanComplex_underlyingSegal_obj n _ (hC i j))
      (isWeakEquivalence_underlying_fst φ s hy hB hC hs i j)).2 (hCS i j)

end Pairs

end HigherFusion.Condensation
