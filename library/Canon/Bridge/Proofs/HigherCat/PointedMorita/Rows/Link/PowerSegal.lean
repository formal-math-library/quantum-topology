import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.PredicateTransfer
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.RectifiedEmbedding
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.SectionPredicate
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.MonomorphismLifting

/-!
# Segal conditions for images of composite algebras in the powers

Let a map between symmetric monoidal infinity-categories keep coCartesian edges, be a homotopy
monomorphism on the cores of maps out of every simplex into the underlying infinity-categories,
and preserve colimits of simplicial objects there, the source having good relative tensor
products.  Then the chains of maps in the powers of the target between images of composite
algebras of the source form Segal spaces in the algebra directions.

## Main results

* `HigherCat.Bridge.isSegalSpace_predUple_imagePred_mapNat`
* `HigherCat.Bridge.isSegalSpace_predUple_imagePred_deltaPowerPush`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open InfinityCat.Rectification
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Canon (MultiSimplex relativeNerve HasBarColimits)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- For a map of monoidal quasicategories which embeds and preserves colimits of simplicial
objects, the chains of maps of relative nerves between images of composite algebras are Segal in
the algebra directions. -/
theorem isSegalSpace_predUple_imagePred_mapNat {F G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∃ C : Canon.EnMonoidalQuasicategory.{u} n, C.diagram = F ∧
      ∀ i, HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ C.diagram))
    (hG : ∃ D : Canon.EnMonoidalQuasicategory.{u} n, D.diagram = G) (g : F ⟶ G)
    (hmono : ∀ c (j : ℕ), IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (g.app c)))
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (g.app c))))
    (hpres : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ F.obj c),
      SSet.PreservesColimitOf (g.app c) d)
    (hP : PredStable (diagramBase G) (ImagePred (Canon.RelativeNerve.mapNat g) (diagramBase F)
      (DeltaAlg.IsComposite (diagramBase F))))
    (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    IsSegalSpace ((predUple hP).slice i.castSucc K) := by
  have hn : 1 ≤ n := i.pos
  obtain ⟨C, rfl, hbar⟩ := hF
  obtain ⟨D, rfl⟩ := hG
  have hτ : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Subfunctor.toRange (SSet.pathEnd (g.app c))) := fun c =>
    have := C.isQuasicategory c
    have := D.isQuasicategory c
    rlp_toRange_pathEnd (g.app c) (hmono c)
  obtain ⟨R, e, ι, he, rfl, hι, hline, hR, hιpres⟩ :=
    Canon.exists_repleteImage hn g hτ hpres hbar
  have := innerFibration_diagramBase C.isQuasicategory
  have := innerFibration_diagramBase R.isQuasicategory
  have := innerFibration_diagramBase D.isQuasicategory
  have := isDeltaMonoidal_diagramBase R
  have heq : ImagePred (Canon.RelativeNerve.mapNat ι) (diagramBase R.diagram)
      (IsStableAlg R.diagram) = IsImageAlg ι := by
    refine funext fun I => funext fun M => propext ⟨?_, ?_⟩
    · rintro ⟨_, -, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s.push ι, ⟨s, hs, rfl⟩, (congrArg (_ ≫ ·)
        (Canon.RelativeNerve.sectionEquiv_comp_mapNat s ι).symm).trans (Category.assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl, ⟨s, hs, rfl⟩,
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (Canon.RelativeNerve.sectionEquiv_comp_mapNat s ι))⟩
  have himg : PredStable (diagramBase D.diagram)
      (ImagePred (Canon.RelativeNerve.mapNat ι) (diagramBase R.diagram)
        (IsStableAlg R.diagram)) :=
    predStable_imagePred _ (predStable_isStableAlg R.diagram)
  refine (isSegalSpace_predUple_imagePred_iff (f := 𝟙 (relativeNerve D.diagram))
    (mapNat_diagramBase e) (SSet.isCategoricalEquivalence_mapNat C.isQuasicategory
      R.isQuasicategory e he) (mapNat_diagramBase (e ≫ ι)) (mapNat_diagramBase ι)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (fun I M hM => isComposite_iff_isStableAlg hn R
      (fun j _ _ hr => hasGoodRelativeTensorProducts_iff_hasBarColimits R j hr) hR I M hM)
    (Category.id_comp _) ?_ hP himg i.castSucc K).2 ?_
  · have := quasicategory_of_innerFibration_nDelta (diagramBase D.diagram)
    exact SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ _)
  · have key : ∀ P (h : PredStable (diagramBase D.diagram) P), P = IsImageAlg ι →
        IsSegalSpace ((predUple h).slice i.castSucc K) := by
      rintro _ h rfl
      exact isSegalSpace_predUple_isImageAlg hι hline hιpres i K
    exact key _ himg heq

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {F : V ⟶ V'}
  (hq : InfinityCat.IsSymmetricMonoidal q) (hq' : InfinityCat.IsSymmetricMonoidal q')
  (hw : F ≫ q' = q) (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
  {G : (underlying q : SSet.{u}) ⟶ (underlying q' : SSet.{u})}
  (hG : G ≫ (underlying q').ι = (underlying q).ι ≫ F)
  (hmono : ∀ j : ℕ, IsHomotopyPullback (𝟙 _) (𝟙 _)
    (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)) (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)))
  (hpres : ∀ d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶
      (underlying q : SSet.{u}), SSet.PreservesColimitOf G d)

include hq hq' hw hc hgood hG hmono hpres

/-- The chains of maps in a power between images of composite algebras of the source are Segal
in the algebra directions. -/
theorem isSegalSpace_predUple_imagePred_deltaPowerPush (k : SegalGamma)
    (hP : PredStable (deltaPower.proj q' n k) (ImagePred (deltaPowerPush hw hc n k)
      (deltaPower.proj q n k) (DeltaAlg.IsComposite (deltaPower.proj q n k))))
    (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    IsSegalSpace ((predUple hP).slice i.castSucc K) := by
  have hn : 1 ≤ n := i.pos
  have hpq : IsDeltaOfSymmetric q (pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  have hψ := isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n
  have hψ' := isCategoricalEquivalence_gammaToRelative hq'.isCoCartesianFibration n
  have hbar := hasBarColimits_gammaDiagrams_one hq hψ hpq
    fun _ D r hr => hgood D r (hpq.of_isUnderlyingMonoidal hr)
  have := innerFibration_diagramBase (quasicategory_gammaDiagrams hq (n := n) k)
  have := innerFibration_diagramBase (quasicategory_gammaDiagrams hq' (n := n) k)
  have := innerFibration_deltaPower_proj hq (n := n) k
  have := innerFibration_deltaPower_proj hq' (n := n) k
  have := innerFibration_gammaSections hq (n := n) k
  have := innerFibration_gammaSections hq' (n := n) k
  have : SSet.InnerFibration
      ((gammaToRelative q n).app k ≫ diagramBase ((gammaDiagrams q n).obj k)) := by
    rw [gammaToRelative_diagramBase]
    infer_instance
  have : @SSet.InnerFibration ((diagramFamily (gammaDiagrams q n)).obj k) _
      (diagramBase ((gammaDiagrams q n).obj k)) :=
    innerFibration_diagramBase (quasicategory_gammaDiagrams hq (n := n) k)
  have : @SSet.InnerFibration ((diagramFamily (gammaDiagrams q' n)).obj k) _
      (diagramBase ((gammaDiagrams q' n).obj k)) :=
    innerFibration_diagramBase (quasicategory_gammaDiagrams hq' (n := n) k)
  have : @SSet.InnerFibration ((deltaPowerFunctor q n).obj k) _ (deltaPower.proj q n k) :=
    innerFibration_deltaPower_proj hq k
  have : @SSet.InnerFibration ((deltaPowerFunctor q' n).obj k) _ (deltaPower.proj q' n k) :=
    innerFibration_deltaPower_proj hq' k
  have hC := exists_gammaDiagrams_value hq hbar k
  have hD : ∃ D : Canon.EnMonoidalQuasicategory.{u} n,
      D.diagram = (gammaDiagrams q' n).obj k := by
    obtain ⟨D, hD⟩ := exists_gammaDiagrams_one hq' (n := n)
    exact Canon.exists_enMonoidal_of_segal (F := gammaDiagrams q' n) (a := k)
      (fun β : Fin k => SegalGamma.segalMorphism k β) (quasicategory_gammaDiagrams hq')
      (segal_gammaDiagrams hq' k) D hD
  have hR : PredStable (diagramBase ((gammaDiagrams q n).obj k))
      (DeltaAlg.IsComposite (diagramBase ((gammaDiagrams q n).obj k))) :=
    predStable_of_comp (Category.id_comp _) (predStable_isStableAlg _) fun I M hM => by
      rw [Category.comp_id]
      exact isComposite_iff_isStableAlg_gammaDiagrams hq hbar hn k I M hM
  have hW : PredStable (gammaSections.proj q n k)
      (DeltaAlg.IsComposite (gammaSections.proj q n k)) := by
    have h := (predStable_isComposite_iff_of_isCategoricalEquivalence (hψ k)).2 hR
    rwa [gammaToRelative_diagramBase] at h
  let σ := (gammaSectionsMap F hw hc n).app k
  let τ := (gammaDiagramsMap F hw hc n).app k
  have hWσ : PredStable (gammaSections.proj q' n k) (ImagePred σ (gammaSections.proj q n k)
      (DeltaAlg.IsComposite (gammaSections.proj q n k))) := predStable_imagePred σ hW
  have hRτ : PredStable (diagramBase ((gammaDiagrams q' n).obj k))
      (ImagePred (Canon.RelativeNerve.mapNat τ) (diagramBase ((gammaDiagrams q n).obj k))
        (DeltaAlg.IsComposite (diagramBase ((gammaDiagrams q n).obj k)))) :=
    predStable_imagePred _ hR
  refine (isSegalSpace_predUple_imagePred_iff (f := (gammaToPower q' n).app k)
    (gammaToPower_proj q n k) (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration k)
    (gammaSectionsMap_proj F hw hc n k) (deltaPowerPush_proj hw hc n k) ?_
    (fun _ _ _ => Iff.rfl) (gammaToPower_proj q' n k)
    (isCategoricalEquivalence_gammaToPower q' n hq'.isCoCartesianFibration k)
    hWσ hP i.castSucc K).1 ?_
  · exact (cancel_mono (deltaPower q' n k).ι).1 ((Category.assoc _ _ _).trans
      ((gammaSectionsMap_gammaToPower F hw hc n k).trans
        ((congrArg (_ ≫ ·) (deltaPowerPush_ι hw hc n k).symm).trans (Category.assoc _ _ _).symm)))
  refine (isSegalSpace_predUple_imagePred_iff (f := (gammaToRelative q' n).app k)
    (gammaToRelative_diagramBase q n k) (hψ k) (gammaSectionsMap_proj F hw hc n k)
    (mapNat_diagramBase τ) (gammaSectionsMap_gammaToRelative F hw hc n k)
    (fun _ _ _ => Iff.rfl) (gammaToRelative_diagramBase q' n k) (hψ' k)
    hWσ hRτ i.castSucc K).2 ?_
  refine isSegalSpace_predUple_imagePred_mapNat ?_ hD τ (fun c j => ?_) (fun c d => ?_) hRτ i K
  · obtain ⟨E, hE, hb⟩ := hC
    exact ⟨E, hE, hb⟩
  · exact isHomotopyPullback_diag_coreMap_straightenMap hq hq' F hw hc hG _ (hmono j) _
  · exact preservesColimitOf_straightenMap hq hq' F hw hc hG hpres _ d

end HigherCat.Bridge
