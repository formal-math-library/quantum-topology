import Canon.CobordismProgram.BaseChange.Proofs.CWApproximation
import Canon.CobordismProgram.BaseChange.Proofs.GammaInvariance
import Canon.CobordismProgram.BaseChange.Proofs.RealisedBaseChange
import Canon.CobordismProgram.Collapse.Proofs.BordismEmpty
import Canon.CobordismProgram.Collapse.Proofs.SpectrumMap
import Canon.CobordismProgram.Completion.Proofs.Completed
import Canon.CobordismProgram.Completion.Proofs.Grouplike
import Canon.CobordismProgram.Completion.Proofs.Tangential
import Canon.CobordismProgram.Excision.Proofs.GroupComparison
import Canon.CobordismProgram.Excision.Proofs.RealiseLocal
import Canon.CobordismProgram.Excision.Proofs.ThomContinuous
import Canon.CobordismProgram.Excision.Proofs.Transfer

/-!
# The realised bordism category and the Madsen–Tillmann spectrum

Over a CW complex the realised bordisms and the loops of closed submanifolds carry families over
the subsets of the base, the first excisive, the second carried from the family of the parts of
the Madsen–Tillmann spectrum by the collapse.  So the map between them is a levelwise weak
equivalence once the parts glue over open covers and the map is group-local over the contractible
sets with a section.  A CW approximation of the base and the completion then give the equivalence
for every tangential structure.

## Main results

* `CobordismProgram.Collapse.isContinuousFamily_overSub`
* `CobordismProgram.Collapse.isWeakEquivalence_bordismToLoops`
* `CobordismProgram.areWeaklyEquivalent_realisation_infiniteLoopGamma_of_cwComplex`
* `CobordismProgram.areWeaklyEquivalent_realisation_infiniteLoopGamma_of_isGroupLocal`
-/

open CategoryTheory Simplicial Opposite Set Topology Bundle Canon.Bordism HigherBord CobordismLow
  CobordismProgram.Excision
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open CobordismLurie (IsCompletionOfGamma)

noncomputable section

namespace CobordismProgram

namespace Collapse

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (θ : C(X, TopCat.infiniteGrassmannian (n + 1)))

/-- The collapse, on diagrams. -/
abbrev collapseDiagram : gammaDiagram (spectrumShift (madsenTillmann θ) (n + 1)) ⟶
    CategoryTheory.Prod.fst _ _ ⋙ loopGamma θ :=
  Functor.whiskerLeft _ (collapseMap θ)

omit [T2Space X] [CWComplex (univ : Set X)] in
/-- The collapse is local. -/
theorem isLocal_collapseDiagram : Local.IsLocal (collapseDiagram θ) :=
  Local.isLocal_of_levelwise fun i ↦ isWeakEquivalence_collapseMap θ i.1

/-- The loops of closed submanifolds over the subsets of the base are a continuous family. -/
theorem isContinuousFamily_overSub :
    IsContinuousFamily (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (OrthonormalFrameB.proj : Frames θ → X) (overSub θ) :=
  (isContinuousFamily_thomFamily θ (n + 1) OrthonormalFrameB.isPrincipalBundle_proj).of_isLocal
    (mapsInto_collapseMap θ) (isLocal_restrictMap_collapseMap θ) (isLocal_collapseDiagram θ)
    (overSub_mono θ) (overSub_inter θ)

omit [T2Space X] [CWComplex (univ : Set X)] in
/-- The loops of closed submanifolds over a subset of the base are grouplike special. -/
theorem isGrouplikeSpecial_overSub (T : Set X) :
    IsGrouplikeSpecial (overSub θ T).toDiagram :=
  (isGrouplikeSpecial_congr (Local.Sub.restrictMap _ _ _ (mapsInto_collapseMap θ T))
    (isWeakEquivalence_restrictMap_collapseMap θ T)).1
      (isGrouplikeSpecial_thomFamily θ (n + 1) T)

/-- **The map from the realised bordisms to the loops of closed submanifolds** is a levelwise weak
equivalence, when the parts of the Madsen–Tillmann spectrum glue over open covers and the map is
group-local over the contractible sets with a section. -/
theorem isWeakEquivalence_bordismToLoops
    (hcover : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      ∀ hle : Local.Sub.union (thomFamily θ (n + 1) (U ∩ T)) (thomFamily θ (n + 1) (V ∩ T)) ≤
        thomFamily θ (n + 1) T, IsGroupLocal (Local.Sub.homOfLE hle))
    (hbase : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → Frames θ, Continuous s ∧ ∀ x, (s x).proj = x) →
        IsGroupLocal (Local.Sub.restrictMap (bordismToLoops θ) _ _
          (mapsInto_bordismToLoops θ T)))
    (i : Local.Index 0) : HigherCat.IsWeakEquivalence ((bordismToLoops θ).app i) := by
  have h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)) :=
    OrthonormalFrameB.isPrincipalBundle_proj
  refine isWeakEquivalence_app_of_isExcisive h
    (isExcisive_realisedSub (isExcisive_valuesOver h)) (isContinuousFamily_overSub θ) ?_
    (mapsInto_bordismToLoops θ) (isGrouplikeSpecial_realise_fieldBord h) ?_
    (fun _ hS ↦ isGrouplikeSpecial_realisedSub_cellUnion h hS)
    (fun _ _ ↦ isGrouplikeSpecial_overSub θ _) (isGroupLocal_bordismToLoops_empty θ) hbase i
  · exact fun T U V hU hV hT ↦ isGroupLocal_cover_of_isLocal (thomFamily_mono θ (n + 1))
      (thomFamily_inter θ (n + 1)) (overSub_inter θ) (mapsInto_collapseMap θ)
      (isLocal_restrictMap_collapseMap θ) (hcover T U V hU hV hT)
  · exact (isGrouplikeSpecial_congr (collapseDiagram θ)
      fun j ↦ isWeakEquivalence_collapseMap θ j.1).1
      (isGrouplikeSpecial_gammaDiagram _)

end Collapse

open Collapse

section Zigzag

variable {n : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian (n + 1)))

/-- If the map from the realised bordisms to the loops of closed submanifolds is a levelwise weak
equivalence, the realised bordisms are weakly equivalent to the infinite loop space of the
Madsen–Tillmann spectrum. -/
theorem areWeaklyEquivalent_realisation_infiniteLoopGamma_of_bordismToLoops
    (hw : ∀ i, HigherCat.IsWeakEquivalence ((bordismToLoops θ).app i)) :
    AreWeaklyEquivalent
      (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) (TangentialFibre θ) (n + 1) (n + 1) ⋙
        realisation (n + 1))
      (infiniteLoopGamma (spectrumShift (madsenTillmann θ) (n + 1))) := by
  let D := structureClassType (n + 1) (Frames θ)
  let u := Functor.currying.unitIso.app
    (HigherCat.Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure D)))
  let k₀ : (Fin 0 → SimplexCategory)ᵒᵖ := op fun i ↦ i.elim0
  let τ : Functor.curry.obj (Opens.fieldBord D) ⋙ realisation (n + 1) ⟶ loopGamma θ :=
    { app := fun m ↦ (bordismToLoops θ).app (m, k₀)
      naturality := fun m m' f ↦ (bordismToLoops θ).naturality
        ((f, 𝟙 k₀) : ((m, k₀) : Local.Index 0) ⟶ (m', k₀)) }
  refine Relation.EqvGen.trans _ (loopGamma θ) _ (Relation.EqvGen.rel _ _
    ⟨Functor.whiskerRight (strComparison (TangentialFibre θ) ≫ u.hom) (realisation (n + 1)) ≫ τ,
      fun m ↦ ?_⟩) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ⟨collapseMap θ, isWeakEquivalence_collapseMap θ⟩))
  refine HigherCat.IsWeakEquivalence.comp (isWeakEquivalence_realisation _ fun k ↦ ?_) (hw (m, k₀))
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_strRestrict m k)).comp
    (HigherCat.isWeakEquivalence_of_isIso ((u.app m).app k).hom)

/-- **The groupoid completion of the bordism category over a CW complex**: the realised bordisms
are weakly equivalent to the infinite loop space of the Madsen–Tillmann spectrum, when its parts
glue over open covers and the map to the loops of closed submanifolds is group-local over the
contractible sets with a section. -/
theorem areWeaklyEquivalent_realisation_infiniteLoopGamma_of_cwComplex [T2Space X]
    [CWComplex (univ : Set X)]
    (hcover : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      ∀ hle : Local.Sub.union (thomFamily θ (n + 1) (U ∩ T)) (thomFamily θ (n + 1) (V ∩ T)) ≤
        thomFamily θ (n + 1) T, IsGroupLocal (Local.Sub.homOfLE hle))
    (hbase : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → Frames θ, Continuous s ∧ ∀ x, (s x).proj = x) →
        IsGroupLocal (Local.Sub.restrictMap (bordismToLoops θ) _ _
          (mapsInto_bordismToLoops θ T))) :
    AreWeaklyEquivalent
      (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) (TangentialFibre θ) (n + 1) (n + 1) ⋙
        realisation (n + 1))
      (infiniteLoopGamma (spectrumShift (madsenTillmann θ) (n + 1))) :=
  areWeaklyEquivalent_realisation_infiniteLoopGamma_of_bordismToLoops θ
    (isWeakEquivalence_bordismToLoops θ hcover hbase)

end Zigzag

/-- **The groupoid completion of the bordism category** for every tangential structure, when over
every CW complex the parts of the Madsen–Tillmann spectrum glue over open covers and the map to
the loops of closed submanifolds is group-local over the contractible sets with a section. -/
theorem areWeaklyEquivalent_realisation_infiniteLoopGamma_of_isGroupLocal {d : ℕ} (hd : 1 ≤ d)
    (hcover : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      (η : C(Y, TopCat.infiniteGrassmannian d)) (T U V : Set Y),
      IsOpen U → IsOpen V → T ⊆ U ∪ V →
      ∀ hle : Local.Sub.union (thomFamily η d (U ∩ T)) (thomFamily η d (V ∩ T)) ≤
        thomFamily η d T, IsGroupLocal (Local.Sub.homOfLE hle))
    (hbase : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      (η : C(Y, TopCat.infiniteGrassmannian d)) (T : Set Y), ContractibleSpace T →
      (∃ s : T → Frames η, Continuous s ∧ ∀ x, (s x).proj = x) →
        IsGroupLocal (Local.Sub.restrictMap (bordismToLoops η) _ _
          (mapsInto_bordismToLoops η T)))
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    let Bord := PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d
    let loops := infiniteLoopGamma (spectrumShift (madsenTillmann θ) d)
    AreWeaklyEquivalent (Bord ⋙ realisation d) loops ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧ AreWeaklyEquivalent (B ⋙ realisation d) loops := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨Y, _, _, _, f, hf⟩ := BaseChange.exists_cwComplex_isWeakHomotopyEquiv X
  have key : AreWeaklyEquivalent
      (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) (TangentialFibre θ) (n + 1) (n + 1) ⋙
        realisation (n + 1))
      (infiniteLoopGamma (spectrumShift (madsenTillmann θ) (n + 1))) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (BaseChange.areWeaklyEquivalent_realisation_comp θ hf))
      (Relation.EqvGen.trans _ _ _
        (areWeaklyEquivalent_realisation_infiniteLoopGamma_of_cwComplex (θ.comp f)
          (hcover Y (θ.comp f)) (hbase Y (θ.comp f)))
        (MadsenTillmann.areWeaklyEquivalent_infiniteLoopGamma_comp θ (n + 1) hf))
  exact ⟨key, exists_isCompletionOfGamma_tangential θ, fun B k hk ↦
    ⟨isSymmetricMonoidalComplete_of_isCompletionOfGamma_tangential θ hk,
      areWeaklyEquivalent_realisation_of_isCompletionOfGamma hk key⟩⟩

end CobordismProgram
