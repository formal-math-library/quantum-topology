/-
The infinite loop space as the singular set of a colimit of spaces.
-/
import Canon.CobordismProgram.InfiniteLoop
import Canon.Topology.Category.DeltaGenerated.Quillen.Small

/-!
# The infinite loop space as a space

The colimit of the singular sets of a sequence of T1 spaces with closed embeddings as maps is the
singular set of the colimit of the spaces, as a simplex is compact and lies in a stage.  So for a
spectrum whose suspension maps `Ω^q E_q → Ω^{q+1} E_{q+1}` are closed embeddings of T1 spaces the
infinite loop space is the singular set of the colimit of the spaces `Ω^q E_q`.

## Main results

* `Checks.InfiniteLoopSpace.preservesColimit_toSSet`: the singular set of a union.
* `Checks.InfiniteLoopSpace.exists_iso`: the infinite loop space.
-/

open CategoryTheory Limits CobordismProgram DeltaGeneratedQuillen Topology

namespace Checks.InfiniteLoopSpace

/-- **The singular set of a union.**  The singular set of the colimit of a sequence of closed
embeddings of T1 spaces is the colimit of the singular sets. -/
theorem preservesColimit_toSSet (F : ℕ ⥤ TopCat.{0}) [∀ n, T1Space (F.obj n)]
    (hF : ∀ n : ℕ, IsClosedEmbedding (F.map (homOfLE n.le_succ))) :
    PreservesColimit F TopCat.toSSet.{0} := by
  have hmap : ∀ (i k : ℕ) (h : i ≤ k), IsClosedT1Inclusion (F.map (homOfLE h)).hom := by
    intro i k h
    refine isClosedT1Inclusion_of_t1 ?_
    induction k, h using Nat.le_induction with
    | base => simpa using IsClosedEmbedding.id
    | succ n hn ih =>
      have : homOfLE (hn.trans n.le_succ) = homOfLE hn ≫ homOfLE n.le_succ := rfl
      rw [this, F.map_comp]
      exact (hF n).comp ih
  refine ⟨fun {c} hc => ⟨evaluationJointlyReflectsColimits _ fun m => ?_⟩⟩
  have hι := isClosedT1Inclusion_ι_of_chain hc hmap
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) fun i x y hxy => ⟨i, 𝟙 i, ?_⟩
  · obtain ⟨k, hk⟩ := exists_stage_of_isCompact (fun j => Set.finite_Iio j) hc hmap
      (isCompact_range (TopCat.toSSetObjEquiv _ _ x).continuous)
    choose y hy using fun a => hk ⟨a, rfl⟩
    have hcont : Continuous y := by
      rw [(hι k).1.isInducing.continuous_iff]
      exact (funext hy : _ ∘ y = _) ▸ (TopCat.toSSetObjEquiv _ _ x).continuous
    refine ⟨k, (TopCat.toSSetObjEquiv _ _).symm ⟨y, hcont⟩, ?_⟩
    exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun a => (hy a).symm)
  · refine congrArg _ ((TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun a => ?_))
    exact (hι i).1.injective
      (congrArg (fun z => TopCat.toSSetObjEquiv c.pt m z a) hxy)

/-- The spaces `Ω^q E_q` with the suspension maps. -/
noncomputable def loopSpaces (E : SequentialSpectrum.{0}) : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (loopStageSucc E)

/-- **The infinite loop space is the singular set of the colimit** of the spaces `Ω^q E_q`, when
the suspension maps are closed embeddings of T1 spaces. -/
theorem exists_iso (E : SequentialSpectrum.{0}) [∀ q, T1Space (loopStage E q)]
    (hE : ∀ q, IsClosedEmbedding (loopStageSucc E q)) :
    ∃ e : infiniteLoop.obj E ≅ TopCat.toSSet.obj (colimit (loopSpaces E)),
      ∀ q, colimit.ι (loopSystem E) q ≫ e.hom = TopCat.toSSet.map (colimit.ι (loopSpaces E) q) := by
  have : ∀ q, T1Space ((loopSpaces E).obj q) := fun q => inferInstanceAs (T1Space (loopStage E q))
  have hp := preservesColimit_toSSet (loopSpaces E) fun q => by
    rw [loopSpaces, Functor.ofSequence_map_homOfLE_succ]
    exact hE q
  let α : loopSystem E ⟶ loopSpaces E ⋙ TopCat.toSSet :=
    NatTrans.ofSequence (fun q => 𝟙 (TopCat.toSSet.obj (loopStage E q))) fun q => by
      have h₁ : (loopSystem E).map (homOfLE q.le_succ) = TopCat.toSSet.map (loopStageSucc E q) :=
        Functor.ofSequence_map_homOfLE_succ _ _
      have h₂ : (loopSpaces E).map (homOfLE q.le_succ) = loopStageSucc E q :=
        Functor.ofSequence_map_homOfLE_succ _ _
      rw [Functor.comp_map, h₁, h₂]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hα : ∀ q, IsIso (α.app q) := fun q =>
    inferInstanceAs (IsIso (𝟙 (TopCat.toSSet.obj (loopStage E q))))
  have := NatIso.isIso_of_isIso_app α
  let e : colimit (loopSystem E) ≅ TopCat.toSSet.obj (colimit (loopSpaces E)) :=
    HasColimit.isoOfNatIso (asIso α) ≪≫ (preservesColimitIso TopCat.toSSet _).symm
  refine ⟨e, fun q => ?_⟩
  have h : colimit.ι (loopSystem E) q ≫ e.hom =
      α.app q ≫ TopCat.toSSet.map (colimit.ι (loopSpaces E) q) := by
    rw [Iso.trans_hom, HasColimit.isoOfNatIso_ι_hom_assoc, Iso.symm_hom,
      ι_preservesColimitIso_inv]
    rfl
  exact h.trans (Category.id_comp _)

end Checks.InfiniteLoopSpace
