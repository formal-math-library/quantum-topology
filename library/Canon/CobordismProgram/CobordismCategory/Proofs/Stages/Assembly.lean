import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Union
import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Nerve
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.SpectrumStages
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.TangentialStructure

/-!
# The chain from the classifying space to the infinite loop space

The classifying space of `Cob_θ(d)` is the diagonal of its nerve, which straight long manifolds
with cuts model and so all long manifolds with cuts, and so those in one euclidean space over all
parameters.  These are the union over the dimension of
the ambient space of the long manifolds with cuts of each stage, which model long manifolds; the
ladder of scans and zooms leads from there to the loops of Thom spaces of normal planes, and so to
`Ω^∞ Σ MTθ(d)`.

## Main definitions

* `CobordismProgram.Stages.cutsSeq`: the long manifolds with cuts along stabilisation.

## Main results

* `CobordismProgram.Stages.areWeaklyEquivalent_of_scans`: the chain, given the scans and the
  comparison of the Thom spaces.
-/

open CategoryTheory Limits CobordismProgram.Submanifolds CobordismProgram.CutsResolution
open CobordismProgram.LongManifold Bundle

noncomputable section

namespace CobordismProgram.Stages

/-- A weak equivalence of spaces makes the constant diagrams weakly equivalent. -/
theorem areWeaklyEquivalent_const {A B : SSet.{0}} (f : A ⟶ B)
    (hf : HigherCat.IsWeakEquivalence f) :
    AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj A)
      ((Functor.const (Discrete PUnit.{1})).obj B) :=
  .rel _ _ ⟨(Functor.const (Discrete PUnit.{1})).map f, fun _ ↦ hf⟩

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The long manifolds with cuts along stabilisation. -/
def cutsSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (cutsStep θ)

/-- Forgetting the cuts at all stages. -/
def cutsToLongSeq : cutsSeq θ ⟶ longSeq θ :=
  NatTrans.ofSequence (cutsToLong θ) fun q ↦
    (congrArg (· ≫ cutsToLong θ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((cutsStep_cutsToLong θ q).trans (congrArg (cutsToLong θ q ≫ ·)
        (Functor.ofSequence_map_homOfLE_succ (longStep θ) q).symm))

/-- Forgetting the cuts gives a weak equivalence of the colimits. -/
theorem isWeakEquivalence_colimMap_cutsToLongSeq :
    HigherCat.IsWeakEquivalence (colimMap (cutsToLongSeq θ)) :=
  isWeakEquivalence_of_isColimit (cutsToLongSeq θ)
    (fun q ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_cutsToLong θ q))
    (colimit.isColimit _) (colimit.isColimit _) _ fun q ↦ ι_colimMap _ q

/-- The classifying space of `Cob_θ(d)` is weakly equivalent to `Ω^∞ Σ MTθ(d)`, given that
scanning along each axis is a weak equivalence and that the Thom spaces of normal planes have the
stable loops of those of the stages. -/
theorem areWeaklyEquivalent_of_scans
    (hD : ∀ q : ℕ, IsScanWeakEquivalence θ (q + 1))
    (hT : HigherCat.IsWeakEquivalence (colimMap (stageToThom θ))) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj
        (cobordismClassifyingSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d))
      ((Functor.const (Discrete PUnit.{1})).obj
        (infiniteLoop.obj (spectrumShift (madsenTillmann θ) 1))) := by
  let c : Cocone (cutsSeq θ) :=
    { pt := _
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj _) (stageIncl θ) fun q ↦
        (congrArg (· ≫ stageIncl θ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
          ((cutsStep_stageIncl θ q).trans (Category.comp_id _).symm) }
  have hc : IsColimit c :=
    isColimitOfUnion c (stageIncl_injective θ) (exists_stageIncl_eq θ)
  obtain ⟨T, S, a, b, e, ha, hb, he⟩ := exists_span_thomSeq_planeSeq θ
  have hiso : HigherCat.IsWeakEquivalence ((colimit.isColimit (cutsSeq θ)).desc c) :=
    isWeakEquivalence_of_isColimit (𝟙 _) (fun _ ↦ HigherCat.isWeakEquivalence_id _)
      (colimit.isColimit _) hc _ fun q ↦
        ((colimit.isColimit (cutsSeq θ)).fac c q).trans (Category.id_comp _).symm
  have h₁ := areWeaklyEquivalent_const _ (isWeakEquivalence_diag_cutNerve
    (F := EuclideanSpace ℝ (Fin d)) (E := TangentialFibre θ) (d := d))
  have h₂ := areWeaklyEquivalent_const _ (isWeakEquivalence_diag_straightInclusion
    (F := EuclideanSpace ℝ (Fin d)) (E := TangentialFibre θ) (d := d))
  have h₃ := areWeaklyEquivalent_const _ hiso
  have h₃' := areWeaklyEquivalent_const _ (isWeakEquivalence_diag_boundedInclusion
    (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d)
  have h₄ := areWeaklyEquivalent_const _ (isWeakEquivalence_colimMap_cutsToLongSeq θ)
  have h₅ := areWeaklyEquivalent_const _ (isWeakEquivalence_colimMap_longToClosed θ hD)
  have h₆ := areWeaklyEquivalent_const _ (isWeakEquivalence_colimMap_planeToClosed θ)
  have h₇ := areWeaklyEquivalent_const _ he
  have h₈ := areWeaklyEquivalent_const _ hb
  have h₉ := areWeaklyEquivalent_const _ ha
  have h₁₀ := areWeaklyEquivalent_const _ hT
  exact (h₁.symm _ _).trans _ _ _ (h₂.trans _ _ _ ((h₃'.symm _ _).trans _ _ _
    ((h₃.symm _ _).trans _ _ _ (h₄.trans _ _ _ (h₅.trans _ _ _ ((h₆.symm _ _).trans _ _ _
      (h₇.trans _ _ _ ((h₈.symm _ _).trans _ _ _ (h₉.trans _ _ _ (h₁₀.symm _ _))))))))))

end CobordismProgram.Stages
