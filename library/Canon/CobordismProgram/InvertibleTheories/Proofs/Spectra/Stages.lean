import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.LoopLevelEquivalence
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega

/-!
# Invariance of the stabilisation of a spectrum of simplicial sets

The stabilisation keeps level equivalences of spectra with Kan levels and Kan Ω-spectra.

## Main results

* `CobordismProgram.SimplicialStabilisation.isWeakEquivalence_map`: level equivalences of spectra
  with Kan levels are preserved.
* `CobordismProgram.SimplicialStabilisation.isWeakEquivalence_unit`: a Kan Ω-spectrum is
  equivalent to its stabilisation.
* `CobordismProgram.SimplicialStabilisation.map_unit`: the stabilised unit is the unit.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

namespace SimplicialStabilisation

variable (X : SSet.Spectrum.{0})

/-- The steps of a Kan Ω-spectrum are weak equivalences. -/
theorem isWeakEquivalence_step (hX : ∀ n, SSet.KanComplex (X.X n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) :
    ∀ r m, IsWeakEquivalence (step X r m).1 := fun r m =>
  match r with
  | 0 => hΩ m
  | r + 1 =>
    have := kanComplex_stage X hX r (m + 1)
    have := kanComplex_stage X hX (r + 1) (m + 1)
    LoopLevel.isWeakEquivalence_map _ (step X r (m + 1)).2 (isWeakEquivalence_step hX hΩ r (m + 1))

/-- For a Kan Ω-spectrum the transitions are weak equivalences. -/
theorem isWeakEquivalence_trans (hX : ∀ n, SSet.KanComplex (X.X n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) (r m : ℕ) :
    IsWeakEquivalence (trans X m r.zero_le) := by
  induction r with
  | zero =>
    rw [trans_refl]
    exact isWeakEquivalence_of_isIso _
  | succ r ih =>
    rw [← trans_trans X m r.zero_le r.le_succ, trans_succ]
    exact ih.comp (isWeakEquivalence_step X hX hΩ r m)

/-- A Kan Ω-spectrum is equivalent to its stabilisation. -/
theorem isWeakEquivalence_unit (hX : ∀ n, SSet.KanComplex (X.X n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) (m : ℕ) :
    IsWeakEquivalence ((unit X).app m) :=
  isWeakEquivalence_of_isColimit (F := (Functor.const ℕ).obj (X.X m)) (G := system X m)
    { app := fun r => (system X m).map (homOfLE r.zero_le)
      naturality := fun r _ h => (Category.id_comp _).trans
        ((congrArg (system X m).map (Subsingleton.elim _ _)).trans
          ((system X m).map_comp (homOfLE r.zero_le) h)) }
    (fun r => isWeakEquivalence_trans X hX hΩ r m) (isColimitConstCocone ℕ (X.X m))
    (colimit.isColimit (system X m)) _ fun r =>
      (Category.id_comp _).trans (colimit.w (system X m) (homOfLE r.zero_le)).symm

variable {X} {Y Z : SSet.Spectrum.{0}}

/-- Level equivalences of spectra with Kan levels are preserved. -/
theorem isWeakEquivalence_map (f : X ⟶ Y) (hX : ∀ n, SSet.KanComplex (X.X n))
    (hY : ∀ n, SSet.KanComplex (Y.X n)) (hf : ∀ n, IsWeakEquivalence (f.app n)) (m : ℕ) :
    IsWeakEquivalence ((map f).app m) := by
  have key : ∀ r m, IsWeakEquivalence (stageMap f r m).1 := fun r => by
    induction r with
    | zero => exact hf
    | succ r ih =>
      intro m
      have := kanComplex_stage X hX r (m + 1)
      have := kanComplex_stage Y hY r (m + 1)
      exact LoopLevel.isWeakEquivalence_map _ (stageMap f r (m + 1)).2 (ih (m + 1))
  exact isWeakEquivalence_of_isColimit (systemMap f m) (fun r => key r m)
    (colimit.isColimit _) (colimit.isColimit _) _ fun r => ι_colimMap _ r

/-- The stabilisation of the unit, on the stages. -/
theorem incl_trans (r m : ℕ) :
    incl X r m ≫ trans (spectrum X) m r.zero_le = (stageMap (unit X) r m).1 :=
  match r with
  | 0 => (congrArg (_ ≫ ·) (trans_refl (spectrum X) m 0)).trans (Category.comp_id _)
  | r + 1 => by
    have h₁ : trans (spectrum X) m (Nat.zero_le (r + 1)) = (step (spectrum X) 0 m).1 ≫
        LoopLevel.map (trans (spectrum X) (m + 1) r.zero_le) (base_trans _ _ _) := by
      exact ((congrArg₂ (· ≫ ·) (trans_succ (spectrum X) m 0).symm
        (map_trans (spectrum X) m r.zero_le)).trans (trans_trans (spectrum X) m _ _)).symm
    have h₂ : incl X (r + 1) m ≫ (step (spectrum X) 0 m).1 = inclLoop X r m :=
      (congrArg (incl X (r + 1) m ≫ ·) (adjointStructureMap_spectrum X m)).trans
        (incl_succ_adjoint X r m)
    refine (congrArg (incl X (r + 1) m ≫ ·) h₁).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans ?_
    exact LoopLevel.map_map _ _ (base_incl X r (m + 1)) (base_trans _ _ _)
      (incl_trans r (m + 1)) (stageMap (unit X) r (m + 1)).2

/-- The stabilised unit is the unit of the stabilisation. -/
theorem map_unit : map (unit X) = unit (spectrum X) :=
  SSet.Spectrum.Hom.ext (funext fun m => colimit.hom_ext fun r => by
    change incl X r m ≫ colimMap (systemMap (unit X) m) = incl X r m ≫ incl (spectrum X) 0 m
    refine (incl_colimMap (unit X) r m).trans ?_
    exact (congrArg (· ≫ _) (incl_trans r m).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (trans_incl (spectrum X) m r.zero_le))))

end SimplicialStabilisation

end CobordismProgram
