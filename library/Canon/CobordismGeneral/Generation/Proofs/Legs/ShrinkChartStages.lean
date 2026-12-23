import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamily
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarMarks

/-!
# The stages of the shrink in a chart of a star family

With a large factor the patches of the shrink over the intervals at the end of the squeeze of the
fold of a chart are placed at all its stages.  These intervals agree on faces.

## Main results

* `CobordismGeneral.Generation.BirthChart.isPlaced_shrinkStage`: the stages are placed.
* `CobordismGeneral.Generation.BirthChart.starGrid_eq_reindex`: they agree on faces.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Sites (gridOf IsPatchOf)

noncomputable section

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-- **The stages of the shrink are placed** when the factor is large. -/
theorem isPlaced_shrinkStage (L : C(Canon.TopologicalSimplex a.len, ℝ)) (hL : ∀ s, 1 ≤ L s)
    (hfac : ∀ s, IsScaleFactor p C.starGrid (fun q ↦ (C.map q).2) C.func (L s) s) :
    (C.shrinkPatches (shrinkStage L hL) C.starGrid).IsPlaced
      (C.starGrid.comap (shrinkStage L hL).base) :=
  C.isPlaced_shrinkPatches C.isAxisSqueeze fun w ↦
    (shrinkStage_scale_or_factor L hL w).imp_right fun e ↦ by
      rw [e]
      exact hfac w.1

/-- **The squeezed intervals agree on faces.** -/
theorem starGrid_eq_reindex (f : b ⟶ a)
    {ρ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (hρ : ρ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart p Q ρ) :
    C'.starGrid = C.starGrid.comap (Canon.TopologicalSimplex.map f) := by
  have e : starSqueezeGrid (gridOf ρ.family.intervals) C'.starProfile =
      (starSqueezeGrid (gridOf σ.family.intervals) C.starProfile).comap
        ((Canon.TopologicalSimplex.map f).prodMap (ContinuousMap.id unitInterval)) :=
    starSqueezeGrid_eq _ C.starProfile C'.starProfile (Canon.TopologicalSimplex.map f)
      (fun r i t ↦ ⟨by subst hρ; rfl, by subst hρ; rfl⟩)
      (fun t ↦ C.foldSet_eq_reindex f hρ C' t) fun t X hX ↦ C.profile_eq_reindex f hρ C' hX
  refine MovingGrid.ext_ends ?_ ?_ <;> funext r i <;> refine ContinuousMap.ext fun s ↦ ?_
  · exact (starSqueezeGrid_one _ C'.starProfile r i s).1.symm.trans
      ((DFunLike.congr_fun (congrFun (congrArg (fun G ↦ G.lo r) e) i) (s, 1)).trans
        (starSqueezeGrid_one _ C.starProfile r i _).1)
  · exact (starSqueezeGrid_one _ C'.starProfile r i s).2.symm.trans
      ((DFunLike.congr_fun (congrFun (congrArg (fun G ↦ G.hi r) e) i) (s, 1)).trans
        (starSqueezeGrid_one _ C.starProfile r i _).2)

end CobordismGeneral.Generation.BirthChart
