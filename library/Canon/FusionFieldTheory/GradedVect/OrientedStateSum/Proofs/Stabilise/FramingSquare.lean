/-
The product with the interval and the restriction of framed bordisms to topological simplices.
-/
import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.FusionFieldTheory.GradedVect.Proofs.Rotation.Stabilisation
import Canon.Lemmas.Bordism.Higher.StabilisationMap

/-!
# Stabilised framed bordisms over topological simplices

The product of a tuple of framed bordisms with the open unit interval, restricted to the
topological simplex, is the product with the interval of the restriction, framed by the last
direction: the smooth and the continuous stabilisation agree.

## Main results

* `FusionFieldTheory.Stabilise.toOfDim_prodInterval`: **the two stabilisations agree.**
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord Canon.Bordism
open CobordismGeneral.Slices

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- **The two stabilisations agree.** Restricting the product of framed bordisms with the interval
to the topological simplex gives the product of the restriction, framed by the last direction. -/
theorem toOfDim_prodInterval (p : FramedTuple n m (fun i => k i.castSucc) a.len) :
    FramedTuple.toOfDim (a := a) (StableStrTuple.prodInterval (k := k) p) =
      suspFamily (Rotation.slicedFamily (ContinuousMap.const _ default) p.toOfDim) := by
  refine framedFamily_ext (BordismFamily.ext (funext fun i => ?_) (funext fun β => ?_))
    fun q hq hq' => funext fun j => ?_
  · induction i using Fin.lastCases with
    | last =>
      change ((ParamGrid.ofIntSimplex (prodIntervals p.1.1)).pull (stdIncl a.len)).toIntervalGrid
          (Fin.last n) =
        suspGrid (k := k) ((ParamGrid.ofIntSimplex p.1.1).pull (stdIncl a.len)).toIntervalGrid
          (Fin.last n)
      rw [suspGrid_last]
      simp only [ParamGrid.ofIntSimplex, ParamGrid.pull, ParamGrid.toIntervalGrid,
        prodIntervals_last]
      rfl
    | cast i =>
      change ((ParamGrid.ofIntSimplex (prodIntervals p.1.1)).pull (stdIncl a.len)).toIntervalGrid
          i.castSucc =
        suspGrid (k := k) ((ParamGrid.ofIntSimplex p.1.1).pull (stdIncl a.len)).toIntervalGrid
          i.castSucc
      rw [suspGrid_castSucc]
      simp only [ParamGrid.ofIntSimplex, ParamGrid.pull, ParamGrid.toIntervalGrid,
        prodIntervals_castSucc]
  · refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨z, hz, hzq⟩
      obtain ⟨h₀, h₁, h₂, -⟩ := (GraphInf.mem_prodInterval_iff _ z).1 hz
      change z.1.1 = (q.1.1, q.1.2, stdToExt q.2) at hzq
      rw [hzq] at h₁ h₂
      refine ⟨⟨h₁, h₂⟩, GraphInf.dropLast z, h₀, ?_⟩
      change (GraphInf.dropLast z).1.1 = _
      simp only [GraphInf.dropLast, hzq]
      rfl
    · rintro ⟨ht, z, hz, hzq⟩
      change z.1.1 = (q.1.1, fun i => q.1.2 i.castSucc, stdToExt q.2) at hzq
      refine ⟨PBordFrGamma.IsStabilisation.graphPoint z (q.1.2 (Fin.last n)) 0,
        ⟨z, hz, _, ht, 0, rfl⟩, ?_⟩
      refine Prod.ext (congrArg Prod.fst hzq :) (Prod.ext ?_ (congrArg (fun t => t.2.2) hzq :))
      exact (congrArg (fun x => Fin.snoc (α := fun _ => ℝ) x _)
        (congrArg (fun t => t.2.1) hzq :)).trans (Fin.snoc_init_self _)
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hq'
    obtain ⟨ht, hbase⟩ := hβ
    refine (FramedTuple.vec_eq_of_mem (StableStrTuple.prodInterval (k := k) p)
      ⟨(q.1, stdToExt q.2), _⟩ (β := β) ?_)
    refine (GraphInf.mem_prodInterval_iff _ _).2 ⟨(p.mem_graph_iff).2 ⟨hbase, ?_⟩, ht.1, ht.2, ?_⟩
    · change dropVec (suspFrame _ j) = _
      rw [dropVec_suspFrame]
      change ∑ i : Fin n, (default : StableFrames n).matrix i.castSucc j • _ = _
      refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ rfl
      simp [GraphInf.dropLast, matrix_default, Matrix.one_apply, Pi.single_apply]
    · change _ = (suspFrame _ j).2 (Fin.last n)
      rw [suspFrame_last]
      change _ = (default : StableFrames n).matrix (Fin.last n) j
      simp [matrix_default, Matrix.one_apply]

end FusionFieldTheory.Stabilise
