/-
Rays that miss finitely many smooth images.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lines through smooth images

The real multiples of the values of finitely many continuously differentiable maps from open
sets of a space of dimension `d` do not fill an open set of a space of dimension above `d + 1`.

## Main results

* `exists_mem_forall_smul_ne`: a point of the open set off all these lines.
-/

open Set Module
open scoped Topology

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A point of an open set off the lines through finitely many smooth images of smaller
dimension. -/
theorem exists_mem_forall_smul_ne {ι : Type*} [Countable ι] (s : ι → Set F) (f : ι → F → W)
    (hs : ∀ i, IsOpen (s i)) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (s i))
    (hdim : finrank ℝ F + 1 < finrank ℝ W) {O : Set W} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, ∀ i, ∀ x ∈ s i, ∀ t : ℝ, t • f i x ≠ v := by
  let g : ι → ℝ × F → W := fun i p => p.1 • f i p.2
  have hd : Dense (⋃ i, g i '' (univ ×ˢ s i))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2 hdim)
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    refine (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans ?_
    · have hp' : ContDiffAt ℝ 1 (g i) p := (contDiffAt_fst (𝕜 := ℝ)).smul
        (((hf i).contDiffAt ((hs i).mem_nhds hp.2)).comp p contDiffAt_snd)
      obtain ⟨C, t, ht, hC⟩ := hp'.exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
    · refine (dimH_mono (subset_univ _)).trans_eq ((Real.dimH_univ_eq_finrank (ℝ × F)).trans ?_)
      rw [Module.finrank_prod, Module.finrank_self, add_comm]
  obtain ⟨v, hv, hv'⟩ := hd.inter_open_nonempty O hO hne
  exact ⟨v, hv, fun i x hx t h => hv' (mem_iUnion.2 ⟨i, (t, x), ⟨mem_univ _, hx⟩, h⟩)⟩
