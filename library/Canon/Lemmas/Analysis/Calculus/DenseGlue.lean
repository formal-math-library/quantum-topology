/-
Smooth maps fixed by a property on a dense set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Gluing along a dense set

If on a dense part of a set at most one value satisfies a property, and near every point of the
set some smooth map satisfies it on the dense part, then a smooth map on the whole set does.

## Main result

* `DenseGlue.exists_contDiffOn`.
-/

open Set Filter Topology
open scoped ContDiff

namespace DenseGlue

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : WithTop ℕ∞}

/-- **Smooth maps fixed on a dense set glue.** -/
theorem exists_contDiffOn {S D : Set E} (hD : S ⊆ closure (S ∩ D)) (Q : E → F → Prop)
    (huniq : ∀ x ∈ S ∩ D, ∀ a b, Q x a → Q x b → a = b)
    (hloc : ∀ x ∈ S, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ f : E → F,
      ContDiffOn ℝ n f (W ∩ S) ∧ ∀ y ∈ W ∩ (S ∩ D), Q y (f y)) :
    ∃ f : E → F, ContDiffOn ℝ n f S ∧ ∀ y ∈ S ∩ D, Q y (f y) := by
  classical
  choose W hW hxW f hf hQ using hloc
  refine ⟨fun x => if h : x ∈ S then f x h x else 0, ?_, fun y hy => ?_⟩
  swap
  · simpa [hy.1] using hQ y hy.1 y ⟨hxW y hy.1, hy⟩
  intro x hx
  refine ((hf x hx x ⟨hxW x hx, hx⟩).congr_of_mem (fun y hy => ?_) ⟨hxW x hx, hx⟩
    ).mono_of_mem_nhdsWithin
    (inter_comm S (W x hx) ▸ inter_mem_nhdsWithin S ((hW x hx).mem_nhds (hxW x hx)))
  -- the two maps agree near `y` on the dense part
  obtain ⟨hyW, hyS⟩ := hy
  simp only [dif_pos hyS]
  set V := W x hx ∩ W y hyS
  have hyV : y ∈ closure (V ∩ (S ∩ D)) :=
    mem_closure_iff_nhds.2 fun N hN => by
      obtain ⟨z, hz⟩ := mem_closure_iff_nhds.1 (hD hyS) (N ∩ V) (inter_mem hN
        (((hW x hx).inter (hW y hyS)).mem_nhds ⟨hyW, hxW y hyS⟩))
      exact ⟨z, hz.1.1, hz.1.2, hz.2⟩
  have : (𝓝[V ∩ (S ∩ D)] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyV
  have h1 := ((hf x hx).continuousOn y ⟨hyW, hyS⟩).mono_left
    (nhdsWithin_mono y fun z (hz : z ∈ V ∩ (S ∩ D)) => ⟨hz.1.1, hz.2.1⟩)
  have h2 := ((hf y hyS).continuousOn y ⟨hxW y hyS, hyS⟩).mono_left
    (nhdsWithin_mono y fun z (hz : z ∈ V ∩ (S ∩ D)) => ⟨hz.1.2, hz.2.1⟩)
  refine tendsto_nhds_unique_of_eventuallyEq h2 h1
    (eventually_nhdsWithin_of_forall fun z hz => ?_)
  exact huniq z hz.2 _ _ (hQ y hyS z ⟨hz.1.2, hz.2⟩) (hQ x hx z ⟨hz.1.1, hz.2⟩)

end DenseGlue
