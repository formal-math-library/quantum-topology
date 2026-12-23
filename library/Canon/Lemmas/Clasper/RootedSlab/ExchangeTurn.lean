/-
Surgeries along solid tori read with their directions reversed.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.ExchangeCompose

/-!
# Surgery and the directions of the solid tori

Reversing both coordinates of some of the solid tori of a surgery realised within a set gives a
surgery realised within it by the same map.

## Main results

* `Clasper.IsSupportedExchange.turn_congr`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A surgery realised within a set depends only on the open solid tori, not on their
directions. -/
theorem IsSupportedExchange.turn_congr [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {ι : Type*} {κ κ' ν : ι → ℝ × ℂ → M} {f : M → M} {S : Set M}
    (h : IsSupportedExchange o κ ν f S) (s : ι → Bool)
    (he : ∀ x t (w : ℂ), ‖w‖ < 1 → κ' x (t, w) = κ x (turn (s x) (t, w))) :
    IsSupportedExchange o κ' (fun x p => ν x (turn (s x) p)) f S := by
  have hzero : ∀ (b : Bool) (t : ℝ), ∃ t' : ℝ, Clasper.turn b (t, (0 : ℂ)) = (t', 0) := by
    intro b t
    cases b
    · exact ⟨t, rfl⟩
    · exact ⟨-t, by simp [Clasper.turn, turnOver]⟩
  have hc : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ := by
    refine iUnion_congr fun x => Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := hzero (s x) t
      exact ⟨t', by simp only [he x t 0 (by simp), ht']⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := hzero (s x) t
      refine ⟨t', ?_⟩
      show κ' x (t', 0) = κ x (t, 0)
      rw [he x t' 0 (by simp), ← ht', turn_turn]
  refine ⟨(h.exchange.turn s).congr_tube he, h.isCompact, hc ▸ h.isClosed_cores,
    h.apply_of_notMem, fun x t w hw => ?_, fun x t w hw h0 => ?_⟩
  · rw [he x t w hw]
    exact h.tube_mem x _ _ ((norm_turn_snd _ _).trans_lt hw)
  · rw [hc, he x t w hw]
    refine h.tube_notMem_cores x _ _ ((norm_turn_snd _ _).trans_lt hw)
      fun e => h0 (norm_eq_zero.1 ?_)
    exact (norm_turn_snd (s x) (t, w)).symm.trans (norm_eq_zero.2 e)

end Clasper
