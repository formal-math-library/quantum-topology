/-
Child handles for the last components of a block.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.TowerCells

/-!
# The child handles of a stage

The identity is a handle map, and so are the children of a stage; two children are disjoint.

## Main results

* `DiscEmbedding.StageHandle.isHandleMap_child`: children are handle maps.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)
open StageHandle (halfTorus)

attribute [local instance] BingWhitehead.Tower.finite ChartedPattern.finite

theorem isHandleMap_id : IsHandleMap id (ContinuousMap.id (SolidTorus ℂ)) where
  continuousOn := continuousOn_id
  injOn := injOn_id _
  mapsTo := mapsTo_id _
  norm_fst_lt _ _ h := h
  norm_snd_eq_one_iff _ _ := Iff.rfl
  back _ := rfl
  exists_isOpen := ⟨{z | ‖z.1‖ < 1}, isOpen_lt continuous_fst.norm continuous_const, by
    rw [image_id, inter_comm]⟩

namespace StageHandle

variable {n : ℕ}

/-- A child of the stage model is a handle map with its component as back. -/
theorem isHandleMap_child (i : Fin n × Bool) : IsHandleMap (child n i) (pattern n i) where
  continuousOn := (continuous_child i).continuousOn
  injOn := by
    intro z hz w hw
    exact injOn_child i ⟨mem_closedBall_zero_iff.2 (handle_bound hz).1,
      mem_closedBall_zero_iff.2 (handle_bound hz).2⟩ ⟨mem_closedBall_zero_iff.2 (handle_bound hw).1,
        mem_closedBall_zero_iff.2 (handle_bound hw).2⟩
  mapsTo z hz := child_mem i (handle_bound hz).1 (handle_bound hz).2
  norm_fst_lt z hz _ := norm_child_fst_lt i (handle_bound hz).1 (handle_bound hz).2
  norm_snd_eq_one_iff z hz := by
    have h := levelRadius_child i (handle_bound hz).1 (handle_bound hz).2
    have h1 : ∀ b : ℂ, ‖b‖ = 1 ↔ levelRadius b = 1 := fun b => by
      rw [levelRadius]
      refine ⟨fun e => by rw [e]; norm_num, fun e => ?_⟩
      rcases max_choice (1 / 2 : ℝ) ‖b‖ with e' | e' <;> rw [e'] at e
      · norm_num at e
      · exact e
    rw [h1, h1, h]
  back p := child_level i p (by norm_num)
  exists_isOpen := by
    obtain ⟨O, hO, hOe⟩ := exists_isOpen_child i
    refine ⟨O, hO, hOe.trans (congrArg (child n i '' ·) ?_)⟩
    ext z
    rw [mem_prod, mem_ball_zero_iff, mem_closedBall_zero_iff]
    exact ⟨fun h => ⟨mem_handle h.1.le h.2, h.1⟩, fun h => ⟨h.2, (handle_bound h.1).2⟩⟩

/-- Children of one stage are disjoint as handles. -/
theorem disjoint_child_handle {i j : Fin n × Bool} (h : i ≠ j) :
    Disjoint (child n i '' closedBall 0 1) (child n j '' closedBall 0 1) :=
  have hsub : closedBall (0 : ℂ × ℂ) 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun _ hz => ⟨mem_closedBall_zero_iff.2 (handle_bound hz).1,
      mem_closedBall_zero_iff.2 (handle_bound hz).2⟩
  (disjoint_child h).mono (image_mono hsub) (image_mono hsub)

end StageHandle

end DiscEmbedding
