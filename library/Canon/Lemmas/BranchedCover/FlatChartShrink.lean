import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Straightening charts give charts onto `ℂ × F`

A chart in which a subset is the axis `z = 0` can be shrunk about a point of the subset and
stretched to a chart whose image is all of `ℂ × F`, with the subset still the axis.
-/

open Metric Set

noncomputable section

variable {X : Type*} [TopologicalSpace X] {B : Set X} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace OpenPartialHomeomorph

/-- Around a point of `B`, a chart in which `B` is the axis gives a smaller one onto `ℂ × F`. -/
theorem exists_source_subset_of_straighten (e : OpenPartialHomeomorph X (ℂ × F))
    (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) {b : X} (hb : b ∈ e.source) (hbB : b ∈ B) :
    ∃ c : OpenPartialHomeomorph X (ℂ × F), c.source ⊆ e.source ∧ b ∈ c.source ∧ c.target = univ ∧
      ∀ z ∈ c.source, z ∈ B ↔ (c z).1 = 0 := by
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 e.open_target _ (e.map_source hb)
  set U : OpenPartialHomeomorph (ℂ × F) (ℂ × F) := univBall (e b) r
  have hU : U.target = ball (e b) r := univBall_target _ hr
  have hUs : U.source = univ := univBall_source _ _
  have hb0 : (e b).1 = 0 := (hB b hb).1 hbB
  have hU1 : ∀ q, (U q).1 = 0 ↔ q.1 = 0 := fun q => by
    simp only [U, univBall, dif_pos hr]
    change (r • ((√(1 + ‖q‖ ^ 2))⁻¹ • q) + e b).1 = 0 ↔ q.1 = 0
    simp only [Prod.fst_add, Prod.smul_fst, hb0, add_zero, smul_eq_zero, inv_eq_zero, hr.ne',
      false_or]
    refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
    positivity
  refine ⟨e.trans U.symm, fun z hz => ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [trans_source] at hz
    exact hz.1
  · rw [trans_source, symm_source, hU]
    exact ⟨hb, mem_ball_self hr⟩
  · rw [trans_target, symm_target, hUs, univ_inter, symm_symm]
    exact eq_univ_of_forall fun q => hball (hU ▸ U.map_source (hUs ▸ mem_univ q))
  · rw [trans_source, symm_source] at hz
    rw [coe_trans, Function.comp_apply, hB z hz.1, ← hU1 (U.symm (e z)), U.right_inv hz.2]

/-- Around a point of `B`, a chart in which `B` is the axis gives one onto `ℂ × F`. -/
theorem exists_univ_of_straighten (e : OpenPartialHomeomorph X (ℂ × F))
    (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) {b : X} (hb : b ∈ e.source) (hbB : b ∈ B) :
    ∃ c : OpenPartialHomeomorph X (ℂ × F),
      b ∈ c.source ∧ c.target = univ ∧ ∀ z ∈ c.source, z ∈ B ↔ (c z).1 = 0 :=
  (e.exists_source_subset_of_straighten hB hb hbB).imp fun _ h => h.2

end OpenPartialHomeomorph
