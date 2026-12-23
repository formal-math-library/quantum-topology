/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Isotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Moves
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Staircase

/-!
# The isotopy of a run in time

A schedule of flips along the braid of a word gives depths for its flips; every run has one.  Along
the staircase of these depths the motions of its tables, one after another, make one isotopy of the page fixed on the boundary, which
between two windows carries a triangle to its stage at the depth of that time.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule`, `Runs.schedule`: the depths of the flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule.time`: the depth at a time.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule.motion`, `isotopy`: the motions composed.

## Main results

* `Schedule.motion_succ`, `Schedule.isotopy_of_motion`: the stages along the isotopy.
-/

open Set Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model

variable {n N : ℕ}

/-- **A schedule** of the flips `l` of the table `T` along the braid of `w`: the flip `k` is made at
the depth `k + 1`, and from one depth to the next the table between is a stage. -/
structure Schedule (w : List (Fin (n - 1) × Bool)) (T : Fin N → Ordered (Vertex n))
    (l : List (Flip (Vertex n) N)) where
  /-- The depths. -/
  depth : ℕ → ℝ
  depth_zero : depth 0 = 0
  depth_last : depth (l.length + 1) = w.length
  depth_le : ∀ {j : ℕ}, j ≤ l.length → depth j ≤ depth (j + 1)
  isStage_depth : ∀ {j : ℕ}, j ≤ l.length → ∀ {t : ℝ}, t ∈ Icc (depth j) (depth (j + 1)) →
    Triangulates (centres w t) fun i => anticlockwise (after T (l.take j) i)
  valid : ∀ {j : ℕ} (hj : j < l.length), (l[j]).Valid (after T (l.take j))

variable {w : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

/-- A run has a schedule. -/
def Runs.schedule (h : Runs (centres w) 0 T l w.length) : Schedule w T l where
  depth := h.exists_depth.choose
  depth_zero := h.exists_depth.choose_spec.1
  depth_last := h.exists_depth.choose_spec.2.1
  depth_le hj := h.exists_depth.choose_spec.2.2.1 _ hj
  isStage_depth hj _ ht := h.exists_depth.choose_spec.2.2.2.1 _ hj _ ht
  valid hj := h.exists_depth.choose_spec.2.2.2.2 _ hj

namespace Schedule

variable (hr : Schedule w T l)

theorem isStage_start {j : ℕ} (hj : j ≤ l.length) :
    Triangulates (centres w (hr.depth j)) fun i => anticlockwise (after T (l.take j) i) :=
  hr.isStage_depth hj (left_mem_Icc.2 (hr.depth_le hj))

theorem isStage_end {j : ℕ} (hj : j ≤ l.length) :
    Triangulates (centres w (hr.depth (j + 1))) fun i => anticlockwise (after T (l.take j) i) :=
  hr.isStage_depth hj (right_mem_Icc.2 (hr.depth_le hj))

/-- **The depth at a time.** -/
def time (t : ℝ) : ℝ :=
  staircase l.length hr.depth t

theorem isStage_time {j : ℕ} (hj : j ≤ l.length) {t : ℝ} (ht : InSpan l.length j t) :
    Triangulates (centres w (hr.time t)) fun i => anticlockwise (after T (l.take j) i) :=
  hr.isStage_depth hj (staircase_mem hj (hr.depth_le hj) ht)

/-- The motion of the table between two flips. -/
theorem exists_step (j : ℕ) : ∃ K : C(Icc (0 : ℝ) 1 × page n, page n), IsFixedIsotopy K ∧
    ∀ (hj : j ≤ l.length) (u : Icc (0 : ℝ) 1) s (hs : s ∈ Icc (hr.depth j) (hr.depth (j + 1))),
      s = hr.depth j + u * (hr.depth (j + 1) - hr.depth j) → ∀ i q,
        K (u, stage (hr.isStage_start hj) i q) = stage (hr.isStage_depth hj hs) i q := by
  by_cases hj : j ≤ l.length
  · obtain ⟨K, hK, e⟩ := exists_isotopy_stage (hr.depth_le hj) fun _ ht => hr.isStage_depth hj ht
    exact ⟨K, hK, fun _ => e⟩
  · exact ⟨_, isFixedIsotopy_snd, fun h => absurd h hj⟩

/-- The motion between two flips. -/
def step (j : ℕ) : C(Icc (0 : ℝ) 1 × page n, page n) :=
  (hr.exists_step j).choose

/-- **The motions composed**, the `j`-th following its progress. -/
def motion : ℕ → C(Icc (0 : ℝ) 1 × page n, page n)
  | 0 => ⟨Prod.snd, continuous_snd⟩
  | j + 1 => (hr.step j).comp ⟨fun x => (progressMap l.length j x.1, motion j x), by fun_prop⟩

theorem motion_zero (x : Icc (0 : ℝ) 1 × page n) : hr.motion 0 x = x.2 :=
  rfl

theorem motion_apply_succ (j : ℕ) (t : Icc (0 : ℝ) 1) (p : page n) :
    hr.motion (j + 1) (t, p) = hr.step j (progressMap l.length j t, hr.motion j (t, p)) :=
  rfl

theorem isFixedIsotopy_motion : ∀ j, IsFixedIsotopy (hr.motion j)
  | 0 => isFixedIsotopy_snd
  | j + 1 => by
    have hK : IsFixedIsotopy (hr.step j) := (hr.exists_step j).choose_spec.1
    have hH := isFixedIsotopy_motion j
    refine ⟨fun t => (hK.bijective (progressMap l.length j t)).comp (hH.bijective t), fun p => ?_, fun t p hp => ?_⟩
    · rw [motion_apply_succ, hH.apply_zero, show progressMap l.length j 0 = 0 from
        Subtype.ext (progress_zero _ _), hK.apply_zero]
    · rw [motion_apply_succ, hH.fixed t p hp, hK.fixed _ p hp]

/-- **The isotopy of a run.** -/
def isotopy : C(Icc (0 : ℝ) 1 × page n, page n) :=
  hr.motion (l.length + 1)

theorem isFixedIsotopy_isotopy : IsFixedIsotopy hr.isotopy :=
  hr.isFixedIsotopy_motion _

/-- **The next motion** carries a stage from the one end to the other. -/
theorem motion_succ {j : ℕ} (hj : j ≤ l.length) {i : Fin N} {q : stdSimplex ℝ (Fin 3)}
    {p : page n} (e : hr.motion j (1, p) = stage (hr.isStage_start hj) i q) :
    hr.motion (j + 1) (1, p) = stage (hr.isStage_end hj) i q := by
  rw [motion_apply_succ, e]
  refine (hr.exists_step j).choose_spec.2 hj _ _ (right_mem_Icc.2 (hr.depth_le hj)) ?_ i q
  show _ = hr.depth j + progress l.length j 1 * _
  rw [progress_one]
  ring

/-- Motions that are over stand at their ends. -/
theorem motion_of_inSpan {j : ℕ} (hj : j ≤ l.length) {t : Icc (0 : ℝ) 1}
    (ht : InSpan l.length j t) (p : page n) : ∀ m ≤ j, hr.motion m (t, p) = hr.motion m (1, p)
  | 0, _ => rfl
  | m + 1, hm => by
    rw [motion_apply_succ, motion_apply_succ, motion_of_inSpan hj ht p m (Nat.le_of_succ_le hm),
      show progressMap l.length m t = progressMap l.length m 1 from
        Subtype.ext ((progress_of_lt_inSpan ht hm hj).trans (progress_one _ _).symm)]

/-- **Between two windows the isotopy carries a stage to that at the depth of the time.** -/
theorem isotopy_of_motion {j : ℕ} (hj : j ≤ l.length) {t : Icc (0 : ℝ) 1}
    (ht : InSpan l.length j t) {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {p : page n}
    (e : hr.motion j (1, p) = stage (hr.isStage_start hj) i q) :
    hr.isotopy (t, p) = stage (hr.isStage_time hj ht) i q := by
  have key : ∀ m, j + 1 ≤ m → m ≤ l.length + 1 →
      hr.motion m (t, p) = hr.motion (j + 1) (t, p) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ m hm ih =>
      intro hm'
      rw [motion_apply_succ, ih (Nat.le_of_succ_le hm'), show progressMap l.length m t = 0 from
        Subtype.ext (progress_of_inSpan_lt ht hm (Nat.le_of_succ_le_succ hm'))]
      exact (hr.exists_step m).choose_spec.1.apply_zero _
  rw [isotopy, key _ (Nat.succ_le_succ hj) le_rfl, motion_apply_succ,
    hr.motion_of_inSpan hj ht p j le_rfl, e]
  exact (hr.exists_step j).choose_spec.2 hj _ _ (staircase_mem hj (hr.depth_le hj) ht)
    (staircase_of_inSpan hj ht) i q

end DefectTQFT.SurgeryHQFT.OpenBook.Stages.Schedule

end
