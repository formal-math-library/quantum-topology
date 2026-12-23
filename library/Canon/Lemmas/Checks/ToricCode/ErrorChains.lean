import Canon.ToricCode.NoisyMemory
import Mathlib.Algebra.Module.ZMod

/-!
# Error chains and the recorded syndrome

A history of the noisy toric code is a chain of links of a cubic lattice: the errors of a round lie
in one slice, and a check that is read after them has the vertical link above its place.  The
violated checks form a second chain, of vertical links.  The two chains have the same boundary, and
this determines what is recorded: two histories leave the same record exactly when they differ by
a cycle.

## Main results

* `Checks.ErrorChains.syndromeHistory_eq_iff`
* `Checks.ErrorChains.syndromeHistory_eq_syndromeHistory_iff`
-/

open Finset ToricCode

namespace Checks.ErrorChains

variable {L : ℕ} [NeZero L] {T : ℕ}

/-- The interval below a successor. -/
theorem Iic_succ (t : Fin T) : Iic t.succ = insert t.succ (Iic t.castSucc) := by
  ext s
  simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

/-- Sequences with the same partial sums agree. -/
theorem eq_of_sum_Iic_eq {A : Type*} [AddCommGroup A] {f g : Fin (T + 1) → A}
    (h : ∀ t, ∑ s ∈ Iic t, f s = ∑ s ∈ Iic t, g s) : f = g := by
  have h0 : Iic (0 : Fin (T + 1)) = {0} := by ext; simp
  funext t
  cases t using Fin.cases with
  | zero => simpa [h0] using h 0
  | succ t =>
    have hn : t.succ ∉ Iic t.castSucc := by simp [Fin.le_def]
    have := h t.succ
    rwa [Iic_succ, sum_insert hn, sum_insert hn, h t.castSucc, add_left_inj] at this

/-- The boundary of the chain of links with the errors `h t` in the slice `t` and the vertical links
`v t` above that slice.  A link above the last slice has no upper end. -/
noncomputable def linkBoundary (h : Fin (T + 1) → PauliError L)
    (v : Fin (T + 1) → Check L → ZMod 2) : Fin (T + 1) → Check L → ZMod 2 :=
  fun t => syndrome L (h t) + v t + Fin.cases 0 (fun s => v s.castSucc) t

/-- The boundary of the chain of the errors and of the checks that are read wrongly. -/
noncomputable def errorBoundary (ω : NoiseHistory L T) : Fin (T + 1) → Check L → ZMod 2 :=
  linkBoundary (Fin.snoc (α := fun _ => PauliError L) ω.1 0)
    (Fin.snoc (α := fun _ => Check L → ZMod 2) ω.2 0)

/-- The boundary of the chain of the checks that are recorded as violated. -/
noncomputable def recordBoundary (r : SyndromeRecord L T) : Fin (T + 1) → Check L → ZMod 2 :=
  linkBoundary 0 (Fin.snoc (α := fun _ => Check L → ZMod 2) r.1 r.2)

/-- The syndrome as an additive map. -/
noncomputable def syndromeHom (L : ℕ) [NeZero L] : PauliError L →+ (Check L → ZMod 2) where
  toFun := syndrome L
  map_zero' := by funext c; rcases c with v | f <;> simp [syndrome]
  map_add' P Q := by funext c; rcases c with v | f <;> simp [syndrome]

/-- The boundaries up to the slice `t` add up to the link above it and the accumulated errors. -/
theorem sum_linkBoundary (h : Fin (T + 1) → PauliError L)
    (v : Fin (T + 1) → Check L → ZMod 2) (t : Fin (T + 1)) :
    ∑ s ∈ Iic t, linkBoundary h v s = syndrome L (∑ s ∈ Iic t, h s) + v t := by
  induction t using Fin.induction with
  | zero =>
    have h0 : Iic (0 : Fin (T + 1)) = {0} := by ext; simp
    simp [h0, linkBoundary]
  | succ t ih =>
    have hn : t.succ ∉ Iic t.castSucc := by simp [Fin.le_def]
    rw [Iic_succ, sum_insert hn, sum_insert hn, ih]
    change _ = syndromeHom L _ + _
    rw [map_add]
    change syndrome L (h t.succ) + v t.succ + v t.castSucc + (_ + v t.castSucc) =
      syndrome L (h t.succ) + syndrome L _ + _
    rw [add_add_add_comm, add_assoc (syndrome L (h t.succ) + v t.succ), ZModModule.add_self]
    abel

/-- The chain of violated checks and the chain of errors of a history have the same boundary, and
only the recorded data satisfy this. -/
theorem syndromeHistory_eq_iff (ω : NoiseHistory L T) (r : SyndromeRecord L T) :
    syndromeHistory L ω = r ↔ recordBoundary r = errorBoundary ω := by
  have key : ∀ t, Fin.snoc (α := fun _ => Check L → ZMod 2) (syndromeHistory L ω).1
      (syndromeHistory L ω).2 t = ∑ s ∈ Iic t, errorBoundary ω s := fun t => by
    rw [errorBoundary, sum_linkBoundary]
    cases t using Fin.lastCases with
    | last =>
      have : Iic (Fin.last T) = univ := by ext s; simp [Fin.le_last]
      simp [this, Fin.sum_univ_castSucc, syndromeHistory]
    | cast t => simp [Fin.sum_Iic_castSucc, syndromeHistory]
  have key' : ∀ t, Fin.snoc (α := fun _ => Check L → ZMod 2) r.1 r.2 t =
      ∑ s ∈ Iic t, recordBoundary r s := fun t => by
    rw [recordBoundary, sum_linkBoundary, sum_eq_zero (f := 0) fun _ _ => rfl]
    exact (add_eq_right.2 (map_zero (syndromeHom L))).symm
  constructor
  · rintro rfl
    exact eq_of_sum_Iic_eq fun t => by rw [← key, ← key']
  · intro h
    have : ∀ t, Fin.snoc (α := fun _ => Check L → ZMod 2) (syndromeHistory L ω).1
      (syndromeHistory L ω).2 t = Fin.snoc (α := fun _ => Check L → ZMod 2) r.1 r.2 t :=
      fun t => by rw [key, key', h]
    refine Prod.ext (funext fun t => ?_) ?_
    · simpa using this t.castSucc
    · simpa using this (Fin.last T)

/-- Two histories leave the same record exactly when their chains of errors have the same
boundary. -/
theorem syndromeHistory_eq_syndromeHistory_iff (ω ω' : NoiseHistory L T) :
    syndromeHistory L ω = syndromeHistory L ω' ↔ errorBoundary ω = errorBoundary ω' := by
  rw [syndromeHistory_eq_iff, (syndromeHistory_eq_iff ω' _).1 rfl, eq_comm]

end Checks.ErrorChains
